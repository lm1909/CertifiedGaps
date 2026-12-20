"""
    StaggeredUnconditional

Exact integer witness generator and verifier for unconditional Lean 4 spectral gap theorems of
the spin-1/2 antiferromagnetic Heisenberg chain in a staggered field,

    H_L = ∑_{j=1}^L S_j · S_{j+1} - h ∑_{j=1}^L (-1)^j S_j^z,

at h = m / 4 (m = 4 gives h = 1; m = 3 gives h = 3/4) on n₀ = 4 (rings L = 4, 8).

In the sublattice-rotated frame (`CertifiedGaps.StaggeredHeisenberg.model (m / 4)`), 8 H_L is an
exact integer symmetric stoquastic matrix. For each ring L ∈ {4, 8}, one integer ground trial
vector u (scaled by S = 2^40) encloses E₀(L) within rad = 10^-7, and one positive integer
Collatz–Wielandt vector w on {1, ..., 2^L - 1} proves a pointwise Loewner upper bound on
Tr exp(-β H_L) checked purely by integer arithmetic.
"""
module StaggeredUnconditional

using LinearAlgebra
using CertifiedGaps
using CertifiedGaps.ExactArithmetic: RationalBig, parse_rational
using CertifiedGaps.Recurrence: certified_gap_bound, rational_gap_chain
using CertifiedGaps.Results
using CertifiedGaps.RingModels: RingModel, rp_certificate, verify_rp, cell_model, is_frame_change
using CertifiedGaps.Spins: exact_spin_half

export POINTS, SCALE, RAD, A_DEN, POW_DEN, Q16_NUM, Q16_DEN, MAX_BUCKET,
    site_model, site_rp, physical_cell_model, frame_check,
    diag8, apply_H8, apply_H8_sub, pow16_table,
    generate_point, verify_point, write_lean_data, certificate_path, MODEL_DIR

const Q = RationalBig
const MODEL_DIR = dirname(@__DIR__)
const RESULTS_DIR = joinpath(MODEL_DIR, "results")

"Target flagship Table I points: (tag, m = 4h, β₀)."
const POINTS = [
    (tag = "h1", m = 4, h = Q(1, 1), β = Q(4, 1)),
    (tag = "h3_4", m = 3, h = Q(3, 4), β = Q(19, 4)),
]

const SCALE = big(2)^40
const RAD = Q(1, 10^7)
const A_DEN = big(10)^8
const POW_DEN = big(10)^10
const Q16_NUM = big(93941307)   # exp(-1/16) <= 93941307 / 10^8
const Q16_DEN = big(10)^8
const MAX_BUCKET = 240
const DEFECT_DIGITS = 8

certificate_path(tag; dir = RESULTS_DIR) = joinpath(dir, "certificate_$(tag).json")

# ------------------------------------------------------------------ exact model & RP verification
const X, J, Z, I2 = let S = exact_spin_half(Q); (S.x, S.iy, S.z, S.id) end
const ROT_U = 2J

physical_bond() = kron(X, X) - kron(J, J) + kron(Z, Z)
rotated_bond() = -(kron(X, X) + kron(J, J) + kron(Z, Z))

"One-site rotated-frame RingModel matching CertifiedGaps.StaggeredHeisenberg.model h."
site_model(h::Q) = RingModel(2, rotated_bond(), -h * Z; charge = [0, 1], modulus = 2,
    reflection = I2, name = "spin-1/2 Heisenberg, staggered field $h, rotated frame")

"Exact real RP certificate: -h_bond = X⊗X + (iSʸ)⊗(iSʸ) + Z⊗Z, o = -h Z."
site_rp(h::Q) = rp_certificate(site_model(h); factors = [X, J, Z])

"Two-site physical staggered-field RingModel for exact frame equivalence checking."
function physical_cell_model(h::Q)
    b = physical_bond()
    o_phys = b + h * kron(Z, I2) - h * kron(I2, Z)
    # Inter-cell bond acts between site 2 of cell j and site 1 of cell j+1.
    h_phys = zeros(Q, 16, 16)
    for s1 in 0:1, s2 in 0:1, t1 in 0:1, t2 in 0:1
        col = (s1 * 2 + s2) * 4 + (t1 * 2 + t2) + 1
        for s2p in 0:1, t1p in 0:1
            val = b[s2p * 2 + t1p + 1, s2 * 2 + t1 + 1]
            val == 0 && continue
            row = (s1 * 2 + s2p) * 4 + (t1p * 2 + t2) + 1
            h_phys[row, col] += val
        end
    end
    return RingModel(4, h_phys, o_phys; name = "physical staggered Heisenberg $h")
end

"Exact unitary equivalence check between physical 2-site cell model and rotated site_model."
function frame_check(h::Q)
    U_cell = kron(ROT_U, I2)
    return is_frame_change(physical_cell_model(h), cell_model(site_model(h), 2), U_cell)
end

# ------------------------------------------------------------------ exact integer Hamiltonian 8 H_L
"Diagonal entry of 8 H_L at h = m / 4 on bitstring s ∈ 0 .. 2^L - 1."
function diag8(m::Integer, L::Int, s::Int)
    acc = big(0)
    for j in 0:(L - 1)
        jn = (j + 1) % L
        zj = ((s >> j) & 1) == 0 ? big(1) : big(-1)
        zjn = ((s >> jn) & 1) == 0 ? big(1) : big(-1)
        acc += -2 * zj * zjn - big(m) * zj
    end
    return acc
end

"Action (8 H_L v)[s] on a 0-indexed vector v of length 2^L (stored 1-indexed in Julia)."
function apply_H8(m::Integer, L::Int, v::AbstractVector{<:Integer}, s::Int)
    acc = diag8(m, L, s) * big(v[s + 1])
    for j in 0:(L - 1)
        jn = (j + 1) % L
        if ((s >> j) & 1) == ((s >> jn) & 1)
            s2 = xor(s, (1 << j) | (1 << jn))
            acc -= 4 * big(v[s2 + 1])
        end
    end
    return acc
end

"Action (8 H_L|_{B^c} w)[s] on B^c = {1, ..., 2^L - 1}, where w[s] is for state s ∈ 1 .. 2^L - 1."
function apply_H8_sub(m::Integer, L::Int, w::AbstractVector{<:Integer}, s::Int)
    acc = diag8(m, L, s) * big(w[s])
    for j in 0:(L - 1)
        jn = (j + 1) % L
        if ((s >> j) & 1) == ((s >> jn) & 1)
            s2 = xor(s, (1 << j) | (1 << jn))
            s2 != 0 && (acc -= 4 * big(w[s2]))
        end
    end
    return acc
end

"Dense Float64 matrix of 8 H_L for witness search (never trusted; checked in exact arithmetic)."
function dense_H8(m::Integer, L::Int)
    N = 1 << L
    H = zeros(Float64, N, N)
    for s in 0:(N - 1)
        H[s + 1, s + 1] = Float64(diag8(m, L, s))
        for j in 0:(L - 1)
            jn = (j + 1) % L
            if ((s >> j) & 1) == ((s >> jn) & 1)
                s2 = xor(s, (1 << j) | (1 << jn))
                H[s2 + 1, s + 1] -= 4.0
            end
        end
    end
    return H
end

"Precomputed upper bounds ceil(POW_DEN * (Q16_NUM / Q16_DEN)^k) for k = 0 .. MAX_BUCKET."
function pow16_table()
    q = Q(Q16_NUM, Q16_DEN)
    return [cld(numerator(q^k) * POW_DEN, denominator(q^k)) for k in 0:MAX_BUCKET]
end

round_up(x::Q, digits::Int) = (s = big(10)^digits; Q(cld(numerator(x) * s, denominator(x)), s))

# ------------------------------------------------------------------ convex Collatz-Wielandt search
function optimize_cw_weights(H8::Matrix{Float64}, β::Float64, E0::Float64; nsteps = 3000)
    Hsub = H8[2:end, 2:end] ./ 8.0
    n = size(Hsub, 1)
    D = diag(Hsub)
    nbrs = [Tuple{Int,Float64}[] for _ in 1:n]
    for i in 1:n, j in 1:n
        if i != j && Hsub[i, j] < -1e-12
            push!(nbrs[i], (j, -Hsub[i, j]))
        end
    end
    u = zeros(n)
    function val_grad(u)
        mu = copy(D)
        for i in 1:n, (j, a) in nbrs[i]
            mu[i] -= a * exp(clamp(u[j] - u[i], -30.0, 30.0))
        end
        ex = [-β * (mu[i] - E0) for i in 1:n]
        mx = maximum(ex)
        w = [exp(ex[i] - mx) for i in 1:n]
        S = sum(w)
        p = w ./ S
        g = zeros(n)
        for i in 1:n, (j, a) in nbrs[i]
            t = p[i] * β * a * exp(clamp(u[j] - u[i], -30.0, 30.0))
            g[j] += t
            g[i] -= t
        end
        return mx + log(S), g
    end
    Φ, g = val_grad(u)
    lr = 0.5
    for _ in 1:nsteps
        gn = maximum(abs, g)
        gn < 1e-11 && break
        unew = u .- (lr / max(1.0, gn)) .* g
        Φn, gn2 = val_grad(unew)
        if Φn < Φ
            u = unew; Φ = Φn; g = gn2
            lr = min(lr * 1.1, 2.0)
        else
            lr *= 0.5
        end
    end
    w_raw = exp.(u .- maximum(u))
    # Keep ratios moderate so all entries fit comfortably in 1 .. 10^6.
    w_min = max(minimum(w_raw), 1e-5)
    w_scaled = clamp.(w_raw ./ w_min, 1.0, 1e6)
    return round.(BigInt, w_scaled)
end

"Generate and verify the exact integer witness for one ring length L."
function generate_ring_witness(m::Int, L::Int, β::Q)
    H8 = dense_H8(m, L)
    F = eigen(Symmetric(H8))
    E0_8 = F.values[1]
    v0 = F.vectors[:, 1]
    v0[1] < 0 && (v0 = -v0)
    u = round.(BigInt, v0 .* Float64(SCALE))
    lam = round(BigInt, E0_8 * Float64(SCALE))

    # Exact ground-state residual check.
    dot_u = sum(x -> x^2, u)
    res_sq = sum(s -> (SCALE * apply_H8(m, L, u, s) - lam * u[s + 1])^2, 0:((1 << L) - 1))
    abs(dot_u - SCALE^2) * big(10)^10 <= SCALE^2 || error("L=$L: norm check failed")
    res_sq * big(10)^14 <= SCALE^4 || error("L=$L: residual check failed")

    # Rational bracket [a_low, b_hi] containing lam / (8 * SCALE) ± RAD.
    center = Q(lam, 8 * SCALE)
    a_num = fld(numerator(center - RAD) * A_DEN, denominator(center - RAD))
    b_num = cld(numerator(center + RAD) * A_DEN, denominator(center + RAD))
    a_low, b_hi = Q(a_num, A_DEN), Q(b_num, A_DEN)
    a_low <= center - RAD && center + RAD <= b_hi || error("L=$L: bracket error")

    # Positive Collatz-Wielandt integer weights on B^c = {1, ..., 2^L - 1}.
    w = optimize_cw_weights(H8, Float64(β), E0_8 / 8.0)
    b_num_q, b_den_q = numerator(β), denominator(β)
    k = Vector{Int}(undef, (1 << L) - 1)
    for s in 1:((1 << L) - 1)
        w[s] > 0 || error("L=$L: nonpositive weight")
        hw = apply_H8_sub(m, L, w, s)
        # Want β * (μ(s) - a_low) >= k[s] / 16, i.e.,
        # 2 * b_num * (A_DEN * hw - 8 * a_num * w) >= k[s] * b_den * A_DEN * w.
        lhs = 2 * b_num_q * (A_DEN * hw - 8 * a_num * w[s])
        rhs_unit = b_den_q * A_DEN * w[s]
        ks = Int(min(big(MAX_BUCKET), fld(lhs, rhs_unit)))
        ks >= 16 || error("L=$L, s=$s: bucket $ks < 16 (gap below 1/β)")
        k[s] = ks
    end
    tbl = pow16_table()
    T_num = sum(tbl[ks + 1] for ks in k)
    return (; L, u, lam, dot_u, res_sq, a_num, b_num, w, k, T_num)
end

"Verify a ring witness purely in exact BigInt / Rational{BigInt} arithmetic."
function verify_ring_witness(m::Int, β::Q, rw)
    L = rw.L
    N = 1 << L
    length(rw.u) == N || error("L=$L: wrong u length")
    length(rw.w) == N - 1 && length(rw.k) == N - 1 || error("L=$L: wrong w/k length")
    dot_u = sum(x -> big(x)^2, rw.u)
    res_sq = sum(s -> (SCALE * apply_H8(m, L, rw.u, s) - big(rw.lam) * big(rw.u[s + 1]))^2,
        0:(N - 1))
    abs(dot_u - SCALE^2) * big(10)^10 <= SCALE^2 || error("L=$L: norm bound failed")
    res_sq * big(10)^14 <= SCALE^4 || error("L=$L: residual bound failed")
    center = Q(rw.lam, 8 * SCALE)
    a_low, b_hi = Q(rw.a_num, A_DEN), Q(rw.b_num, A_DEN)
    a_low <= center - RAD || error("L=$L: a_low too high")
    center + RAD <= b_hi || error("L=$L: b_hi too low")
    b_hi < a_low + 1 / β || error("L=$L: ρ = a_low + 1/β not above b_hi")
    b_num_q, b_den_q = numerator(β), denominator(β)
    tbl = pow16_table()
    T_sum = big(0)
    for s in 1:(N - 1)
        ws = big(rw.w[s])
        ks = rw.k[s]
        ws > 0 || error("L=$L, s=$s: w <= 0")
        16 <= ks <= MAX_BUCKET || error("L=$L, s=$s: bucket out of range")
        hw = apply_H8_sub(m, L, rw.w, s)
        lhs = 2 * b_num_q * (A_DEN * hw - 8 * big(rw.a_num) * ws)
        rhs = big(ks) * b_den_q * A_DEN * ws
        lhs >= rhs || error("L=$L, s=$s: bucket inequality failed")
        T_sum += tbl[ks + 1]
    end
    T_sum <= big(rw.T_num) || error("L=$L: T_num bound failed")
    return (; a_low, b_hi, T = Q(rw.T_num, POW_DEN), dot_u, res_sq)
end

"Generate and verify a full point certificate (L = 4 and L = 8 witnesses, defects, gap bounds)."
function generate_point(p)
    verify_rp(site_model(p.h), site_rp(p.h))
    frame_check(p.h) || error("frame check failed at h = $(p.h)")
    r4 = generate_ring_witness(p.m, 4, p.β)
    r8 = generate_ring_witness(p.m, 8, p.β)
    v4 = verify_ring_witness(p.m, p.β, r4)
    v8 = verify_ring_witness(p.m, p.β, r8)
    x_s = p.β * (v8.b_hi - 2 * v4.a_low)
    x_t = 2 * p.β * (v8.b_hi - v8.a_low)
    exp_neg_xs_lo = 1 - x_s + x_s^2 / 2 - x_s^3 / 6
    exp_neg_xt_lo = 1 - x_t + x_t^2 / 2 - x_t^3 / 6
    ps_lo = exp_neg_xs_lo / (1 + v4.T)^2
    pt_lo = exp_neg_xt_lo / (1 + v8.T)^2
    eps_s = round_up(1 - ps_lo, DEFECT_DIGITS)
    eps_t = round_up(1 - pt_lo, DEFECT_DIGITS)
    ib = certified_gap_bound(eps_s, eps_t, p.β)
    ib.bound === nothing && error("interval bound failed at h = $(p.h)")
    rc = rational_gap_chain(eps_s, eps_t, 4, p.β; steps = 9)
    chain_bound = parse_rational(rc["gap_strict_lower"])
    return (; point = p, r4, r8, x_s, x_t, T4 = v4.T, T8 = v8.T, eps_s, eps_t,
        interval_bound = ib, chain_bound)
end

function encode_ring(rw)
    return Dict(
        "L" => rw.L,
        "lam" => string(rw.lam),
        "a_num" => string(rw.a_num),
        "b_num" => string(rw.b_num),
        "T_num" => string(rw.T_num),
        "u" => string.(rw.u),
        "w" => string.(rw.w),
        "k" => rw.k,
    )
end

function decode_ring(d)
    return (; L = Int(d["L"]), lam = parse(BigInt, d["lam"]),
        a_num = parse(BigInt, d["a_num"]), b_num = parse(BigInt, d["b_num"]),
        T_num = parse(BigInt, d["T_num"]),
        u = parse.(BigInt, d["u"]), w = parse.(BigInt, d["w"]), k = Int.(d["k"]))
end

"Write one point's exact JSON certificate."
function write_certificate(path, res, meta)
    p = res.point
    payload = Dict{String,Any}(
        "format" => "StaggeredHeisenberg unconditional Collatz-Wielandt certificate v1",
        "model" => "spin-1/2 Heisenberg chain in a staggered field",
        "h" => string(p.h),
        "m_4h" => p.m,
        "n0" => 4,
        "beta0" => string(p.β),
        "epsilon_s" => string(res.eps_s),
        "epsilon_t" => string(res.eps_t),
        "x_s" => string(res.x_s),
        "x_t" => string(res.x_t),
        "T4" => string(res.T4),
        "T8" => string(res.T8),
        "gap_lower_bound" => string(res.chain_bound),
        "interval_bound_decimal" => string(res.interval_bound.bound),
        "ring4" => encode_ring(res.r4),
        "ring8" => encode_ring(res.r8),
        "metadata" => meta,
    )
    write_result(path, payload)
    return payload
end

"Replay and verify a stored certificate JSON from scratch in exact arithmetic."
function verify_point(path, p)
    d = read_result(path, Dict{String,Any})
    parse_rational(d["h"]) == p.h || error("$path: h mismatch")
    Int(d["m_4h"]) == p.m || error("$path: m mismatch")
    Int(d["n0"]) == 4 || error("$path: n0 mismatch")
    parse_rational(d["beta0"]) == p.β || error("$path: beta0 mismatch")
    verify_rp(site_model(p.h), site_rp(p.h))
    frame_check(p.h) || error("$path: frame check failed")
    r4, r8 = decode_ring(d["ring4"]), decode_ring(d["ring8"])
    v4, v8 = verify_ring_witness(p.m, p.β, r4), verify_ring_witness(p.m, p.β, r8)
    x_s = p.β * (v8.b_hi - 2 * v4.a_low)
    x_t = 2 * p.β * (v8.b_hi - v8.a_low)
    exp_neg_xs_lo = 1 - x_s + x_s^2 / 2 - x_s^3 / 6
    exp_neg_xt_lo = 1 - x_t + x_t^2 / 2 - x_t^3 / 6
    eps_s = parse_rational(d["epsilon_s"])
    eps_t = parse_rational(d["epsilon_t"])
    (1 - eps_s) <= exp_neg_xs_lo / (1 + v4.T)^2 || error("$path: eps_s too small")
    (1 - eps_t) <= exp_neg_xt_lo / (1 + v8.T)^2 || error("$path: eps_t too small")
    ib = certified_gap_bound(eps_s, eps_t, p.β)
    ib.bound !== nothing || error("$path: interval bound failed")
    rc = rational_gap_chain(eps_s, eps_t, 4, p.β; steps = 9)
    chain_bound = parse_rational(rc["gap_strict_lower"])
    chain_bound == parse_rational(d["gap_lower_bound"]) || error("$path: chain bound mismatch")
    return (; eps_s, eps_t, interval_bound = ib.bound, chain_bound)
end

# ------------------------------------------------------------------ Lean 4 data generator
const U_BITS = 44
const U_BIAS = big(2)^42
const W_BITS = 24
const K_BITS = 8
const POW_BITS = 40

function pack_unsigned(vals, bits::Int)
    bound = big(1) << bits
    acc = big(0)
    for (i, v) in enumerate(vals)
        bv = big(v)
        0 <= bv < bound || error("value $bv out of $bits-bit unsigned range at index $i")
        acc += bv << ((i - 1) * bits)
    end
    return acc
end

function pack_signed(vals, bits::Int, bias::BigInt)
    return pack_unsigned([big(v) + bias for v in vals], bits)
end

"Write `code/leaderboard/Leaderboard/Unconditional/StaggeredHeisenbergData.lean`."
function write_lean_data(path, results)
    tbl = pow16_table()
    io = IOBuffer()
    println(io, "/-")
    println(io, "Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.")
    println(io, "Released under Apache 2.0 license as described in the file LICENSE.")
    println(io, "Authors: CertifiedGaps contributors")
    println(io, "-/")
    println(io, "")
    println(io, "/-!")
    println(io, "# Packed integer witness data for unconditional staggered-field Heisenberg seeds")
    println(io, "")
    println(io, "Generated by `code/models/staggered_heisenberg_unconditional/certify.jl`.")
    println(io, "Checked by `decide +kernel` in `Leaderboard.Unconditional.StaggeredHeisenberg`.")
    println(io, "Bit widths: `pow16Packed` (40-bit unsigned), `*_u` (44-bit signed, bias `2^42`),")
    println(io, "`*_w` (24-bit unsigned), `*_k` (8-bit unsigned).")
    println(io, "-/")
    println(io, "")
    println(io, "namespace Leaderboard.Unconditional.StaggeredHeisenbergData")
    println(io, "")
    println(io, "/-- Packed upper bounds `⌈10¹⁰ · (93941307 / 10⁸)^k⌉` (40 bits each, `k = 0..240`). -/")
    println(io, "def pow16Packed : Nat := ", pack_unsigned(tbl, POW_BITS))
    for res in results
        tag = res.point.tag
        println(io, "")
        println(io, "/-! ### Point `$(tag)` (`h = $(res.point.h)`, `β₀ = $(res.point.β)`) -/")
        for (Ltag, rw) in (("4", res.r4), ("8", res.r8))
            pfx = "$(tag)_L$(Ltag)"
            println(io, "def $(pfx)_lam : Int := $(rw.lam)")
            println(io, "def $(pfx)_aNum : Int := $(rw.a_num)")
            println(io, "def $(pfx)_bNum : Int := $(rw.b_num)")
            println(io, "def $(pfx)_TNum : Nat := $(rw.T_num)")
            println(io, "def $(pfx)_u : Nat := ", pack_signed(rw.u, U_BITS, U_BIAS))
            println(io, "def $(pfx)_w : Nat := ", pack_unsigned(rw.w, W_BITS))
            println(io, "def $(pfx)_k : Nat := ", pack_unsigned(rw.k, K_BITS))
        end
    end
    println(io, "")
    println(io, "end Leaderboard.Unconditional.StaggeredHeisenbergData")
    mkpath(dirname(path))
    write(path, String(take!(io)))
    return path
end

end
