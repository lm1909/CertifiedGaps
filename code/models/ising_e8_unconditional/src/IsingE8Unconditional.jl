"""
    IsingE8Unconditional

Exact integer witness generator and verifier for unconditional Lean 4 spectral gap theorems of
the longitudinal-field Ising chain,

    H_L = -∑_{j=1}^L Z_j Z_{j+1} - g ∑_{j=1}^L X_j - h ∑_{j=1}^L Z_j,

on the E8 quantum critical line (g = 1, h ∈ {1, 1/2, 1/4}) and paramagnetic side (g = 2, h = 1),
at seed length n₀ = 4 (rings L = 4, 8).

In the physical computational basis (`CertifiedGaps.IsingLongitudinal.model g h`), 4 H_L at
g = mg / 4, h = mh / 4 is an exact integer real symmetric stoquastic matrix (off-diagonal
entries equal -mg <= 0 on single-spin flips). For each ring L ∈ {4, 8}, one integer ground trial
vector u (scaled by S = 2^40) encloses E₀(L) within rad = 10^-7, and one positive integer
Collatz–Wielandt vector w on {1, ..., 2^L - 1} proves a pointwise Loewner upper bound on
Tr exp(-β H_L) checked purely by integer arithmetic.
"""
module IsingE8Unconditional

using LinearAlgebra
using CertifiedGaps
using CertifiedGaps.ExactArithmetic: RationalBig, parse_rational
using CertifiedGaps.Recurrence: certified_gap_bound, rational_gap_chain
using CertifiedGaps.Results
using CertifiedGaps.RingModels: RingModel, rp_certificate, verify_rp

export POINTS, SCALE, RAD, A_DEN, POW_DEN, Q16_NUM, Q16_DEN, MAX_BUCKET,
    site_model, site_rp, diag4, apply_H4, apply_H4_sub, pow16_table,
    generate_point, verify_point, write_lean_data, certificate_path, MODEL_DIR

const Q = RationalBig
const MODEL_DIR = dirname(@__DIR__)
const RESULTS_DIR = joinpath(MODEL_DIR, "results")

"Target points: (tag, mg = 4g, mh = 4h, g, h, β₀)."
const POINTS = [
    (tag = "g1_h1",   mg = 4, mh = 4, g = Q(1, 1), h = Q(1, 1), β = Q(3, 1)),
    (tag = "g1_h1_2", mg = 4, mh = 2, g = Q(1, 1), h = Q(1, 2), β = Q(7, 2)),
    (tag = "g1_h1_4", mg = 4, mh = 1, g = Q(1, 1), h = Q(1, 4), β = Q(9, 2)),
    (tag = "g2_h1",   mg = 8, mh = 4, g = Q(2, 1), h = Q(1, 1), β = Q(4, 1)),
]

const SCALE = big(2)^40
const RAD = Q(1, 10^7)
const A_DEN = big(10)^8
const POW_DEN = big(10)^10
const Q16_NUM = big(93941307)   # exp(-1/16) <= 93941307 / 10^8
const Q16_DEN = big(10)^8
const MAX_BUCKET = 255
const DEFECT_DIGITS = 8

certificate_path(tag; dir = RESULTS_DIR) = joinpath(dir, "certificate_$(tag).json")

# ------------------------------------------------------------------ exact model & RP verification
const PAULI_X = Q[0 1; 1 0]
const PAULI_Z = Q[1 0; 0 -1]
const ID2 = Q[1 0; 0 1]

"One-site physical-basis RingModel matching CertifiedGaps.IsingLongitudinal.model g h."
site_model(g::Q, h::Q) = RingModel(2, -kron(PAULI_Z, PAULI_Z), -g * PAULI_X - h * PAULI_Z;
    reflection = ID2, name = "Ising chain, g = $g, h = $h")

"Exact real RP certificate: -h_bond = Z ⊗ Z, o = -g X - h Z."
site_rp(g::Q, h::Q) = rp_certificate(site_model(g, h); factors = [PAULI_Z])

# ------------------------------------------------------------------ exact integer Hamiltonian 4 H_L
"Diagonal entry of 4 H_L at h = mh / 4 on bitstring s ∈ 0 .. 2^L - 1."
function diag4(mh::Integer, L::Int, s::Int)
    acc = big(0)
    for j in 0:(L - 1)
        jn = (j + 1) % L
        zj = ((s >> j) & 1) == 0 ? big(1) : big(-1)
        zjn = ((s >> jn) & 1) == 0 ? big(1) : big(-1)
        acc += -4 * zj * zjn - big(mh) * zj
    end
    return acc
end

"Action (4 H_L v)[s] on a 0-indexed vector v of length 2^L (stored 1-indexed in Julia)."
function apply_H4(mg::Integer, mh::Integer, L::Int, v::AbstractVector{<:Integer}, s::Int)
    acc = diag4(mh, L, s) * big(v[s + 1])
    for j in 0:(L - 1)
        s2 = xor(s, 1 << j)
        acc -= big(mg) * big(v[s2 + 1])
    end
    return acc
end

"Action (4 H_L|_{B^c} w)[s] on B^c = {1, ..., 2^L - 1}, where w[s] is for state s ∈ 1 .. 2^L - 1."
function apply_H4_sub(mg::Integer, mh::Integer, L::Int, w::AbstractVector{<:Integer}, s::Int)
    acc = diag4(mh, L, s) * big(w[s])
    for j in 0:(L - 1)
        s2 = xor(s, 1 << j)
        s2 != 0 && (acc -= big(mg) * big(w[s2]))
    end
    return acc
end

"Dense Float64 matrix of 4 H_L for witness search (never trusted; checked in exact arithmetic)."
function dense_H4(mg::Integer, mh::Integer, L::Int)
    N = 1 << L
    H = zeros(Float64, N, N)
    for s in 0:(N - 1)
        H[s + 1, s + 1] = Float64(diag4(mh, L, s))
        for j in 0:(L - 1)
            s2 = xor(s, 1 << j)
            H[s2 + 1, s + 1] -= Float64(mg)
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
function optimize_cw_weights(H4::Matrix{Float64}, β::Float64, E0::Float64; nsteps = 3000)
    Hsub = H4[2:end, 2:end] ./ 4.0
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
    w_scaled = clamp.(w_raw .* 1e7, 1.0, 1e7)
    return round.(BigInt, w_scaled)
end

"Generate and verify the exact integer witness for one ring length L."
function generate_ring_witness(mg::Int, mh::Int, L::Int, β::Q)
    H4 = dense_H4(mg, mh, L)
    F = eigen(Symmetric(H4))
    E0_4 = F.values[1]
    v0 = F.vectors[:, 1]
    v0[1] < 0 && (v0 = -v0)
    u = round.(BigInt, v0 .* Float64(SCALE))
    lam = round(BigInt, E0_4 * Float64(SCALE))

    dot_u = sum(x -> x^2, u)
    res_sq = sum(s -> (SCALE * apply_H4(mg, mh, L, u, s) - lam * u[s + 1])^2, 0:((1 << L) - 1))
    abs(dot_u - SCALE^2) * big(10)^10 <= SCALE^2 || error("L=$L: norm check failed")
    res_sq * big(10)^14 <= SCALE^4 || error("L=$L: residual check failed")

    center = Q(lam, 4 * SCALE)
    a_num = fld(numerator(center - RAD) * A_DEN, denominator(center - RAD))
    b_num = cld(numerator(center + RAD) * A_DEN, denominator(center + RAD))
    a_low, b_hi = Q(a_num, A_DEN), Q(b_num, A_DEN)
    a_low <= center - RAD && center + RAD <= b_hi || error("L=$L: bracket error")

    w = optimize_cw_weights(H4, Float64(β), E0_4 / 4.0)
    b_num_q, b_den_q = numerator(β), denominator(β)
    k = Vector{Int}(undef, (1 << L) - 1)
    for s in 1:((1 << L) - 1)
        w[s] > 0 || error("L=$L: nonpositive weight")
        hw = apply_H4_sub(mg, mh, L, w, s)
        # Want β * (μ(s) - a_low) >= k[s] / 16, i.e.,
        # 4 * b_num * (A_DEN * hw - 4 * a_num * w) >= k[s] * b_den * A_DEN * w.
        lhs = 4 * b_num_q * (A_DEN * hw - 4 * a_num * w[s])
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
function verify_ring_witness(mg::Int, mh::Int, β::Q, rw)
    L = rw.L
    N = 1 << L
    length(rw.u) == N || error("L=$L: wrong u length")
    length(rw.w) == N - 1 && length(rw.k) == N - 1 || error("L=$L: wrong w/k length")
    dot_u = sum(x -> big(x)^2, rw.u)
    res_sq = sum(s -> (SCALE * apply_H4(mg, mh, L, rw.u, s) - big(rw.lam) * big(rw.u[s + 1]))^2,
        0:(N - 1))
    abs(dot_u - SCALE^2) * big(10)^10 <= SCALE^2 || error("L=$L: norm bound failed")
    res_sq * big(10)^14 <= SCALE^4 || error("L=$L: residual bound failed")
    center = Q(rw.lam, 4 * SCALE)
    a_low, b_hi = Q(rw.a_num, A_DEN), Q(rw.b_num, A_DEN)
    a_low <= center - RAD || error("L=$L: a_low too high")
    center + RAD <= b_hi || error("L=$L: b_hi too low")
    a_low <= b_hi || error("L=$L: inverted bracket")
    b_num_q, b_den_q = numerator(β), denominator(β)
    tbl = pow16_table()
    T_sum = big(0)
    for s in 1:(N - 1)
        ws = big(rw.w[s])
        ks = Int(rw.k[s])
        ws > 0 || error("L=$L, s=$s: w <= 0")
        16 <= ks <= MAX_BUCKET || error("L=$L, s=$s: bucket out of range")
        hw = apply_H4_sub(mg, mh, L, rw.w, s)
        4 * b_num_q * (A_DEN * hw - 4 * big(rw.a_num) * ws) >=
            big(ks) * b_den_q * A_DEN * ws || error("L=$L, s=$s: CW inequality failed")
        T_sum += tbl[ks + 1]
    end
    T_sum <= big(rw.T_num) || error("L=$L: T_num too small")
    return (; a_low, b_hi, T = Q(rw.T_num, POW_DEN))
end

"Generate full verified seed and gap certificate data for one parameter point."
function generate_point(p)
    verify_rp(site_model(p.g, p.h), site_rp(p.g, p.h))
    r4 = generate_ring_witness(p.mg, p.mh, 4, p.β)
    r8 = generate_ring_witness(p.mg, p.mh, 8, p.β)
    v4 = verify_ring_witness(p.mg, p.mh, p.β, r4)
    v8 = verify_ring_witness(p.mg, p.mh, p.β, r8)

    x_s = p.β * (v8.b_hi - 2 * v4.a_low)
    x_s >= 0 || error("$(p.tag): negative x_s = $x_s")
    x_t = 2 * p.β * (v8.b_hi - v8.a_low)
    x_t >= 0 || error("$(p.tag): negative x_t = $x_t")
    exp_neg_xs_lo = 1 - x_s + x_s^2 / 2 - x_s^3 / 6
    exp_neg_xt_lo = 1 - x_t + x_t^2 / 2 - x_t^3 / 6
    eps_s_exact = 1 - exp_neg_xs_lo / (1 + v4.T)^2
    eps_t_exact = 1 - exp_neg_xt_lo / (1 + v8.T)^2
    eps_s = round_up(eps_s_exact, DEFECT_DIGITS)
    eps_t = round_up(eps_t_exact, DEFECT_DIGITS)

    ib = certified_gap_bound(eps_s, eps_t, p.β)
    ib.bound !== nothing || error("$(p.tag): interval gap bound failed")
    rc = rational_gap_chain(eps_s, eps_t, 4, p.β; steps = 9)
    chain_bound = parse_rational(rc["gap_strict_lower"])
    return (; point = p, r4, r8, x_s, x_t, T4 = v4.T, T8 = v8.T,
        eps_s, eps_t, interval_bound = ib, chain_bound, rc)
end

encode_ring(r) = Dict(
    "L" => r.L,
    "lam" => string(r.lam),
    "a_num" => string(r.a_num),
    "b_num" => string(r.b_num),
    "T_num" => string(r.T_num),
    "u" => string.(r.u),
    "w" => string.(r.w),
    "k" => r.k,
)

decode_ring(d) = (
    L = Int(d["L"]),
    lam = parse(BigInt, d["lam"]),
    a_num = parse(BigInt, d["a_num"]),
    b_num = parse(BigInt, d["b_num"]),
    T_num = parse(BigInt, d["T_num"]),
    u = parse.(BigInt, d["u"]),
    w = parse.(BigInt, d["w"]),
    k = Int.(d["k"]),
)

function write_certificate(path, res, meta)
    payload = Dict(
        "model" => "Ising chain in transverse and longitudinal fields (unconditional Lean 4 seed)",
        "g" => string(res.point.g),
        "h" => string(res.point.h),
        "mg_4g" => res.point.mg,
        "mh_4h" => res.point.mh,
        "n0" => 4,
        "beta0" => string(res.point.β),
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
    parse_rational(d["g"]) == p.g || error("$path: g mismatch")
    parse_rational(d["h"]) == p.h || error("$path: h mismatch")
    Int(d["mg_4g"]) == p.mg || error("$path: mg mismatch")
    Int(d["mh_4h"]) == p.mh || error("$path: mh mismatch")
    Int(d["n0"]) == 4 || error("$path: n0 mismatch")
    parse_rational(d["beta0"]) == p.β || error("$path: beta0 mismatch")
    verify_rp(site_model(p.g, p.h), site_rp(p.g, p.h))
    r4, r8 = decode_ring(d["ring4"]), decode_ring(d["ring8"])
    v4 = verify_ring_witness(p.mg, p.mh, p.β, r4)
    v8 = verify_ring_witness(p.mg, p.mh, p.β, r8)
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

"Write `code/leaderboard/Leaderboard/Unconditional/IsingE8Data.lean`."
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
    println(io, "# Packed integer witness data for unconditional Ising E8 / paramagnetic seeds")
    println(io, "")
    println(io, "Generated by `code/models/ising_e8_unconditional/certify.jl`.")
    println(io, "Checked by `decide +kernel` in `Leaderboard.Unconditional.IsingE8`.")
    println(io, "Bit widths: `pow16Packed` (40-bit unsigned), `*_u` (44-bit signed, bias `2^42`),")
    println(io, "`*_w` (24-bit unsigned), `*_k` (8-bit unsigned).")
    println(io, "-/")
    println(io, "")
    println(io, "namespace Leaderboard.Unconditional.IsingE8Data")
    println(io, "")
    println(io, "/-- Packed upper bounds `⌈10¹⁰ · (93941307 / 10⁸)^k⌉` (40 bits, `k = 0..255`). -/")
    println(io, "def pow16Packed : Nat := ", pack_unsigned(tbl, POW_BITS))
    for res in results
        tag = res.point.tag
        println(io, "")
        println(io, "/-! ### Point `$(tag)` -/")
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
    println(io, "end Leaderboard.Unconditional.IsingE8Data")
    mkpath(dirname(path))
    write(path, String(take!(io)))
    return path
end

end
