# The stored certificate: encoding, `certify` and `check`.

const FORMAT = "spin-1 seed at 56 sites from eigenvalue windows v1 (Lean reduction data)"

rationals(x) = collect(string.(x))
encode_filter((a, q)) = Dict("a" => a, "polynomial" => rationals(q))
decode_filter(f) = (parse(Int, string(f["a"])), Q[parse_rational(x) for x in f["polynomial"]])
three(f, x) = ntuple(s -> f(x[s]), 3)
encode_enclosure(e) = Dict("tail" => rationals(c.T for c in e),
    "lower" => rationals(c.lo for c in e), "upper" => rationals(c.hi for c in e))

function encode(d, counts)
    return Dict{String,Any}(
        "short_centers" => Dict("$b" => Dict("$n" => rationals(d.short[(b, n)])
                                             for n in FULL_RINGS) for b in SHORT_BETAS),
        "windows" => Dict("$n" => [[[string(w.lo), string(w.hi), w.m, k]
                                    for (w, k) in zip(d.windows[(g, n)], counts[n][g])]
                                   for g in 1:3] for n in RINGS),
        "next" => Dict("$n" => Dict("beta" => string(TAIL_BETA[n]),
            "cap_filters" => collect(encode_filter.(N.cap_filter)), "caps" => rationals(N.cap),
            "upper_filters" => collect(encode_filter.(N.upper)),
            "lower_filters" => collect(encode_filter.(N.lower)),
            "trace_upper" => rationals(d.upper[n])) for (n, N) in d.next),
        "intermediate" => Dict("$(n)_$(b)" => encode_enclosure(e) for ((n, b), e) in d.mid),
        "final" => Dict("$n" => encode_enclosure(e) for (n, e) in d.final))
end

"The design stored in a certificate, rebuilt in the order of the chain."
function decode(cert)
    int(x) = parse(Int, string(x))
    short = Dict((b, n) => three(parse_rational, cert["short_centers"]["$b"]["$n"])
                 for b in SHORT_BETAS for n in FULL_RINGS)
    wins = Dict((g, n) => [Window(parse(BigInt, string(w[1])), parse(BigInt, string(w[2])),
                    int(w[3])) for w in cert["windows"]["$n"][g]] for n in RINGS for g in 1:3)
    function enclosures(e, n, β, β′, U)
        r = β // β′
        return ntuple(3) do g
            FixedEnclosure(wins[(g, n)], SCALE, shift(n), Int(numerator(β)), Int(denominator(β)),
                Int(numerator(β′)), Int(denominator(β′)), Int(numerator(r)), Int(denominator(r)),
                U[g], parse_rational(e["tail"][g]), parse_rational(e["lower"][g]),
                parse_rational(e["upper"][g]))
        end
    end
    next, upper = Dict{Int,Any}(), Dict{Int,Any}()
    mid = Dict{Tuple{Int,Int},Any}()
    rows = Dict(b => Dict{Int,Any}(n => short_row(short[(b, n)]) for n in FULL_RINGS)
                for b in SHORT_BETAS)
    for (n, b) in sort!(collect(TAIL_BETA))
        b′ = Int(b)
        x = cert["next"]["$n"]
        lengths = collect(4:2:n-2)
        next[n] = NextLength(table(Dict(m => rows[b′][m] for m in lengths)), lengths, n,
            three(decode_filter, x["cap_filters"]), three(parse_rational, x["caps"]),
            three(decode_filter, x["upper_filters"]), three(decode_filter, x["lower_filters"]))
        upper[n] = three(parse_rational, x["trace_upper"])
        for b in SHORT_BETAS
            b > b′ || continue
            mid[(n, b)] = enclosures(cert["intermediate"]["$(n)_$(b)"], n, Q(b), Q(b′), upper[n])
            rows[b][n] = row(mid[(n, b)])
        end
    end
    final = Dict{Int,Any}(n => enclosures(cert["final"]["$n"], n, BETA0,
        haskey(TAIL_BETA, n) ? TAIL_BETA[n] : Q(4),
        haskey(TAIL_BETA, n) ? upper[n] : short[(4, n)] .+ SHORT_ERROR) for n in RINGS)
    return (; short, next, upper, mid, final, windows = wins)
end

"Hashes of the inputs taken from `blbq_lifted_seed`: its certificate, levels and trial state."
function input_hashes()
    dir = Lifted.RESULTS
    files = [basename(Lifted.certificate_path(POINT_ID)); basename(Lifted.trial_path(POINT_ID));
        [basename(Lifted.level_path(POINT_ID, n, g)) for n in sort!(collect(keys(TAIL_BETA)))
         for g in 1:3]]
    return Dict(f => sha256_file(joinpath(dir, f)) for f in files)
end

"""
    certify(; lean = LEAN_DATA, path = CERTIFICATE)

Build the chain from verified levels, check the rational data, certify the three hypotheses,
and write the certificate and the Lean data file.
"""
function certify(; lean = LEAN_DATA, path = CERTIFICATE)
    levels = load_levels()
    d = design(levels)
    verify_rules(d)
    verify_short_tables(d, levels)
    counts = Dict(n => verify_counts(d, levels[n], n) for n in RINGS)
    energy = verify_trial()
    S = stored_seed()
    text = lean_data(d, S)
    cert = encode(d, counts)
    cert["format"] = FORMAT
    cert["parameters"] = Dict("kappa" => string(KAPPA), "beta0" => string(BETA0),
        "scale" => string(SCALE), "short_error" => string(SHORT_ERROR),
        "short_accepted_error" => string(SHORT_ACCEPTED), "margin" => string(MARGIN),
        "weight_scale" => string(WSCALE))
    cert["seed"] = Dict("n0" => Lifted.n₀(POINT), "beta" => string(Lifted.β(POINT)),
        "eps_s" => string(S.εs), "eps_t" => string(S.εt))
    cert["trial"] = Dict("length" => Lifted.trial_length(POINT),
        "energy_upper" => string(round_up(energy, 12)))
    cert["lean"] = Dict("data_file" => relpath(LEAN_DATA, REPO),
        "data_sha256" => bytes2hex(sha256(text)),
        "theorem" => "Leaderboard.SpinOneLevelSeed.gap_fiftysix_of_levels",
        "status" => "proved in Lean from the hypotheses ShortTables, LevelCounts and Trial")
    cert["input_sha256"] = input_hashes()
    cert["metadata"] = model_metadata(MODEL, "seed at 56 sites from eigenvalue windows";
        packages = (IntervalArithmetic,), certified = true)
    write_result(path, cert)
    write(lean, text)
    summary(d)
    return cert
end

"Print the size of the data."
function summary(d)
    for n in RINGS
        println("n = $n: windows ", join((length(d.windows[(g, n)]) for g in 1:3), ", "),
            "; eigenvalues ", join((sum(w.m for w in d.windows[(g, n)]) for g in 1:3), ", "),
            "; tails at β₀ ", join((Float64(d.final[n][g].T) for g in 1:3), ", "))
    end
    println("total: ", sum(length, values(d.windows)), " windows, ",
        sum(sum(w.m for w in ws) for ws in values(d.windows)), " eigenvalues")
end

"""
    check(; full = false, lean = LEAN_DATA, path = CERTIFICATE)

Verify the stored certificate: source and input hashes, every rational condition of the Lean
kernel checks, the Lean data file byte for byte, and the three hypotheses: `ShortTables` and the
window counts of the rings of 4, 6, 8 sites from complete verified spectra computed afresh, the
window counts of the rings of 10, 12, 14 sites from the stored levels of `blbq_lifted_seed`
or, with `full`, from levels computed afresh, and the trial energy.
"""
function check(; full = false, lean = LEAN_DATA, path = CERTIFICATE)
    cert = read_exact_json(path)
    cert["format"] == FORMAT || error("unknown certificate format")
    files = verify_model_metadata(cert["metadata"], MODEL)
    for (f, digest) in input_hashes()
        cert["input_sha256"][f] == digest || error("the input $f differs from its stored hash")
    end
    d = decode(cert)
    verify_rules(d)
    text = lean_data(d)
    bytes2hex(sha256(text)) == cert["lean"]["data_sha256"] && read(lean, String) == text ||
        error("the Lean data file differs from the certificate")
    levels = load_levels(; full)
    verify_short_tables(d, levels)
    for n in RINGS
        verify_counts(d, levels[n], n)
    end
    verify_trial()
    println("ok ($files sources): Lean data file reproduced, ", sum(length, values(d.windows)),
        " windows, rational conditions hold, ShortTables, LevelCounts",
        full ? " (levels of 10, 12, 14 sites recomputed)" : " (stored levels of 10, 12, 14 sites)",
        " and Trial verified")
    return true
end
