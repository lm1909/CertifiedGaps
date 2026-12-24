# The stored certificate: encoding, `certify` and `check`.

const FORMAT = "spin-1 trace table from short rings v1 (Lean reduction data and evidence)"

rationals(x) = collect(string.(x))
encode_filter((a, q)) = Dict("a" => a, "polynomial" => rationals(q))
decode_filter(f) = (parse(Int, string(f["a"])), Q[parse_rational(x) for x in f["polynomial"]])
three(f, x) = ntuple(s -> f(x[s]), 3)

function encode(d, traces, counts)
    next = d.next
    return Dict{String,Any}(
        "short_table" => Dict(
            "centers" => Dict(string(n) => rationals(d.center[(g, n)] for g in 1:3)
                              for n in SHORT_RINGS),
            "verified_traces" => Dict(string(n) => [rationals(traces[(g, n)]) for g in 1:3]
                                      for n in SHORT_RINGS)),
        "next_length" => Dict("next" => next.next,
            "cap_filters" => collect(encode_filter.(next.cap_filter)),
            "caps" => rationals(next.cap), "upper_filters" => collect(encode_filter.(next.upper)),
            "lower_filters" => collect(encode_filter.(next.lower)),
            "sector_bounds" => [rationals((next_lo(next, s), next_hi(next, s))) for s in 1:3],
            "trace_upper_exact" => rationals(trace_hi(next, g) for g in 1:3),
            "trace_upper" => rationals(d.upper10)),
        "enclosures" => Dict(string(n) => map(1:3) do g
            C = d.enclosures[(g, n)]
            Dict("bound_short" => string(C.U), "tail" => string(C.T),
                "windows" => [Dict("center" => string(l.c), "radius" => string(l.ρ),
                    "eigenvalues" => l.m, "verified_count" => k)
                              for (l, k) in zip(C.levels, counts[n][g])])
        end for n in TABLE_RINGS))
end

"The design stored in a certificate."
function decode(cert)
    t, x = cert["short_table"], cert["next_length"]
    center = Dict((g, n) => parse_rational(t["centers"][string(n)][g])
                  for n in SHORT_RINGS for g in 1:3)
    next = NextLength(centered_table(center, TABLE_ACCEPTED), SHORT_RINGS,
        parse(Int, string(x["next"])),
        three(decode_filter, x["cap_filters"]), three(parse_rational, x["caps"]),
        three(decode_filter, x["upper_filters"]), three(decode_filter, x["lower_filters"]))
    upper10 = three(parse_rational, x["trace_upper"])
    enclosures = Dict((g, n) => begin
        e = cert["enclosures"][string(n)][g]
        levels = [Level(parse_rational(w["center"]), parse_rational(w["radius"]),
            parse(Int, string(w["eigenvalues"]))) for w in e["windows"]]
        LevelEnclosure(levels, BETA, BETA_SHORT, RATIO..., KAPPA * n,
            parse_rational(e["bound_short"]), parse_rational(e["tail"]),
            center60(g, n) - TABLE_ERROR, center60(g, n) + TABLE_ERROR)
    end for n in TABLE_RINGS for g in 1:3)
    return (; center, next, upper10, enclosures)
end

borrowed_hashes() = Dict(f => sha256_file(joinpath(BORROWED, f)) for f in BORROWED_FILES)

"""
    certify(; lean = LEAN_DATA, path = CERTIFICATE)

Compute verified levels of the rings, propose and check the rational data, certify both
hypotheses, and write the certificate and the Lean data file.
"""
function certify(; lean = LEAN_DATA, path = CERTIFICATE)
    levels = Dict(n => ntuple(g -> ring_levels(n, g), 3) for n in (4, 6, 8, 10))
    d = design(levels)
    verify_rules(d)
    traces = verify_short_table(d, levels)
    verify_table60(levels)
    counts = Dict(n => verify_counts(d, levels[n], n) for n in TABLE_RINGS)
    text = lean_data(d)
    cert = encode(d, traces, counts)
    cert["format"] = FORMAT
    cert["parameters"] = Dict("kappa" => string(KAPPA), "beta" => string(BETA),
        "beta_short" => string(BETA_SHORT), "ratio" => collect(RATIO),
        "table_error" => string(TABLE_ERROR), "table_accepted_error" => string(TABLE_ACCEPTED),
        "table60_units_1e-6" => Dict(string(n) => collect(TABLE60[n]) for n in TABLE_RINGS))
    cert["lean"] = Dict("data_file" => relpath(LEAN_DATA, REPO),
        "data_sha256" => bytes2hex(sha256(text)),
        "theorem" => "Leaderboard.SpinOneShortTable.traceTable60_of_short",
        "status" => "reduction proved in Lean; TraceTable3 and LevelCounts are hypotheses there")
    cert["borrowed_sha256"] = borrowed_hashes()
    cert["metadata"] = model_metadata(MODEL, "short-ring reduction of TraceTable60";
        packages = (IntervalArithmetic, KrylovKit), certified = true)
    write_result(path, cert)
    write(lean, text)
    summary(d)
    return cert
end

"Print the size of every enclosure."
function summary(d)
    for n in TABLE_RINGS, g in 1:3
        C = d.enclosures[(g, n)]
        println("n = $n, twist $g: $(length(C.levels)) windows, ",
            "$(sum(l.m for l in C.levels)) eigenvalues, smallest radius ",
            "$(Float64(minimum(l.ρ for l in C.levels))), tail $(Float64(C.T))")
    end
    windows = sum(length(C.levels) for C in values(d.enclosures))
    println("total: $windows windows, ",
        "$(sum(sum(l.m for l in C.levels) for C in values(d.enclosures))) eigenvalues")
end

"""
    check(; full = false, lean = LEAN_DATA, path = CERTIFICATE)

Verify the stored certificate: source hashes, every rational condition of the Lean kernel
checks, the Lean data file byte for byte, `TraceTable3` and the window counts on the rings of
6 and 8 sites from complete verified spectra computed afresh, and with `full` also the window
counts on the ring of ten sites from Lanczos vectors computed afresh.
"""
function check(; full = false, lean = LEAN_DATA, path = CERTIFICATE)
    cert = read_exact_json(path)
    cert["format"] == FORMAT || error("unknown certificate format")
    files = verify_model_metadata(cert["metadata"], MODEL)
    d = decode(cert)
    verify_rules(d)
    text = lean_data(d)
    bytes2hex(sha256(text)) == cert["lean"]["data_sha256"] && read(lean, String) == text ||
        error("the Lean data file differs from the certificate")
    rings = full ? (4, 6, 8, 10) : (4, 6, 8)
    levels = Dict(n => ntuple(g -> ring_levels(n, g), 3) for n in rings)
    verify_short_table(d, levels)
    verify_table60(levels)
    for n in TABLE_RINGS
        if haskey(levels, n)
            verify_counts(d, levels[n], n)
        else
            all(parse(Int, string(w["verified_count"])) >= parse(Int, string(w["eigenvalues"]))
                for e in cert["enclosures"][string(n)] for w in e["windows"]) ||
                error("a stored window count of the ring of $n sites is too small")
        end
    end
    windows = sum(length(C.levels) for C in values(d.enclosures))
    println("ok ($files sources): Lean data file reproduced, $windows windows, rational ",
        "conditions hold, TraceTable3 and the counts on 6, 8", full ? ", 10" : "",
        " sites verified from spectra", full ? "" : " (10 sites: stored counts; use --full)")
    return true
end
