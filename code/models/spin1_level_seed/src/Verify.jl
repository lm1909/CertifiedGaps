# Verification: the rational conditions of the Lean kernel checks, and the three hypotheses.

"The seed of `blbq_lifted_seed` and its two defects."
function stored_seed()
    cert = read_exact_json(Lifted.certificate_path(POINT_ID))
    seed = cert["seed"]
    S = Lifted.decode_seed(cert["lifted_seed"], parse_rational(seed["eps_s"]),
        parse_rational(seed["eps_t"]))
    (S.q, S.r, S.j, S.l) == (POINT.q, POINT.r, POINT.j, POINT.l) ||
        error("the stored seed differs from the point")
    return S
end

"The parameters of an enclosure of the ring of n sites from β′ to β with the bound U."
function expect(C::FixedEnclosure, wins, n, β::Q, β′::Q, U::Q)
    r = β // β′
    return C.windows == wins && C.S == SCALE && C.shift == shift(n) &&
           C.bn // C.bd == β && C.bn′ // C.bd′ == β′ && C.p // C.q == r && C.U == U
end
Base.:(==)(a::Window, b::Window) = a.lo == b.lo && a.hi == b.hi && a.m == b.m

"""
    verify_rules(d; stored = stored_table())

Every rational condition that the Lean kernel checks, on the data `d`, and the consistency of
the data with each other, as the Lean definitions build them; throws on failure.
"""
function verify_rules(d; stored = stored_table())
    rows = Dict(b => Dict{Int,Any}(n => short_row(d.short[(b, n)]) for n in FULL_RINGS)
                for b in SHORT_BETAS)
    for (n, b) in sort!(collect(TAIL_BETA))
        b′ = Int(b)
        lengths = collect(4:2:n-2)
        N = d.next[n]
        N.bounds == table(Dict(m => rows[b′][m] for m in lengths)) && N.lengths == lengths &&
            N.next == n || error("the table of the ring of $n sites is not the chain's")
        valid(N) || error("the caps of the ring of $n sites fail")
        for g in 1:3
            hi = trace_hi(N, g)
            hi !== nothing && hi <= d.upper[n][g] || error("the bound U fails for ($g, $n)")
        end
        for b in SHORT_BETAS
            b > b′ || continue
            for g in 1:3
                C = d.mid[(n, b)][g]
                expect(C, d.windows[(g, n)], n, Q(b), Q(b′), d.upper[n][g]) && valid(C) ||
                    error("the enclosure of ($g, $n) at β = $b fails")
            end
            rows[b][n] = row(d.mid[(n, b)])
        end
    end
    for n in RINGS, g in 1:3
        C = d.final[n][g]
        β′, U = haskey(TAIL_BETA, n) ? (TAIL_BETA[n], d.upper[n][g]) :
                (Q(4), d.short[(4, n)][g] + SHORT_ERROR)
        expect(C, d.windows[(g, n)], n, BETA0, β′, U) && valid(C) ||
            error("the enclosure of ($g, $n) at β₀ fails")
        (C.lo - MARGIN, C.hi + MARGIN) == stored[n][g] ||
            error("the enclosure of ($g, $n) at β₀ is not the stored table entry")
    end
    # The seed conditions (`LiftedSeed.Valid`) on the stored table, as `blbq_lifted_seed` checks.
    failed = Lifted.check_seed(Lifted.sector_table(stored), stored_seed())
    isempty(failed) || error("the seed conditions fail: $(join(failed, ", "))")
    return true
end

"Hypothesis `ShortTables` from verified complete spectra; returns the trace bounds."
function verify_short_tables(d, levels)
    _, bounds = short_tables(levels)
    for b in SHORT_BETAS, n in FULL_RINGS, g in 1:3
        lo, hi = bounds[(b, n)][g]
        c = d.short[(b, n)][g]
        c - SHORT_ERROR <= lo && hi <= c + SHORT_ERROR ||
            error("the trace ($g, $n) at β = $b is not within $(SHORT_ERROR) of its center")
    end
    return bounds
end

"Hypothesis `LevelCounts` on the ring of n sites; returns the verified counts."
function verify_counts(d, levels, n)
    return map(1:3) do g
        map(d.windows[(g, n)]) do w
            k = verified_count(levels[g], w)
            k >= w.m || error("window $(w.lo) of ($g, $n): $k < $(w.m) eigenvalues")
            k
        end
    end
end

"Hypothesis `Trial`: the stored trial state has energy below −4kκ on 4k = 112 sites."
verify_trial() = Lifted.verify_trial(POINT_ID, POINT)
