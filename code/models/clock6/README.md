# Z₆ quantum clock chain

**Certified at $g = 12, 10, 8, 7, 6,$ and $23/4$:** for every even ring length $L \ge 2$ sites,
the ground state is unique and the spectral gap satisfies $\Delta_L \ge 4.453425, 3.153797,
1.844209, 1.184633, 0.467077,$ and $0.236266$ (the interval bound `certified_gap_bound`; the
exact rational chain gives $\Delta_L > 4.448818, 3.149898, 1.842625, 1.183225, 0.466473,$ and
$0.235990$). Every bound uses a coupled half-length seed at $n_0 = 4$ sites (complete verified
4-site spectrum combined with rigorous Rayleigh–Ritz upper bounds on the lowest 8 levels of each
of the 30 real symmetric blocks of the 8-site ring via core `RitzBounds`), padded by $10^{-8}$
in each defect, together with a verified `finite_bridge` at $L = 2$. All bounds are rounded
**down**; exact rationals are stored in `results/`.

| Transverse field $g$ | Seed $(n_0, \beta_0)$ | Certified gap $\Delta_L \ge$ | Lengths covered |
|---|---|---:|---|
| $12$ | $(4, 11/16)$, coupled | $4.453425$ | every even $L \ge 2$ sites |
| $10$ | $(4, 13/16)$, coupled | $3.153797$ | every even $L \ge 2$ sites |
| $8$ | $(4, 1)$, coupled | $1.844209$ | every even $L \ge 2$ sites |
| $7$ | $(4, 9/8)$, coupled | $1.184633$ | every even $L \ge 2$ sites |
| $6$ | $(4, 21/16)$, coupled | $0.467077$ | every even $L \ge 2$ sites |
| $23/4$ | $(4, 23/16)$, coupled | $0.236266$ | every even $L \ge 2$ sites |
| $11/2$ | coupled seed at $n_0 = 4$ fails | — | no certificate |

## Model

The one-dimensional $\mathbb{Z}_6$ quantum clock chain on a periodic ring of $L$ six-state
sites ($c = 1$, $d = 6$, lengths $L$ and $n_0$ count sites):

```math
H_L = -\sum_{j=1}^L \bigl(Z_j^\dagger Z_{j+1} + Z_j Z_{j+1}^\dagger\bigr)
      - g \sum_{j=1}^L \bigl(X_j + X_j^\dagger\bigr),
```

where $Z = \mathrm{diag}(1, \omega, \omega^2, \omega^3, \omega^4, \omega^5)$ with
$\omega = e^{i\pi/3}$, and $X |m\rangle = |m + 1 \bmod 6\rangle$. The model is Kramers–Wannier
self-dual ($g \leftrightarrow 1/g$) and exhibits three phases: a $\mathbb{Z}_6$-broken ordered
phase ($g < g_{c1} \approx 0.70$), an extended gapless BKT critical phase ($c = 1$,
$g_{c1} < g < g_{c2}$), and a gapped paramagnetic phase ($g > g_{c2} \approx 1.43$).

**Fourier (charge) frame.** Conjugating every site by the $6 \times 6$ unitary discrete Fourier
transform $F_{jk} = \omega^{jk} / \sqrt{6}$ ($0 \le j, k \le 5$) turns the Hamiltonian into
exact integers (up to $g$):

```math
h = -(S \otimes S^\top + S^\top \otimes S), \qquad
o = -g\,\mathrm{diag}(2, 1, -1, -2, -1, 1),
```

where $S |k\rangle = |k + 1 \bmod 6\rangle$ is the cyclic shift. `verify_dft_frame()` in
`src/Clock6.jl` checks $V^\dagger V = 6I$, $V^\dagger (X + X^\dagger) V = 6\,\mathrm{diag}(2, 1,
-1, -2, -1, 1)$, $V^\dagger Z V = 6 S$, $V^\dagger Z^\dagger V = 6 S^\top$, and
$V^\dagger R V = 6 R$ (for $V = \sqrt{6} F$) exactly in the Eisenstein ring $\mathbb{Q}(\omega)$
($\omega^2 = \omega - 1$) over `Rational{BigInt}`, proving unitary equivalence for every $L$
(also cross-checked against dense diagonalization of the physical $Z$-basis Hamiltonian at
$L = 2, 4$ in `test/runtests.jl`). In this frame, the $\mathbb{Z}_6$ symmetry is the additive
mod-6 charge `charge = [0, 1, 2, 3, 4, 5]`, `modulus = 6`, charge conjugation
$R |k\rangle = |-k \bmod 6\rangle$ is a charge-reversing `flip`, and trivial lattice reflection
`reflection = I` makes every momentum block real symmetric.

## Reflection positivity

With the real symmetric charge-conjugation involution $R |k\rangle = |-k \bmod 6\rangle$
($R^\top = R$, $R^2 = I$, $R o R = o$, and $R S R = S^\top$), the Fourier-basis bond satisfies
the exact integer reflected reflection-positivity identity with unit weights:

```math
-h = S \otimes (R S R) + S^\top \otimes (R S^\top R),
```

and $o$ is real diagonal. `clock6_rp` constructs this certificate with `factors = [SHIFT_MAT,
SHIFT_T]`, `weights = [1, 1]`, and `reflection = R_CONJ`; `RingModels.verify_rp` verifies the
identity exactly in `certify.jl`, `check.jl`, and `test/runtests.jl`. In the physical $Z$-basis,
the equivalent unreflected identity is
$-h = 2 C_1 \otimes C_1 + \frac{3}{2} C_2 \otimes C_2$ with real diagonal
$C_1 = \mathrm{Re}\,Z$ and $C_2 = \frac{2}{\sqrt{3}}\,\mathrm{Im}\,Z$.

## Seeds and certified bounds

Every certificate uses a coupled seed at $n_0 = 4$ sites (complete 4-site spectrum, 18 blocks,
max dim 58; 8-site Rayleigh–Ritz upper bounds on 8 levels per block across all 30 real
symmetric blocks, max dim $35{,}050$) with a $10^{-8}$ defect pad (rounded up on the $10^{-15}$
grid) and a verified $L = 2$ `finite_bridge` (covering every even $L \ge 2$ sites).

| $g$ | $\beta_0$ | $\varepsilon_{\mathrm{s}}$ | $\varepsilon_\tau$ | gap $\ge$ (interval) | gap $>$ (chain) | $\Delta_2 \ge$ |
|---|---|---|---:|---:|---:|---:|
| $12$ | $11/16$ | `4031229421059//10^15` | `38718291769//1953125000000` | $4.453425$ | $4.448818$ | $10.224442$ |
| $10$ | $13/16$ | `4082116095089//500000000000000` | `780051256977//25000000000000` | $3.153797$ | $3.149898$ | $8.268788$ |
| $8$ | $1$ | `3846143783733//200000000000000` | `7291568637877//125000000000000` | $1.844209$ | $1.842625$ | $6.334226$ |
| $7$ | $9/8$ | `126750342117//4000000000000` | `2202809754441//25000000000000` | $1.184633$ | $1.183225$ | $5.379967$ |
| $6$ | $21/16$ | `56438851068341//10^15` | `140383188180059//10^15` | $0.467077$ | $0.466473$ | $4.439408$ |
| $23/4$ | $23/16$ | `68421384046607//10^15` | `156355894902767//10^15` | $0.236266$ | $0.235990$ | $4.207113$ |

## Reproduce

Run from the repository root with Julia 1.12 in the shared core environment:

```sh
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/clock6/certify.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/clock6/check.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/clock6/check.jl --full
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/clock6/test/runtests.jl
```

Measured wall times (2-core ARM Linux, `OPENBLAS_NUM_THREADS=1`):
- `certify.jl` (all 6 points): 4 min 38 s (peak RSS 1.67 GB).
- `check.jl` (fast verification against stored Ritz spectra): 42.3 s (peak RSS 1.36 GB).
- `check.jl --full` (full spectral + 8-site Ritz replay): 4 min 35 s (peak RSS 1.76 GB).
- `test/runtests.jl` (36 assertions): 44.3 s (peak RSS 1.39 GB).

## What is rigorous

- **Exact rational arithmetic:** the Fourier-frame integer Hamiltonian, the Eisenstein-ring
  $\mathbb{Q}(\omega)$ DFT equivalence (`verify_dft_frame`), the reflected reflection-positivity
  identity $-h = S \otimes (R S R) + S^\top \otimes (R S^\top R)$, the mod-6 charge,
  charge-conjugation flip, and lattice reflection symmetries, and the exact rational doubling
  chain (`rational_gap_chain`).
- **IEEE binary64 + BLAS rounding model (`VerifiedSpectra`, `RitzBounds`):** complete 2- and
  4-site spectral enclosures (`verified_eigen`) and rigorous 8-site Rayleigh–Ritz eigenvalue
  upper bounds (`ritz_upper_bounds`) with explicit a priori dot-product rounding bounds
  (round-to-nearest, gradual underflow, $\gamma_K$ bound valid for any summation order and FMA).
  `KrylovKit` Lanczos is used only to propose trial subspaces and is never trusted.
- **Interval arithmetic:** partition-function enclosures (`log_partition_enclosure`,
  `log_partition_lower`), coupled seed defects (`coupled_seed_bounds`), and the 48-step interval
  doubling bound (`certified_gap_bound`).
- **Diagnostics only (not used in any proof):** `scripts/scan.jl`, the choice of $\beta_0$,
  and the 8-site Krylov reference gaps quoted in `records.yml`.

## Layout

Stored results live in [`data/models/clock6/`](../../../data/models/clock6/); this directory's
`results/` is a relative symlink to that canonical location.

- `IDEAS.md`: route analysis memo written before computing.
- `README.md`: model overview, bounds, and reproduction instructions.
- `certify.jl`: certificate generator (core `certify_point`, `coupled_seed_bounds`, `RitzBounds`).
- `check.jl`: standalone checker (fast by default, `--full` replays all 8-site Ritz bounds).
- `src/Clock6.jl`: exact Fourier-frame `RingModel`, RP certificate, exact $\mathbb{Q}(\omega)$
  DFT equivalence check, and physical $Z$-basis reference Hamiltonian.
- `src/RitzSeeds.jl`: coupled $n_0 = 4$ Ritz driver, $L = 2$ finite bridge, and hash-pinned
  `SOURCES` (`src/Clock6.jl`, `src/RitzSeeds.jl`, `certify.jl`, `check.jl`).
- `src/ritz_points.jl`: certified field list (deliberately outside `SOURCES`).
- `scripts/scan.jl`: exploratory transverse-field scan (diagnostic only).
- `test/runtests.jl`: unit and regression tests (DFT frame, RP, full spectral comparison against
  the physical $Z$-basis Hamiltonian at $L = 2, 4$, real blocks, Ritz bounds, finite bridge).
- `results/certificate_g<num>_<den>_n4.json`: 6 core-format certificates.
- `results/partial_g<num>_<den>_L8.json`: 6 hash-pinned 8-site Ritz partial spectra.
