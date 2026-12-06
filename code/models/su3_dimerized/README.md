# Dimerized SU(3) (purely biquadratic spin-1) chain

**Certified at $\delta = 9/10, 4/5, 3/4, 7/10, 3/5, 11/20,$ and $21/40$:** for every even ring
length $L \ge 2$ two-site dimer cells ($N = 2L \ge 4$ spin-1 sites, $4 \mid N$), the ground state
is unique and the spectral gap satisfies $\Delta_L \ge 2.419691, 1.730392, 1.446228, 1.175473,
0.641341, 0.341804,$ and $0.132278$ (interval bounds from `certified_gap_bound`, rounded down;
exact rationals and exact rational chain bounds are stored in `results/`). Every bound uses
complete verified spectra of the 2-cell and 4-cell rings ($n_0 = 2$ cells, 4 and 8 spins) via the
shared core pipeline (`GapCertificates.certify_point`).

| Dimerization $\delta$ | Seed $(n_0, \beta_0)$ | Certified gap $\Delta_L \ge$ | Lengths covered |
|---|---|---:|---|
| $9/10$ | $(2, 13/8)$ cells | $2.419691$ | every even $L \ge 2$ cells ($N \ge 4$ spins, $4 \mid N$) |
| $4/5$ | $(2, 3/2)$ cells | $1.730392$ | every even $L \ge 2$ cells ($N \ge 4$ spins, $4 \mid N$) |
| $3/4$ | $(2, 3/2)$ cells | $1.446228$ | every even $L \ge 2$ cells ($N \ge 4$ spins, $4 \mid N$) |
| $7/10$ | $(2, 3/2)$ cells | $1.175473$ | every even $L \ge 2$ cells ($N \ge 4$ spins, $4 \mid N$) |
| $3/5$ | $(2, 3/2)$ cells | $0.641341$ | every even $L \ge 2$ cells ($N \ge 4$ spins, $4 \mid N$) |
| $11/20$ | $(2, 25/16)$ cells | $0.341804$ | every even $L \ge 2$ cells ($N \ge 4$ spins, $4 \mid N$) |
| $21/40$ | $(2, 13/8)$ cells | $0.132278$ | every even $L \ge 2$ cells ($N \ge 4$ spins, $4 \mid N$) |
| $1/2$ | seed at $n_0 = 2$ fails | — | no certificate |

## Model

The dimerized purely biquadratic spin-1 chain (equivalently the dimerized $\mathrm{SU}(3)$
fundamental–antifundamental $3$–$\bar{3}$ chain, or the $Q = 9$-state Temperley–Lieb chain) on a
periodic ring of $L$ two-site dimer cells ($c = 2$ sites per cell, $d = 9$, $N = 2L$ spin-1 sites;
lengths $L$ and $n_0$ count cells):

```math
H_L = -\sum_{j=1}^{2L} \bigl[1 + (-1)^{j-1} \delta\bigr]\, Q_{j,j+1},
\qquad Q_{j,j+1} = (\mathbf{S}_j \cdot \mathbf{S}_{j+1})^2 - I
= \sum_{a,b=0}^2 E_{ab} \otimes E_{ab} = 3\,|\psi_0\rangle\langle\psi_0|.
```

At $\delta = 0$, this is the integrable Barber–Batchelor–Klümper–Affleck purely biquadratic chain
($\theta = -\pi/2$ in the spin-1 bilinear–biquadratic family), which is spontaneously dimerized
with a two-fold degenerate ground state and exact Bethe-ansatz gap $\Delta \approx 0.173178$.
Explicit dimerization $\delta \in (0, 1]$ breaks translation symmetry between even and odd bonds,
yielding a unique gapped ground state connecting the decoupled $\mathrm{SU}(3)$ singlet limit
($\delta = 1$, exact gap $6$) smoothly down to $\delta \to 0^+$.

**Unit cell and frame.** Each cell $(a, b)$ encloses a strong bond $(1 + \delta)$, giving the
on-site term $o = -(1 + \delta) Q$ and the weak inter-cell bond
$h = -(1 - \delta) (I_3 \otimes Q \otimes I_3)$ directly in the Cartesian spin-1 basis (no basis
rotation). `verify_biquadratic_identity()` in `src/SU3Dimerized.jl` checks the exact rational
identity $(\mathbf{S}_1 \cdot \mathbf{S}_2)^2 - I = Q$ in the Cartesian basis. The model carries
the exact staggered Cartan charge $q(a, b) = c_a - c_b$ with $c = (1, 0, -1)$, global flip
$(a, b) \mapsto (2 - a, 2 - b)$, and lattice reflection $(a, b) \mapsto (2 - b, 2 - a)$, reducing
the 4-cell ring ($9^4 = 6{,}561$ states) to 28 real symmetric blocks of maximum dimension 254.

## Reflection positivity

With the real symmetric cell swap $F = \mathrm{SWAP}_9$ ($F|a,b\rangle = |b,a\rangle$, $F^2 = I$,
$F o F = o$) and the nine integer single-site operators $E_{00}, E_{11}, E_{22}$ (symmetric,
weight $1 - \delta$), $S_{ab} = E_{ab} + E_{ba}$ (symmetric, weight $(1 - \delta)/2$ for $a < b$),
and $A_{ab} = E_{ab} - E_{ba}$ (antisymmetric, weight $(1 - \delta)/2$ for $a < b$), the inter-cell
bond satisfies the exact rational reflected RP identity

```math
-h = (1 - \delta)\sum_{a=0}^2 (I_3 \otimes E_{aa}) \otimes F (I_3 \otimes E_{aa}) F
+ \frac{1 - \delta}{2} \sum_{0 \le a < b \le 2} \Bigl[
  (I_3 \otimes S_{ab}) \otimes F (I_3 \otimes S_{ab}) F
  + (I_3 \otimes A_{ab}) \otimes F (I_3 \otimes A_{ab}) F
\Bigr],
```

verified exactly over `Rational{Int}` by `RingModels.verify_rp` in `certify.jl`, `check.jl`, and
`test/runtests.jl` (which also verifies that unreflected RP fails for the same factors without $F$).

## Seeds and certified bounds

All seven certificates use complete verified spectra of the 2-cell and 4-cell rings ($n_0 = 2$
cells; max eigenvalue enclosure radius $< 10^{-9}$).

| $\delta$ | $\beta_0$ | $\varepsilon_{\mathrm{s}}$ | $\varepsilon_\tau$ | gap $\ge$ (interval) | exact chain bound |
|---|---|---|---:|---:|---:|
| $9/10$ | $13/8$ | `5373923249759//10^15` | `243399732221//40000000000000` | $2.419691$ | `2417742473//10^9` |
| $4/5$ | $3/2$ | `4442922538319//200000000000000` | `19596510275149//10^15` | $1.730392$ | `172828099//10^8` |
| $3/4$ | $3/2$ | `36774531175597//10^15` | `3098034895201//125000000000000` | $1.446228$ | `722586109//500000000` |
| $7/10$ | $3/2$ | `56118936319611//10^15` | `31449148709981//10^15` | $1.175473$ | `293604281//250000000` |
| $3/5$ | $3/2$ | `55959632322117//500000000000000` | `1600896566139//31250000000000` | $0.641341$ | `640813727//10^9` |
| $11/20$ | $25/16$ | `156035952637259//10^15` | `50138972324263//10^15` | $0.341804$ | `341551077//10^9` |
| $21/40$ | $13/8$ | `92798173488513//500000000000000` | `548761897087//12500000000000` | $0.132278$ | `33039151//250000000` |

## Reproduce

Run from the repository root with Julia 1.12 in the shared core environment:

```sh
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/su3_dimerized/certify.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/su3_dimerized/check.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/su3_dimerized/check.jl --full
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/su3_dimerized/test/runtests.jl
```

Measured wall times (2-core ARM Linux, `OPENBLAS_NUM_THREADS=1`):
- `certify.jl` (all 7 points): 1 min 31 s (peak RSS 1.65 GB).
- `check.jl` (fast rational/hash verification): 2 min 53 s (peak RSS 1.66 GB).
- `check.jl --full` (complete 2-cell and 4-cell spectral replay): 3 min 01 s (peak RSS 1.62 GB).
- `test/runtests.jl` (136 assertions): 56.0 s (peak RSS 1.45 GB).

## What is rigorous

- **Exact rational arithmetic:** the Cartesian spin-1 Hamiltonian, the biquadratic identity
  $(\mathbf{S}_1 \cdot \mathbf{S}_2)^2 - I = Q$, the 9-factor reflected RP identity, all
  symmetries, and the exact rational doubling chain (`rational_gap_chain`).
- **IEEE binary64 + BLAS rounding model (`VerifiedSpectra`):** complete 2-cell and 4-cell spectral
  enclosures (`verified_eigen`) under IEEE 754 round-to-nearest with gradual underflow and the
  a priori $\gamma_n$ dot-product bound valid for any summation order and FMA.
- **Interval arithmetic:** partition-function enclosures (`log_partition_enclosure`), seed defect
  upper bounds, and the 48-step interval doubling bound (`certified_gap_bound`).
- **Diagnostics only (not used in any proof):** `scripts/scan.jl` and the choice of $\beta_0$.

## Layout

Stored certificates live in [`data/models/su3_dimerized/`](../../../data/models/su3_dimerized/);
this directory's `results/` is a relative symlink to that canonical location.

- `IDEAS.md`: route analysis memo written before computing.
- `README.md`: model overview, bounds, and reproduction instructions.
- `certify.jl`: certificate generator (`GapCertificates.certify_point`, hash-pinned in
  certificates).
- `check.jl`: standalone checker (`GapCertificates.check_point`, hash-pinned in certificates).
- `src/SU3Dimerized.jl`: exact `RingModel`, reflected RP certificate, biquadratic identity check,
  and certified point table (hash-pinned in certificates).
- `scripts/scan.jl`: exploratory $\delta$ scan (diagnostic only).
- `test/runtests.jl`: unit and regression tests (biquadratic identity, symmetric/antisymmetric RP
  factors, reflected RP, block decomposition and dense site-level spectrum match at $L = 2, 3$,
  decoupled singlet limit).
- `results/certificate_d<num>_<den>.json`: 7 core-format certificates.
