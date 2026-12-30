# Spin-1 Heisenberg chain by finite pressure comparison

The periodic spin-1 Heisenberg ring has a unique ground state and a computer-certified
gap of at least $0.256$ at every even length. A finite comparison of ordinary traces
uses the [partial spectra](../blbq_lifted_seed/README.md) through 14 sites and the
same trial tensor to reach a seed on 4104 sites. The previous
[all-even bound](../blbq_all_even/README.md) was $0.150148$.

| parameter | seed (n₀, β₀) | certified gap ≥ | lengths covered |
|---|---|---:|---|
| $J=1$ | $(4104,960)$ | $32/125=0.256$ | even $L\ge2$ |

## Model

```math
H_L=\sum_{j=1}^L \mathbf S_j\cdot\mathbf S_{j+1},\qquad
\mathbf S_{L+1}=\mathbf S_1,\qquad \mathbf S_j^2=2I.
```

One cell is one site. At $L=2$ both terms count. The quantum Monte Carlo estimate
is about $0.41048$ ([Todo and Kato](https://arxiv.org/abs/cond-mat/9911047)).

## Reflection positivity

In the Cartesian basis $G_\alpha=iS^\alpha$ is real antisymmetric and $o=0$.
The identity $`-h=\sum_\alpha G_\alpha\otimes\overline{G_\alpha}`$ and the
change to the magnetic basis are verified exactly by `BLBQLiftedSeed.verify_rp`
at $\theta=0$ inside the imported checker.

## Seeds and certified bounds

The defects at the seed are bounded by

```math
1-P_{\mathrm{s}}(4104,960)\le 3/10^{108},\qquad
1-P_\tau(8208,960)\le 6/10^{108}.
```

The [proof](METHOD.md) normalizes by the ground energy per site of an 8210-site
ring. A centered matrix-product contraction bounds that energy from above.
Starting from the twisted trace table at $29/2$, the checker verifies two lists
of pressure bounds by a finite maximum argument. It uses the multiplicity of the
first excited level in the temperature direction.

- For even $L\ge4104$, the two-purity doubling criterion gives $0.2561801$
  by interval arithmetic and $0.256030018$ by an exact two-step chain with a
  uniform tail.
- For even $30\le L<4104$, interpolation on the same grid gives $0.256$.
- For even $10\le L\le28$, short-ring trial energies and trace bounds give
  $0.256$. Complete verified spectra cover $L=2,4,6,8$.

## Reproduce

From the repository root with Julia 1.12 and `OPENBLAS_NUM_THREADS=1`, run

```sh
julia --project=code/julia code/models/spin1_pressure/certify.jl
julia --project=code/julia code/models/spin1_pressure/check.jl
julia --project=code/julia code/models/spin1_pressure/check.jl --full
julia --project=code/julia code/models/spin1_pressure/test/runtests.jl
```

Measured wall times on a shared aarch64 machine with Julia 1.12.7 and correctly
rounded interval functions, including queue time, were 71 s for generation,
104 s for checking, 371 s for full replay and 33 s for the tests.

## What is rigorous

- The source certificate verifies the reflection-positive identity and sector
  filters exactly. Both check modes recompute complete small spectra, enclose the
  omitted weight on larger rings, and verify the trial energies. The default uses
  stored enclosed levels at 10, 12 and 14 sites. `--full` recomputes them.
- Spectral enclosures and matrix-product contractions use IEEE binary64 with
  round-to-nearest, gradual underflow and the standard $`\gamma_n`$ dot-product
  bound for arbitrary summation order and FMA. See
  [the underlying method](../blbq_lifted_seed/METHOD.md) and [Section 2](METHOD.md).
- The grid uses `IntervalArithmetic` with `BigFloat` endpoints. The search for
  rates and predecessors uses binary64 only to propose witnesses. The checker
  verifies each selected move and both strict comparison tests. Both the shared
  interval recurrence and the exact rational chain must exceed the claim.
- This is a computer certificate. The finite comparison and the multiplicity
  argument in [METHOD.md](METHOD.md) are mathematical proofs outside Lean.
  The source checker and the interval recurrence require correctly rounded
  elementary functions. See [issue #196](https://github.com/LionSR/CertifiedGaps/issues/196)
  for a platform caveat.

## Layout

- `certify.jl` and `check.jl` generate and verify `results/certificate.json`.
- `src/Comparison.jl` searches for and verifies the pressure bounds.
- `src/SpinOnePressure.jl` handles the trial, traces, two purities and doubling chain.
- `test/runtests.jl` checks small cases and deliberately invalid witnesses.
- `IDEAS.md` and `METHOD.md` give the route analysis and proof.
- The certificate records model-local source hashes and hashes of the reused
  certificate, levels and tensor under `data/models/blbq_lifted_seed/`.
