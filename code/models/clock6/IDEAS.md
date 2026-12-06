# Z₆ quantum clock chain: route analysis

## Model and reflection positivity

The one-dimensional $\mathbb{Z}_6$ quantum clock chain on a periodic ring of $L$ six-state
sites ($d = 6$) is

```math
H_L = -\sum_{j=1}^L \bigl(Z_j^\dagger Z_{j+1} + Z_j Z_{j+1}^\dagger\bigr)
      - g \sum_{j=1}^L \bigl(X_j + X_j^\dagger\bigr),
```

where $Z = \mathrm{diag}(1, \omega, \omega^2, \omega^3, \omega^4, \omega^5)$ with
$\omega = e^{i\pi/3}$, and $X |m\rangle = |m + 1 \bmod 6\rangle$ is the cyclic clock shift.

- The chain is exact Kramers–Wannier self-dual ($g \leftrightarrow 1/g$) and is the canonical
  $q \ge 5$ clock model with three phases: a $\mathbb{Z}_6$-broken ordered phase
  ($g < g_{c1} \approx 0.70$), an **extended gapless Berezinskii–Kosterlitz–Thouless (BKT)
  critical phase** ($c = 1$, $g_{c1} < g < g_{c2}$), and a gapped paramagnetic phase
  ($g > g_{c2} = 1/g_{c1} \approx 1.43$) with a unique ground state and bulk gap
  $\Delta(g) \sim g - 2 + O(1/g)$ at large $g$.

**Fourier (charge) frame and exact integer reflection positivity.** In the physical $Z$-basis,
$-h = 2 C_1 \otimes C_1 + \frac{3}{2} C_2 \otimes C_2$ (with real diagonal $C_1 = \mathrm{Re}\,Z$,
$C_2 = \frac{2}{\sqrt{3}}\,\mathrm{Im}\,Z$) is exact rational RP, but the $\mathbb{Z}_6$
symmetry $X^{\otimes L}$ is off-diagonal, so `RingModel` could only exploit the $\mathbb{Z}_2^2$
subgroup $\langle X^3, C \rangle$.

Conjugating every site by the discrete Fourier transform $F_{jk} = \omega^{jk} / \sqrt{6}$
($0 \le j, k \le 5$, verified exactly in the Eisenstein ring $\mathbb{Q}(\omega)$ with
$\omega^2 = \omega - 1$ over `Rational{BigInt}`) diagonalizes $X + X^\dagger$ into exact
integers and turns $Z, Z^\dagger$ into the cyclic shifts $S^\top, S$:

```math
h = -(S \otimes S^\top + S^\top \otimes S), \qquad
o = -g\,\mathrm{diag}(2, 1, -1, -2, -1, 1).
```

With the charge-conjugation involution $R |k\rangle = |-k \bmod 6\rangle$ ($R^\top = R$,
$R^2 = I$, $R o R = o$, $R S R = S^\top$), the bond has an **exact integer reflected RP
factorization** with unit weights:

```math
-h = S \otimes (R S R) + S^\top \otimes (R S^\top R).
```

In this Fourier basis, the $\mathbb{Z}_6$ symmetry is the exact additive mod-6 charge
`charge = [0, 1, 2, 3, 4, 5]`, `modulus = 6`; charge conjugation $R$ is an exact
charge-reversing `flip`; and trivial lattice reflection (`reflection = I`) makes every
momentum block real symmetric, reducing the 8-site Hilbert space ($6^8 = 1{,}679{,}616$) to
30 real blocks of dimension at most $35{,}050$.

## Candidate routes

1. **Free fermions / closed forms.** No free-fermion mapping exists for $q = 6$ (unlike $q = 2$
   or the decoupled $q = 4$ clock chain).
2. **Large-$g$ cluster expansion.** Perturbing around $|k = 0\rangle^{\otimes L}$ would require
   a custom Kotecký–Preiss remainder proof and is unnecessary where coupled $n_0 = 4$ works.
3. **Complete verified spectra at $n_0 = 2$ ($L = 2, 4$) or odd $n_0 = 3$ ($L = 3, 6$).**
   $L = 2, 4$ is too short ($n_0 = 2$ requires very large $g$); odd $n_0 = 3$ requires an extra
   transfer-operator positivity argument and is strictly shorter than even $n_0 = 4$.
4. **Coupled half-length Ritz seeds at $n_0 = 4$ ($L = 4$ complete + $L = 8$ Ritz; chosen route).**
   In the Fourier charge frame:
   - $L = 2$: $6^2 = 36$ states, 10 real blocks, max dim $4$ (verified `finite_bridge`, extending
     every bound down to every even $L \ge 2$ sites).
   - $L = 4$: $6^4 = 1{,}296$ states, 18 real blocks, max dim $58$ (complete verified spectrum
     in $< 0.05$ s).
   - $L = 8$: $6^8 = 1{,}679{,}616$ states, 30 real blocks, max dim $35{,}050$ (rigorous
     Rayleigh–Ritz upper bounds on 8 levels per block via core `RitzBounds` take $\sim 35$ s per
     point, $< 1.6$ GB peak RAM; 16 levels/block gives identical bounds to 6+ digits).
   - Coupled $n_0 = 4$ certifies down to $g = 23/4$ ($\Delta_L \ge 0.236266$) and fails at
     $g = 11/2$. Reaching closer to the BKT transition $g_{c2} \approx 1.43$ would require
     $n_0 \ge 6$ ($6^{12} = 2.18 \times 10^9$ states, out of reach of sparse Lanczos on 3.5 GB
     RAM).

## Chosen route

Coupled $n_0 = 4$ Ritz seeds (Route 4) in the exact integer Fourier charge frame, with verified
$L = 2$ `finite_bridge` covering every even $L \ge 2$ sites at six fields
$g \in \{12, 10, 8, 7, 6, 23/4\}$.

## Outcome

Succeeded at all six planned transverse fields ($g \in \{12, 10, 8, 7, 6, 23/4\}$) using coupled
$n_0 = 4$ Ritz seeds ($L = 4$ complete verified spectrum + $L = 8$ rigorous Rayleigh–Ritz upper
bounds on 8 levels per block, 30 real symmetric blocks, max dim $35{,}050$) with a $10^{-8}$
defect pad and verified $L = 2$ `finite_bridge`, certifying a unique ground state and uniform
spectral gap for every even $L \ge 2$ sites:

- $g = 12$: $\Delta_L \ge 4.453425$ (chain $> 4.448818$), seed $(4, 11/16)$
- $g = 10$: $\Delta_L \ge 3.153797$ (chain $> 3.149898$), seed $(4, 13/16)$
- $g = 8$: $\Delta_L \ge 1.844209$ (chain $> 1.842625$), seed $(4, 1)$
- $g = 7$: $\Delta_L \ge 1.184633$ (chain $> 1.183225$), seed $(4, 9/8)$
- $g = 6$: $\Delta_L \ge 0.467077$ (chain $> 0.466473$), seed $(4, 21/16)$
- $g = 23/4$: $\Delta_L \ge 0.236266$ (chain $> 0.235990$), seed $(4, 23/16)$

At $g = 11/2$, coupled $n_0 = 4$ is inadmissible (checked with both 8 and 16 levels per block).
All 6 certificates generated in 4 min 38 s (peak RSS 1.67 GB) and passed `check.jl` (42.3 s),
`check.jl --full` (4 min 35 s, peak RSS 1.76 GB), `test/runtests.jl` (36/36, 44.3 s), and
`check_records.jl`.
