# Quantum Blume–Capel chain: route analysis

## Model and reflection positivity

The one-dimensional spin-1 quantum Blume–Capel chain (transverse-field spin-1 Ising chain with
single-ion crystal field $D$) on a periodic ring of $L$ sites ($d = 3$) is

```math
H_L = -\sum_{j=1}^L S_j^z S_{j+1}^z + D \sum_{j=1}^L (S_j^z)^2 - g \sum_{j=1}^L S_j^x,
\qquad \mathbf{S}_j^2 = 2I,
```

with standard spin-1 operators $S^z = \mathrm{diag}(1, 0, -1)$ and
$`S^x = \tilde{X}/\sqrt{2}`$ where $`\tilde{X} = \begin{psmallmatrix}0 & 1 & 0\\ 1 & 0 & 1\\ 0 & 1 & 0\end{psmallmatrix}`$.

- At $D = 0$, the model is the spin-1 transverse-field Ising chain, with a continuous Ising
  ($c = 1/2$) transition between the $\mathbb{Z}_2$-ordered ferromagnet and the paramagnet near
  $g_c \approx 1.326$.
- At $g = 0$, the chain is classical and diagonal in the $S^z$ basis, with a first-order
  transition at $D_c = 1$ between the ferromagnetic doublet $|{\pm 1}\rangle^{\otimes L}$ and
  the unique large-$D$ ground state $|0\rangle^{\otimes L}$ (bulk gap $\Delta = D$ for $D > 1$).
- Between these limits, the Ising critical line terminates at a **tricritical Ising point**
  (central charge $c = 7/10$, $\mathcal{N} = 1$ supersymmetric minimal CFT) near
  $(D_t, g_t) \approx (0.91, 0.42)$, beyond which the transition is first order.
- Throughout the gapped paramagnetic / large-$D$ phase outside this phase boundary, $H_L$ has a
  unique ground state and a positive uniform spectral gap $\Delta(D, g) > 0$.

**Rotated $S^x$ frame and exact rational reflection positivity.** In the physical $S^z$ basis,
$S^x$ contains $1/\sqrt{2}$, which prevents exact rational matrix entries for $o$. Rotating
every spin by the real symmetric orthogonal involution

```math
W = \frac{1}{2}\begin{pmatrix} 1 & \sqrt{2} & 1 \\ \sqrt{2} & 0 & -\sqrt{2} \\ 1 & -\sqrt{2} & 1 \end{pmatrix}
  = A + \sqrt{2}\,B,
```

which swaps $W S^z W = S^x$ and $W S^x W = S^z$ (verified exactly in $\mathbb{Q}(\sqrt{2})$ via
$A^2 + 2B^2 = I$, $AB + BA = 0$, $A S^z A + 2 B S^z B = 0$, and $A S^z B + B S^z A = \frac{1}{2}\tilde{X}$),
eliminates all irrational entries and gives the exact rational single-site ring model

```math
h = -\frac{1}{2}\,\tilde{X} \otimes \tilde{X}, \qquad
o = \frac{D}{2}\,\tilde{X}^2 - g\,S^z, \qquad
\tilde{X}^2 = \begin{pmatrix} 1 & 0 & 1 \\ 0 & 2 & 0 \\ 1 & 0 & 1 \end{pmatrix}.
```

The bond term has an exact rank-1 rational reflection-positivity factorization with no shift and
no internal cell reflection ($F = I$):

```math
-h = \frac{1}{2}\,\tilde{X} \otimes \tilde{X},
```

and $o$ is real symmetric for every rational $(D, g)$. In this basis, the spin-flip $\mathbb{Z}_2$
symmetry $P_{\mathrm{phys}} = \mathrm{antidiag}(1, 1, 1)$ becomes the diagonal parity
$P = W P_{\mathrm{phys}} W = \mathrm{diag}(1, -1, 1)$, i.e., an exact additive mod-2 charge
`charge = [0, 1, 0]`, `modulus = 2`, and trivial lattice reflection (`reflection = I`) makes
every momentum block real symmetric.

## Candidate routes

1. **Free fermions / closed forms.** For $g > 0$, the spin-1 chain is non-integrable (even at
   $D = 0$, spin-1 TFIM does not map to free fermions). Only the classical $g = 0$ line is
   solvable in closed form.
2. **Cluster / high-field expansion.** Perturbing around $|x = +1\rangle^{\otimes L}$ (large $g$)
   or $|z = 0\rangle^{\otimes L}$ (large $D$) would require custom Kotecký–Preiss remainder bounds
   and would miss the crossover region around $D = 1$, $g \in [1/2, 2]$ near the tricritical
   point.
3. **Complete verified spectra at $n_0 = 4$ ($L = 4, 8$).** Total dimensions $3^4 = 81$ and
   $3^8 = 6{,}561$ (max block dim $424$) run in under a second, but $n_0 = 4$ is short and cannot
   approach the critical line or tricritical neighborhood tightly.
4. **Coupled half-length Ritz seeds at $n_0 = 6$ ($L = 6$ complete + $L = 12$ Ritz; chosen route).**
   With mod-2 charge and lattice reflection in the rotated frame:
   - $L = 4$: $3^4 = 81$ states, 6 real blocks, max dim $14$ (used as verified `finite_bridge`,
     extending every bound to every even $L \ge 4$ sites; $L = 2$ is excluded because its repeated
     periodic bond $-2 S_1^z S_2^z$ artificially lowers $\Delta_2$ below bulk bounds near
     $D > 1$, small $g$).
   - $L = 6$: $3^6 = 729$ states, 8 real blocks, max dim $68$ (complete verified spectrum in
     $< 0.05$ s).
   - $L = 12$: $3^{12} = 531{,}441$ states, 14 real blocks, max dim $22{,}218$ (rigorous
     Rayleigh–Ritz upper bounds on the lowest 8 levels per block via core `RitzBounds` take
     $\sim 25\text{–}45$ s per point, $< 1.5$ GB peak RAM).
   - Combining $L = 6$ complete spectra with $L = 12$ Ritz lower bounds via
     `GapCertificates.coupled_seed_bounds` certifies a 2D $(D, g)$ grid spanning the spin-1 TFIM
     line ($D = 0$), intermediate $D = 1/2$, the tricritical neighborhood ($D = 1$, down to
     $g = 1/2$), and the large-$D$ crystal-field phase ($D = 3/2$, down to $g = 1/4$).
5. **Coupled $n_0 = 7$ or $n_0 = 8$ ($L = 14$ or $L = 16$ Ritz).** $3^{14} = 4.78 \times 10^6$
   (odd seed, requiring an extra positivity check for $X_\beta$) and $3^{16} = 4.30 \times 10^7$
   (max block dim $\sim 1.35 \times 10^6$, exceeding the 3.5 GB worker memory cap).

## Chosen route

Coupled $n_0 = 6$ Ritz seeds (Route 4) in the exact rational $S^x$ frame, with verified $L = 4$
`finite_bridge` covering every even $L \ge 4$ sites across a 12-point 2D $(D, g)$ grid:
$D \in \{0, 1/2, 1, 3/2\}$ and $g \in \{1/4, 1/2, 1, 3/2, 2, 5/2\}$.

## Outcome

Succeeded across all 12 planned grid points ($D \in \{0, 1/2, 1, 3/2\}$,
$g \in \{1/4, 1/2, 1, 3/2, 2, 5/2\}$) using coupled $n_0 = 6$ Ritz seeds ($L = 6$ complete
verified spectrum + $L = 12$ rigorous Rayleigh–Ritz bounds on 8 levels per block, 14 real
symmetric blocks, max dim $22{,}218$) with a $10^{-8}$ defect pad and verified $L = 4$
`finite_bridge`, certifying a unique ground state and uniform spectral gap for every even
$L \ge 4$ sites:

- $D = 0$ (spin-1 TFIM): $g = 5/2$ ($\ge 0.537675$), $g = 2$ ($\ge 0.043292$). At $g = 7/4$,
  coupled $n_0 = 6$ is inadmissible.
- $D = 1/2$: $g = 5/2$ ($\ge 0.883495$), $g = 2$ ($\ge 0.483042$). At $g = 3/2$, coupled $n_0 = 6$
  is inadmissible.
- $D = 1$ (tricritical neighborhood): $g = 2$ ($\ge 0.890709$), $g = 3/2$ ($\ge 0.556332$),
  $g = 1$ ($\ge 0.263517$), $g = 1/2$ ($\ge 0.081579$). At $g = 1/4$, coupled $n_0 = 6$ is
  inadmissible.
- $D = 3/2$ (crystal-field paramagnetic phase): $g = 2$ ($\ge 1.312742$), $g = 1$ ($\ge 0.875178$),
  $g = 1/2$ ($\ge 0.933544$), $g = 1/4$ ($\ge 1.100157$).

All 12 certificates generated in 5 m 58 s (peak RSS 1.40 GB), and passed `check.jl`,
`check.jl --full`, `test/runtests.jl`, and `check_records.jl`.
