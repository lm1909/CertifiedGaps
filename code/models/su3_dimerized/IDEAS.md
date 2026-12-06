# Route analysis: dimerized SU(3) (purely biquadratic spin-1) chain

## Model

The dimerized purely biquadratic spin-1 chain (equivalently the dimerized $\mathrm{SU}(3)$
fundamental–antifundamental $3$–$\bar{3}$ chain, or the $Q = 9$-state Temperley–Lieb chain)
on a periodic ring of $N = 2L$ spin-1 sites ($L$ two-site dimer unit cells, $c = 2$, $d = 9$)
with dimerization $\delta \in (0, 1)$:

```math
H_L = -\sum_{j=1}^{2L} \bigl[1 + (-1)^{j-1} \delta\bigr]\, Q_{j,j+1},
\qquad Q_{j,j+1} = (\mathbf{S}_j \cdot \mathbf{S}_{j+1})^2 - I
= \sum_{a,b=0}^2 E_{ab} \otimes E_{ab} = 3\,|\psi_0\rangle\langle\psi_0|,
```

where the last equality holds in the Cartesian spin-1 basis $\{|x\rangle, |y\rangle, |z\rangle\}$
(with $|\psi_0\rangle = \frac{1}{\sqrt{3}}(|xx\rangle + |yy\rangle + |zz\rangle)$). At $\delta = 0$
this is the integrable Barber–Batchelor–Klümper–Affleck purely biquadratic chain ($\theta = -\pi/2$
in the spin-1 BLBQ family), which is spontaneously dimerized with a two-fold degenerate ground
state and an exact Bethe-ansatz gap $\Delta \approx 0.173178$. Explicit dimerization $\delta > 0$
lifts the degeneracy and yields a unique gapped ground state for every $\delta \in (0, 1]$,
connecting the decoupled $\mathrm{SU}(3)$ singlet limit ($\delta = 1$, exact gap $6$) smoothly down
to $\delta \to 0^+$.

## Candidate routes

1. **Complete verified spectra at $n_0 = 2$ dimer cells ($L = 2, 4$, i.e. 4 and 8 spins) with
   strong intra-cell bonds (chosen).**
   - Grouping each strong bond $(1 + \delta)$ inside the two-site unit cell ($o = -(1 + \delta) Q$)
     and each weak bond $(1 - \delta)$ between neighboring cells
     ($h = -(1 - \delta)(I_3 \otimes Q \otimes I_3)$) minimizes entanglement across the spatial
     transfer cut.
   - Using the symmetric/antisymmetric decomposition of the $3 \times 3$ matrix units
     ($E_{aa}$ for $a \in \{0,1,2\}$, $S_{ab} = E_{ab} + E_{ba}$ and $A_{ab} = E_{ab} - E_{ba}$
     for $a < b$), every bond satisfies the exact rational reflected RP identity
     $$-h = (1 - \delta)\sum_{a=0}^2 (I_3 \otimes E_{aa}) \otimes F(I_3 \otimes E_{aa})F
     + \frac{1 - \delta}{2}\sum_{a < b}\Bigl[(I_3 \otimes S_{ab})\otimes F(I_3 \otimes S_{ab})F
     + (I_3 \otimes A_{ab})\otimes F(I_3 \otimes A_{ab})F\Bigr]$$
     directly in the Cartesian basis with $F = \mathrm{SWAP}_9$ (no frame rotation needed), and
     every factor is either real symmetric or real antisymmetric so it satisfies Lean 4's
     `RPRing` structure directly.
   - With staggered Cartan charge $q(a,b) = c_a - c_b$ ($c = (1, 0, -1)$), global flip
     $(a, b) \mapsto (2-a, 2-b)$, and lattice reflection $(a, b) \mapsto (2-b, 2-a)$, the 4-cell
     ring ($9^4 = 6{,}561$ states) splits into just 28 real symmetric blocks with maximum
     dimension 254. Complete verified spectra (`GapCertificates.certify_point`) take only a few
     seconds per parameter point, prove a uniform gap for every even $L \ge 2$ cells ($N \ge 4$
     spins, $4 \mid N$), and map 1-to-1 onto seeded Lean 4 theorems (`L0 = 2`).
   - Cost: $O(254^3)$ per point (< 5 s per point, < 1 GB RAM).

2. **Coupled $n_0 = 4$ Rayleigh–Ritz seeds ($L = 4$ complete + $L = 8$ sparse Ritz).**
   - Would push below the $n_0 = 2$ threshold ($\delta \approx 0.52$) toward smaller $\delta$,
     at the cost of $9^8 \approx 4.3 \times 10^7$ states (large sparse blocks even with full
     $\mathrm{SU}(3)$ Cartan blocking). Deferred to future work; $n_0 = 2$ already covers a wide
     parameter range cleanly with complete spectra and full Lean 4 formalization.

3. **Odd seed $n_0 = 3$ ($L = 3, 6$, up to $9^6 = 531{,}441$ states).**
   - Would require an explicit transfer-operator positivity proof ($X_\beta = K K^* \ge 0$, which
     holds because $Q$ is positive semidefinite in the Cartesian basis) and a custom odd-seed
     Lean formalization. Deferred; even $n_0 = 2$ directly reuses `RPRing.gapGT_of_chainCertificate`
     with zero changes to `code/lean/`.

4. **Cluster / polymer expansion around $\delta = 1$.**
   - Converges for large $\delta$ (small $1 - \delta$), but gives weaker bounds than exact $n_0 = 2$
     spectra in the same regime and requires substantial bespoke analytic machinery.

## Outcome

Route 1 (complete verified $n_0 = 2$ spectra via `GapCertificates.certify_point`, paired with
companion Lean 4 formalizations `Leaderboard.Models.SU3Dimerized`, `Chains`, and `Records`)
certified seven parameter points across $\delta \in \{9/10, 4/5, 3/4, 7/10, 3/5, 11/20, 21/40\}$,
reaching down to $\delta = 21/40$ ($\Delta_L \ge 0.132278$ for every even $L \ge 2$ cells). At
$\delta = 1/2$, the $n_0 = 2$ seed falls outside the admissible region of the doubling recurrence.
