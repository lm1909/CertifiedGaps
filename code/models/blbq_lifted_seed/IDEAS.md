# Routes to a certificate for the bilinear–biquadratic ring at $\theta = -1/10$

The survey in [`code/models/blbq_haldane`](../blbq_haldane/README.md) proves reflection positivity and
shows that seeds from complete spectra ($n_0 \le 6$) fail. It estimates the first unshifted seed near
$n_0 = 24$–$34$. The correlation length is about 4.2 sites, and the gap is about 0.338.

## Candidate routes

1. **Complete spectra.** $n_0 = 8$ needs all $3^{16}$ levels of the 16-site ring. Its largest
   $\mathrm{SU}(2) \times$ momentum block does not fit on a workstation, and the seed would fail anyway.
2. **Certified thermal MPO.** Direct purities at $n_0 \approx 30$, $\beta_0 \approx 30$ need a rigorous truncation
   bound for a bond dimension of several hundred at 60 sites. The available bounds lose too much at this
   $\beta_0$.
3. **Temperature lifting from twisted traces** (the route of `code/models/spin1`). Short rings at one
   $\beta_0$ give caps on the transfer eigenvalues in each symmetry sector; powers of the caps cover long
   rings, and a trial state covers the ground energy. The cost is set by the longest ring whose traces are
   known. The spin-1 certificate needs 12 sites, with exact integer moments.
   - With 12 sites no seed exists at $\theta = -1/10$ in a scan over $\beta_0$, the block length $q$, the
     power $r$ and the lift $l/j$. The caps are too weak for the longer correlation length.
   - 14 or 16 sites by exact integer moments would cost about 9 or 81 times more memory.
4. **Route 3 with partial spectra.** A trace at large $\beta_0$ is dominated by a few low levels. Lanczos gives
   them on 16 sites in minutes, and `enclose_levels` verifies them. What is missing is an upper bound on the
   weight of the levels that were not found. Candidates:
   - *Count times the highest listed level.* This needs a proof that no lower level was missed, that is,
     an inertia count of a matrix of dimension $3 \times 10^5$. Fill-in makes that expensive.
   - *A trace bound from the shorter rings.* Reflection positivity gives
     $\sum (v^2 - \lambda^2) \lambda^4 q(\lambda)^2 \ge 0$, so the traces of the rings up to $m$ sites bound the
     trace at $m + 2$ from above. Subtracting the listed weights at a smaller $\beta'$ bounds what is missed,
     and the power $\beta_0/\beta'$ makes it small. This costs nothing beyond the shorter rings.

## Choice

Route 4 with the trace bound. The cost is one Lanczos run per block (largest dimension 324,862 at 16
sites) and no spectrum beyond 8 sites. The scaling with $\beta_0$ is favorable, because a lower temperature
needs fewer levels. The scaling with the ring is $3^n$, with a small prefactor; 18 sites would fit into about
10 GB by an estimate, beyond this run.
