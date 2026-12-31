# A finite pressure comparison with momentum trials

The problem with lifting a trace at a single length is that its excited weight at
moderate inverse temperature grows with length. Conversely, a small ring has a
ground energy per site that differs appreciably from the bulk value. We use a finite
list of upper bounds on these two effects. A maximum argument checks both lists
simultaneously. It needs one variational energy on the longest ring, and no estimate
of the energy density in the thermodynamic limit. A second trial tensor
guarantees contributions to the excited mass at selected momenta. This
prevents charging the entire band to the lowest triplet.

## 1. Two directions

Write $`Z_n(t)=\mathrm{Tr}\,e^{-tH_n}`$ and $E_n=\min\mathrm{spec}(H_n)$ for the
periodic spin-1 Heisenberg ring. Use only even lengths. We need two facts.

1. For fixed $t>0$, $Z_n(t)$ is a power sum in $n$ of nonnegative weights. It also
   suffices that these traces are limits of such sums on every finite list of lengths.
   This follows from the reflection-positive transfer construction in
   [the paper](../../../paper/sections/main.tex), `eq:core-gram`. Take square roots
   of the eigenvalues of the two-site transfer matrix. Section 8 gives a specific
   approximating sequence in which the second weight occurs at least three times.
   In particular
   $\log Z_n(t)/n$ is nonincreasing in $n$ by power-sum monotonicity.
2. For fixed $n$, $Z_n(t)$ is a power sum in $t$. The largest weight is simple and
   the next largest has multiplicity at least three. This uses
   [Theorem 1, Triplet first](../../../supplementary/general-spin/general-spin-gap.tex),
   which credits the argument of Yuan, Li, Jiang and Qi. The even ring is connected
   and bipartite, has positive exchange, and has equal total spin on its sublattices.
   The theorem gives a unique singlet ground state and a triplet at the first excited
   energy. Other states at that same energy would also be allowed.

Both facts persist under any shift by a constant per site. The limit as $t$ tends to
infinity in the spatial monotonicity inequality, after division by $t$, gives
$E_n/n\le E_N/N$ for $n\le N$. Fix $N=16402$, set $a=-E_N/N$, and write

```math
F(n,t)=e^{-ant} Z_n(t),\qquad
D(n)=-E_n/n-a,\qquad P(t)=\frac{\log F(N,t)}{Nt}.
```

Thus $D(n)\ge0$, $D(N)=0$ and $F(n,t)\ge1$ throughout the rectangle.
The largest thermal summand of $F(n,t)$ is $e^{ntD(n)}$. Each spatial summand
is at most $F(N,t)^{n/N}=e^{ntP(t)}$. Also, for every $n\le N$,

```math
\max(D(n),P(t))\le\frac{\log F(n,t)}{nt}.
```

## 2. Initial upper bounds and the long trial

We use the exact Cartesian factorization and the twisted spin-1 ring code of
[the partial-spectrum certificate](../blbq_lifted_seed/METHOD.md) at $\theta=0$.
Here is the input chain.

* Recompute the complete spectra of rings of 4, 6 and 8 sites in each twist.
  Use the existing partial spectra of rings of 10, 12 and 14 sites.
  `Sixteen.jl` adds 27 selected blocks on 16 sites. There is no assumption
  that the enclosed levels exhaust the low energies, even within a block.
* Use the sector decomposition into $I,O,N'$ (multiplicities 1, 2, 3) of
  Section 1 of the linked method. Here $N'$ denotes its third spatial sector.
  Each even moment is a linear combination of shifted twisted traces, with
  shift $\kappa=1.401483$. The three angles are $0,\pi,2\pi/3$. For example,
  the first sector moment is $Z(1)/12+Z(P)/4+2Z(C)/3$ in that notation.
* At time $u=2,3,4,6$ for lengths $10,12,14,16$ respectively, use shorter
  moments to enclose the total shifted trace for each twist. This is Lemma 2
  of the linked method. Subtract the **lower** bound of the listed weight to
  leave a budget $D$ for all other levels. At time $t\ge u$ those levels
  contribute at most $D^{t/u}$ by the power-sum inequality. Thus the
  calculation can use the full trace even when whole blocks were omitted.
* At $t_0=29/2$ form bounds on the sector moments through $q=16$. For the
  leading sector the checker uses an even filter $p(z)=z^4 f(z)^2$ with

```math
10^9 f(z)=-787334+67206027z^2-559284808z^4+10^9 z^6 .
```

The moments give an upper bound on $\sum_i p(\lambda_i)$.
`cap_valid` checks that $p(v)$ strictly exceeds it at $v=1.0002506$
and the Taylor coefficients of positive degree at $v$ are nonnegative.
By evenness and nonnegativity this excludes $|\lambda_i|\ge v$. We found
the filter by optimizing near $v=1$ using the moment matrix on degrees
$0,2,4,6$ with weight $z^4$. Only the exact polynomial check matters.
For the other sectors and the shorter bridge at $t=11$ use the same
nonnegative filter test in `TraceTable.best_cap`.

In each sector let $M$ be the mass bound at $q=16$ and $v$ its spectral
cap. Write $M=jv^q+b$ with $j$ an integer and $0\le b<v^q$. For even
$n\ge q$ the contribution before multiplicity is at most

```math
j v^n + b^{n/q}.
```

Indeed the list of $j$ entries at $v^q$, one at $b$ and zeros majorizes
the allowed weights in every partial sum after sorting. Raising to
$n/q\ge1$ preserves the total upper bound by convexity, first on finite
lists and then by passage to the limit. Sum with multiplicities to obtain
$U_n(t)\ge e^{-\kappa nt}Z_n(t)$. For $n=10,12,14,16$ use the untwisted
trace bound directly.

We show $a\ge s=1.4014839$ using the same bond-dimension-40 trial tensor. Therefore
$F(n,t_0)\le U_n(t_0) e^{-(s-\kappa)nt_0}$. For the trial norm transfer matrix $E$
and bond insertion $E_h$ of Section 4 in the linked method, the expectation of
$H_N+sN$ in the unnormalized trial state divided by $N$ is

```math
\mathrm{Tr}\left(E^8(E_h+sE^2)E^8 E^{16384}\right).
```

A strictly negative upper bound proves the state is nonzero and the energy test
holds. Centering the insertion before contracting the long power matters. In a
Frobenius ball product, the error of the long power is then multiplied by the
small norm of the centered, padded insertion.

`prepare_trial` supplies balls for $E_h$ and the binary powers of $E$. The bond
matrix is exact here. For centers $H,B$ of $E_h,E^2$ with radii $r_H,r_B$,
`centered_trace` encloses the centered insertion with radius

```math
r_H+s r_B+\gamma_4(\|H\|_F+s\|B\|_F)+10d^2\,\mathrm{TINY},
\qquad d=40^2.
```

The shift conversion is checked within $\gamma_1s$. Combining it with a rounded
product and addition costs at most $\gamma_4$ componentwise on the absolute
inputs. The last term covers underflow in the $d^2$ entries. The remaining matrix
products and final trace use the existing `TrialEnergy` ball operations.

## 3. Capped power sums

Let $w_i\ge0$ have sum at most $S$, largest entry $g\le C$, and each remaining
entry at most $g$. If the next entry occurs at least $m$ times, or if $m=1$,
then for $r\ge1$,

```math
\sum_i w_i^r \le C^r+m^{1-r}(S-C)_+^r.
```

For $C\ge S$ this follows by bounding the sum by $S^r$. Otherwise the remaining
entries are at most $(S-g)/m$, so the sum is at most
$f(g)=g^r+m^{1-r}(S-g)^r$. This function increases on $[S/(m+1),S]$.
If $g<S/(m+1)$, use $\sum_i w_i^r\le S g^{r-1}\le f(S/(m+1))$, the minimum of
$f$. This last case is important when an upper bound on the mass is loose.

Apply the inequality with $m=3$ in both time and space. For the limiting
transfer construction, use the actual mass and the cap given by the $N$-site
moment of the approximant, then pass to the limit by continuity. The right side
is nondecreasing in $S$. Any larger cap also works by applying the same argument
with that cap (or its maximum with the approximating cap before taking limits).

### Subtracting lower bounds on other weights

There is a stronger move from the initial time $t_0$ on lengths with momentum
trials. The following lemma lets one use lower bounds on excited weights even
when neither the ground energy nor the common shift is known exactly.

Suppose that

- the sum is at most $dS$, where $S\le4$ and $0<d\le1$,
- the largest entry satisfies $d\le g\le C$,
- three entries equal the maximum $u$ among the remaining entries,
- among all entries other than these four, distinct entries are at least
  $d b_i$ for given $b_i\ge0$.

Put $B=\sum b_i$. For $r\ge1$,

```math
\sum_j w_j^r
\le C^r + 3\left(\frac{(S-B-C)_+}{3}\right)^r + \sum_i b_i^r .
```

**Proof.** Extend the list of lower bounds by zeros to all entries outside
the four reserved ones. Write $R=d(S-B)$, so $R\ge g+3u$. Between $d b_i$
and the corresponding weight, the derivative of the power is at most
$r u^{r-1}$. Thus the whole sum is bounded by

```math
g^r + \sum_i(d b_i)^r + 3u^r+r u^{r-1}(R-g-3u)
\le g^r + \sum_i(d b_i)^r + 3\left(\frac{R-g}3\right)^r .
```

The last inequality is the tangent inequality at $u$, evaluated at $(R-g)/3$.
Since $g\ge d\ge R/4$, we can increase $g$ to $C$ in
$g^r+3^{1-r}(R-g)_+^r$. Now replace $d$ by one. This proves the lemma.

We only subtract weights for states orthogonal to the reserved states.
An upper bound on the triplet energy itself would give no such subtraction.

## 4. Checking the finite comparison

The certificate proposes nonnegative rates $x_n,y_t$ on the two grids with $x_N=0$.
We must prove $D(n)\le x_n$ and $P(t)\le y_t$. To avoid assuming the conclusion,
put

```math
\mu=\max\left(0,\max_n(D(n)-x_n),\max_t(P(t)-y_t)\right),\qquad
G(n,t)=e^{-\mu nt}F(n,t).
```

For $G$, the proposed caps hold by definition. Its base values are at most the
initial upper bounds of Section 2. Build upper bounds $1+A(n,t)$ on $G(n,t)$ in
increasing time, then increasing length. Each step uses one earlier entry.

| Move | Earlier entry | Exponent $r$ | Cap $C$ there | $m$ |
|---|---|---|---|---|
| Time | $(n,u)$ with $u<t$ | $t/u$ | $e^{nu x_n}$ | 3 |
| Space | $(l,t)$ with $l<n$ | $n/l$ | $e^{lt y_t}$ | 3 |

If the earlier excess bound is $A'$, Section 3 permits
$A(n,t)=C^r-1+m^{1-r}(A'-(C-1))_+^r$, rounded up. This remains valid even when
$G$ is below one. `expm1` evaluates the small differences from one. The binary64
search only selects an earlier entry. Every accepted move is recomputed in
interval arithmetic, using a lower bound for $C-1$ in the subtraction.

On a time move starting at $t_0$, use the stronger lemma at the lengths
with momentum trials. In its notation set

```math
S=e^{-(s-\kappa)nt_0}U_n(t_0),\qquad d=e^{-(a+\mu-s)nt_0}.
```

Then $0<d\le1$, $G(n,t_0)\le dS$, and the shifted ground weight
$g=d\,e^{(-E_n-ns)t_0}$ is at least $d$ since $-E_n/n\ge a\ge s$.
The checker rounds $S$ upward and tests $S\le4$ on these lengths.
Use six copies of $b_l=e^{-t_0 u_l}$ for each momentum pair from Section 7.
The weighted sum at time $t$ is bounded as in the lemma with $r=t/t_0$.
In particular we subtract a lower bound for $6\sum_l e^{-t_0 u_l}$
from the initial mass budget and add an upper bound for
$6\sum_l e^{-t u_l}$ to the final power sum. Both expressions use the
same upper endpoints $u_l$, treated as exact dyadic numbers. We take
$1\le l\le\lceil n/20\rceil$ at grid lengths $60\le n\le224$.

For each $n<N$ the checker requires a $t$ with $1+A(n,t)<e^{nt x_n}$.
For every $t$ it requires an $n$ with $1+A(n,t)<e^{nt y_t}$.
If $\mu>0$, one of the finite maxima defining it is attained away from $D(N)$.
Section 1 then gives $\log G(n,t)/(nt)\ge x_n$ along that entire length row,
or $\log G(n,t)/(nt)\ge y_t$ along that entire temperature column.
Either case contradicts its strict comparison. Hence $\mu=0$ and every computed
bound applies to $F$ itself. No convergence assumption on the search is needed.

This argument uses the maximum comparison idea of the
[spin-2 projected criterion](../../../blueprint/src/chapter/projected.tex).
The finite end ring and the two independent lists of rates let us use ordinary
traces and arbitrary earlier entries, without a projected spectrum or an
infinite sequence of estimates.

## 5. From the rectangle to all even lengths

At $n_0=8200$, $\beta_0=1685$, the numerators of both purities in the shifted
normalization are at least one, since $2n_0\le N$. Thus the spatial and thermal
defects are bounded by $2A(n_0,\beta_0)$ and $2A(2n_0,\beta_0)$ respectively,
using $1-(1+z)^{-2}\le2z$ for $z\ge0$. The ordinary two-purity doubling criterion
then covers every even $L\ge n_0$.

On the grid of 81 lengths and 65 inverse temperatures, the two computed
excess bounds were about $2.12016\times10^{-258}$ and
$4.24032\times10^{-258}$. The checker compares twice each unrounded
upper endpoint with its respective defect bound, $10^{-257}$ and
$2\times10^{-257}$. For these inputs the core interval recurrence gives
more than $0.3502176$. The exact rational chain uses two steps with
upward rounding to multiples of $10^{-1100}$, then the uniform tail
estimate. It gives a strict lower bound of $0.350132111$. The extra
digits in the rounding grid let the second squaring retain information.

For adjacent grid lengths $l,h$ up to $n_0$ and even $l\le L\le h$,

```math
1+3e^{-t\Delta_L}\le F(L,t)\le (1+A(l,t))^{h/l}.
```

The left side counts the ground state and triplet, the right uses power-sum
monotonicity. For each pair the checker finds a grid time making the right side
strictly less than $1+3e^{-7t/20}$. This covers $40\le L\le8200$.
For even $10\le L\le38$ it uses $u=11$ and checks

```math
1+3e^{-u\Delta_L}
\le e^{u E_L} Z_L(u)
\le e^{u(E_{\rm trial}(L)+\kappa L)} U_L(u)
<1+3e^{-7u/20}
```

using the [short-ring trial contractions](../blbq_all_even/README.md).
Complete verified spectra handle $L=2,4,6,8$, including both bonds at $L=2$.

## 6. Why the first excited weight occurs at least three times

Here is the part of the triplet argument needed for the certificate, specialized
to this ring. It follows the strand approach of
[Yuan, Li, Jiang and Qi][spin-two]
and Theorem 1 of the general-spin note. We give the details because using a
numerically observed degeneracy in Section 3 would leave the bound unproved.

**Heat kernel.** Embed each spin 1 as the symmetric pair of two spin-$1/2$
strands. The spin operator is the sum of those on the pair, so an exchange bond
becomes the sum of four strand exchanges. Conjugate by the sign $(-1)^k$ where
$k$ counts the up strands on one sublattice. This preserves the symmetric pairs.
Let $W$ be the isometric embedding in the occupation basis (one up spin embeds
as the normalized symmetric sum) and $H'$ the signed spin-1 operator. On strand
subsets the real symmetric matrix $D_r=W e^{-rH'}W^T$ is the signed full strand
heat operator times the product of the pair symmetrizers. Indeed the full sum
of exchanges commutes with each within-site swap.

For a matrix $K$ on strand subsets use the polynomial
$`\sum_{A,B}K(A,B)x^A u^{B^c}`$, where a subset exponent denotes the product of
its variables. Call it stable if it never vanishes with all variables in the
open upper half-plane. The identity on one strand has polynomial $x+u$.
For a pair, the signed exchange heat gate at time $t$ and the symmetrizer have
polynomials, up to positive factors,

```math
(x+u)(y+v)+c(x+y)(u+v),\qquad
xy+uv+(x+y)(u+v)/2,\qquad c=(e^t-1)/2.
```

The first follows from the strand singlet projector, whose signed vector is
proportional to $|10\rangle+|01\rangle$. Both real quadratics are nonpositive
on the hyperplane $x+y+u+v=0$. For the second, use $4xy\le(x+y)^2$ and
$4uv\le(u+v)^2$. Hence each has at most one positive direction. A zero at
$a+ib$ with $b>0$ would give two orthogonal positive directions for the form,
since $Q(a)=Q(b)>0$ and its mixed term vanishes. This proves stability.

Composition preserves it. Multiply the two polynomials and identify each
intermediate input variable of the first factor with the corresponding output
variable of the second. Extract degree one in each identified variable. The
complement in the definition makes this exactly matrix multiplication.
Identification preserves stability. Differentiation and specialization to a real
number preserve stability up to the zero polynomial by Gauss-Lucas and Hurwitz
(the degree in one variable cannot drop at interior values of the others, since
its leading coefficient is a limit obtained along the positive imaginary axis).
These operations implement the extraction. The product formula for exponentials
and Hurwitz now give a stable polynomial for the nonzero $D_r$.

**Neighboring subsets.** Write $`A=I\cup\{i\}`$, $`A'=I\cup\{j\}`$ for two distinct
half-filled subsets differing by one exchange and $B=A\cup A'$. Put
$d_J=D_r(J,J)$ and $b=D_r(A,A')$. Extract the coefficient with exactly $x^I$
and $u^{B^c}$ outside the two free strands. The remaining stable quadratic is

```math
d_B xy + d_I uv + d_A xv + d_{A'} yu + b(xu+yv).
```

Fix $y,u>0$. Stability in $x,v$ implies
$`(d_B y+b u)(b y+d_I u)\ge d_A d_{A'} y u`$ by solving for $v$ and requiring
its imaginary part to be nonpositive when $x$ is in the upper half-plane.
All diagonals are positive because $W^T$ maps each basis vector to a nonzero
multiple of an occupation vector. Take $y=\sqrt{d_I}$ and $u=\sqrt{d_B}$.
Then $`\sqrt{d_A d_{A'}}\le b+\sqrt{d_Bd_I}`$. Together with positivity of the
matrix and its entries this gives

```math
0\le d_A d_{A'}-b^2\le2\sqrt{d_Bd_I d_A d_{A'}}.
```

**Energies.** Denote the sector minima by $\epsilon_m$ in total magnetization
$m$, and the second energy in sector zero by $\epsilon_{0,2}$. The signed
Hamiltonian has nonpositive off-diagonals and a connected hopping graph within
each sector. Indeed adjacent strand transpositions on a connected graph generate
all permutations, and projecting their action to site occupations gives the
allowed hops. Perron-Frobenius gives a simple strictly positive sector ground
vector. In sector zero it overlaps a product of nearest-neighbor spin-1 singlets
whose coefficients after the sign change are nonnegative up to a global sign.
Thus the physical sector ground vector is a singlet by spin symmetry. Every
multiplet contains a zero-magnetization state, so this ground state is unique.

Embed orthonormal first and second sector-zero vectors by $W$. Their ratios
cannot be constant along every edge of the connected graph of half-filled
subsets related by one exchange. Hence some fixed $A,A'$ have a nonzero
two-by-two minor of those vectors. By Cauchy-Binet the determinant on the left
above is at least that minor squared times
$e^{-r(\epsilon_0+\epsilon_{0,2})}$. Each diagonal on the right is bounded by
$e^{-r\epsilon_m}$ in its own sector, by the spectral theorem. Taking logarithms,
dividing by $r$ and passing to infinity gives
$`\epsilon_{0,2}\ge(\epsilon_{-1}+\epsilon_1)/2=\epsilon_1`$.
The multiplet at $\epsilon_1$ has spin at least one, so it contains at least
three states and also appears in sector zero. This proves the claimed lower
bound on the multiplicity at the gap.

**Momentum.** The translation permutes configurations in sector one and
commutes with the signed Hamiltonian. By uniqueness and positivity, the
signed sector ground vector is translation invariant. Undoing the sign
gives translation eigenvalue $-1$. A one-site translation exchanges the
sublattices and the total up-strand count is $n+1$, odd for these rings.
Translations commute with global spin rotations, so the three reserved
states can all be taken at momentum $\pi$.

[spin-two]: https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture

## 7. A band of finite-ring variational states

For background on momentum eigenstates built from one tensor insertion, see
[Variational matrix product ansatz for dispersion relations](https://arxiv.org/abs/1103.2286).
The optional search in `scripts/magnon.jl` starts with the 40-dimensional
ground-state tensor. It fits a generator of virtual spin rotations by least
squares, changes to its charge basis and keeps 24 directions using the left
and right transfer fixed points. It then solves a generalized eigenvalue
problem for a **single real** insertion at $\pi+0.065$. This proposal uses
an infinite environment, summing translated overlaps by a resolvent.
After rounding to dyadic numbers, we reuse the same tensor at all momenta.
Each energy used in the proof is recomputed on the actual finite ring.

The trial tensors are inputs. Here is everything we require of them. In the
physical basis with $m=1,0,-1$ take real matrices $A^m,B^m$ of size 24, with
integer virtual charges $q_i$. The checker requires

```math
A^m_{ij}=0\ \text{unless}\ m=q_i-q_j,\qquad
B^m_{ij}=0\ \text{unless}\ m=q_i-q_j+1.
```

Let $|j\rangle$ be the periodic matrix-product state with $B$ at $j$, $A$
elsewhere, with amplitudes given by the trace of the ordered product. Every
nonzero amplitude has total magnetization one by telescoping. Translation
takes $|j\rangle$ to $|j+1\rangle$. Thus for
$k=\pi+2\pi l/n$, $0<l<n/2$, the state
$\sum_j e^{-ikj}|j\rangle$ lies at momentum $k$. Its squared norm and
its unnormalized expectation of $H_n+ns$, each divided by $n$, are

```math
\sum_{d=0}^{n/2} (2-\delta_{d0}-\delta_{d,n/2})\cos(kd)
\,\langle 0|O|d\rangle,\qquad O=I,\ H_n+ns .
```

Here $|0\rangle$ denotes an insertion at site zero. The reduction to half
the separations uses translation, reality and symmetry. The checker verifies
a strictly positive lower endpoint for the norm and bounds the quotient
above by $u_l$. In this momentum and magnetization sector some eigenvalue
has shifted energy at most $u_l$. Choose simultaneous eigenvectors of total
spin, magnetization, translation and energy. This state belongs to a multiplet
of spin at least one, containing three states at this momentum. Complex
conjugation gives three at $-k$. Distinct positive indices in the indicated
range use disjoint momentum pairs, none at $\pi$. The three states reserved
at the gap in Section 6 therefore remain available. Each $l$ guarantees six
other Boltzmann weights at least $e^{-t_0 u_l}$ in the normalization with
shift $s$.

### Finite contractions

For a pair of tensors $X=(U,V)$ define
$T_X=\sum_a U^a\otimes V^a$. For $Y=(W,D)$ let

```math
K_{XY}=\sum_{abcd}(h+sI)_{ab,cd}\,U^a W^b\otimes V^c D^d .
```

Write $O=(A,A)$, $X=(B,A)$, $Y=(A,B)$, $Z=(B,B)$. For $j$ ordinary sites
put $P_j=T_O^j$ and let $H'_j$ sum the insertions of a single $K_{OO}$ on
one internal bond. For $a,b\ge1$,

```math
H'_{a+b}=H'_a P_b + P_a H'_b + P_{a-1}K_{OO}P_{b-1},
\qquad H'_0=H'_1=0 .
```

For $j$ sites starting with $X$ and ordinary elsewhere put

```math
U_X(j)=T_X P_{j-1},\quad
V_X(j)=T_X H'_{j-1}+ K_{XO}P_{j-2},\quad W_X(j)=K_{OX}P_{j-1},
```

with $V_X(1)=0$, and likewise for $Y$. At separation $d>0$, set $e=n-d$.
The overlap is the trace of $U_X(d)U_Y(e)$. The shifted matrix element
is the trace of

```math
V_X(d)U_Y(e) + U_X(d)V_Y(e) + W_X(d)U_Y(e-1)
+ \begin{cases}
 K_{XY}P_{e-1}& d=1,\\
 U_X(d-1)W_Y(e)& d>1 .
\end{cases}
```

These are the internal bonds of both pieces and the two joins. At $d=0$ the
corresponding matrices are $T_Z P_{n-1}$ and
$T_Z H'_{n-1}+(K_{ZO}+K_{OZ})P_{n-2}$.

The virtual charge difference of the two layers increases by one across
$T_X$, decreases by one across $T_Y$, and is preserved by $T_O,T_Z$. Since
the bond conserves total magnetization, $K$ obeys the sum of these rules.
In particular $K_{XY}$ preserves the outer difference even if there is no
intermediate index of the next higher difference. The checker includes
this term independently. The charge blocks have the same contractions as
the full matrices and reduce the cost of the products.

### Arithmetic

The tensor entries are signed integers in units of $2^{-30}$, converted
exactly to binary64. Products forming $T,K$ are evaluated in interval
arithmetic. Each block then has a binary64 center and a Frobenius radius
obtained by bounding the Frobenius norm of the entrywise deviations.
For a product of two blocks with centers $P,Q$, center norm bounds $p,q$
and radii $u,v$, respectively, the propagated error is at most
$pv+uq+uv$ plus the rounding of the center product. With inner dimension
$k$ and $D$ output entries the latter is bounded by
$\gamma_{k+2}pq + D(k+2)\,\mathrm{TINY}$, as in the imported
[trial energy code](../blbq_lifted_seed/src/TrialEnergy.jl).
For a trace product use a single dot product of length $D$ equal to the
number of entries in one factor, incurring at most
$\gamma_{D+2}pq+D\,\mathrm{TINY}$ in center rounding.
Addition costs the sum of the radii plus
$\gamma_1(p+q)+D\,\mathrm{TINY}$. Here
$\gamma_j=ju_*/(1-ju_*)$, $u_*=2^{-53}$ and
$\mathrm{TINY}=2^{-1021}$. These bounds allow any summation order
and fused multiply-add with binary64 rounding to nearest and gradual
underflow. Final Fourier sums, cosine values and divisions use intervals.

## 8. Triplet counting in the spatial direction

Here is a Trotter approximation in which the first subleading **absolute**
transfer eigenvalue also has multiplicity at least three. This gives the
factor three on spatial moves in Section 4. We need the property at finite
Trotter number only. We never infer a transfer multiplicity from numerical
eigenvalues or exchange limits in length and time.

### Rotating the strand network

Fix even $n$ and write $b$ for the number of time slices. Use the two
spin-$1/2$ strands of Section 6, called left and right at each site.
Let $\Pi$ project onto the symmetric pair at each site. In a layer, couple
the right strand of each site to the left strand of the next. All $n$
strand bonds are disjoint. Write $V$ for the sum of their spin-$1/2$
Heisenberg interactions. Each strand spin compresses to half the physical
spin by symmetry, so on the physical space $\Pi V\Pi=H_n/4$.
Consequently

```math
Z_n(t)=\lim_{b\to\infty}
\mathrm{Tr}\left[(\Pi e^{-4tV/b})^b\right].
```

Indeed insert $\Pi$ on the right of each exponential as well by cyclicity
and idempotence. The compressed factor is $I-tH_n/b+O(b^{-2})$ in fixed
finite dimension. The trace on the complement vanishes.

After the sign of Section 6, a strand bond gate is
$e^{-t/b}(I+cJ)$, where $c=(e^{4t/b}-1)/2>0$ and
$J=(|01\rangle+|10\rangle)(\langle01|+\langle10|)$.
The on-site symmetrizer is $(I+R)/2$ for the two-bit swap $R$.
In one slice denote the before and after bits on the right strand of one
site by $u,x$ and those on the left strand of the next site by $v,y$.
For propagation to the right, index the input of the bond by $(1-x,u)$
and the output by $(y,1-v)$. Its matrix, apart from the scalar, becomes

```math
K_0=J+cI .
```

In fact the two equalities $x=u,y=v$ require a mixed pair of bits at
both ends. The other term requires $x+y=u+v=1$, which identifies input
and output. The site between two such bonds acts across time. Now
$y,x$ are the left and right **after** bits on that site and $v,u$ the
left and right **before** bits of the next slice. Its horizontal input
is $(y,1-v)$ and output $(1-x,u)$. The equalities $y=v,x=u$ again give
$J$, and $y=u,x=v$ give the swap. Thus its matrix is

```math
W_0=(J+R)/2=(I+J)R/2 .
```

Let $K$ be the product of $K_0$ on the $b$ disjoint pairs of bits
within slices, and $W$ the product of $W_0$ on the other matching,
pairing each after bit with the before bit of the next slice, cyclically.
Both are real symmetric, and $K$ is positive definite. Horizontal
contraction gives

```math
\mathrm{Tr}\left[(\Pi e^{-4tV/b})^b\right]
=e^{-nt}\mathrm{Tr}[(KW)^n]
=e^{-nt}\mathrm{Tr}[T^n],\qquad T=K^{1/2} W K^{1/2}.
```

The second equality is similarity. $W$ need not be positive semidefinite.
For even lengths we can use $T^2$ and the exponent $n/2$.

### Spin symmetry, positivity and stability

The $2b$ bits conserve occupation. The positive square root of each
$K_0$ is $\sqrt c\,I+(\sqrt{c+2}-\sqrt c)J/2$ since $J^2=2J$.
Thus $T$ has nonnegative entries and positive diagonal. Within any
occupation sector its graph is connected, since either matching can swap
unequal bits with the other factors staying diagonal. This applies also
to $T^2$. The symbol of $T$ is stable by Section 6. Indeed, positive
combinations $aI+dJ$ with $a,d>0$ are its stable heat gates, and
$W_0$ additionally permutes inputs. Tensor products multiply symbols on
disjoint variables and composition preserves stability.

To recover spin symmetry, conjugate by $D$, the sign of the occupation
of alternate bits around the time circle. On either matching $J$ becomes
twice the singlet projector. The simultaneous swap of all pairs of the
second matching picks up $(-1)^p$ on total occupation $p$, since it
exchanges the two sublattices. Hence $DTD=(-1)^p U$, where $U$ commutes
with global spin rotations. Its factors involve only singlet projectors,
identities and ordinary swaps. As $U$ conserves occupation, $DT^2D=U^2$
commutes with these rotations too.

### Multiplicity

Apply the neighboring-subset argument of Section 6 to $D_r=(T^2)^r$
for positive integers $r$. These matrices are positive semidefinite,
entrywise nonnegative and have stable symbols. Perron-Frobenius in
occupation $b$ and overlap with a signed product of singlets show that
the top eigenvalue of $T^2$ is simple, just as in Section 6.
Write $\lambda_m$ for the largest eigenvalue of $T^2$ at occupation
$b+m$, and $\lambda_{0,2}$ for the second at occupation $b$.
The same nonzero minor of the top two sector-zero vectors gives, for some
constant $c_*>0$ independent of $r$,

```math
c_*(\lambda_0\lambda_{0,2})^r
\le 2\left(\lambda_0\sqrt{\lambda_1\lambda_{-1}}\right)^r .
```

Taking roots of order $r$ gives $\lambda_{0,2}\le\lambda_1$ by spin symmetry.
Conversely an eigenvector at $\lambda_1$ in sector one belongs to a
multiplet containing a sector-zero state orthogonal to the ground
singlet. Thus equality holds. Since every multiplet contains a
sector-zero state, the second eigenvalue overall occurs at least three
times. The spatial inequality now follows by applying Section 3 to the
finite power sums of $T^2$ and passing to the limit at fixed lengths.
