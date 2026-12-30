# Certified Spectral Gaps of Quantum Spin Chains

[![Check certificates](https://github.com/LionSR/CertifiedGaps/actions/workflows/certificates.yml/badge.svg)](https://github.com/LionSR/CertifiedGaps/actions/workflows/certificates.yml)
[![Kernel re-check](https://github.com/LionSR/CertifiedGaps/actions/workflows/kernel-check.yml/badge.svg)](https://github.com/LionSR/CertifiedGaps/actions/workflows/kernel-check.yml)
[![Compile blueprint](https://github.com/LionSR/CertifiedGaps/actions/workflows/blueprint.yml/badge.svg)](https://github.com/LionSR/CertifiedGaps/actions/workflows/blueprint.yml)

[Website](https://sirui-lu.com/CertifiedGaps/) ·
[Leaderboard](https://sirui-lu.com/CertifiedGaps/leaderboard.html) ·
[Interactive explainer](https://sirui-lu.com/CertifiedGaps/explainer/) ([open chains](https://sirui-lu.com/CertifiedGaps/explainer/open.html)) ·
[Lean blueprint](https://sirui-lu.com/CertifiedGaps/blueprint/) ([PDF](https://sirui-lu.com/CertifiedGaps/blueprint.pdf)) ·
[Lean API docs](https://sirui-lu.com/CertifiedGaps/docs/) ·
[Contributing](CONTRIBUTING.md)

This repository proves lower bounds on the spectral gap $\Delta_L = E_1(L) - E_0(L)$ of quantum
spin chains. A computer certifies a finite seed calculation in Julia, and Lean 4 proves the
doubling step to all larger even lengths.

The method, the **spacetime bootstrap**, generalizes the two-purity doubling argument from OpenAI's
October 2026 spin-1 Haldane gap preprints
([result 268](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/CONTENTS.md?plain=1#L6747) of the OpenAI Math Release) for
[periodic rings](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026)
and
[open chains](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-boundary-field-gap-for-the-spin-one-Heisenberg-chain-September-24-2026).
See the [website](https://sirui-lu.com/CertifiedGaps/) and
[interactive explainer](https://sirui-lu.com/CertifiedGaps/explainer/) for an overview.

## Paper

**Bridging Gaps with Tensor Networks: From the Haldane Gap and Beyond**, Sirui Lu (2026).
[arXiv:2611.11049](https://arxiv.org/abs/2611.11049) ·
[PDF](paper/certified-gap.pdf) · [LaTeX source](paper/certified-gap.tex) ·
[PDF on the website](https://sirui-lu.com/CertifiedGaps/notes/certified-gap.pdf).
[`paper/README.md`](paper/README.md) has the build command and the earlier companion notes.

### Talk to this paper

The repository follows the
[Agentic Publication Protocol](https://github.com/LionSR/AgenticPublicationProtocol). Clone it and
open it in an AI coding agent that reads [`AGENTS.md`](AGENTS.md); in Claude Code,
`/load-paper https://github.com/LionSR/CertifiedGaps`.

## Models

All values are rounded down. The [leaderboard](https://sirui-lu.com/CertifiedGaps/leaderboard.html)
and each model's `README.md` list every parameter point, seed, and Lean 4 theorem.

In the dimerized chains, $\delta$ is the bond alternation: the couplings alternate between
$1 + \delta$ and $1 - \delta$. Lengths count two-site cells. The cell is the strong pair, except in the
spin-1 dimerized Heisenberg and XXZ chains, where it is the weak pair.

| Model | Points | Largest certified gap | Lengths | Directory |
|---|---:|---|---|---|
| Spin-1 Heisenberg chain | 5 | $0.256$ | even $L \ge 2$ | [`code/models/spin1_pressure`](code/models/spin1_pressure/), [`code/models/blbq_lifted_seed`](code/models/blbq_lifted_seed/), [`code/models/spin1`](code/models/spin1/) |
| Spin-1 Heisenberg open chain | 1 | $0.0058$, at $h = 3/5$ | odd $n \ge 1921$ | [`code/lean/.../OpenChain.lean`](code/lean/CertifiedGaps/Heisenberg/OpenChain.lean) |
| Transverse- and longitudinal-field Ising chain | 36 | $4.5202$, at $g = 3/4, h = 1$ | even $L \ge 6$ | [`code/models/tfim_longitudinal`](code/models/tfim_longitudinal/) |
| Transverse-field Ising chain (free fermions, $h = 0$) | 3 | $1.9189$, at $g = 2$ | even $L \ge 128$ (at $g = 2$) | [`code/models/tfim_free_fermions`](code/models/tfim_free_fermions/) |
| XY chain in a field ($J_x J_y < 0$, free fermions) | 3 | $1.8649$, at $J_x = -1, J_y = 1, h = 1$ | even $L \ge 128$ | [`code/models/xy_field`](code/models/xy_field/) |
| Cluster chain in a transverse field (free fermions) | 1 | $0.9515$, at $g = 1/2$ | even $L \ge 128$ cells | [`code/models/cluster_chain`](code/models/cluster_chain/) |
| Spin-½ Heisenberg chain in a staggered field | 6 | $1.3021$, at $h = 1$ | even $L \ge 8$ | [`code/models/heisenberg_staggered_field`](code/models/heisenberg_staggered_field/) |
| Spin-½ dimerized Heisenberg chain | 6 | $0.6572$, at $\delta = 1/2$ | even $L \ge 4$ ($0.1802$ at $\delta = 1/10$ for $L \ge 20$, $0.0789$ at $\delta = 1/20$ for $L \ge 40$) | [`code/models/dimerized_heisenberg`](code/models/dimerized_heisenberg/), [`code/models/dimerized_lifted_seed`](code/models/dimerized_lifted_seed/) |
| Spin-1 dimerized Heisenberg chain | 3 | $0.7474$, at $\delta = 9/10$ | even $L \ge 2$ | [`code/models/spin1_dimerized`](code/models/spin1_dimerized/) |
| Dimerized $\mathrm{SU}(3)$ (purely biquadratic spin-1) chain | 7 | $2.4196$, at $\delta = 9/10$ | even $L \ge 2$ | [`code/models/su3_dimerized`](code/models/su3_dimerized/) |
| Spin-1 Heisenberg chain with single-ion anisotropy | 4 | $0.8994$, at $D = 4$ | even $L \ge 6$ | [`code/models/spin1_largeD`](code/models/spin1_largeD/) |
| Spin-1 XXZ chain with single-ion anisotropy | 16 | $2.2455$, at $\Delta = 3, D = 7$ | even $L \ge 6$ | [`code/models/spin1_xxz_largeD`](code/models/spin1_xxz_largeD/) |
| Two-leg spin-½ Heisenberg ladder | 10 | $1.4601$, at $J_\perp = 4$ | even $L \ge 4$ (at $J_\perp = 1$: $0.2066$ for $L \ge 24$, $0.2437$ for $L \ge 48$) | [`code/models/heisenberg_ladder`](code/models/heisenberg_ladder/), [`code/models/heisenberg_ladder_lifted_seed`](code/models/heisenberg_ladder_lifted_seed/) |
| Spin-1 bilinear–biquadratic chain | 4 | $0.1032$, at $\theta = -1/20$ | even $L \ge 2$ | [`code/models/blbq_all_even`](code/models/blbq_all_even/), [`code/models/blbq_lifted_seed`](code/models/blbq_lifted_seed/) |
| Two-leg spin-1 Heisenberg ladder | 5 | $5.0624$, at $J_\perp = 16$ | even $L \ge 4$ | [`code/models/spin1_ladder`](code/models/spin1_ladder/) |
| Two-leg transverse-field Ising ladder | 3 | $2.5466$, at $g = 4$ | even $L \ge 4$ | [`code/models/two_leg_tfim`](code/models/two_leg_tfim/) |
| Quantum Ashkin–Teller chain (incl. 4-state Potts) | 10 | $4.2599$, at $\lambda = 1, g = 3$ | even $L \ge 2$ | [`code/models/ashkin_teller`](code/models/ashkin_teller/) |
| 3-state quantum Potts chain | 6 | $5.9678$, at $g = 4$ | even $L \ge 2$ | [`code/models/potts3`](code/models/potts3/) |
| Spin-1 quantum Blume–Capel chain | 12 | $1.3127$, at $D = 3/2, g = 2$ | even $L \ge 4$ | [`code/models/blume_capel`](code/models/blume_capel/) |
| $\mathbb{Z}_6$ quantum clock chain | 6 | $4.4534$, at $g = 12$ | even $L \ge 2$ | [`code/models/clock6`](code/models/clock6/) |
| Spin-½ XXZ chain in a staggered field ($\Delta \ne 1$) | 8 | $1.8710$, at $\Delta = 3, h = 1/2$ | even $L \ge 4$ | [`code/models/xxz_staggered_field`](code/models/xxz_staggered_field/) |
| Two-leg spin-½ Heisenberg ladder in a staggered field | 12 | $2.1077$, at $J_\perp = 2, h = 3$ | even $L \ge 4$ rungs | [`code/models/heisenberg_ladder_staggered_field`](code/models/heisenberg_ladder_staggered_field/) |
| Two-leg 3-state quantum Potts ladder | 6 | $7.0409$, at $g = 8$ | even $L \ge 4$ rungs | [`code/models/two_leg_potts3`](code/models/two_leg_potts3/) |
| Spin-1 Heisenberg chain in a staggered field | 7 | $3.3314$, at $h = 4$ | even $L \ge 6$ | [`code/models/spin1_staggered_field`](code/models/spin1_staggered_field/) |
| Three-leg transverse-field Ising ladder | 6 | $6.1797$, at $g = 10$ | even $L \ge 4$ rungs | [`code/models/three_leg_tfim`](code/models/three_leg_tfim/) |
| Two-leg Ising ladder in transverse and longitudinal fields | 18 | $6.0674$, at $g = 1/2, h = 1$ | even $L \ge 4$ rungs | [`code/models/two_leg_tfim_longitudinal`](code/models/two_leg_tfim_longitudinal/) |
| Spin-1 bilinear–biquadratic chain with single-ion anisotropy | 16 | $3.2187$, at $\lambda = 2, D = 8$ | even $L \ge 6$ | [`code/models/blbq_largeD`](code/models/blbq_largeD/) |
| 5-state quantum Potts chain | 6 | $7.8710$, at $g = 4$ | even $L \ge 4$ | [`code/models/potts5`](code/models/potts5/) |
| Spin-1 XXZ chain in a staggered field | 19 | $3.7667$, at $\Delta = 3, h = 1$ | even $L \ge 6$ | [`code/models/spin1_xxz_staggered_field`](code/models/spin1_xxz_staggered_field/) |
| Spin-1 dimerized bilinear–biquadratic chain | 15 | $5.9878$, at $\lambda = 2, \delta = 9/10$ | even $L \ge 2$ cells | [`code/models/blbq_dimerized`](code/models/blbq_dimerized/) |
| Spin-1 dimerized XXZ chain | 12 | $0.7286$, at $\Delta = 3/2, \delta = 19/20$ | even $L \ge 2$ cells | [`code/models/spin1_dimerized_xxz`](code/models/spin1_dimerized_xxz/) |
| Frustrated two-leg spin-½ Heisenberg ladder | 16 | $2.2702$, at $J_\times = 1, J_\perp = 3$ | even $L \ge 4$ | [`code/models/frustrated_ladder`](code/models/frustrated_ladder/) |
| Spin-½ dimerized XXZ chain | 12 | $1.0727$, at $\Delta = 2, \delta = 4/5$ | even $L \ge 4$ cells | [`code/models/dimerized_xxz`](code/models/dimerized_xxz/) |
| 3-state Potts chain in transverse and longitudinal fields | 19 | $6.5336$, at $g = 1/2, h = 1$ | even $L \ge 4$ | [`code/models/potts3_longitudinal`](code/models/potts3_longitudinal/) |
| Two-leg spin-½ XXZ ladder | 16 | $2.0609$, at $\Delta = 3, J_\perp = 8$ | even $L \ge 4$ rungs | [`code/models/xxz_ladder`](code/models/xxz_ladder/) |
| Quantum XYZ chain in a magnetic field | 12 | $3.6711$, at $J_x = -1, J_y = 1/2, J_z = -1, h = 3/2$ | even $L \ge 8$ | [`code/models/xyz_field`](code/models/xyz_field/) |
| Two-leg spin-½ XYZ ladder | 15 | $1.4912$, at $J_z = 0, J_\perp = 4$ | even $L \ge 4$ | [`code/models/xyz_ladder`](code/models/xyz_ladder/) |
| Spin-½ dimerized Heisenberg chain in a staggered field | 12 | $0.8697$, at $\delta = 1/2, h = 1/2$ | even $L \ge 4$ | [`code/models/dimerized_heisenberg_staggered`](code/models/dimerized_heisenberg_staggered/) |
| Frustrated two-leg transverse-field Ising ladder | 18 | $2.7420$, at $J_\times = -1, g = 5$ | even $L \ge 4$ rungs | [`code/models/frustrated_two_leg_tfim`](code/models/frustrated_two_leg_tfim/) |
| Frustrated two-leg spin-½ XXZ ladder | 25 | $1.9839$, at $J_\times = 1, \Delta = 2, J_\perp = 5/2$ | even $L \ge 4$ rungs | [`code/models/frustrated_xxz_ladder`](code/models/frustrated_xxz_ladder/) |
| Spin-½ XYZ chain in a staggered field | 12 | $1.7348$, at $J_x = 1, J_y = 1/2, J_z = 3, h = 1/2$ | even $L \ge 6$ | [`code/models/xyz_staggered_field`](code/models/xyz_staggered_field/) |
| Kondo necklace (spin-½ chain with a local moment on every site) | 15 | $1.9519$, at $D = 0, J = 4$ | even $L \ge 4$ cells ($L \ge 8$ at weak coupling) | [`code/models/kondo_necklace`](code/models/kondo_necklace/) |

The following genuinely two-dimensional result uses verified Julia seed arithmetic and the
three-direction theorem in the [2+1 dimensional note](paper/thermal-mpo-gap-2plus1d.tex).
Its spatial-transfer proof is supplied in the model's `METHOD.md`; it is not yet formalized
in Lean and is not included in the Lean leaderboard.

| Model | Points | Largest certified gap | Sizes | Directory |
|---|---:|---|---|---|
| Square-lattice transverse-field Ising | 5 ($g/J=15,16,18,20,24$) | $8.14192J$, at $g/J=24$ | every even square side $L\ge4$ | [`code/models/square_tfim`](code/models/square_tfim/) |

The [spin-2 Heisenberg chain](code/models/spin2/#result) has a conditional Lean bound
of $E_1(L)-E_0(L)>1/100$ for even $L\ge512$. The numerical and spectral hypotheses remain open.
Other pilot studies without a gap certificate include the
[bilinear–biquadratic chain with complete spectra](code/models/blbq_haldane/) and
[honeycomb AKLT](code/models/aklt/). The
[short-ring reduction of the spin-1 trace table](code/models/spin1_short_table/) proves in
Lean that the table behind the conditional spin-1 gap for even $L\ge60$ follows from traces at
$\beta'=3$ on rings of at most eight sites and 51 eigenvalue window counts; both inputs are
certified in interval arithmetic and remain hypotheses in Lean.
The
[window reduction of the spin-1 seed](code/models/spin1_level_seed/) proves in Lean that the seed
inequalities of the spin-1 record at $L\ge56$ follow from 27 traces of rings of at most eight
sites, 3010 eigenvalue window counts on rings of at most 14 sites, and one trial energy at 112
sites; these inputs are certified in interval arithmetic and remain hypotheses in Lean.

## Layout

The folders follow the
[Agentic Publication Protocol](https://github.com/LionSR/AgenticPublicationProtocol/blob/main/PROTOCOL.md)
(v1.1.0) layout. [`AGENTS.md`](AGENTS.md) holds the APP frontmatter and paper-agent instructions,
[`code/figure-reproduction/README.md`](code/figure-reproduction/README.md) maps every table and
diagram in the paper to its verification commands, and release `v1.0.1` includes the validation
report ([`supplementary/validation-report.md`](supplementary/validation-report.md)), paper-agent
smoke test ([`supplementary/paper-agent-test.md`](supplementary/paper-agent-test.md)), and an
`APP_PUBLICATION.json` GitHub Release asset.

| Directory | Content |
|---|---|
| [`paper/`](paper/) | Main diagrammatic Haldane-gap note, companion notes, and PDFs |
| [`code/`](code/) | Julia package, model generators/checkers, Lean proofs, leaderboard, and tools |
| [`data/`](data/) | Stored certificates, witnesses, numerical summaries, and external-data instructions |
| [`environment/`](environment/) | Setup commands and canonical dependency specifications |
| [`supplementary/`](supplementary/) | Interactive visual explainer and narrated-film instructions |
| [`blueprint/`](blueprint/), [`home_page/`](home_page/) | Lean blueprint and Jekyll website |

The paper is [`paper/certified-gap.pdf`](paper/certified-gap.pdf); the earlier full-length note is
[*A Diagrammatic Proof of the Haldane Gap via Spacetime Tensor Networks*](paper/thermal-mpo-gap-note.pdf).
The root Lake files, `blueprint/`, and `home_page/` remain where the Lean documentation build
expects them. Each model's `results/` is a relative symlink to its canonical data directory;
certificate bytes and model-local source hashes are preserved.

See [`CONTRIBUTING.md`](CONTRIBUTING.md) to submit a record and [`AGENTS.md`](AGENTS.md) for the
certificate specification.

## Reproduce

Requirements: Julia 1.12 and `elan` (Lean 4). See
[`environment/README.md`](environment/README.md) for setup and dependency locations.

```sh
# Julia core tests
julia --project=code/julia -e 'using Pkg; Pkg.instantiate(); Pkg.test()'

# Check a model certificate (add --full to recompute spectra)
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/heisenberg_ladder/check.jl

# Check the spin-1 certificate
julia code/tools/fetch_upstream.jl
julia --project=code/models/spin1 -e 'using Pkg; Pkg.instantiate()'
julia --project=code/models/spin1 code/models/spin1/check.jl

# Build Lean 4 proofs and validate the leaderboard
lake exe cache get && lake build
lake exe leaderboard_audit home_page/_data/lean_records.json
julia --project=code/tools/leaderboard -e 'using Pkg; Pkg.instantiate()'
julia --project=code/tools/leaderboard code/tools/leaderboard/check_records.jl \
  --lean-records home_page/_data/lean_records.json
```

## Citation

```bibtex
@article{Lu2026BridgingGaps,
  title         = {Bridging Gaps with Tensor Networks: From the {Haldane} Gap and Beyond},
  author        = {Lu, Sirui},
  year          = {2026},
  eprint        = {2611.11049},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph},
  note          = {Companion repository: \url{https://github.com/LionSR/CertifiedGaps}}
}
```

## License

Code and data: MIT (see [`LICENSE`](LICENSE)). Manuscript, blueprint, and notes: CC BY 4.0, with third-party notices in [`LICENSE-CONTENT.md`](LICENSE-CONTENT.md).
