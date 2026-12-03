# The Exact Equality Locus of the Principal and Optimal Complex Arithmetic-Geometric Means (MathOverflow 386363)

This repository provides a complete, self-contained Lean 4 resolution of [MathOverflow question 386363](https://mathoverflow.net/questions/386363) (posed by Wane on March 13, 2021; companion [Math Stack Exchange question 4057289](https://math.stackexchange.com/questions/4057289)), together with the companion 12-page AMS paper in [`paper/mathoverflow_386363.pdf`](paper/mathoverflow_386363.pdf) ([LaTeX source](paper/mathoverflow_386363.tex)).

## Mathematical summary

On the nondegenerate complex domain $\mathcal{D} = \{(a, b) \in \mathbb{C}^2 : a \ne 0,\, b \ne 0,\, a \ne b,\, a \ne -b\}$, the *principal* arithmetic-geometric mean $\mathrm{AGP}(a, b)$ iterates $(a_n, b_n) \mapsto \bigl((a_n + b_n)/2,\, (a_n b_n)^{1/2}\bigr)$ using the principal square root in $H_+ = \{z \in \mathbb{C} : \mathrm{Re}\, z > 0 \text{ or } (\mathrm{Re}\, z = 0 \text{ and } \mathrm{Im}\, z > 0)\}$, while the *optimal* arithmetic-geometric mean $\mathrm{AGO}(a, b)$ of Gauss and Cox selects at each step $n \ge 1$ the square root $b_n^{\mathrm{O}}$ satisfying $|a_n^{\mathrm{O}} - b_n^{\mathrm{O}}| < |a_n^{\mathrm{O}} + b_n^{\mathrm{O}}|$, or equality together with $\mathrm{Im}(b_n^{\mathrm{O}} / a_n^{\mathrm{O}}) > 0$. Question 386363 asks for the exact subset of $\mathcal{D}$ where $\mathrm{AGP}(a, b) = \mathrm{AGO}(a, b)$.

Over only two Mathlib imports (`Mathlib.Analysis.SpecialFunctions.Pow.Complex` and `Mathlib.MeasureTheory.Measure.Lebesgue.Basic`) and without elliptic modular functions or theta-function uniformization, we prove:

1. **Universal goodness, convergence, and monotone-cone dominance** (`good_agm_converges`, `ago_isGood_and_converges`, `agp_isGood_and_converges`, `ago_mul_left`, `agp_and_ago_symm`, `ago_modulus_dominance`, `good_limit_eq_ago_iff`, `agp_eq_ago_iff_forall_step`): Both $\mathrm{AGO}$ and $\mathrm{AGP}$ are good in Cox's sense and converge to nonzero limits on all of $\mathcal{D}$ (via the superlinear recurrence $M_{n+1} \ge 2\sqrt{M_n}$ on orbits with $\mathrm{Re}\, a_n^{\mathrm{P}} < 0$), and a positively $1$-homogeneous monotone cone operator gives $|L| \le |\mathrm{AGO}(a, b)|$ and $\mathrm{AGP}(a, b) = \mathrm{AGO}(a, b) \iff \forall n \ge 1,\, b_n^{\mathrm{O}}(a, b) \in H_+$.
2. **Finite first-crossing and exact two-index characterization** (`firstCrossing_nonempty`, `phase_extrema_at_one_and_firstCrossing_succ`, `mathoverflow_386363`, `agp_eq_ago_iff_two_step`, `agp_eq_ago_of_both_inPrincipalHalfPlane`): Letting $m(a, b) = \inf\{k \ge 1 : |a_k^{\mathrm{O}}| \le |b_k^{\mathrm{O}}|\}$ (with $\inf \emptyset = 0$ when $b_1^{\mathrm{O}}/a_1^{\mathrm{O}} \in (0, 1)$), Cayley-transform slope doubling proves $m(a, b) < \infty$ whenever $\mathrm{Im}(b_1^{\mathrm{O}}/a_1^{\mathrm{O}}) \ne 0$, the cumulative geometric-mean phases attain both global extrema at $1$ and $m(a, b) + 1$ with span strictly less than $\pi / 2$, and $\mathrm{AGP}(a, b) = \mathrm{AGO}(a, b) \iff b_1^{\mathrm{O}} \in H_+ \wedge b_{m(a, b) + 1}^{\mathrm{O}} \in H_+$ (collapsing to $b_1^{\mathrm{O}}, b_2^{\mathrm{O}} \in H_+$ whenever $|a + b| \le 2\sqrt{|a||b|}$).
3. **Unbounded-depth strata, circle-orbit measure, slice geometry, and Fungrim convention** (`exists_open_stratum_every_step`, `circle_orbit_measure_eq`, `circle_orbit_measure_sharp_bounds`, `slice_one_of_re_ge_neg_one`, `slice_one_closed_unit_disk_sharp`, `slice_one_hyperbola_iff`, `slice_one_corner_and_departure`, `slice_one_no_sector`, `wane_examples`, `fungrim_agp_eq_ago_iff`): For every $K \ge 0$ there is a nonempty open set in $\mathcal{D}$ where $b_1^{\mathrm{O}}, \dots, b_K^{\mathrm{O}}, \mathrm{AGO} \in H_+$ yet $b_{K+1}^{\mathrm{O}} \notin H_+$; every circle orbit $\{(e^{i\theta} a, e^{i\theta} b)\}$ has equality measure $\pi - |\beta_1 - \beta_{m+1}| \in (\pi/2, \pi]$ (both endpoints sharp); on $\mathcal{S}_1 = \{b \notin \{0, 1, -1\} : \mathrm{AGP}(1, b) = \mathrm{AGO}(1, b)\}$, $\{\mathrm{Re}\, b \ge -1\} \subseteq \mathcal{S}_1$, the boundary on $-3 \le \mathrm{Re}\, b < -1$ is the exact hyperbola $y^2 = (x + 1)(3x + 1)$ ending at $-3 \pm 4i$ with strict $m = 2$ departure at $-4 + 6i$ and no sector around $\mathbb{R}_{<0}$; all three examples from Question 386363 hold; and Fungrim entry `a2b0f9` obeys the parallel two-index criterion.

## Repository layout

- `Mathoverflow386363.lean` (5,427 lines): Complete, self-contained formalization (namespace `Mathoverflow386363`, 152 declarations: 21 public definitions, 23 public theorems, 108 private lemmas and definitions) over two Mathlib imports, with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (357 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all 23 exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_386363.tex`, `paper/mathoverflow_386363.pdf`: Self-contained 12-page AMS mathematical paper aligned declaration-by-declaration with `Mathoverflow386363.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib build configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
