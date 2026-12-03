module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace Mathoverflow386363

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate

/-- Nondegeneracy domain `D = {(a, b) ∈ ℂ² : a ≠ 0, b ≠ 0, a ≠ b, a ≠ -b}` of the complex AGM. -/
def IsValidPair (a b : ℂ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b

/-- Strict principal square-root half-plane `H_+ = {z ∈ ℂ : Re z > 0 ∨ (Re z = 0 ∧ Im z > 0)}`,
consisting of all nonzero complex numbers with `arg z ∈ (-π / 2, π / 2]`. -/
def inPrincipalHalfPlane (z : ℂ) : Prop :=
  0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)

/-- Principal complex square root `z ^ (1 / 2)`, mapping `0` to `0` and `ℂ \ {0}` into `H_+`. -/
noncomputable def principalSqrt (z : ℂ) : ℂ :=
  z ^ ((1 : ℂ) / 2)

/-- Cox's right-choice predicate for a complex AGM pair `(a, b)`, with strict imaginary-ratio
tie-breaking `Im(b / a) > 0` on the equidistant locus `‖a - b‖ = ‖a + b‖`. -/
def IsRightChoice (a b : ℂ) : Prop :=
  ‖a - b‖ < ‖a + b‖ ∨ (‖a - b‖ = ‖a + b‖ ∧ 0 < (b / a).im)

/-- Optimal square root of `prod` relative to arithmetic mean `a`, selecting the sign satisfying
`IsRightChoice a w`. -/
noncomputable def optimalSqrt (a prod : ℂ) : ℂ :=
  open scoped Classical in
  let w := principalSqrt prod
  if IsRightChoice a w then w else -w

/-- One step `(a, b) ↦ ((a + b) / 2, principalSqrt (a * b))` of the principal complex AGM. -/
noncomputable def agpStep (p : ℂ × ℂ) : ℂ × ℂ :=
  ((p.1 + p.2) / 2, principalSqrt (p.1 * p.2))

/-- The `n`-th iterate `(a_n^P, b_n^P)` of the principal AGM starting from `(a, b)`. -/
noncomputable def agpSeq (a b : ℂ) (n : ℕ) : ℂ × ℂ :=
  agpStep^[n] (a, b)

/-- One step `(a, b) ↦ (a', optimalSqrt a' (a * b))` (`a' = (a + b) / 2`) of the optimal AGM. -/
noncomputable def agoStep (p : ℂ × ℂ) : ℂ × ℂ :=
  let a' := (p.1 + p.2) / 2
  (a', optimalSqrt a' (p.1 * p.2))

/-- The `n`-th iterate `(a_n^O, b_n^O)` of the optimal AGM starting from `(a, b)`. -/
noncomputable def agoSeq (a b : ℂ) (n : ℕ) : ℂ × ℂ :=
  agoStep^[n] (a, b)

/-- A complex AGM sequence starting from `(a, b)`: any sequence `(a_n, b_n)` with `(a_0, b_0) =
(a, b)`, `a_{n+1} = (a_n + b_n) / 2`, and `b_{n+1}^2 = a_n * b_n` for all `n`. -/
def IsAGMSeq (a b : ℂ) (seq : ℕ → ℂ × ℂ) : Prop :=
  seq 0 = (a, b) ∧
    ∀ n : ℕ, (seq (n + 1)).1 = ((seq n).1 + (seq n).2) / 2 ∧
      (seq (n + 1)).2 ^ 2 = (seq n).1 * (seq n).2

/-- Cox's notion of a good AGM sequence: an AGM sequence making the right choice for all but
finitely many indices `n ≥ 1`. -/
def IsGoodAGMSeq (a b : ℂ) (seq : ℕ → ℂ × ℂ) : Prop :=
  IsAGMSeq a b seq ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → IsRightChoice (seq n).1 (seq n).2

/-- Convergence of both components of an AGM sequence `seq` to a common limit `L ∈ ℂ`. -/
def HasAGM (seq : ℕ → ℂ × ℂ) (L : ℂ) : Prop :=
  Tendsto (fun n => (seq n).1) atTop (𝓝 L) ∧ Tendsto (fun n => (seq n).2) atTop (𝓝 L)

/-- The principal arithmetic-geometric mean `AGP(a, b) = lim_{n → ∞} a_n^P`. -/
noncomputable def agp (a b : ℂ) : ℂ :=
  limUnder atTop (fun n => (agpSeq a b n).1)

/-- The optimal arithmetic-geometric mean `AGO(a, b) = lim_{n → ∞} a_n^O`. -/
noncomputable def ago (a b : ℂ) : ℂ :=
  limUnder atTop (fun n => (agoSeq a b n).1)

/-- The first-crossing index `m(a, b) = sInf {k ≥ 1 : ‖a_k^O‖ ≤ ‖b_k^O‖}`. For every `(a, b) ∈ D`
with nonreal initial ratio `b_1^O / a_1^O`, this set is nonempty so `m(a, b) ≥ 1`; when
`b_1^O / a_1^O ∈ (0, 1)` the set is empty and `Nat.sInf ∅ = 0` yields `m(a, b) + 1 = 1`. -/
noncomputable def firstCrossing (a b : ℂ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ‖(agoSeq a b k).1‖ ≤ ‖(agoSeq a b k).2‖}

/-- Continuous cumulative arithmetic-mean phase `α_k(a, b)` relative to `arg a_1^O`, defined for
`k ≥ 1` with `α_1 = 0` and `α_{k+1} = α_k + arg (1 + b_k^O / a_k^O)`. -/
noncomputable def agoRelArgA (a b : ℂ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    agoRelArgA a b (k + 1) + (1 + (agoSeq a b (k + 1)).2 / (agoSeq a b (k + 1)).1).arg

/-- Continuous cumulative geometric-mean phase `β_k(a, b) = α_k(a, b) + arg (b_k^O / a_k^O)`
relative to `arg a_1^O` (for `k ≥ 1`), satisfying `b_k^O = ‖b_k^O‖ exp(i (arg a_1^O + β_k))`. -/
noncomputable def agoRelArgB (a b : ℂ) (k : ℕ) : ℝ :=
  agoRelArgA a b k + ((agoSeq a b k).2 / (agoSeq a b k).1).arg

/-- One step of Fungrim entry `a2b0f9`'s optimal AGM iteration, which keeps `y = principalSqrt
(a * b)` whenever `y = 0` or `0 ≤ Re (a' / y)` and negates `y` otherwise. -/
noncomputable def fungrimStep (p : ℂ × ℂ) : ℂ × ℂ :=
  open scoped Classical in
  let x := (p.1 + p.2) / 2
  let y := principalSqrt (p.1 * p.2)
  (x, if y = 0 ∨ 0 ≤ (x / y).re then y else -y)

/-- The `n`-th iterate of Fungrim entry `a2b0f9`'s optimal AGM starting from `(a, b)`. -/
noncomputable def fungrimSeq (a b : ℂ) (n : ℕ) : ℂ × ℂ :=
  fungrimStep^[n] (a, b)

/-- The limit of Fungrim entry `a2b0f9`'s optimal AGM iteration starting from `(a, b)`. -/
noncomputable def fungrimAgo (a b : ℂ) : ℂ :=
  limUnder atTop (fun n => (fungrimSeq a b n).1)

/-- First-crossing index `sInf {k ≥ 1 : ‖a_k^FG‖ ≤ ‖b_k^FG‖}` for Fungrim's optimal AGM. -/
noncomputable def fungrimFirstCrossing (a b : ℂ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ‖(fungrimSeq a b k).1‖ ≤ ‖(fungrimSeq a b k).2‖}

/-- Every good AGM sequence starting from `(a, b) ∈ D` stays in `D` at every step and converges
to a unique nonzero complex limit `L ≠ 0`. -/
theorem good_agm_converges {a b : ℂ} (hv : IsValidPair a b) {seq : ℕ → ℂ × ℂ}
    (hg : IsGoodAGMSeq a b seq) :
    (∀ n : ℕ, IsValidPair (seq n).1 (seq n).2) ∧ ∃ L : ℂ, L ≠ 0 ∧ HasAGM seq L := by
  sorry

/-- For every `(a, b) ∈ D`, the optimal AGM iteration `agoSeq a b` is good (making the right
choice at every step `n ≥ 1`) and converges to `ago a b ≠ 0`. -/
theorem ago_isGood_and_converges {a b : ℂ} (hv : IsValidPair a b) :
    IsGoodAGMSeq a b (agoSeq a b) ∧ ago a b ≠ 0 ∧ HasAGM (agoSeq a b) (ago a b) := by
  sorry

/-- For every `(a, b) ∈ D`, the principal AGM iteration `agpSeq a b` is a good AGM sequence and
converges to `agp a b ≠ 0`. -/
theorem agp_isGood_and_converges {a b : ℂ} (hv : IsValidPair a b) :
    IsGoodAGMSeq a b (agpSeq a b) ∧ agp a b ≠ 0 ∧ HasAGM (agpSeq a b) (agp a b) := by
  sorry

/-- Full complex homogeneity of the optimal AGM: `ago (c * a) (c * b) = c * ago a b` for every
`c ∈ ℂ \ {0}` and `(a, b) ∈ D`. -/
theorem ago_mul_left {c a b : ℂ} (hc : c ≠ 0) (hv : IsValidPair a b) :
    ago (c * a) (c * b) = c * ago a b := by
  sorry

/-- Symmetry of both the principal AGM and the optimal AGM on `ℂ²`. -/
theorem agp_and_ago_symm (a b : ℂ) : agp a b = agp b a ∧ ago a b = ago b a := by
  sorry

/-- Strict modulus dominance of the optimal AGM on `D`: for every good AGM sequence `seq` starting
from `(a, b) ∈ D` with limit `L`, we have `‖L‖ ≤ ‖ago a b‖`, with equality if and only if either
`seq n = agoSeq a b n` for all `n`, or `(seq 1).2 = -(agoSeq a b 1).2` on the equidistant tie locus
`‖(agoSeq a b 1).1 - (agoSeq a b 1).2‖ = ‖(agoSeq a b 1).1 + (agoSeq a b 1).2‖` and `seq` makes
the right choice at every step `n ≥ 2` (in which case `L ≠ ago a b`). -/
theorem ago_modulus_dominance {a b L : ℂ} (hv : IsValidPair a b) {seq : ℕ → ℂ × ℂ}
    (hg : IsGoodAGMSeq a b seq) (hL : HasAGM seq L) :
    ‖L‖ ≤ ‖ago a b‖ ∧
      (‖L‖ = ‖ago a b‖ → (∀ n : ℕ, seq n = agoSeq a b n) ∨ L ≠ ago a b) := by
  sorry

/-- Sign-history injectivity at the optimal AGM: a good AGM sequence starting from `(a, b) ∈ D`
converges to `ago a b` if and only if it agrees with `agoSeq a b` at every step. -/
theorem good_limit_eq_ago_iff {a b L : ℂ} (hv : IsValidPair a b) {seq : ℕ → ℂ × ℂ}
    (hg : IsGoodAGMSeq a b seq) (hL : HasAGM seq L) :
    L = ago a b ↔ ∀ n : ℕ, seq n = agoSeq a b n := by
  sorry

/-- All-step sign characterization of `agp a b = ago a b`: on `D`, the principal and optimal AGMs
coincide if and only if every geometric-mean iterate `(agoSeq a b n).2` (`n ≥ 1`) lies in `H_+`. -/
theorem agp_eq_ago_iff_forall_step {a b : ℂ} (hv : IsValidPair a b) :
    agp a b = ago a b ↔ ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2 := by
  sorry

/-- Universal finite first-crossing theorem: for every `(a, b) ∈ D` whose initial optimal ratio
`b_1^O / a_1^O` has nonzero imaginary part, there exists `k ≥ 1` with `‖a_k^O‖ ≤ ‖b_k^O‖`, so
`1 ≤ firstCrossing a b` and `‖(agoSeq a b m).1‖ ≤ ‖(agoSeq a b m).2‖` at `m = firstCrossing a b`. -/
theorem firstCrossing_nonempty {a b : ℂ} (hv : IsValidPair a b)
    (him : ((agoSeq a b 1).2 / (agoSeq a b 1).1).im ≠ 0) :
    {k : ℕ | 1 ≤ k ∧ ‖(agoSeq a b k).1‖ ≤ ‖(agoSeq a b k).2‖}.Nonempty ∧
      1 ≤ firstCrossing a b ∧
      ‖(agoSeq a b (firstCrossing a b)).1‖ ≤ ‖(agoSeq a b (firstCrossing a b)).2‖ ∧
      ∀ j : ℕ, 1 ≤ j → j < firstCrossing a b → ‖(agoSeq a b j).2‖ < ‖(agoSeq a b j).1‖ := by
  sorry

/-- Exact two-index phase extrema theorem: for every `(a, b) ∈ D` and `m = firstCrossing a b`,
every cumulative geometric-mean phase `β_k = agoRelArgB a b k` (`k ≥ 1`) lies in the closed
interval spanned by `β_1` and `β_{m + 1}`, whose length satisfies `|β_1 - β_{m + 1}| < π / 2`;
moreover `β_k` is strictly monotone on `1 ≤ k ≤ m + 1` whenever `Im (b_1^O / a_1^O) ≠ 0`. -/
theorem phase_extrema_at_one_and_firstCrossing_succ {a b : ℂ} (hv : IsValidPair a b) :
    let m := firstCrossing a b
    let β := agoRelArgB a b
    (∀ k : ℕ, 1 ≤ k → min (β 1) (β (m + 1)) ≤ β k ∧ β k ≤ max (β 1) (β (m + 1))) ∧
      |β 1 - β (m + 1)| < Real.pi / 2 ∧
      (0 < ((agoSeq a b 1).2 / (agoSeq a b 1).1).im →
        0 < β (m + 1) ∧ β (m + 1) < β 1 ∧ β 1 ≤ Real.pi / 2 ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ m → β (j + 1) < β j) ∧
        (∀ k : ℕ, m + 1 ≤ k → β (m + 1) ≤ β k ∧ β k ≤ β m)) ∧
      (((agoSeq a b 1).2 / (agoSeq a b 1).1).im < 0 →
        -(Real.pi / 2) < β 1 ∧ β 1 < β (m + 1) ∧ β (m + 1) < 0 ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ m → β j < β (j + 1)) ∧
        (∀ k : ℕ, m + 1 ≤ k → β m ≤ β k ∧ β k ≤ β (m + 1))) ∧
      (((agoSeq a b 1).2 / (agoSeq a b 1).1).im = 0 → ∀ k : ℕ, 1 ≤ k → β k = 0) := by
  sorry

/-- **Main Theorem (Exact Equality Locus of the Principal and Optimal Complex AGMs,
MathOverflow 386363).** For every `(a, b) ∈ ℂ²` with `a ≠ 0`, `b ≠ 0`, `a ≠ b`, and `a ≠ -b`,
both `agp a b` and `ago a b` exist as nonzero complex limits, and
`agp a b = ago a b ↔ inPrincipalHalfPlane (agoSeq a b 1).2 ∧
  inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2`. -/
theorem mathoverflow_386363 {a b : ℂ} (hv : IsValidPair a b) :
    agp a b = ago a b ↔
      inPrincipalHalfPlane (agoSeq a b 1).2 ∧
        inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2 := by
  sorry

/-- Purely algebraic two-step radical criterion in the dominant geometric-mean regime
`‖a + b‖ ≤ 2 √(‖a‖ ‖b‖)` (where `firstCrossing a b = 1`): `agp a b = ago a b` holds if and only
if the first two optimal geometric-mean iterates `(agoSeq a b 1).2` and `(agoSeq a b 2).2` lie in
`H_+`. -/
theorem agp_eq_ago_iff_two_step {a b : ℂ} (hv : IsValidPair a b)
    (hdom : ‖a + b‖ ≤ 2 * √(‖a‖ * ‖b‖)) :
    firstCrossing a b = 1 ∧
      (agp a b = ago a b ↔
        inPrincipalHalfPlane (agoSeq a b 1).2 ∧ inPrincipalHalfPlane (agoSeq a b 2).2) := by
  sorry

/-- Every nondegenerate pair `(a, b) ∈ D` with both `a ∈ H_+` and `b ∈ H_+` satisfies
`agp a b = ago a b`, and this containment is strict (witnessed by `(i, -2 i) ∈ D`). -/
theorem agp_eq_ago_of_both_inPrincipalHalfPlane :
    (∀ a b : ℂ, IsValidPair a b → inPrincipalHalfPlane a → inPrincipalHalfPlane b →
      agp a b = ago a b) ∧
    (IsValidPair I (-(2 : ℂ) * I) ∧ ¬ inPrincipalHalfPlane (-(2 : ℂ) * I) ∧
      agp I (-(2 : ℂ) * I) = ago I (-(2 : ℂ) * I)) := by
  sorry

/-- Unbounded-depth open stratification: for every `K : ℕ`, there exists a nonempty open set
`U ⊆ ℂ × ℂ` contained in `D` on which `(agoSeq a b n).2 ∈ H_+` for all `1 ≤ n ≤ K` and
`ago a b ∈ H_+`, yet `(agoSeq a b (K + 1)).2 ∉ H_+` (hence `agp a b ≠ ago a b`), with exact
first-crossing index `firstCrossing a b = K` whenever `1 ≤ K`. -/
theorem exists_open_stratum_every_step (K : ℕ) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, IsValidPair p.1 p.2 ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ K → inPrincipalHalfPlane (agoSeq p.1 p.2 n).2) ∧
        inPrincipalHalfPlane (ago p.1 p.2) ∧
        ¬ inPrincipalHalfPlane (agoSeq p.1 p.2 (K + 1)).2 ∧
        agp p.1 p.2 ≠ ago p.1 p.2 ∧
        (1 ≤ K → firstCrossing p.1 p.2 = K) := by
  sorry

/-- Exact Lebesgue measure on every `S¹`-orbit: for every `(a, b) ∈ D`, the set of rotation angles
`θ ∈ (-π, π]` with `agp (e^{iθ} a) (e^{iθ} b) = ago (e^{iθ} a) (e^{iθ} b)` has Lebesgue measure
`π - |β_1(a, b) - β_{m(a, b) + 1}(a, b)| ∈ (π / 2, π]`. -/
theorem circle_orbit_measure_eq {a b : ℂ} (hv : IsValidPair a b) :
    let Δ := |agoRelArgB a b 1 - agoRelArgB a b (firstCrossing a b + 1)|
    Real.pi / 2 < Real.pi - Δ ∧ Real.pi - Δ ≤ Real.pi ∧
      volume {θ ∈ Ioc (-Real.pi) Real.pi |
        agp (exp ((θ : ℂ) * I) * a) (exp ((θ : ℂ) * I) * b) =
          ago (exp ((θ : ℂ) * I) * a) (exp ((θ : ℂ) * I) * b)} =
        ENNReal.ofReal (Real.pi - Δ) := by
  sorry

/-- Sharpness of both endpoints `(π / 2, π]` for the `S¹`-orbit equality measure: `π` is attained
at `(1, 2) ∈ D`, and for every `ε > 0` there exists `(a, b) ∈ D` whose circle-orbit equality set
has Lebesgue measure strictly less than `π / 2 + ε`. -/
theorem circle_orbit_measure_sharp_bounds :
    (IsValidPair 1 2 ∧
      volume {θ ∈ Ioc (-Real.pi) Real.pi |
        agp (exp ((θ : ℂ) * I) * 1) (exp ((θ : ℂ) * I) * 2) =
          ago (exp ((θ : ℂ) * I) * 1) (exp ((θ : ℂ) * I) * 2)} =
        ENNReal.ofReal Real.pi) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a b : ℂ, IsValidPair a b ∧
      volume {θ ∈ Ioc (-Real.pi) Real.pi |
        agp (exp ((θ : ℂ) * I) * a) (exp ((θ : ℂ) * I) * b) =
          ago (exp ((θ : ℂ) * I) * a) (exp ((θ : ℂ) * I) * b)} <
        ENNReal.ofReal (Real.pi / 2 + ε)) := by
  sorry

/-- Closed half-plane inclusion for the normalized slice `S₁`: for every `b ∈ ℂ \ {0, 1, -1}` with
`-1 ≤ Re b`, `agp 1 b = ago 1 b`. -/
theorem slice_one_of_re_ge_neg_one {b : ℂ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbn1 : b ≠ -1)
    (hre : -1 ≤ b.re) :
    agp 1 b = ago 1 b := by
  sorry

/-- Sharp closed-unit-disk theorem on `S₁`: `agp 1 b = ago 1 b` holds for every `b ∈ ℂ` with
`‖b‖ ≤ 1` and `b ∉ {0, 1, -1}`, and radius `1` is sharp since `agp 1 (-r) ≠ ago 1 (-r)` for every
real `r > 1`. -/
theorem slice_one_closed_unit_disk_sharp :
    (∀ b : ℂ, ‖b‖ ≤ 1 → b ≠ 0 → b ≠ 1 → b ≠ -1 → agp 1 b = ago 1 b) ∧
    (∀ r : ℝ, 1 < r → IsValidPair 1 (-(r : ℂ)) ∧ agp 1 (-(r : ℂ)) ≠ ago 1 (-(r : ℂ))) := by
  sorry

/-- Exact hyperbolic boundary of the slice `S₁` on the strip `-3 ≤ Re b < -1`: for every
`x ∈ [-3, -1)` and `y ∈ ℝ`, setting `b = x + i y`, `(1, b) ∈ D` and
`agp 1 b = ago 1 b ↔ (x + 1) * (3 * x + 1) < y ^ 2 ∨ (0 < y ∧ y ^ 2 = (x + 1) * (3 * x + 1))`. -/
theorem slice_one_hyperbola_iff {x y : ℝ} (hx_ge : -3 ≤ x) (hx_lt : x < -1) :
    let b : ℂ := (x : ℂ) + (y : ℂ) * I
    IsValidPair 1 b ∧
      (agp 1 b = ago 1 b ↔
        (x + 1) * (3 * x + 1) < y ^ 2 ∨ (0 < y ∧ y ^ 2 = (x + 1) * (3 * x + 1))) := by
  sorry

/-- Pythagorean corner `-3 ± 4 i` and strict `m = 2` departure past `Re b = -3`:
`agp 1 (-3 + 4 i) = ago 1 (-3 + 4 i)` while `agp 1 (-3 - 4 i) ≠ ago 1 (-3 - 4 i)`, and at
`b = -4 + 6 i` (strictly outside the hyperbola since `6 ^ 2 = 36 > 33 = (-4 + 1)(3(-4) + 1)`) we
have `b_1^O, b_2^O ∈ H_+`, `firstCrossing 1 b = 2`, `b_3^O ∉ H_+`, and `agp 1 b ≠ ago 1 b`. -/
theorem slice_one_corner_and_departure :
    (agp 1 (-3 + 4 * I) = ago 1 (-3 + 4 * I) ∧
      agp 1 (-3 - 4 * I) ≠ ago 1 (-3 - 4 * I)) ∧
    (let b : ℂ := -4 + 6 * I
     IsValidPair 1 b ∧ ((-4 : ℝ) + 1) * (3 * (-4 : ℝ) + 1) < (6 : ℝ) ^ 2 ∧
       inPrincipalHalfPlane (agoSeq 1 b 1).2 ∧
       inPrincipalHalfPlane (agoSeq 1 b 2).2 ∧
       firstCrossing 1 b = 2 ∧
       ¬ inPrincipalHalfPlane (agoSeq 1 b 3).2 ∧
       agp 1 b ≠ ago 1 b) := by
  sorry

/-- Superlinear departure of the boundary of `S₁` as `Re b → -∞`: `S₁` omits every sector around
the negative real axis — for every slope `M > 0`, there exists `X₀ < -3` such that
`agp 1 (x + i y) ≠ ago 1 (x + i y)` whenever `x ≤ X₀` and `|y| ≤ M * (-x)`. -/
theorem slice_one_no_sector (M : ℝ) (hM : 0 < M) :
    ∃ X₀ : ℝ, X₀ < -3 ∧ ∀ x y : ℝ, x ≤ X₀ → |y| ≤ M * (-x) →
      IsValidPair 1 ((x : ℂ) + (y : ℂ) * I) ∧
        agp 1 ((x : ℂ) + (y : ℂ) * I) ≠ ago 1 ((x : ℂ) + (y : ℂ) * I) := by
  sorry

/-- Verification of all three concrete examples from MathOverflow 386363 (`Wane`, 2021):
(1) `agp (2 + 3 i) (1 + i) = ago (2 + 3 i) (1 + i)`;
(2) `agp 1 (-2 - i) ≠ ago 1 (-2 - i)`;
(3) for `a = -0.95 - 0.65 i` and `b = 0.683 + 0.747 i`, `agp a b ≠ ago a b` while
`a * agp 1 (b / a) = ago a b` (illustrating the failure of complex homogeneity of `agp`). -/
theorem wane_examples :
    (IsValidPair (2 + 3 * I) (1 + I) ∧ agp (2 + 3 * I) (1 + I) = ago (2 + 3 * I) (1 + I)) ∧
    (IsValidPair 1 (-2 - I) ∧ agp 1 (-2 - I) ≠ ago 1 (-2 - I)) ∧
    (let a : ℂ := -(95 / 100 : ℂ) - (65 / 100 : ℂ) * I
      let b : ℂ := (683 / 1000 : ℂ) + (747 / 1000 : ℂ) * I
      IsValidPair a b ∧ IsValidPair 1 (b / a) ∧
        agp a b ≠ ago a b ∧ a * agp 1 (b / a) = ago a b) := by
  sorry

/-- Exact parallel characterization for Fungrim entry `a2b0f9`'s optimal AGM (`fungrimSeq`,
`fungrimAgo`): for every `(a, b) ∈ D`, `fungrimSeq a b` converges to `fungrimAgo a b ≠ 0`,
coincides identically with `agoSeq a b` off the negative-real-ratio locus `{a / b ∈ ℝ_{<0}}` (and
whenever `0 < Im (principalSqrt (a * b) / ((a + b) / 2))`), satisfies `(fungrimSeq a b 1).2 ∈ H_+`
on `{a / b ∈ ℝ_{<0}}`, and obeys the exact two-index equality criterion
`agp a b = fungrimAgo a b ↔ inPrincipalHalfPlane (fungrimSeq a b 1).2 ∧
  inPrincipalHalfPlane (fungrimSeq a b (fungrimFirstCrossing a b + 1)).2`. -/
theorem fungrim_agp_eq_ago_iff {a b : ℂ} (hv : IsValidPair a b) :
    fungrimAgo a b ≠ 0 ∧ HasAGM (fungrimSeq a b) (fungrimAgo a b) ∧
      ((∀ r : ℝ, r < 0 → a ≠ (r : ℂ) * b) →
        fungrimSeq a b = agoSeq a b ∧ fungrimAgo a b = ago a b) ∧
      (agp a b = fungrimAgo a b ↔
        inPrincipalHalfPlane (fungrimSeq a b 1).2 ∧
          inPrincipalHalfPlane (fungrimSeq a b (fungrimFirstCrossing a b + 1)).2) := by
  sorry

end Mathoverflow386363

end
