module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Exact Equality Locus of the Principal and Optimal Complex Arithmetic-Geometric Means

We resolve MathOverflow question 386363 (posed by user `Wane`, March 13, 2021; also asked as
Math Stack Exchange question 4057289), determining the exact subset of the nondegenerate domain
`D = {(a, b) ∈ ℂ² : a ≠ 0, b ≠ 0, a ≠ b, a ≠ -b}` on which the principal complex
arithmetic-geometric mean `AGP(a, b)` (choosing the principal square root in
`H_+ = {z ∈ ℂ : 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)}` at every step) equals the optimal complex
arithmetic-geometric mean `AGO(a, b)` of Gauss and Cox (choosing the square root satisfying
`‖a_n - b_n‖ < ‖a_n + b_n‖`, or `‖a_n - b_n‖ = ‖a_n + b_n‖` and `0 < (b_n / a_n).im`).

## Main Results

1. `good_agm_converges`, `ago_isGood_and_converges`, and `agp_isGood_and_converges`: Every good
   AGM sequence starting from `(a, b) ∈ D` stays in `D` and converges geometrically to a nonzero
   complex limit; moreover, both the optimal iteration `agoSeq a b` and the principal iteration
   `agpSeq a b` are universally good on all of `D` and converge to nonzero limits `ago a b` and
   `agp a b`.
2. `ago_modulus_dominance`, `good_limit_eq_ago_iff`, and `agp_eq_ago_iff_forall_step`: Elementary
   monotone-cone proof (via the `1`-homogeneous operator on `(‖a‖² + ‖b‖², 2‖a‖‖b‖, 2 Re(a b̄))`)
   that every good AGM limit `L` of `(a, b) ∈ D` satisfies `‖L‖ ≤ ‖ago a b‖`, with strict
   inequality after any non-tie sign flip and strict argument separation after any tie-break sign
   flip. Consequently `L = ago a b` iff every geometric-mean step agrees with `agoSeq a b`, and
   `agp a b = ago a b ↔ ∀ n ≥ 1, inPrincipalHalfPlane (agoSeq a b n).2`.
3. `firstCrossing_nonempty` and `phase_extrema_at_one_and_firstCrossing_succ`: For every
   `(a, b) ∈ D` with nonreal initial ratio `z₁ = b₁ᴼ / a₁ᴼ`, the set
   `{k ≥ 1 : ‖a_kᴼ‖ ≤ ‖b_kᴼ‖}` is nonempty (proved via Cayley-transform slope doubling), and the
   continuous cumulative geometric-mean phases `β_k` move strictly monotonically up to
   `m + 1 = firstCrossing a b + 1` and remain trapped between `β_m` and `β_{m+1}` for all
   `k ≥ m + 1`, so `{β_k : k ≥ 1}` attains both its global minimum and global maximum at the two
   finite indices `1` and `m + 1` with span `|β₁ - β_{m+1}| < π / 2`.
4. `mathoverflow_386363` and `agp_eq_ago_iff_two_step`: Exact two-index characterization on all
   of `D`,
   `agp a b = ago a b ↔ inPrincipalHalfPlane (agoSeq a b 1).2 ∧
     inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2`,
   collapsing to the two-step radical criterion `b₁ᴼ ∈ H_+ ∧ b₂ᴼ ∈ H_+` whenever
   `‖a + b‖ ≤ 2 √(‖a‖ ‖b‖)`.
5. `exists_open_stratum_every_step`, `circle_orbit_measure_eq`, and
   `circle_orbit_measure_sharp_bounds`: For every `K : ℕ`, there is a nonempty open subset
   `U ⊆ D` on which `b₁ᴼ, …, b_Kᴼ ∈ H_+` and `ago a b ∈ H_+` while `b_{K+1}ᴼ ∉ H_+` (so
   `agp a b ≠ ago a b` and no bounded step count suffices); on every circle orbit
   `{(e^{iθ} a, e^{iθ} b) : θ ∈ (-π, π]}` the equality set has exact Lebesgue measure
   `π - |β₁ - β_{m+1}| ∈ (π / 2, π]` with sharp infimum `π / 2` and attained maximum `π`.
6. `slice_one_of_re_ge_neg_one`, `slice_one_closed_unit_disk_sharp`, `slice_one_hyperbola_iff`,
   `slice_one_corner_and_departure`, `slice_one_no_sector`, `wane_examples`, and
   `fungrim_agp_eq_ago_iff`: Complete geometry of the normalized slice
   `S₁ = {b ∉ {0, 1, -1} : agp 1 b = ago 1 b}` (containing `{Re b ≥ -1} \ {0, 1, -1}` and the
   punctured closed unit disk, bounded on `-3 ≤ Re b < -1` by the exact hyperbola
   `y² = (x + 1)(3 x + 1)` up to the Pythagorean corner `-3 ± 4 i`, departing strictly at
   `-4 + 6 i` and superlinearly as `Re b → -∞`), verification of all three examples from
   MathOverflow 386363, and the parallel characterization for Fungrim entry `a2b0f9`.
-/

@[expose] public section

namespace Mathoverflow386363

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate

/-! ## Section 1: Public Definitions -/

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

/-! ## Section 2: Principal Half-Plane, Square Roots, and Nondegeneracy -/

private lemma inPrincipalHalfPlane_ne_zero {z : ℂ} (hz : inPrincipalHalfPlane z) : z ≠ 0 := by
  intro h
  subst h
  rcases hz with h | ⟨_, h⟩ <;> simp at h

private lemma inPrincipalHalfPlane_re_nonneg {z : ℂ} (hz : inPrincipalHalfPlane z) :
    0 ≤ z.re := by
  rcases hz with h | ⟨h, _⟩
  · exact h.le
  · exact h.ge

private lemma inPrincipalHalfPlane_neg_iff {z : ℂ} (hz : z ≠ 0) :
    inPrincipalHalfPlane (-z) ↔ ¬ inPrincipalHalfPlane z := by
  simp only [inPrincipalHalfPlane, neg_re, neg_im]
  constructor
  · rintro (h | ⟨h1, h2⟩) (g | ⟨g1, g2⟩) <;> linarith
  · intro h
    push Not at h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · exact Or.inl (by linarith)
    · right
      refine ⟨by linarith, ?_⟩
      have him := h.2 heq
      have hne : z.im ≠ 0 := by
        intro hi
        exact hz (Complex.ext heq hi)
      exact neg_pos.mpr (lt_of_le_of_ne him hne)

private lemma inPrincipalHalfPlane_or_neg {z : ℂ} (hz : z ≠ 0) :
    inPrincipalHalfPlane z ∨ inPrincipalHalfPlane (-z) := by
  by_cases h : inPrincipalHalfPlane z
  · exact Or.inl h
  · exact Or.inr ((inPrincipalHalfPlane_neg_iff hz).mpr h)

private lemma inPrincipalHalfPlane_add {z w : ℂ}
    (hz : inPrincipalHalfPlane z) (hw : inPrincipalHalfPlane w) :
    inPrincipalHalfPlane (z + w) := by
  rcases hz with hz | ⟨hz0, hzi⟩ <;> rcases hw with hw | ⟨hw0, hwi⟩
  · exact Or.inl (by simp; linarith)
  · exact Or.inl (by simp; linarith)
  · exact Or.inl (by simp; linarith)
  · exact Or.inr ⟨by simp [hz0, hw0], by simp; linarith⟩

private lemma inPrincipalHalfPlane_ofReal_mul {c : ℝ} (hc : 0 < c) {z : ℂ} :
    inPrincipalHalfPlane ((c : ℂ) * z) ↔ inPrincipalHalfPlane z := by
  simp only [inPrincipalHalfPlane, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    mul_im, add_zero, mul_pos_iff_of_pos_left hc, mul_eq_zero, hc.ne', false_or]

private lemma inPrincipalHalfPlane_div_ofReal {c : ℝ} (hc : 0 < c) {z : ℂ} :
    inPrincipalHalfPlane (z / (c : ℂ)) ↔ inPrincipalHalfPlane z := by
  have : z / (c : ℂ) = ((c⁻¹ : ℝ) : ℂ) * z := by
    rw [ofReal_inv, div_eq_mul_inv, mul_comm]
  rw [this, inPrincipalHalfPlane_ofReal_mul (inv_pos.mpr hc)]

private lemma inPrincipalHalfPlane_iff_arg {z : ℂ} :
    inPrincipalHalfPlane z ↔ z ≠ 0 ∧ z.arg ∈ Ioc (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · intro hz
    refine ⟨inPrincipalHalfPlane_ne_zero hz, ?_⟩
    rcases hz with hre | ⟨hre, him⟩
    · have habs : |z.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
      rw [abs_lt] at habs
      exact ⟨habs.1, habs.2.le⟩
    · have harg : z.arg = Real.pi / 2 := arg_eq_pi_div_two_iff.mpr ⟨hre, him⟩
      rw [harg]
      exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  · rintro ⟨hz, hgt, hle⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · have habs : |z.arg| < Real.pi / 2 := abs_lt.mpr ⟨hgt, hlt⟩
      rcases abs_arg_lt_pi_div_two_iff.mp habs with hre | hz0
      · exact Or.inl hre
      · exact absurd hz0 hz
    · exact Or.inr (arg_eq_pi_div_two_iff.mp heq)

private lemma principalSqrt_zero : principalSqrt 0 = 0 := by
  simp [principalSqrt]

private lemma principalSqrt_sq (z : ℂ) : principalSqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz, principalSqrt]
  · simp only [principalSqrt, cpow_def_of_ne_zero hz, sq, ← exp_add]
    have : log z * ((1 : ℂ) / 2) + log z * ((1 : ℂ) / 2) = log z := by ring
    rw [this, exp_log hz]

private lemma principalSqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : principalSqrt z ≠ 0 := by
  intro h
  have := principalSqrt_sq z
  rw [h, zero_pow two_ne_zero] at this
  exact hz this.symm

private lemma norm_principalSqrt (z : ℂ) : ‖principalSqrt z‖ = √‖z‖ := by
  have hsq : ‖principalSqrt z‖ ^ 2 = ‖z‖ := by
    rw [← norm_pow, principalSqrt_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma principalSqrt_eq_polar {z : ℂ} (hz : z ≠ 0) :
    principalSqrt z = (√‖z‖ : ℂ) * exp (((z.arg / 2 : ℝ) : ℂ) * I) := by
  rw [principalSqrt, cpow_def_of_ne_zero hz, ← re_add_im (log z), log_re, log_im]
  have h2 : (((Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * I) * ((1 : ℂ) / 2)) =
      ((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((z.arg / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h2, exp_add, ← ofReal_exp]
  congr 1
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
  congr 1; ring

private lemma arg_principalSqrt {z : ℂ} (hz : z ≠ 0) :
    (principalSqrt z).arg = z.arg / 2 := by
  rw [principalSqrt_eq_polar hz, exp_mul_I,
    arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz))]
  have hm := arg_mem_Ioc z
  exact ⟨by linarith [hm.1, Real.pi_pos], by linarith [hm.2, Real.pi_pos]⟩

private lemma principalSqrt_inPrincipalHalfPlane {z : ℂ} (hz : z ≠ 0) :
    inPrincipalHalfPlane (principalSqrt z) := by
  rw [inPrincipalHalfPlane_iff_arg]
  refine ⟨principalSqrt_ne_zero hz, ?_⟩
  rw [arg_principalSqrt hz]
  have hm := arg_mem_Ioc z
  exact ⟨by linarith [hm.1, Real.pi_pos], by linarith [hm.2, Real.pi_pos]⟩

private lemma principalSqrt_re_pos {z : ℂ} (hz : z ∈ slitPlane) :
    0 < (principalSqrt z).re := by
  have hne : z ≠ 0 := slitPlane_ne_zero hz
  have hlt : z.arg < Real.pi := arg_lt_pi_iff.mpr (by
    rw [mem_slitPlane_iff] at hz
    rcases hz with h | h
    · exact Or.inl h.le
    · exact Or.inr h)
  have hgt : -Real.pi < z.arg := (arg_mem_Ioc z).1
  have habs : |(principalSqrt z).arg| < Real.pi / 2 := by
    rw [arg_principalSqrt hne, abs_lt]
    exact ⟨by linarith, by linarith⟩
  rcases abs_arg_lt_pi_div_two_iff.mp habs with hre | h0
  · exact hre
  · exact absurd h0 (principalSqrt_ne_zero hne)

private lemma principalSqrt_unique {w z : ℂ} (hsq : w ^ 2 = z) (hw : inPrincipalHalfPlane w) :
    w = principalSqrt z := by
  have hw0 : w ≠ 0 := inPrincipalHalfPlane_ne_zero hw
  have hz0 : z ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hw0
  have heq : w ^ 2 = principalSqrt z ^ 2 := by rw [hsq, principalSqrt_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · exact h
  · exfalso
    have h1 := principalSqrt_inPrincipalHalfPlane hz0
    have h2 : inPrincipalHalfPlane (-principalSqrt z) := h ▸ hw
    exact ((inPrincipalHalfPlane_neg_iff (principalSqrt_ne_zero hz0)).mp h2) h1

private lemma principalSqrt_ofReal {x : ℝ} (hx : 0 ≤ x) :
    principalSqrt (x : ℂ) = (√x : ℂ) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [principalSqrt_zero]
  · symm
    apply principalSqrt_unique
    · rw [← ofReal_pow, Real.sq_sqrt hx]
    · exact Or.inl (by simp [Real.sqrt_pos.mpr hpos])

private lemma principalSqrt_neg_ofReal {x : ℝ} (hx : 0 < x) :
    principalSqrt (-(x : ℂ)) = (√x : ℂ) * I := by
  symm
  apply principalSqrt_unique
  · rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hx.le, mul_neg_one]
  · exact Or.inr ⟨by simp, by simp [Real.sqrt_pos.mpr hx]⟩

private lemma principalSqrt_conj {z : ℂ} (hz : z ∈ slitPlane) :
    principalSqrt (conj z) = conj (principalSqrt z) := by
  symm
  apply principalSqrt_unique
  · rw [← map_pow, principalSqrt_sq]
  · exact Or.inl (by rw [conj_re]; exact principalSqrt_re_pos hz)

private lemma continuousAt_principalSqrt {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt principalSqrt z := by
  have heq : principalSqrt =ᶠ[𝓝 z] fun w => exp (log w * ((1 : ℂ) / 2)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact cpow_def_of_ne_zero (slitPlane_ne_zero hw) _
  refine ContinuousAt.congr ?_ heq.symm
  exact Complex.continuous_exp.continuousAt.comp
    ((continuousAt_clog hz).mul continuousAt_const)

private lemma norm_sub_lt_norm_add_iff {a b : ℂ} :
    ‖a - b‖ < ‖a + b‖ ↔ 0 < (a * conj b).re := by
  have h1 : 0 ≤ ‖a - b‖ := norm_nonneg _
  have h2 : 0 ≤ ‖a + b‖ := norm_nonneg _
  have hiff : ‖a - b‖ < ‖a + b‖ ↔ ‖a - b‖ ^ 2 < ‖a + b‖ ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hiff, Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, conj_re, conj_im]
  constructor <;> intro h <;> nlinarith

private lemma norm_sub_eq_norm_add_iff {a b : ℂ} :
    ‖a - b‖ = ‖a + b‖ ↔ (a * conj b).re = 0 := by
  have h1 : 0 ≤ ‖a - b‖ := norm_nonneg _
  have h2 : 0 ≤ ‖a + b‖ := norm_nonneg _
  have hiff : ‖a - b‖ = ‖a + b‖ ↔ ‖a - b‖ ^ 2 = ‖a + b‖ ^ 2 := by
    constructor
    · intro h; rw [h]
    · intro h; nlinarith
  rw [hiff, Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, conj_re, conj_im]
  constructor <;> intro h <;> nlinarith

private lemma norm_sub_le_norm_add_iff {a b : ℂ} :
    ‖a - b‖ ≤ ‖a + b‖ ↔ 0 ≤ (a * conj b).re := by
  constructor
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact (norm_sub_lt_norm_add_iff.mp hlt).le
    · exact (norm_sub_eq_norm_add_iff.mp heq).ge
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact (norm_sub_lt_norm_add_iff.mpr hlt).le
    · exact (norm_sub_eq_norm_add_iff.mpr heq.symm).le

private lemma div_re_eq_mul_conj (a b : ℂ) :
    (b / a).re = (a * conj b).re * (normSq a)⁻¹ := by
  rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero]
  simp only [mul_re, conj_re, conj_im]
  ring

private lemma div_re_pos_iff {a b : ℂ} (ha : a ≠ 0) :
    0 < (b / a).re ↔ 0 < (a * conj b).re := by
  rw [div_re_eq_mul_conj, mul_pos_iff_of_pos_right (inv_pos.mpr (normSq_pos.mpr ha))]

private lemma div_re_eq_zero_iff {a b : ℂ} (ha : a ≠ 0) :
    (b / a).re = 0 ↔ (a * conj b).re = 0 := by
  rw [div_re_eq_mul_conj, mul_eq_zero, or_iff_left (inv_ne_zero (normSq_pos.mpr ha).ne')]

private lemma isRightChoice_iff_div {a b : ℂ} (ha : a ≠ 0) :
    IsRightChoice a b ↔ inPrincipalHalfPlane (b / a) := by
  simp only [IsRightChoice, inPrincipalHalfPlane, norm_sub_lt_norm_add_iff,
    norm_sub_eq_norm_add_iff, div_re_pos_iff ha, div_re_eq_zero_iff ha]

private lemma isRightChoice_neg_iff {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsRightChoice a (-b) ↔ ¬ IsRightChoice a b := by
  rw [isRightChoice_iff_div ha, isRightChoice_iff_div ha, neg_div,
    inPrincipalHalfPlane_neg_iff (div_ne_zero hb ha)]

private lemma isRightChoice_norm_le {a b : ℂ} (h : IsRightChoice a b) :
    ‖a - b‖ ≤ ‖a + b‖ := by
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

private lemma optimalSqrt_sq (a prod : ℂ) : optimalSqrt a prod ^ 2 = prod := by
  classical
  simp only [optimalSqrt]
  split_ifs <;> simp [principalSqrt_sq]

private lemma optimalSqrt_ne_zero {a prod : ℂ} (hp : prod ≠ 0) :
    optimalSqrt a prod ≠ 0 := by
  intro h
  have := optimalSqrt_sq a prod
  rw [h, zero_pow two_ne_zero] at this
  exact hp this.symm

private lemma optimalSqrt_isRightChoice {a prod : ℂ} (ha : a ≠ 0) (hp : prod ≠ 0) :
    IsRightChoice a (optimalSqrt a prod) := by
  classical
  simp only [optimalSqrt]
  split_ifs with h
  · exact h
  · exact (isRightChoice_neg_iff ha (principalSqrt_ne_zero hp)).mpr h

private lemma optimalSqrt_unique {a prod w : ℂ} (ha : a ≠ 0) (hp : prod ≠ 0)
    (hsq : w ^ 2 = prod) (hr : IsRightChoice a w) :
    w = optimalSqrt a prod := by
  have heq : w ^ 2 = optimalSqrt a prod ^ 2 := by rw [hsq, optimalSqrt_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · exact h
  · exfalso
    have h1 := optimalSqrt_isRightChoice ha hp
    have h2 : IsRightChoice a (-optimalSqrt a prod) := h ▸ hr
    exact ((isRightChoice_neg_iff ha (optimalSqrt_ne_zero hp)).mp h2) h1

private lemma optimalSqrt_eq_mul_principalSqrt {a prod : ℂ} (ha : a ≠ 0) (hp : prod ≠ 0) :
    optimalSqrt a prod = a * principalSqrt (prod / a ^ 2) := by
  symm
  apply optimalSqrt_unique ha hp
  · rw [mul_pow, principalSqrt_sq, mul_div_cancel₀ _ (pow_ne_zero 2 ha)]
  · rw [isRightChoice_iff_div ha, mul_div_cancel_left₀ _ ha]
    exact principalSqrt_inPrincipalHalfPlane (div_ne_zero hp (pow_ne_zero 2 ha))

private lemma optimalSqrt_inPrincipalHalfPlane_iff {a prod : ℂ} (hp : prod ≠ 0) :
    inPrincipalHalfPlane (optimalSqrt a prod) ↔ IsRightChoice a (principalSqrt prod) := by
  classical
  simp only [optimalSqrt]
  split_ifs with h
  · exact iff_of_true (principalSqrt_inPrincipalHalfPlane hp) h
  · refine iff_of_false ?_ h
    intro hn
    exact ((inPrincipalHalfPlane_neg_iff (principalSqrt_ne_zero hp)).mp hn)
      (principalSqrt_inPrincipalHalfPlane hp)

private lemma isValidPair_step {a b a' b' : ℂ} (h : IsValidPair a b)
    (ha' : a' = (a + b) / 2) (hb' : b' ^ 2 = a * b) : IsValidPair a' b' := by
  rcases h with ⟨ha, hb, hne, hneg⟩
  have hsum : a + b ≠ 0 := fun hs => hneg (eq_neg_of_add_eq_zero_left hs)
  have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hne
  have ha'0 : a' ≠ 0 := by rw [ha']; exact div_ne_zero hsum two_ne_zero
  have hb'0 : b' ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hb'; exact mul_ne_zero ha hb hb'.symm
  have hfac : (a' - b') * (a' + b') = ((a - b) / 2) ^ 2 := by
    calc (a' - b') * (a' + b') = a' ^ 2 - b' ^ 2 := by ring
      _ = ((a + b) / 2) ^ 2 - a * b := by rw [ha', hb']
      _ = ((a - b) / 2) ^ 2 := by ring
  have hprod : (a' - b') * (a' + b') ≠ 0 := by
    rw [hfac]; exact pow_ne_zero 2 (div_ne_zero hdiff two_ne_zero)
  refine ⟨ha'0, hb'0, ?_, ?_⟩
  · intro heq; apply hprod; simp [heq]
  · intro heq; apply hprod; rw [heq]; ring

private lemma isAGMSeq_isValidPair {a b : ℂ} {seq : ℕ → ℂ × ℂ}
    (hv : IsValidPair a b) (hs : IsAGMSeq a b seq) :
    ∀ n : ℕ, IsValidPair (seq n).1 (seq n).2
  | 0 => by rw [hs.1]; exact hv
  | n + 1 => isValidPair_step (isAGMSeq_isValidPair hv hs n) (hs.2 n).1 (hs.2 n).2

private lemma agpSeq_succ (a b : ℂ) (n : ℕ) :
    agpSeq a b (n + 1) = agpStep (agpSeq a b n) :=
  Function.iterate_succ_apply' agpStep n (a, b)

private lemma agoSeq_succ (a b : ℂ) (n : ℕ) :
    agoSeq a b (n + 1) = agoStep (agoSeq a b n) :=
  Function.iterate_succ_apply' agoStep n (a, b)

private lemma fungrimSeq_succ (a b : ℂ) (n : ℕ) :
    fungrimSeq a b (n + 1) = fungrimStep (fungrimSeq a b n) :=
  Function.iterate_succ_apply' fungrimStep n (a, b)

private lemma agpSeq_isAGMSeq (a b : ℂ) : IsAGMSeq a b (agpSeq a b) :=
  ⟨rfl, fun n => by rw [agpSeq_succ]; exact ⟨rfl, principalSqrt_sq _⟩⟩

private lemma agoSeq_isAGMSeq (a b : ℂ) : IsAGMSeq a b (agoSeq a b) :=
  ⟨rfl, fun n => by rw [agoSeq_succ]; exact ⟨rfl, optimalSqrt_sq _ _⟩⟩

private lemma fungrimSeq_isAGMSeq (a b : ℂ) : IsAGMSeq a b (fungrimSeq a b) :=
  ⟨rfl, fun n => by
    classical
    rw [fungrimSeq_succ]
    refine ⟨rfl, ?_⟩
    dsimp only [fungrimStep]
    split_ifs <;> simp [principalSqrt_sq]⟩

private lemma agoSeq_isRightChoice {a b : ℂ} (hv : IsValidPair a b) {n : ℕ} (hn : 1 ≤ n) :
    IsRightChoice (agoSeq a b n).1 (agoSeq a b n).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hk := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) k
  have hk1 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (k + 1)
  rw [agoSeq_succ] at hk1 ⊢
  exact optimalSqrt_isRightChoice hk1.1 (mul_ne_zero hk.1 hk.2.1)

private lemma agpSeq_inPrincipalHalfPlane {a b : ℂ} (hv : IsValidPair a b) {n : ℕ} (hn : 1 ≤ n) :
    inPrincipalHalfPlane (agpSeq a b n).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hk := isAGMSeq_isValidPair hv (agpSeq_isAGMSeq a b) k
  rw [agpSeq_succ]
  exact principalSqrt_inPrincipalHalfPlane (mul_ne_zero hk.1 hk.2.1)

/-! ## Section 3: Universal Quadratic Convergence of Good Sequences, `ago`, and `agp` -/

private lemma re_sq_of_sq_eq {w z : ℂ} (h : w ^ 2 = z) :
    2 * w.re ^ 2 = ‖z‖ + z.re := by
  have hz : z = w ^ 2 := h.symm
  subst hz
  rw [norm_pow]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have hr : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [sq]
  nlinarith

private lemma re_sqrt_ge_min {u v w : ℂ} (hu : 0 < u.re) (hv : 0 < v.re)
    (hw : 0 ≤ w.re) (hsq : w ^ 2 = u * v) :
    min u.re v.re ≤ w.re := by
  have h2 := re_sq_of_sq_eq hsq
  rw [norm_mul] at h2
  have hcs : u.re * v.re + u.im * v.im ≤ ‖u‖ * ‖v‖ := by
    have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    by_cases hneg : u.re * v.re + u.im * v.im ≤ 0
    · linarith
    · push Not at hneg
      have hsq_le : (u.re * v.re + u.im * v.im) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
        nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
      nlinarith
  have hprod : (u * v).re = u.re * v.re - u.im * v.im := mul_re u v
  have hge : u.re * v.re ≤ w.re ^ 2 := by linarith
  have hm : 0 < min u.re v.re := lt_min hu hv
  have hm2 : min u.re v.re ^ 2 ≤ u.re * v.re := by
    have h1 : min u.re v.re ≤ u.re := min_le_left _ _
    have h2' : min u.re v.re ≤ v.re := min_le_right _ _
    nlinarith
  nlinarith

private lemma step_right_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    0 < ((u + v) / 2).re ∧ 0 < (principalSqrt (u * v)).re ∧
      IsRightChoice ((u + v) / 2) (principalSqrt (u * v)) := by
  have ha : 0 < ((u + v) / 2).re := by simp; linarith
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  let w := principalSqrt (u * v)
  have hw0 : w ≠ 0 := principalSqrt_ne_zero (mul_ne_zero hu0 hv0)
  have huarg : |u.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  have hvarg : |v.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv)
  have hsum : u.arg + v.arg ∈ Ioo (-Real.pi) Real.pi := by
    rw [abs_lt] at huarg hvarg
    exact ⟨by linarith, by linarith⟩
  have harg_mul : (u * v).arg = u.arg + v.arg := by
    have hpol : u * v = ((‖u‖ * ‖v‖ : ℝ) : ℂ) * exp (((u.arg + v.arg : ℝ) : ℂ) * I) := by
      calc u * v = (‖u‖ * exp (u.arg * I)) * (‖v‖ * exp (v.arg * I)) := by
            conv_lhs => rw [← norm_mul_exp_arg_mul_I u, ← norm_mul_exp_arg_mul_I v]
        _ = ((‖u‖ * ‖v‖ : ℝ) : ℂ) * (exp (u.arg * I) * exp (v.arg * I)) := by push_cast; ring
        _ = ((‖u‖ * ‖v‖ : ℝ) : ℂ) * exp (((u.arg + v.arg : ℝ) : ℂ) * I) := by
            rw [← exp_add]; push_cast; ring
    rw [hpol, exp_mul_I, arg_mul_cos_add_sin_mul_I
      (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)) ⟨hsum.1, hsum.2.le⟩]
  have hwarg : w.arg = (u.arg + v.arg) / 2 := by
    rw [arg_principalSqrt (mul_ne_zero hu0 hv0), harg_mul]
  have hwre : 0 < w.re := by
    have habs : |w.arg| < Real.pi / 2 := by
      rw [hwarg, abs_lt]; exact ⟨by linarith [hsum.1], by linarith [hsum.2]⟩
    exact (abs_arg_lt_pi_div_two_iff.mp habs).resolve_right hw0
  refine ⟨ha, hwre, Or.inl (norm_sub_lt_norm_add_iff.mpr ?_)⟩
  have hrot : (((u + v) / 2) * conj w).re =
      (‖u‖ * ‖w‖ * Real.cos ((u.arg - v.arg) / 2) +
        ‖v‖ * ‖w‖ * Real.cos ((v.arg - u.arg) / 2)) / 2 := by
    have huc : u * conj w = ((‖u‖ * ‖w‖ : ℝ) : ℂ) *
        exp ((((u.arg - v.arg) / 2 : ℝ) : ℂ) * I) := by
      have hwpol : conj w = (‖w‖ : ℂ) * exp (((-w.arg : ℝ) : ℂ) * I) := by
        conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
        rw [map_mul, conj_ofReal, ← exp_conj]
        simp [neg_mul]
      calc u * conj w = (‖u‖ * exp (u.arg * I)) * ((‖w‖ : ℂ) * exp (((-w.arg : ℝ) : ℂ) * I)) := by
            conv_lhs => rw [← norm_mul_exp_arg_mul_I u]
            rw [hwpol]
        _ = ((‖u‖ * ‖w‖ : ℝ) : ℂ) * exp (((u.arg - w.arg : ℝ) : ℂ) * I) := by
            rw [show (‖u‖ : ℂ) * exp (u.arg * I) * (‖w‖ * exp (((-w.arg : ℝ) : ℂ) * I)) =
              (‖u‖ * ‖w‖) * (exp (u.arg * I) * exp (((-w.arg : ℝ) : ℂ) * I)) by ring,
              ← exp_add]
            push_cast; ring
        _ = ((‖u‖ * ‖w‖ : ℝ) : ℂ) * exp ((((u.arg - v.arg) / 2 : ℝ) : ℂ) * I) := by
            rw [hwarg]; exact congrArg _ (congrArg exp (by push_cast; ring))
    have hvc : v * conj w = ((‖v‖ * ‖w‖ : ℝ) : ℂ) *
        exp ((((v.arg - u.arg) / 2 : ℝ) : ℂ) * I) := by
      have hwpol : conj w = (‖w‖ : ℂ) * exp (((-w.arg : ℝ) : ℂ) * I) := by
        conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
        rw [map_mul, conj_ofReal, ← exp_conj]
        simp [neg_mul]
      calc v * conj w = (‖v‖ * exp (v.arg * I)) * ((‖w‖ : ℂ) * exp (((-w.arg : ℝ) : ℂ) * I)) := by
            conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
            rw [hwpol]
        _ = ((‖v‖ * ‖w‖ : ℝ) : ℂ) * exp (((v.arg - w.arg : ℝ) : ℂ) * I) := by
            rw [show (‖v‖ : ℂ) * exp (v.arg * I) * (‖w‖ * exp (((-w.arg : ℝ) : ℂ) * I)) =
              (‖v‖ * ‖w‖) * (exp (v.arg * I) * exp (((-w.arg : ℝ) : ℂ) * I)) by ring,
              ← exp_add]
            push_cast; ring
        _ = ((‖v‖ * ‖w‖ : ℝ) : ℂ) * exp ((((v.arg - u.arg) / 2 : ℝ) : ℂ) * I) := by
            rw [hwarg]; exact congrArg _ (congrArg exp (by push_cast; ring))
    have hsplit : ((u + v) / 2) * conj w = (u * conj w + v * conj w) / 2 := by ring
    rw [hsplit, huc, hvc, div_ofNat_re, add_re, mul_re, mul_re, ofReal_re, ofReal_im,
      ofReal_re, ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_re]
  rw [hrot]
  rw [abs_lt] at huarg hvarg
  have hc1 : 0 < Real.cos ((u.arg - v.arg) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc2 : 0 < Real.cos ((v.arg - u.arg) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : 0 < ‖u‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hw0)
  have h2 : 0 < ‖v‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hv0) (norm_pos_iff.mpr hw0)
  positivity

private lemma step_right_of_inPrincipalHalfPlane {u v : ℂ}
    (hu : inPrincipalHalfPlane u) (hv : inPrincipalHalfPlane v) :
    inPrincipalHalfPlane ((u + v) / 2) ∧
      inPrincipalHalfPlane (principalSqrt (u * v)) ∧
      IsRightChoice ((u + v) / 2) (principalSqrt (u * v)) := by
  have ha : inPrincipalHalfPlane ((u + v) / 2) :=
    (inPrincipalHalfPlane_div_ofReal two_pos).mpr (inPrincipalHalfPlane_add hu hv)
  have hu0 := inPrincipalHalfPlane_ne_zero hu
  have hv0 := inPrincipalHalfPlane_ne_zero hv
  have hb := principalSqrt_inPrincipalHalfPlane (mul_ne_zero hu0 hv0)
  refine ⟨ha, hb, ?_⟩
  rcases hu with hure | ⟨hu0r, hui⟩ <;> rcases hv with hvre | ⟨hv0r, hvi⟩
  · exact (step_right_of_re_pos hure hvre).2.2
  · -- u.re > 0, v = i * t (t > 0): arg u ∈ (-π/2, π/2), arg v = π/2
    have huarg : |u.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hure)
    have hvarg : v.arg = Real.pi / 2 := arg_eq_pi_div_two_iff.mpr ⟨hv0r, hvi⟩
    rw [abs_lt] at huarg
    have hsum : u.arg + v.arg ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
    let w := principalSqrt (u * v)
    have hw0 : w ≠ 0 := principalSqrt_ne_zero (mul_ne_zero hu0 hv0)
    have harg_mul : (u * v).arg = u.arg + v.arg := by
      have hpol : u * v = ((‖u‖ * ‖v‖ : ℝ) : ℂ) * exp (((u.arg + v.arg : ℝ) : ℂ) * I) := by
        calc u * v = (‖u‖ * exp (u.arg * I)) * (‖v‖ * exp (v.arg * I)) := by
              conv_lhs => rw [← norm_mul_exp_arg_mul_I u, ← norm_mul_exp_arg_mul_I v]
          _ = ((‖u‖ * ‖v‖ : ℝ) : ℂ) * exp (((u.arg + v.arg : ℝ) : ℂ) * I) := by
              rw [show (‖u‖ : ℂ) * exp (u.arg * I) * (‖v‖ * exp (v.arg * I)) =
                (‖u‖ * ‖v‖) * (exp (u.arg * I) * exp (v.arg * I)) by ring, ← exp_add]
              push_cast; ring
      rw [hpol, exp_mul_I, arg_mul_cos_add_sin_mul_I
        (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0))
        ⟨by linarith [Real.pi_pos], hsum.2.le⟩]
    have hwarg : w.arg = (u.arg + v.arg) / 2 := by
      rw [arg_principalSqrt (mul_ne_zero hu0 hv0), harg_mul]
    refine Or.inl (norm_sub_lt_norm_add_iff.mpr ?_)
    have hwpol : conj w = (‖w‖ : ℂ) * exp (((-w.arg : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
      rw [map_mul, conj_ofReal, ← exp_conj]; simp [neg_mul]
    have hrot : (((u + v) / 2) * conj w).re =
        ((‖u‖ + ‖v‖) * ‖w‖ * Real.cos ((u.arg - v.arg) / 2)) / 2 := by
      have h1 : u * conj w = ((‖u‖ * ‖w‖ : ℝ) : ℂ) *
          exp ((((u.arg - v.arg) / 2 : ℝ) : ℂ) * I) := by
        calc u * conj w = (‖u‖ * exp (u.arg * I)) * (‖w‖ * exp (((-w.arg : ℝ) : ℂ) * I)) := by
              conv_lhs => rw [← norm_mul_exp_arg_mul_I u]
              rw [hwpol]
          _ = ((‖u‖ * ‖w‖ : ℝ) : ℂ) * exp ((((u.arg - v.arg) / 2 : ℝ) : ℂ) * I) := by
              rw [show (‖u‖ : ℂ) * exp (u.arg * I) * (‖w‖ * exp (((-w.arg : ℝ) : ℂ) * I)) =
                (‖u‖ * ‖w‖) * (exp (u.arg * I) * exp (((-w.arg : ℝ) : ℂ) * I)) by ring, ← exp_add,
                hwarg]
              rw [ofReal_mul]; exact congrArg _ (congrArg exp (by push_cast; ring))
      have h2 : v * conj w = ((‖v‖ * ‖w‖ : ℝ) : ℂ) *
          exp ((((v.arg - u.arg) / 2 : ℝ) : ℂ) * I) := by
        calc v * conj w = (‖v‖ * exp (v.arg * I)) * (‖w‖ * exp (((-w.arg : ℝ) : ℂ) * I)) := by
              conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
              rw [hwpol]
          _ = ((‖v‖ * ‖w‖ : ℝ) : ℂ) * exp ((((v.arg - u.arg) / 2 : ℝ) : ℂ) * I) := by
              rw [show (‖v‖ : ℂ) * exp (v.arg * I) * (‖w‖ * exp (((-w.arg : ℝ) : ℂ) * I)) =
                (‖v‖ * ‖w‖) * (exp (v.arg * I) * exp (((-w.arg : ℝ) : ℂ) * I)) by ring, ← exp_add,
                hwarg]
              rw [ofReal_mul]; exact congrArg _ (congrArg exp (by push_cast; ring))
      have hcos : Real.cos ((v.arg - u.arg) / 2) = Real.cos ((u.arg - v.arg) / 2) := by
        rw [show (v.arg - u.arg) / 2 = -((u.arg - v.arg) / 2) by ring, Real.cos_neg]
      rw [show ((u + v) / 2) * conj w = (u * conj w + v * conj w) / 2 by ring, h1, h2,
        div_ofNat_re, add_re, mul_re, mul_re, ofReal_re, ofReal_im, ofReal_re, ofReal_im,
        zero_mul, zero_mul, sub_zero, sub_zero, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, hcos]
      ring
    rw [hrot]
    have hcos : 0 < Real.cos ((u.arg - v.arg) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hpos1 : 0 < ‖u‖ + ‖v‖ := add_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)
    have hpos2 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    positivity
  · -- symmetric: u = i * s, v.re > 0
    have hvarg : |v.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hvre)
    have huarg : u.arg = Real.pi / 2 := arg_eq_pi_div_two_iff.mpr ⟨hu0r, hui⟩
    rw [abs_lt] at hvarg
    have hsum : u.arg + v.arg ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
    let w := principalSqrt (u * v)
    have hw0 : w ≠ 0 := principalSqrt_ne_zero (mul_ne_zero hu0 hv0)
    have harg_mul : (u * v).arg = u.arg + v.arg := by
      have hpol : u * v = ((‖u‖ * ‖v‖ : ℝ) : ℂ) * exp (((u.arg + v.arg : ℝ) : ℂ) * I) := by
        calc u * v = (‖u‖ * exp (u.arg * I)) * (‖v‖ * exp (v.arg * I)) := by
              conv_lhs => rw [← norm_mul_exp_arg_mul_I u, ← norm_mul_exp_arg_mul_I v]
          _ = ((‖u‖ * ‖v‖ : ℝ) : ℂ) * exp (((u.arg + v.arg : ℝ) : ℂ) * I) := by
              rw [show (‖u‖ : ℂ) * exp (u.arg * I) * (‖v‖ * exp (v.arg * I)) =
                (‖u‖ * ‖v‖) * (exp (u.arg * I) * exp (v.arg * I)) by ring, ← exp_add]
              push_cast; ring
      rw [hpol, exp_mul_I, arg_mul_cos_add_sin_mul_I
        (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0))
        ⟨by linarith [Real.pi_pos], hsum.2.le⟩]
    have hwarg : w.arg = (u.arg + v.arg) / 2 := by
      rw [arg_principalSqrt (mul_ne_zero hu0 hv0), harg_mul]
    refine Or.inl (norm_sub_lt_norm_add_iff.mpr ?_)
    have hwpol : conj w = (‖w‖ : ℂ) * exp (((-w.arg : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
      rw [map_mul, conj_ofReal, ← exp_conj]; simp [neg_mul]
    have hrot : (((u + v) / 2) * conj w).re =
        ((‖u‖ + ‖v‖) * ‖w‖ * Real.cos ((u.arg - v.arg) / 2)) / 2 := by
      have h1 : u * conj w = ((‖u‖ * ‖w‖ : ℝ) : ℂ) *
          exp ((((u.arg - v.arg) / 2 : ℝ) : ℂ) * I) := by
        calc u * conj w = (‖u‖ * exp (u.arg * I)) * (‖w‖ * exp (((-w.arg : ℝ) : ℂ) * I)) := by
              conv_lhs => rw [← norm_mul_exp_arg_mul_I u]
              rw [hwpol]
          _ = ((‖u‖ * ‖w‖ : ℝ) : ℂ) * exp ((((u.arg - v.arg) / 2 : ℝ) : ℂ) * I) := by
              rw [show (‖u‖ : ℂ) * exp (u.arg * I) * (‖w‖ * exp (((-w.arg : ℝ) : ℂ) * I)) =
                (‖u‖ * ‖w‖) * (exp (u.arg * I) * exp (((-w.arg : ℝ) : ℂ) * I)) by ring, ← exp_add,
                hwarg]
              rw [ofReal_mul]; exact congrArg _ (congrArg exp (by push_cast; ring))
      have h2 : v * conj w = ((‖v‖ * ‖w‖ : ℝ) : ℂ) *
          exp ((((v.arg - u.arg) / 2 : ℝ) : ℂ) * I) := by
        calc v * conj w = (‖v‖ * exp (v.arg * I)) * (‖w‖ * exp (((-w.arg : ℝ) : ℂ) * I)) := by
              conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
              rw [hwpol]
          _ = ((‖v‖ * ‖w‖ : ℝ) : ℂ) * exp ((((v.arg - u.arg) / 2 : ℝ) : ℂ) * I) := by
              rw [show (‖v‖ : ℂ) * exp (v.arg * I) * (‖w‖ * exp (((-w.arg : ℝ) : ℂ) * I)) =
                (‖v‖ * ‖w‖) * (exp (v.arg * I) * exp (((-w.arg : ℝ) : ℂ) * I)) by ring, ← exp_add,
                hwarg]
              rw [ofReal_mul]; exact congrArg _ (congrArg exp (by push_cast; ring))
      have hcos : Real.cos ((v.arg - u.arg) / 2) = Real.cos ((u.arg - v.arg) / 2) := by
        rw [show (v.arg - u.arg) / 2 = -((u.arg - v.arg) / 2) by ring, Real.cos_neg]
      rw [show ((u + v) / 2) * conj w = (u * conj w + v * conj w) / 2 by ring, h1, h2,
        div_ofNat_re, add_re, mul_re, mul_re, ofReal_re, ofReal_im, ofReal_re, ofReal_im,
        zero_mul, zero_mul, sub_zero, sub_zero, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, hcos]
      ring
    rw [hrot]
    have hcos : 0 < Real.cos ((u.arg - v.arg) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hpos1 : 0 < ‖u‖ + ‖v‖ := add_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)
    have hpos2 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    positivity
  · -- u = i * s, v = i * t with s, t > 0
    have hueq : u = (u.im : ℂ) * I := by apply Complex.ext <;> simp [hu0r]
    have hveq : v = (v.im : ℂ) * I := by apply Complex.ext <;> simp [hv0r]
    have hprod : u * v = -(((u.im * v.im : ℝ) : ℂ)) := by
      rw [hueq, hveq]; push_cast; ring_nf; simp [I_sq]
    have hw : principalSqrt (u * v) = (√(u.im * v.im) : ℂ) * I := by
      rw [hprod]; exact principalSqrt_neg_ofReal (mul_pos hui hvi)
    have haeq : (u + v) / 2 = (((u.im + v.im) / 2 : ℝ) : ℂ) * I := by
      conv_lhs => rw [hueq, hveq]
      push_cast; ring
    refine Or.inl (norm_sub_lt_norm_add_iff.mpr ?_)
    rw [haeq, hw]
    have hre_eq : (((((u.im + v.im) / 2 : ℝ) : ℂ) * I) *
        conj ((√(u.im * v.im) : ℂ) * I)).re = ((u.im + v.im) / 2) * √(u.im * v.im) := by
      simp [mul_re]
    rw [hre_eq]
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos hui hvi))

private lemma ratio_step_identity {w : ℂ} (hw : 0 < w.re) :
    0 < (2 * w / (1 + w ^ 2)).re ∧
      (1 + w ^ 2 ≠ 0) ∧
      (2 * w / (1 + w ^ 2)).im = 2 * w.im * (1 - ‖w‖ ^ 2) / ‖1 + w ^ 2‖ ^ 2 := by
  have h1w : 1 + w ^ 2 ≠ 0 := by
    intro h
    have hsq : w ^ 2 = -1 := eq_neg_of_add_eq_zero_right h
    have hr : (w ^ 2).re = -1 := by rw [hsq]; simp
    have hi : (w ^ 2).im = 0 := by rw [hsq]; simp
    simp only [sq, mul_re, mul_im] at hr hi
    have hwy : w.im = 0 := by nlinarith
    nlinarith
  have hns : 0 < normSq (1 + w ^ 2) := normSq_pos.mpr h1w
  have hdiv : 2 * w / (1 + w ^ 2) =
      (2 * w * conj (1 + w ^ 2)) * (((normSq (1 + w ^ 2))⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, inv_def, ← mul_assoc]
  have hnum_re : (2 * w * conj (1 + w ^ 2)).re = 2 * w.re * (1 + ‖w‖ ^ 2) := by
    rw [Complex.sq_norm, normSq_apply]; simp [sq, mul_re, mul_im]; ring
  have hnum_im : (2 * w * conj (1 + w ^ 2)).im = 2 * w.im * (1 - ‖w‖ ^ 2) := by
    rw [Complex.sq_norm, normSq_apply]; simp [sq, mul_re, mul_im]; ring
  have hre : (2 * w / (1 + w ^ 2)).re = 2 * w.re * (1 + ‖w‖ ^ 2) / normSq (1 + w ^ 2) := by
    rw [hdiv, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hnum_re, div_eq_mul_inv]
  have him : (2 * w / (1 + w ^ 2)).im = 2 * w.im * (1 - ‖w‖ ^ 2) / normSq (1 + w ^ 2) := by
    rw [hdiv, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, hnum_im, div_eq_mul_inv]
  refine ⟨?_, h1w, ?_⟩
  · rw [hre]; positivity
  · rw [him, ← Complex.sq_norm]

private lemma normalized_right_step {a b a' b' : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : IsRightChoice a b) (ha' : a' = (a + b) / 2) (hb' : b' ^ 2 = a * b)
    (hr' : IsRightChoice a' b') :
    let z := b / a
    let w := principalSqrt z
    a' = a * ((1 + z) / 2) ∧ b' = a * w ∧
      0 < w.re ∧ 0 < (b' / a').re ∧ b' / a' = 2 * w / (1 + z) := by
  intro z w
  have hz : inPrincipalHalfPlane z := (isRightChoice_iff_div ha).mp hr
  have hz0 : z ≠ 0 := div_ne_zero hb ha
  have harg : w.arg ∈ Ioc (-(Real.pi / 4)) (Real.pi / 4) := by
    rw [arg_principalSqrt hz0]
    have hm := (inPrincipalHalfPlane_iff_arg.mp hz).2
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hwre : 0 < w.re := by
    have habs : |w.arg| < Real.pi / 2 := abs_lt.mpr
      ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2, Real.pi_pos]⟩
    exact (abs_arg_lt_pi_div_two_iff.mp habs).resolve_right (principalSqrt_ne_zero hz0)
  have ha'_eq : a' = a * ((1 + z) / 2) := by
    rw [ha']; dsimp only [z]; field_simp
  have hwsq : w ^ 2 = z := principalSqrt_sq z
  obtain ⟨hqre, h1z, _⟩ := ratio_step_identity hwre
  rw [hwsq] at hqre h1z
  have ha'0 : a' ≠ 0 := by
    rw [ha'_eq]; exact mul_ne_zero ha (div_ne_zero h1z two_ne_zero)
  have hcand_sq : (a * w) ^ 2 = a * b := by
    rw [mul_pow, hwsq]; dsimp only [z]; field_simp
  have hcand_div : (a * w) / a' = 2 * w / (1 + z) := by
    rw [ha'_eq, mul_div_mul_left _ _ ha]; field_simp
  have hcand_r : IsRightChoice a' (a * w) :=
    (isRightChoice_iff_div ha'0).mpr (Or.inl (by rw [hcand_div]; exact hqre))
  have hb'_eq : b' = a * w := by
    have h1 := optimalSqrt_unique ha'0 (mul_ne_zero ha hb) hb' hr'
    have h2 := optimalSqrt_unique ha'0 (mul_ne_zero ha hb) hcand_sq hcand_r
    exact h1.trans h2.symm
  refine ⟨ha'_eq, hb'_eq, hwre, ?_, ?_⟩
  · rw [hb'_eq, hcand_div]; exact hqre
  · rw [hb'_eq, hcand_div]

private lemma norm_sub_half_of_right {a b a' b' : ℂ}
    (ha' : a' = (a + b) / 2) (hb' : b' ^ 2 = a * b) (hr' : IsRightChoice a' b') :
    ‖a' - b'‖ ≤ ‖a - b‖ / 2 := by
  have hle : ‖a' - b'‖ ≤ ‖a' + b'‖ := isRightChoice_norm_le hr'
  have hfac : (a' - b') * (a' + b') = ((a - b) / 2) ^ 2 := by
    calc (a' - b') * (a' + b') = a' ^ 2 - b' ^ 2 := by ring
      _ = ((a + b) / 2) ^ 2 - a * b := by rw [ha', hb']
      _ = ((a - b) / 2) ^ 2 := by ring
  have hnm : ‖a' - b'‖ * ‖a' + b'‖ = (‖a - b‖ / 2) ^ 2 := by
    rw [← norm_mul, hfac, norm_pow, norm_div, Complex.norm_ofNat]
  have hsq : ‖a' - b'‖ ^ 2 ≤ (‖a - b‖ / 2) ^ 2 := by
    nlinarith [norm_nonneg (a' - b')]
  nlinarith [norm_nonneg (a' - b'), norm_nonneg (a - b)]

/-- Every good AGM sequence starting from `(a, b) ∈ D` stays in `D` at every step and converges
to a unique nonzero complex limit `L ≠ 0`. -/
theorem good_agm_converges {a b : ℂ} (hv : IsValidPair a b) {seq : ℕ → ℂ × ℂ}
    (hg : IsGoodAGMSeq a b seq) :
    (∀ n : ℕ, IsValidPair (seq n).1 (seq n).2) ∧ ∃ L : ℂ, L ≠ 0 ∧ HasAGM seq L := by
  rcases hg with ⟨hs, N, hN1, hright⟩
  have hval := isAGMSeq_isValidPair hv hs
  refine ⟨hval, ?_⟩
  have hdiff : ∀ k : ℕ, ‖(seq (N + k)).1 - (seq (N + k)).2‖ ≤
      (1 / 2 : ℝ) ^ k * ‖(seq N).1 - (seq N).2‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := norm_sub_half_of_right (hs.2 (N + k)).1 (hs.2 (N + k)).2
        (hright (N + k + 1) (by omega))
      rw [show N + (k + 1) = N + k + 1 by omega, pow_succ]
      linarith
  -- Use cauchySeq_of_le_geometric on shifted sequence `fun k => (seq (N + k)).1`
  have hcauchy_shift : CauchySeq (fun k : ℕ => (seq (N + k)).1) := by
    refine cauchySeq_of_le_geometric (1 / 2) (‖(seq N).1 - (seq N).2‖ / 2) (by norm_num) ?_
    intro k
    have heq : (seq (N + k)).1 - (seq (N + (k + 1))).1 =
        ((seq (N + k)).1 - (seq (N + k)).2) / 2 := by
      rw [show N + (k + 1) = N + k + 1 by omega, (hs.2 (N + k)).1]; ring
    rw [dist_eq_norm, heq, norm_div, Complex.norm_ofNat]
    have := hdiff k
    linarith
  obtain ⟨L, hL_shift⟩ := cauchySeq_tendsto_of_complete hcauchy_shift
  have hLa : Tendsto (fun n : ℕ => (seq n).1) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat N).mp (by simpa [add_comm] using hL_shift)
  have hdiff_zero : Tendsto (fun k : ℕ => (seq (N + k)).1 - (seq (N + k)).2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall hdiff) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const
      ‖(seq N).1 - (seq N).2‖
  have hLb_shift : Tendsto (fun k : ℕ => (seq (N + k)).2) atTop (𝓝 L) := by
    have := hL_shift.sub hdiff_zero
    simpa using this
  have hLb : Tendsto (fun n : ℕ => (seq n).2) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat N).mp (by simpa [add_comm] using hLb_shift)
  refine ⟨L, ?_, hLa, hLb⟩
  -- Nonvanishing of L via normalized real-part lower bound starting at N + 1
  have haN : (seq N).1 ≠ 0 := (hval N).1
  have hbN : (seq N).2 ≠ 0 := (hval N).2.1
  obtain ⟨ha1, hb1, hwre, _, _⟩ := normalized_right_step haN hbN (hright N le_rfl)
    (hs.2 N).1 (hs.2 N).2 (hright (N + 1) (by omega))
  let u : ℕ → ℂ := fun k => (seq (N + 1 + k)).1 / (seq N).1
  let v : ℕ → ℂ := fun k => (seq (N + 1 + k)).2 / (seq N).1
  have hu0 : 0 < (u 0).re := by
    have heq : u 0 = (1 + (seq N).2 / (seq N).1) / 2 := by
      dsimp only [u]; rw [add_zero, ha1, mul_div_cancel_left₀ _ haN]
    rw [heq]
    have hzre := inPrincipalHalfPlane_re_nonneg
      ((isRightChoice_iff_div haN).mp (hright N le_rfl))
    simp; linarith
  have hv0 : 0 < (v 0).re := by
    have heq : v 0 = principalSqrt ((seq N).2 / (seq N).1) := by
      dsimp only [v]; rw [add_zero, hb1, mul_div_cancel_left₀ _ haN]
    rw [heq]; exact hwre
  let c : ℝ := min (u 0).re (v 0).re
  have hc : 0 < c := lt_min hu0 hv0
  have hge : ∀ k : ℕ, c ≤ (u k).re ∧ c ≤ (v k).re := by
    intro k
    induction k with
    | zero => exact ⟨min_le_left _ _, min_le_right _ _⟩
    | succ k ih =>
      have hure : 0 < (u k).re := lt_of_lt_of_le hc ih.1
      have hvre : 0 < (v k).re := lt_of_lt_of_le hc ih.2
      have huk_eq : u (k + 1) = (u k + v k) / 2 := by
        dsimp only [u, v]
        rw [show N + 1 + (k + 1) = N + 1 + k + 1 by omega, (hs.2 (N + 1 + k)).1]
        ring
      have hvk_sq : v (k + 1) ^ 2 = u k * v k := by
        dsimp only [u, v]
        rw [show N + 1 + (k + 1) = N + 1 + k + 1 by omega, div_pow, (hs.2 (N + 1 + k)).2]
        field_simp
      have hvk_r : IsRightChoice (u (k + 1)) (v (k + 1)) := by
        have hnk := hval (N + 1 + (k + 1))
        have hu10 : u (k + 1) ≠ 0 := div_ne_zero hnk.1 haN
        rw [isRightChoice_iff_div hu10]
        have hq : v (k + 1) / u (k + 1) =
            (seq (N + 1 + (k + 1))).2 / (seq (N + 1 + (k + 1))).1 :=
          div_div_div_cancel_right₀ haN _ _
        rw [hq]
        exact (isRightChoice_iff_div hnk.1).mp (hright (N + 1 + (k + 1)) (by omega))
      obtain ⟨_, hpw_re, hpw_r⟩ := step_right_of_re_pos hure hvre
      have hu10 : u (k + 1) ≠ 0 := by
        intro h0; have : (u (k + 1)).re = 0 := by simp [h0]
        rw [huk_eq] at this; simp at this; linarith
      have hu0' : u k ≠ 0 := by intro h0; simp [h0] at hure
      have hv0' : v k ≠ 0 := by intro h0; simp [h0] at hvre
      have hvk_eq : v (k + 1) = principalSqrt (u k * v k) := by
        have h1 := optimalSqrt_unique hu10 (mul_ne_zero hu0' hv0') hvk_sq hvk_r
        have h2 := optimalSqrt_unique hu10 (mul_ne_zero hu0' hv0')
          (principalSqrt_sq _) (huk_eq.symm ▸ hpw_r)
        exact h1.trans h2.symm
      have hure1 : c ≤ (u (k + 1)).re := by rw [huk_eq]; simp; linarith [ih.1, ih.2]
      have hvre1 : c ≤ (v (k + 1)).re := by
        have hm := re_sqrt_ge_min hure hvre (by rw [hvk_eq]; exact hpw_re.le) hvk_sq
        exact le_trans (le_min ih.1 ih.2) hm
      exact ⟨hure1, hvre1⟩
  have hutend : Tendsto (fun k : ℕ => (u k).re) atTop (𝓝 ((L / (seq N).1).re)) := by
    have hs1 : Tendsto (fun k : ℕ => (seq (N + 1 + k)).1) atTop (𝓝 L) := by
      simpa only [add_comm (N + 1)] using (tendsto_add_atTop_iff_nat (N + 1)).mpr hLa
    exact Complex.continuous_re.continuousAt.tendsto.comp (hs1.div_const (seq N).1)
  have hLre : c ≤ (L / (seq N).1).re :=
    ge_of_tendsto hutend (Eventually.of_forall fun k => (hge k).1)
  intro hL0
  rw [hL0, zero_div, zero_re] at hLre
  linarith

private lemma hasAGM_limUnder {seq : ℕ → ℂ × ℂ} {L : ℂ} (h : HasAGM seq L) :
    limUnder atTop (fun n => (seq n).1) = L :=
  h.1.limUnder_eq

/-- For every `(a, b) ∈ D`, the optimal AGM iteration `agoSeq a b` is good (making the right
choice at every step `n ≥ 1`) and converges to `ago a b ≠ 0`. -/
theorem ago_isGood_and_converges {a b : ℂ} (hv : IsValidPair a b) :
    IsGoodAGMSeq a b (agoSeq a b) ∧ ago a b ≠ 0 ∧ HasAGM (agoSeq a b) (ago a b) := by
  have hg : IsGoodAGMSeq a b (agoSeq a b) :=
    ⟨agoSeq_isAGMSeq a b, 1, le_rfl, fun _ hn => agoSeq_isRightChoice hv hn⟩
  obtain ⟨_, L, hL0, hL⟩ := good_agm_converges hv hg
  have heq : ago a b = L := hasAGM_limUnder hL
  exact ⟨hg, heq ▸ hL0, heq ▸ hL⟩

/-- For every `(a, b) ∈ D`, the principal AGM iteration `agpSeq a b` is a good AGM sequence and
converges to `agp a b ≠ 0`. -/
theorem agp_isGood_and_converges {a b : ℂ} (hv : IsValidPair a b) :
    IsGoodAGMSeq a b (agpSeq a b) ∧ agp a b ≠ 0 ∧ HasAGM (agpSeq a b) (agp a b) := by
  have hs := agpSeq_isAGMSeq a b
  have hval := isAGMSeq_isValidPair hv hs
  have hbp : ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agpSeq a b n).2 :=
    fun n hn => agpSeq_inPrincipalHalfPlane hv hn
  have hg : IsGoodAGMSeq a b (agpSeq a b) := by
    refine ⟨hs, ?_⟩
    by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ inPrincipalHalfPlane (agpSeq a b m).1
    · obtain ⟨m, hm1, hma⟩ := hex
      have hall : ∀ k : ℕ, inPrincipalHalfPlane (agpSeq a b (m + k)).1 ∧
          (1 ≤ k → IsRightChoice (agpSeq a b (m + k)).1 (agpSeq a b (m + k)).2) := by
        intro k
        induction k with
        | zero => exact ⟨hma, fun h => absurd h (by omega)⟩
        | succ k ih =>
          have hstep := step_right_of_inPrincipalHalfPlane ih.1 (hbp (m + k) (by omega))
          rw [show m + (k + 1) = m + k + 1 by omega, agpSeq_succ]
          exact ⟨hstep.1, fun _ => hstep.2.2⟩
      refine ⟨m + 1, by omega, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
      exact (hall k).2 (by omega)
    · push Not at hex
      -- First show a_n.re < 0 for every n ≥ 1
      have haneg : ∀ n : ℕ, 1 ≤ n → (agpSeq a b n).1.re < 0 := by
        intro n hn
        have hna := hex n hn
        have hle : (agpSeq a b n).1.re ≤ 0 := by
          by_contra hpos; exact hna (Or.inl (lt_of_not_ge hpos))
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hbre0 : 0 ≤ (agpSeq a b n).2.re := inPrincipalHalfPlane_re_nonneg (hbp n hn)
          have ha1re : (agpSeq a b (n + 1)).1.re = (agpSeq a b n).2.re / 2 := by
            rw [agpSeq_succ]; dsimp [agpStep]; simp [heq]
          have hna1 := hex (n + 1) (by omega)
          have hb0 : (agpSeq a b n).2.re = 0 := by
            by_contra hne
            have hpos : 0 < (agpSeq a b n).2.re := lt_of_le_of_ne hbre0 (Ne.symm hne)
            exact hna1 (Or.inl (by rw [ha1re]; linarith))
          have hbi : 0 < (agpSeq a b n).2.im :=
            (hbp n hn).resolve_left (by linarith) |>.2
          have hai : (agpSeq a b n).1.im < 0 := by
            have hle_i : (agpSeq a b n).1.im ≤ 0 := by
              by_contra hpi; exact hna (Or.inr ⟨heq, lt_of_not_ge hpi⟩)
            refine lt_of_le_of_ne hle_i fun hi0 => (hval n).1 (Complex.ext heq hi0)
          have hprod : (agpSeq a b n).1 * (agpSeq a b n).2 =
              ((-(agpSeq a b n).1.im * (agpSeq a b n).2.im : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [heq, hb0]
          have hpos_p : 0 < -(agpSeq a b n).1.im * (agpSeq a b n).2.im :=
            mul_pos (neg_pos.mpr hai) hbi
          have hb1re : 0 < (agpSeq a b (n + 1)).2.re := by
            rw [agpSeq_succ]; dsimp [agpStep]
            rw [hprod, principalSqrt_ofReal hpos_p.le, ofReal_re]
            exact Real.sqrt_pos.mpr hpos_p
          have ha2re : 0 < (agpSeq a b (n + 2)).1.re := by
            have : (agpSeq a b (n + 2)).1.re =
                ((agpSeq a b (n + 1)).1.re + (agpSeq a b (n + 1)).2.re) / 2 := by
              rw [show n + 2 = n + 1 + 1 by omega, agpSeq_succ]; dsimp [agpStep]; simp
            rw [this, ha1re, hb0]; linarith
          exact hex (n + 2) (by omega) (Or.inl ha2re)
      -- Normalized quantities: e_n = -a_n.re > 0, M_n = ‖b_n‖ / e_n satisfies M_{n+1} ≥ 2 √M_n
      let e : ℕ → ℝ := fun n => -(agpSeq a b n).1.re
      let M : ℕ → ℝ := fun n => ‖(agpSeq a b n).2‖ / e n
      have he_pos : ∀ n, 1 ≤ n → 0 < e n := fun n hn => neg_pos.mpr (haneg n hn)
      have hb_lt_e : ∀ n, 1 ≤ n → 0 ≤ (agpSeq a b n).2.re ∧ (agpSeq a b n).2.re < e n := by
        intro n hn
        refine ⟨inPrincipalHalfPlane_re_nonneg (hbp n hn), ?_⟩
        have h1 := haneg (n + 1) (by omega)
        rw [agpSeq_succ] at h1; dsimp [agpStep] at h1
        simp only [add_re, div_ofNat_re] at h1
        dsimp only [e]; linarith
      have he_half : ∀ n, 1 ≤ n → e (n + 1) ≤ e n / 2 := by
        intro n hn
        have hb0 := (hb_lt_e n hn).1
        dsimp only [e]
        rw [agpSeq_succ]; dsimp [agpStep]; simp only [add_re, div_ofNat_re]; linarith
      have hM_pos : ∀ n, 1 ≤ n → 0 < M n := fun n hn =>
        div_pos (norm_pos_iff.mpr (hval n).2.1) (he_pos n hn)
      have hM_step : ∀ n, 1 ≤ n → 2 * √(M n) ≤ M (n + 1) := by
        intro n hn
        have hep := he_pos n hn
        have he1p := he_pos (n + 1) (by omega)
        have han : e n ≤ ‖(agpSeq a b n).1‖ := by
          have := Complex.abs_re_le_norm (agpSeq a b n).1
          rw [abs_of_neg (haneg n hn)] at this; exact this
        have hbn : ‖(agpSeq a b (n + 1)).2‖ = √(‖(agpSeq a b n).1‖ * ‖(agpSeq a b n).2‖) := by
          rw [agpSeq_succ]; dsimp [agpStep]; rw [norm_principalSqrt, norm_mul]
        have hge1 : √(e n * ‖(agpSeq a b n).2‖) ≤ ‖(agpSeq a b (n + 1)).2‖ := by
          rw [hbn]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right han (norm_nonneg _))
        have hident : √(e n * ‖(agpSeq a b n).2‖) = e n * √(M n) := by
          dsimp only [M]
          rw [show e n * ‖(agpSeq a b n).2‖ = e n ^ 2 * (‖(agpSeq a b n).2‖ / e n) by field_simp,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hep.le]
        rw [hident] at hge1
        have hhalf := he_half n hn
        dsimp only [M]
        rw [le_div_iff₀ he1p]
        have hsm : 0 ≤ √(M n) := Real.sqrt_nonneg _
        nlinarith
      -- Deduce ∃ N₀ ≥ 1, ∀ n ≥ N₀, 3 < M n
      have hM_gt3 : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → 3 < M n := by
        have hlog : ∀ k : ℕ, Real.log (M (1 + k) / 4) ≥
            (1 / 2 : ℝ) ^ k * Real.log (M 1 / 4) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hmk := hM_pos (1 + k) (by omega)
            have hst := hM_step (1 + k) (by omega)
            have hdiv : √(M (1 + k) / 4) ≤ M (1 + (k + 1)) / 4 := by
              have hsq4 : √(4 : ℝ) = 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              rw [Real.sqrt_div hmk.le, hsq4,
                show 1 + (k + 1) = 1 + k + 1 by omega]
              linarith
            have hlg := Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hdiv
            rw [Real.log_sqrt (by positivity)] at hlg
            rw [pow_succ]
            linarith
        have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * Real.log (M 1 / 4)) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const
            (Real.log (M 1 / 4))
        have hlt0 : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
        obtain ⟨K, hK⟩ := (tendsto_order.mp htend).1 _ hlt0 |> eventually_atTop.mp
        refine ⟨1 + K, by omega, fun n hn => ?_⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
        have h1 : Real.log (3 / 4 : ℝ) < Real.log (M (1 + j) / 4) :=
          lt_of_lt_of_le (hK j (by omega)) (hlog j)
        have h2 : (3 / 4 : ℝ) < M (1 + j) / 4 :=
          (Real.log_lt_log_iff (by norm_num) (div_pos (hM_pos (1 + j) (by omega))
            (by norm_num))).mp h1
        linarith
      obtain ⟨N₀, hN₀1, hN₀⟩ := hM_gt3
      -- Opposite-sign bound: if a_n.im * b_n.im ≤ 0, then |a_n.im| * |b_n.im| < (3/4) * (e n)^2
      have hopp : ∀ n, 1 ≤ n → (agpSeq a b n).1.im * (agpSeq a b n).2.im ≤ 0 →
          |(agpSeq a b n).1.im| * |(agpSeq a b n).2.im| < (3 / 4 : ℝ) * e n ^ 2 := by
        intro n hn hle
        have hsq : (agpSeq a b (n + 1)).2 ^ 2 = (agpSeq a b n).1 * (agpSeq a b n).2 :=
          (hs.2 n).2
        have h2 := re_sq_of_sq_eq hsq
        rw [norm_mul, mul_re] at h2
        have hna : |(agpSeq a b n).1.im| ≤ ‖(agpSeq a b n).1‖ := Complex.abs_im_le_norm _
        have hnb : |(agpSeq a b n).2.im| ≤ ‖(agpSeq a b n).2‖ := Complex.abs_im_le_norm _
        have hnm : |(agpSeq a b n).1.im| * |(agpSeq a b n).2.im| ≤
            ‖(agpSeq a b n).1‖ * ‖(agpSeq a b n).2‖ :=
          mul_le_mul hna hnb (abs_nonneg _) (norm_nonneg _)
        have habs : |(agpSeq a b n).1.im| * |(agpSeq a b n).2.im| =
            -((agpSeq a b n).1.im * (agpSeq a b n).2.im) := by
          rw [← abs_mul, abs_of_nonpos hle]
        have hb1 : (agpSeq a b (n + 1)).2.re < e n / 2 :=
          lt_of_lt_of_le (hb_lt_e (n + 1) (by omega)).2 (he_half n hn)
        have hb1_0 : 0 ≤ (agpSeq a b (n + 1)).2.re := (hb_lt_e (n + 1) (by omega)).1
        have hb1_sq : (agpSeq a b (n + 1)).2.re ^ 2 < e n ^ 2 / 4 := by
          nlinarith [he_pos n hn]
        have hrb : -(e n ^ 2) < (agpSeq a b n).1.re * (agpSeq a b n).2.re := by
          have ⟨h0, hlt⟩ := hb_lt_e n hn
          have : (agpSeq a b n).1.re = -e n := by simp [e]
          rw [this]; nlinarith [he_pos n hn]
        nlinarith
      -- For every n ≥ N₀, |b_n.im| > (5/2) * e n (in fact > 2√2 * e n)
      have hbim : ∀ n, N₀ ≤ n → (28 / 10 : ℝ) * e n < |(agpSeq a b n).2.im| := by
        intro n hn
        have hn1 : 1 ≤ n := le_trans hN₀1 hn
        have hep := he_pos n hn1
        have hm3 : 3 * e n < ‖(agpSeq a b n).2‖ := by
          have := hN₀ n hn; dsimp only [M] at this; rwa [lt_div_iff₀ hep] at this
        have hnsq : ‖(agpSeq a b n).2‖ ^ 2 =
            (agpSeq a b n).2.re ^ 2 + |(agpSeq a b n).2.im| ^ 2 := by
          rw [sq_abs, Complex.sq_norm, normSq_apply]; ring
        have ⟨hbr0, hbr⟩ := hb_lt_e n hn1
        have him2 : (28 / 10 * e n) ^ 2 < |(agpSeq a b n).2.im| ^ 2 := by nlinarith
        nlinarith [abs_nonneg (agpSeq a b n).2.im]
      -- Show ∀ n ≥ N₀ + 1, (5/2) * e n < |a_n.im| and IsRightChoice a_n b_n
      have haim : ∀ n, N₀ + 1 ≤ n → (5 / 2 : ℝ) * e n < |(agpSeq a b n).1.im| := by
        intro n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N₀ + 1 ≤ n by omega)
        have hstep_a : ∀ m, N₀ ≤ m → (5 / 2 : ℝ) * e (m + 1) < |(agpSeq a b (m + 1)).1.im| := by
          intro m hm
          have hm1 : 1 ≤ m := le_trans hN₀1 hm
          have hep := he_pos m hm1
          have hbm := hbim m hm
          have ha1im : (agpSeq a b (m + 1)).1.im =
              ((agpSeq a b m).1.im + (agpSeq a b m).2.im) / 2 := by
            rw [agpSeq_succ]; dsimp [agpStep]; simp
          have he1 := he_half m hm1
          by_cases hsgn : 0 < (agpSeq a b m).1.im * (agpSeq a b m).2.im
          · have hsame : |(agpSeq a b m).2.im| ≤ |(agpSeq a b m).1.im + (agpSeq a b m).2.im| := by
              rcases mul_pos_iff.mp hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [abs_of_pos h2, abs_of_pos (by linarith)]; linarith
              · rw [abs_of_neg h2, abs_of_neg (by linarith)]; linarith
            rw [ha1im, abs_div, show |(2 : ℝ)| = 2 by norm_num]
            linarith
          · push Not at hsgn
            have ho := hopp m hm1 hsgn
            have hasmall : |(agpSeq a b m).1.im| < (3 / 10 : ℝ) * e m := by
              nlinarith [abs_nonneg (agpSeq a b m).1.im]
            have htri : |(agpSeq a b m).2.im| - |(agpSeq a b m).1.im| ≤
                |(agpSeq a b m).1.im + (agpSeq a b m).2.im| := by
              have := abs_sub_abs_le_abs_sub (agpSeq a b m).2.im (-(agpSeq a b m).1.im)
              simpa [add_comm] using this
            rw [ha1im, abs_div, show |(2 : ℝ)| = 2 by norm_num]
            linarith
        simpa [show N₀ + 1 + k = (N₀ + k) + 1 by omega] using hstep_a (N₀ + k) (by omega)
      refine ⟨N₀ + 1, by omega, fun n hn => Or.inl (norm_sub_lt_norm_add_iff.mpr ?_)⟩
      have hn1 : 1 ≤ n := by omega
      have hep := he_pos n hn1
      have ha_gt := haim n hn
      have hb_gt := hbim n (by omega)
      have hsgn : 0 < (agpSeq a b n).1.im * (agpSeq a b n).2.im := by
        by_contra hle
        push Not at hle
        have ho := hopp n hn1 hle
        have hprod : (5 / 2 * e n) * (28 / 10 * e n) <
            |(agpSeq a b n).1.im| * |(agpSeq a b n).2.im| :=
          mul_lt_mul'' ha_gt hb_gt (by positivity) (by positivity)
        nlinarith
      have hprod_im : (5 / 2 * e n) * (28 / 10 * e n) <
          (agpSeq a b n).1.im * (agpSeq a b n).2.im := by
        rw [← abs_of_pos hsgn, abs_mul]
        exact mul_lt_mul'' ha_gt hb_gt (by positivity) (by positivity)
      have ⟨hbr0, hbr⟩ := hb_lt_e n hn1
      have hre_mul : ((agpSeq a b n).1 * conj (agpSeq a b n).2).re =
          (agpSeq a b n).1.re * (agpSeq a b n).2.re +
            (agpSeq a b n).1.im * (agpSeq a b n).2.im := by
        simp [mul_re]
      rw [hre_mul]
      have hare : (agpSeq a b n).1.re = -e n := by simp [e]
      rw [hare]
      nlinarith
  obtain ⟨_, L, hL0, hL⟩ := good_agm_converges hv hg
  have heq : agp a b = L := hasAGM_limUnder hL
  exact ⟨hg, heq ▸ hL0, heq ▸ hL⟩

private lemma agoSeq_mul_left {c a b : ℂ} (hc : c ≠ 0) (hv : IsValidPair a b) :
    ∀ n : ℕ, agoSeq (c * a) (c * b) n = (c * (agoSeq a b n).1, c * (agoSeq a b n).2)
  | 0 => rfl
  | n + 1 => by
    have ih := agoSeq_mul_left hc hv n
    have hn := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) n
    have hn1 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (n + 1)
    rw [agoSeq_succ, ih, agoSeq_succ]
    dsimp only [agoStep]
    have ha' : (c * (agoSeq a b n).1 + c * (agoSeq a b n).2) / 2 =
        c * (((agoSeq a b n).1 + (agoSeq a b n).2) / 2) := by ring
    have ha0 : ((agoSeq a b n).1 + (agoSeq a b n).2) / 2 ≠ 0 := by
      have := hn1.1; rwa [agoSeq_succ] at this
    have hp0 : (agoSeq a b n).1 * (agoSeq a b n).2 ≠ 0 := mul_ne_zero hn.1 hn.2.1
    rw [ha']
    refine Prod.ext rfl ?_
    rw [optimalSqrt_eq_mul_principalSqrt (mul_ne_zero hc ha0)
        (by rw [show c * (agoSeq a b n).1 * (c * (agoSeq a b n).2) =
          c ^ 2 * ((agoSeq a b n).1 * (agoSeq a b n).2) by ring]
            exact mul_ne_zero (pow_ne_zero 2 hc) hp0),
      optimalSqrt_eq_mul_principalSqrt ha0 hp0]
    have hq : c * (agoSeq a b n).1 * (c * (agoSeq a b n).2) / (c * (((agoSeq a b n).1 +
        (agoSeq a b n).2) / 2)) ^ 2 = (agoSeq a b n).1 * (agoSeq a b n).2 /
        (((agoSeq a b n).1 + (agoSeq a b n).2) / 2) ^ 2 := by
      field_simp
    rw [hq, mul_assoc]

private lemma isValidPair_mul_left {c a b : ℂ} (hc : c ≠ 0) (hv : IsValidPair a b) :
    IsValidPair (c * a) (c * b) := by
  rcases hv with ⟨ha, hb, hne, hneg⟩
  refine ⟨mul_ne_zero hc ha, mul_ne_zero hc hb,
    fun h => hne (mul_left_cancel₀ hc h),
    fun h => hneg (mul_left_cancel₀ hc (by linear_combination h))⟩

private lemma isValidPair_symm {a b : ℂ} (hv : IsValidPair a b) : IsValidPair b a :=
  ⟨hv.2.1, hv.1, hv.2.2.1.symm, fun h => hv.2.2.2 (by rw [h, neg_neg])⟩

/-- Full complex homogeneity of the optimal AGM: `ago (c * a) (c * b) = c * ago a b` for every
`c ∈ ℂ \ {0}` and `(a, b) ∈ D`. -/
theorem ago_mul_left {c a b : ℂ} (hc : c ≠ 0) (hv : IsValidPair a b) :
    ago (c * a) (c * b) = c * ago a b := by
  have hL := (ago_isGood_and_converges hv).2.2.1
  have hLc : Tendsto (fun n => (agoSeq (c * a) (c * b) n).1) atTop (𝓝 (c * ago a b)) := by
    have : (fun n => (agoSeq (c * a) (c * b) n).1) = fun n => c * (agoSeq a b n).1 :=
      funext fun n => congrArg Prod.fst (agoSeq_mul_left hc hv n)
    rw [this]
    exact hL.const_mul c
  exact hLc.limUnder_eq

private lemma agpSeq_pos_mul {r : ℝ} (hr : 0 < r) (a b : ℂ) :
    ∀ n : ℕ, agpSeq ((r : ℂ) * a) ((r : ℂ) * b) n =
      ((r : ℂ) * (agpSeq a b n).1, (r : ℂ) * (agpSeq a b n).2)
  | 0 => rfl
  | n + 1 => by
    rw [agpSeq_succ, agpSeq_pos_mul hr a b n, agpSeq_succ]
    dsimp only [agpStep]
    refine Prod.ext (by ring) ?_
    by_cases hp : (agpSeq a b n).1 * (agpSeq a b n).2 = 0
    · have : (r : ℂ) * (agpSeq a b n).1 * ((r : ℂ) * (agpSeq a b n).2) = 0 := by
        linear_combination (r : ℂ) ^ 2 * hp
      rw [this, hp, principalSqrt_zero, mul_zero]
    · symm
      apply principalSqrt_unique
      · rw [mul_pow, principalSqrt_sq]; ring
      · exact (inPrincipalHalfPlane_ofReal_mul hr).mpr (principalSqrt_inPrincipalHalfPlane hp)

/-- Symmetry of both the principal AGM and the optimal AGM on `ℂ²`. -/
theorem agp_and_ago_symm (a b : ℂ) : agp a b = agp b a ∧ ago a b = ago b a := by
  have h1 : ∀ n : ℕ, agpSeq a b (n + 1) = agpSeq b a (n + 1) := by
    intro n
    induction n with
    | zero => simp [agpSeq, agpStep, add_comm, mul_comm]
    | succ n ih => rw [agpSeq_succ, ih, ← agpSeq_succ]
  have h2 : ∀ n : ℕ, agoSeq a b (n + 1) = agoSeq b a (n + 1) := by
    intro n
    induction n with
    | zero => simp [agoSeq, agoStep, add_comm, mul_comm]
    | succ n ih => rw [agoSeq_succ, ih, ← agoSeq_succ]
  constructor
  · dsimp only [agp, limUnder]
    congr 1
    exact Filter.map_congr (eventually_atTop.mpr ⟨1, fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      exact congrArg Prod.fst (h1 k)⟩)
  · dsimp only [ago, limUnder]
    congr 1
    exact Filter.map_congr (eventually_atTop.mpr ⟨1, fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      exact congrArg Prod.fst (h2 k)⟩)

/-! ## Section 4: Monotone `(X, Y, Z)` Cone Dominance and Exact Sign-History Injectivity -/

private structure ConeTriple where
  x : ℝ
  y : ℝ
  z : ℝ

private noncomputable def pairTriple (p : ℂ × ℂ) : ConeTriple :=
  ⟨‖p.1‖ ^ 2 + ‖p.2‖ ^ 2, 2 * ‖p.1‖ * ‖p.2‖, 2 * (p.1 * conj p.2).re⟩

private noncomputable def coneStep (t : ConeTriple) : ConeTriple :=
  ⟨(t.x + 2 * t.y + t.z) / 4,
   √(2 * t.y * (t.x + t.z)) / 2,
   √((t.x + t.y) * (t.y + t.z)) / 2⟩

private def ConeLE (s t : ConeTriple) : Prop :=
  s.x ≤ t.x ∧ s.y ≤ t.y ∧ s.z ≤ t.z

private noncomputable def coneScale (c : ℝ) (t : ConeTriple) : ConeTriple :=
  ⟨c * t.x, c * t.y, c * t.z⟩

private lemma pairTriple_bounds (p : ℂ × ℂ) :
    0 ≤ (pairTriple p).y ∧ (pairTriple p).y ≤ (pairTriple p).x ∧
      |(pairTriple p).z| ≤ (pairTriple p).y := by
  dsimp only [pairTriple]
  refine ⟨by positivity, by nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)], ?_⟩
  have h1 : |(p.1 * conj p.2).re| ≤ ‖p.1 * conj p.2‖ := Complex.abs_re_le_norm _
  rw [norm_mul, norm_conj] at h1
  rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  linarith

private lemma pairTriple_step {a b a' b' : ℂ}
    (ha' : a' = (a + b) / 2) (hb' : b' ^ 2 = a * b) :
    (pairTriple (a', b')).x = (coneStep (pairTriple (a, b))).x ∧
      (pairTriple (a', b')).y = (coneStep (pairTriple (a, b))).y ∧
      |(pairTriple (a', b')).z| = (coneStep (pairTriple (a, b))).z := by
  have ha'2 : 4 * ‖a'‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re := by
    rw [ha', norm_div, Complex.norm_ofNat, div_pow]
    have : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re := by
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
      ring
    linarith
  have hb'2 : ‖b'‖ ^ 2 = ‖a‖ * ‖b‖ := by
    rw [← norm_pow, hb', norm_mul]
  have hx : (pairTriple (a', b')).x = (coneStep (pairTriple (a, b))).x := by
    dsimp only [pairTriple, coneStep]; linarith
  have hy : (pairTriple (a', b')).y = (coneStep (pairTriple (a, b))).y := by
    dsimp only [pairTriple, coneStep]
    have hnn : 0 ≤ 2 * ‖a'‖ * ‖b'‖ := by positivity
    have hsq : 2 * (2 * ‖a‖ * ‖b‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re) =
        (4 * ‖a'‖ * ‖b'‖) ^ 2 := by
      calc 2 * (2 * ‖a‖ * ‖b‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re)
          = 4 * (‖a‖ * ‖b‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re) := by ring
        _ = 4 * ‖b'‖ ^ 2 * (4 * ‖a'‖ ^ 2) := by rw [hb'2, ha'2]
        _ = (4 * ‖a'‖ * ‖b'‖) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]; ring
  have hz : |(pairTriple (a', b')).z| = (coneStep (pairTriple (a, b))).z := by
    dsimp only [pairTriple, coneStep]
    -- Algebraic identity: 4 * ((a' * conj b').re)^2 = (X + Y)(Y + Z) / 4
    have hident : (2 * (a' * conj b').re) ^ 2 =
        ((‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ‖a‖ * ‖b‖) *
          (2 * ‖a‖ * ‖b‖ + 2 * (a * conj b).re)) / 4 := by
      have hlhs : 4 * (a' * conj b').re ^ 2 =
          2 * ‖a'‖ ^ 2 * ‖b'‖ ^ 2 + 2 * ((a' ^ 2) * conj (b' ^ 2)).re := by
        simp only [Complex.sq_norm, normSq_apply]
        simp only [sq, mul_re, mul_im, conj_re, conj_im]
        ring
      have hprod : ((a' ^ 2) * conj (b' ^ 2)).re =
          ((‖a‖ ^ 2 + ‖b‖ ^ 2) * (a * conj b).re + 2 * ‖a‖ ^ 2 * ‖b‖ ^ 2) / 4 := by
        rw [ha', hb']
        have hre_div : ∀ z : ℂ, (z / 4).re = z.re / 4 := fun z => by
          rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, div_ofReal_re]
        rw [div_pow, show (2 : ℂ) ^ 2 = 4 by norm_num, div_mul_eq_mul_div, hre_div]
        simp only [Complex.sq_norm, normSq_apply]
        simp only [sq, mul_re, mul_im, add_re, add_im, conj_re, conj_im]
        ring
      have hrhs : (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ‖a‖ * ‖b‖) *
          (2 * ‖a‖ * ‖b‖ + 2 * (a * conj b).re) =
          8 * ‖a'‖ ^ 2 * ‖b'‖ ^ 2 + 8 * ((a' ^ 2) * conj (b' ^ 2)).re := by
        rw [hprod]
        have h1 : 8 * ‖a'‖ ^ 2 * ‖b'‖ ^ 2 =
            2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re) * (‖a‖ * ‖b‖) := by
          calc 8 * ‖a'‖ ^ 2 * ‖b'‖ ^ 2 = 2 * (4 * ‖a'‖ ^ 2) * ‖b'‖ ^ 2 := by ring
            _ = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re) * (‖a‖ * ‖b‖) := by
              rw [ha'2, hb'2]
        rw [h1]; ring
      linarith
    have hnn : 0 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ‖a‖ * ‖b‖) *
        (2 * ‖a‖ * ‖b‖ + 2 * (a * conj b).re) := by
      have := hident; nlinarith [sq_nonneg (2 * (a' * conj b').re)]
    have hsq4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Real.sqrt_sq_eq_abs, hident, Real.sqrt_div hnn, hsq4]
  exact ⟨hx, hy, hz⟩

private lemma pairTriple_step_le {a b a' b' : ℂ}
    (ha' : a' = (a + b) / 2) (hb' : b' ^ 2 = a * b) :
    ConeLE (pairTriple (a', b')) (coneStep (pairTriple (a, b))) := by
  obtain ⟨hx, hy, hz⟩ := pairTriple_step ha' hb'
  exact ⟨hx.le, hy.le, hz ▸ le_abs_self _⟩

private lemma pairTriple_step_eq_of_right {a b a' b' : ℂ}
    (ha' : a' = (a + b) / 2) (hb' : b' ^ 2 = a * b) (hr' : IsRightChoice a' b') :
    pairTriple (a', b') = coneStep (pairTriple (a, b)) := by
  obtain ⟨hx, hy, hz⟩ := pairTriple_step ha' hb'
  have hznn : 0 ≤ (pairTriple (a', b')).z := by
    dsimp only [pairTriple]
    have := norm_sub_le_norm_add_iff.mp (isRightChoice_norm_le hr')
    linarith
  rw [abs_of_nonneg hznn] at hz
  cases h1 : pairTriple (a', b')
  cases h2 : coneStep (pairTriple (a, b))
  simp_all

private lemma coneStep_mono {s t : ConeTriple}
    (hsx : 0 ≤ s.x) (hsy : 0 ≤ s.y) (hsxy : s.x + s.z ≥ 0) (hsyz : s.y + s.z ≥ 0)
    (hle : ConeLE s t) :
    ConeLE (coneStep s) (coneStep t) := by
  rcases hle with ⟨hx, hy, hz⟩
  dsimp only [ConeLE, coneStep]
  refine ⟨by linarith, ?_, ?_⟩
  · have : 2 * s.y * (s.x + s.z) ≤ 2 * t.y * (t.x + t.z) :=
      mul_le_mul (by linarith) (by linarith) hsxy (by linarith)
    linarith [Real.sqrt_le_sqrt this]
  · have : (s.x + s.y) * (s.y + s.z) ≤ (t.x + t.y) * (t.y + t.z) :=
      mul_le_mul (by linarith) (by linarith) hsyz (by linarith)
    linarith [Real.sqrt_le_sqrt this]

private lemma coneStep_scale {c : ℝ} (hc : 0 ≤ c) (t : ConeTriple) :
    coneStep (coneScale c t) = coneScale c (coneStep t) := by
  dsimp only [coneStep, coneScale]
  have h1 : 2 * (c * t.y) * (c * t.x + c * t.z) = c ^ 2 * (2 * t.y * (t.x + t.z)) := by ring
  have h2 : (c * t.x + c * t.y) * (c * t.y + c * t.z) =
      c ^ 2 * ((t.x + t.y) * (t.y + t.z)) := by ring
  rw [h1, h2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  congr 1 <;> ring

private lemma cone_propagate {seq opt : ℕ → ℂ × ℂ} {a b : ℂ}
    (hs : IsAGMSeq a b seq) (ho : IsAGMSeq a b opt)
    (hor : ∀ k, 1 ≤ k → IsRightChoice (opt k).1 (opt k).2)
    {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h0 : ConeLE (pairTriple (seq n)) (coneScale c (pairTriple (opt n)))) :
    ∀ k : ℕ, ConeLE (pairTriple (seq (n + k))) (coneScale c (pairTriple (opt (n + k))))
  | 0 => by simpa using h0
  | k + 1 => by
    have ih := cone_propagate hs ho hor hc h0 k
    have h1 := pairTriple_step_le (hs.2 (n + k)).1 (hs.2 (n + k)).2
    have hb := pairTriple_bounds (seq (n + k))
    have hxy : 0 ≤ (pairTriple (seq (n + k))).x + (pairTriple (seq (n + k))).z := by
      linarith [(abs_le.mp hb.2.2).1, hb.2.1]
    have hyz : 0 ≤ (pairTriple (seq (n + k))).y + (pairTriple (seq (n + k))).z := by
      linarith [(abs_le.mp hb.2.2).1]
    have h2 := coneStep_mono (le_trans hb.1 hb.2.1) hb.1 hxy hyz ih
    rw [coneStep_scale hc, ← pairTriple_step_eq_of_right (ho.2 (n + k)).1 (ho.2 (n + k)).2
      (hor (n + k + 1) (by omega))] at h2
    rw [show n + (k + 1) = n + k + 1 by omega]
    exact ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1, le_trans h1.2.2 h2.2.2⟩

private lemma strict_loss_of_neg_z {seq opt : ℕ → ℂ × ℂ} {a b L Lo : ℂ}
    (hv : IsValidPair a b) (hs : IsAGMSeq a b seq) (ho : IsAGMSeq a b opt)
    (hor : ∀ k, 1 ≤ k → IsRightChoice (opt k).1 (opt k).2)
    (hL : HasAGM seq L) (hLo : HasAGM opt Lo) {n : ℕ}
    (hx_eq : (pairTriple (seq n)).x = (pairTriple (opt n)).x)
    (hy_eq : (pairTriple (seq n)).y = (pairTriple (opt n)).y)
    (hz_pos : 0 < (pairTriple (opt n)).z)
    (hz_neg : (pairTriple (seq n)).z = -(pairTriple (opt n)).z) :
    ‖L‖ < ‖Lo‖ := by
  have hvo := isAGMSeq_isValidPair hv ho n
  have hbo := pairTriple_bounds (opt n)
  have hy_pos : 0 < (pairTriple (opt n)).y := by
    dsimp only [pairTriple]
    exact mul_pos (mul_pos two_pos (norm_pos_iff.mpr hvo.1)) (norm_pos_iff.mpr hvo.2.1)
  have hxy_strict : 0 < (pairTriple (opt n)).x - (pairTriple (opt n)).z := by
    -- x - z = ‖a - b‖^2 > 0 since a ≠ b
    have : (pairTriple (opt n)).x - (pairTriple (opt n)).z = ‖(opt n).1 - (opt n).2‖ ^ 2 := by
      dsimp only [pairTriple]
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]
      ring
    rw [this]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvo.2.2.1))
  let s1 := pairTriple (seq (n + 1))
  let t1 := pairTriple (opt (n + 1))
  have ht1 : t1 = coneStep (pairTriple (opt n)) :=
    pairTriple_step_eq_of_right (ho.2 n).1 (ho.2 n).2 (hor (n + 1) (by omega))
  obtain ⟨hsx, hsy, hsz⟩ := pairTriple_step (hs.2 n).1 (hs.2 n).2
  have ht1x_pos : 0 < t1.x := by rw [ht1]; dsimp [coneStep]; linarith
  have ht1y_pos : 0 < t1.y := by
    rw [ht1]; dsimp [coneStep]
    have : 0 < 2 * (pairTriple (opt n)).y * ((pairTriple (opt n)).x + (pairTriple (opt n)).z) :=
      mul_pos (by linarith) (by linarith [hbo.2.1])
    exact div_pos (Real.sqrt_pos.mpr this) two_pos
  have ht1z_pos : 0 < t1.z := by
    rw [ht1]; dsimp [coneStep]
    have : 0 < ((pairTriple (opt n)).x + (pairTriple (opt n)).y) *
        ((pairTriple (opt n)).y + (pairTriple (opt n)).z) :=
      mul_pos (by linarith [hbo.2.1]) (by linarith)
    exact div_pos (Real.sqrt_pos.mpr this) two_pos
  have hlt_x : s1.x < t1.x := by
    change (pairTriple (seq (n + 1))).x < t1.x
    rw [hsx, ht1]; dsimp [coneStep]; linarith
  have hlt_y : s1.y < t1.y := by
    change (pairTriple (seq (n + 1))).y < t1.y
    rw [hsy, ht1]; dsimp [coneStep]
    rw [hx_eq, hy_eq, hz_neg]
    have hlt : 2 * (pairTriple (opt n)).y * ((pairTriple (opt n)).x + -(pairTriple (opt n)).z) <
        2 * (pairTriple (opt n)).y * ((pairTriple (opt n)).x + (pairTriple (opt n)).z) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have hnn : 0 ≤ 2 * (pairTriple (opt n)).y *
        ((pairTriple (opt n)).x + -(pairTriple (opt n)).z) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [Real.sqrt_lt_sqrt hnn hlt]
  have hlt_z : |s1.z| < t1.z := by
    change |(pairTriple (seq (n + 1))).z| < t1.z
    rw [hsz, ht1]; dsimp [coneStep]
    rw [hx_eq, hy_eq, hz_neg]
    have hlt : ((pairTriple (opt n)).x + (pairTriple (opt n)).y) *
          ((pairTriple (opt n)).y + -(pairTriple (opt n)).z) <
        ((pairTriple (opt n)).x + (pairTriple (opt n)).y) *
          ((pairTriple (opt n)).y + (pairTriple (opt n)).z) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith [hbo.2.1])
    have hnn : 0 ≤ ((pairTriple (opt n)).x + (pairTriple (opt n)).y) *
        ((pairTriple (opt n)).y + -(pairTriple (opt n)).z) :=
      mul_nonneg (by linarith [hbo.2.1]) (by linarith [(abs_le.mp hbo.2.2).2])
    linarith [Real.sqrt_lt_sqrt hnn hlt]
  let c : ℝ := max (s1.x / t1.x) (max (s1.y / t1.y) (|s1.z| / t1.z))
  have hc_nonneg : 0 ≤ c :=
    le_trans (div_nonneg (abs_nonneg _) ht1z_pos.le)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hc_lt : c < 1 := max_lt ((div_lt_one ht1x_pos).mpr hlt_x)
    (max_lt ((div_lt_one ht1y_pos).mpr hlt_y) ((div_lt_one ht1z_pos).mpr hlt_z))
  have h0 : ConeLE s1 (coneScale c t1) := by
    refine ⟨?_, ?_, ?_⟩
    · have : s1.x / t1.x ≤ c := le_max_left _ _
      rwa [div_le_iff₀ ht1x_pos] at this
    · have : s1.y / t1.y ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
      rwa [div_le_iff₀ ht1y_pos] at this
    · have : |s1.z| / t1.z ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
      rw [div_le_iff₀ ht1z_pos] at this
      exact le_trans (le_abs_self _) this
  have hprop := cone_propagate hs ho hor hc_nonneg h0
  have htx : Tendsto (fun k : ℕ => (pairTriple (seq (n + 1 + k))).x) atTop (𝓝 (2 * ‖L‖ ^ 2)) := by
    have ha1 : Tendsto (fun k => (seq (n + 1 + k)).1) atTop (𝓝 L) := by
      simpa only [add_comm (n + 1)] using (tendsto_add_atTop_iff_nat (n + 1)).mpr hL.1
    have hb1 : Tendsto (fun k => (seq (n + 1 + k)).2) atTop (𝓝 L) := by
      simpa only [add_comm (n + 1)] using (tendsto_add_atTop_iff_nat (n + 1)).mpr hL.2
    simpa [pairTriple, two_mul] using (ha1.norm.pow 2).add (hb1.norm.pow 2)
  have htox : Tendsto (fun k : ℕ => c * (pairTriple (opt (n + 1 + k))).x) atTop
      (𝓝 (c * (2 * ‖Lo‖ ^ 2))) := by
    have ha1 : Tendsto (fun k => (opt (n + 1 + k)).1) atTop (𝓝 Lo) := by
      simpa only [add_comm (n + 1)] using (tendsto_add_atTop_iff_nat (n + 1)).mpr hLo.1
    have hb1 : Tendsto (fun k => (opt (n + 1 + k)).2) atTop (𝓝 Lo) := by
      simpa only [add_comm (n + 1)] using (tendsto_add_atTop_iff_nat (n + 1)).mpr hLo.2
    simpa [pairTriple, two_mul] using ((ha1.norm.pow 2).add (hb1.norm.pow 2)).const_mul c
  have hle_lim : 2 * ‖L‖ ^ 2 ≤ c * (2 * ‖Lo‖ ^ 2) :=
    le_of_tendsto_of_tendsto htx htox (Eventually.of_forall fun k => (hprop k).1)
  have hLo_pos : 0 < ‖Lo‖ ^ 2 := by
    by_contra h0'
    have hLo0 : ‖Lo‖ ^ 2 = 0 := le_antisymm (not_lt.mp h0') (sq_nonneg _)
    -- opt is good, so Lo ≠ 0
    obtain ⟨_, Lo', hLo'0, hLo'⟩ := good_agm_converges hv ⟨ho, 1, le_rfl, hor⟩
    have : Lo = Lo' := tendsto_nhds_unique hLo.1 hLo'.1
    subst this
    exact (sq_pos_of_pos (norm_pos_iff.mpr hLo'0)).ne' hLo0
  have hsq_lt : ‖L‖ ^ 2 < ‖Lo‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg L, norm_nonneg Lo]

private lemma ago_one_mul_I_im_pos {r : ℝ} (hr : 0 < r) :
    0 < (ago 1 ((r : ℂ) * I)).im := by
  have hv : IsValidPair 1 ((r : ℂ) * I) := by
    refine ⟨one_ne_zero, mul_ne_zero (ofReal_ne_zero.mpr hr.ne') I_ne_zero, ?_, ?_⟩
    · intro h; have := congrArg im h; simp at this; linarith
    · intro h; have := congrArg im h; simp at this; linarith
  have hL := (ago_isGood_and_converges hv).2.2
  -- Compute step 1: a_1 = (1 + i r)/2, b_1 = √(r/2) (1 + i), both with re > 0 and im > 0
  let s : ℝ := √(r / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hw : principalSqrt ((r : ℂ) * I) = (s : ℂ) * (1 + I) := by
    symm
    apply principalSqrt_unique
    · calc ((s : ℂ) * (1 + I)) ^ 2 = (s ^ 2 : ℂ) * (1 + 2 * I + I ^ 2) := by ring
        _ = (s ^ 2 : ℂ) * (2 * I) := by rw [I_sq]; ring
        _ = (r : ℂ) * I := by
          rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
    · exact Or.inl (by simp [hs])
  have ha1 : (agoSeq 1 ((r : ℂ) * I) 1).1 = (1 + (r : ℂ) * I) / 2 := rfl
  have hb1 : (agoSeq 1 ((r : ℂ) * I) 1).2 = (s : ℂ) * (1 + I) := by
    change optimalSqrt ((1 + (r : ℂ) * I) / 2) (1 * ((r : ℂ) * I)) = _
    symm
    apply optimalSqrt_unique
    · intro h; have := congrArg re h; simp at this
    · exact mul_ne_zero one_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') I_ne_zero)
    · rw [one_mul, ← hw, principalSqrt_sq]
    · refine Or.inl (norm_sub_lt_norm_add_iff.mpr ?_)
      have : (((1 + (r : ℂ) * I) / 2) * conj ((s : ℂ) * (1 + I))).re = s * (1 + r) / 2 := by
        simp [mul_re]; ring
      rw [this]; positivity
  -- Both a_k and b_k for k ≥ 1 stay in the open first quadrant with im ≥ min (r / 2) s
  let c : ℝ := min (r / 2) s
  have hc : 0 < c := lt_min (by positivity) hs
  have hquad : ∀ k : ℕ, 0 < (agoSeq 1 ((r : ℂ) * I) (1 + k)).1.re ∧
      c ≤ (agoSeq 1 ((r : ℂ) * I) (1 + k)).1.im ∧
      0 < (agoSeq 1 ((r : ℂ) * I) (1 + k)).2.re ∧
      c ≤ (agoSeq 1 ((r : ℂ) * I) (1 + k)).2.im := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, ha1, hb1]
      refine ⟨by simp, ?_, by simp [hs], ?_⟩
      · have him1 : ((1 + (r : ℂ) * I) / 2).im = r / 2 := by simp
        rw [him1]; exact min_le_left (r / 2) s
      · have him2 : ((s : ℂ) * (1 + I)).im = s := by simp
        rw [him2]; exact min_le_right (r / 2) s
    | succ k ih =>
      rcases ih with ⟨har, hai, hbr, hbi⟩
      have haip : 0 < (agoSeq 1 ((r : ℂ) * I) (1 + k)).1.im := lt_of_lt_of_le hc hai
      have hbip : 0 < (agoSeq 1 ((r : ℂ) * I) (1 + k)).2.im := lt_of_lt_of_le hc hbi
      let u := agoSeq 1 ((r : ℂ) * I) (1 + k)
      obtain ⟨ha'r, hwr, hright⟩ := step_right_of_re_pos har hbr
      have hu0 : u.1 ≠ 0 := by intro h; change 0 < u.1.re at har; simp [h] at har
      have hv0 : u.2 ≠ 0 := by intro h; change 0 < u.2.re at hbr; simp [h] at hbr
      have ha'0 : (u.1 + u.2) / 2 ≠ 0 := by
        intro h; change 0 < ((u.1 + u.2) / 2).re at ha'r; simp [h] at ha'r
      have hbeq : (agoSeq 1 ((r : ℂ) * I) (1 + (k + 1))).2 = principalSqrt (u.1 * u.2) := by
        rw [show 1 + (k + 1) = 1 + k + 1 by omega, agoSeq_succ]
        dsimp only [agoStep]
        exact (optimalSqrt_unique ha'0 (mul_ne_zero hu0 hv0) (principalSqrt_sq _) hright).symm
      have haeq : (agoSeq 1 ((r : ℂ) * I) (1 + (k + 1))).1 = (u.1 + u.2) / 2 := by
        rw [show 1 + (k + 1) = 1 + k + 1 by omega, agoSeq_succ]; rfl
      -- Rotate by exp(-i π/4) is not even needed: principalSqrt(u.1*u.2) has im > 0 since
      -- 0 < arg u.1, arg u.2 < π/2, and applying re_sqrt_ge_min to (-I*u.1)? Wait:
      -- (-I*u).re = u.im > 0, ((-I)*w)^2 = -w^2 = (-I*u.1)*(-I*u.2), ((-I)*w).re = w.im ≥ 0!
      have hwim_pos : 0 < (principalSqrt (u.1 * u.2)).im := by
        have h1 : 0 < u.1.arg := by
          have hnn := arg_nonneg_iff.mpr haip.le
          exact lt_of_le_of_ne hnn fun h0 => haip.ne' (arg_eq_zero_iff.mp h0.symm).2
        have h2 : 0 < u.2.arg := by
          have hnn := arg_nonneg_iff.mpr hbip.le
          exact lt_of_le_of_ne hnn fun h0 => hbip.ne' (arg_eq_zero_iff.mp h0.symm).2
        have h1u : u.1.arg < Real.pi / 2 := (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr
          (Or.inl har))).2
        have h2u : u.2.arg < Real.pi / 2 := (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr
          (Or.inl hbr))).2
        have hpol : u.1 * u.2 = ((‖u.1‖ * ‖u.2‖ : ℝ) : ℂ) *
            exp (((u.1.arg + u.2.arg : ℝ) : ℂ) * I) := by
          calc u.1 * u.2 = (‖u.1‖ * exp (u.1.arg * I)) * (‖u.2‖ * exp (u.2.arg * I)) := by
                rw [norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I]
            _ = ((‖u.1‖ * ‖u.2‖ : ℝ) : ℂ) * exp (((u.1.arg + u.2.arg : ℝ) : ℂ) * I) := by
                rw [show (‖u.1‖ : ℂ) * exp (u.1.arg * I) * (‖u.2‖ * exp (u.2.arg * I)) =
                  (‖u.1‖ * ‖u.2‖) * (exp (u.1.arg * I) * exp (u.2.arg * I)) by ring, ← exp_add]
                push_cast; ring
        have harg : (principalSqrt (u.1 * u.2)).arg = (u.1.arg + u.2.arg) / 2 := by
          rw [arg_principalSqrt (mul_ne_zero hu0 hv0), hpol, exp_mul_I,
            arg_mul_cos_add_sin_mul_I (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0))
              ⟨by linarith [Real.pi_pos], by linarith⟩]
        have hnw_pos : 0 < ‖principalSqrt (u.1 * u.2)‖ :=
          norm_pos_iff.mpr (principalSqrt_ne_zero (mul_ne_zero hu0 hv0))
        have hsin := Complex.sin_arg (principalSqrt (u.1 * u.2))
        have hspos : 0 < Real.sin (principalSqrt (u.1 * u.2)).arg := by
          rw [harg]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [hsin, div_pos_iff_of_pos_right hnw_pos] at hspos
        exact hspos
      have hwim_ge : c ≤ (principalSqrt (u.1 * u.2)).im := by
        have hreI : ∀ z : ℂ, (-I * z).re = z.im := fun z => by simp [mul_re]
        have hm := re_sqrt_ge_min (u := -I * u.1) (v := -I * u.2)
          (w := -I * principalSqrt (u.1 * u.2))
          (by rw [hreI]; exact haip) (by rw [hreI]; exact hbip)
          (by rw [hreI]; exact hwim_pos.le)
          (by calc (-I * principalSqrt (u.1 * u.2)) ^ 2 =
                  I ^ 2 * principalSqrt (u.1 * u.2) ^ 2 := by ring
                _ = (-I * u.1) * (-I * u.2) := by rw [principalSqrt_sq]; ring)
        rw [hreI, hreI, hreI] at hm
        exact le_trans (le_min hai hbi) hm
      rw [haeq, hbeq]
      exact ⟨ha'r, by simp; linarith, hwr, hwim_ge⟩
  have htend : Tendsto (fun k : ℕ => (agoSeq 1 ((r : ℂ) * I) (1 + k)).1.im) atTop
      (𝓝 (ago 1 ((r : ℂ) * I)).im) := by
    have hs1 : Tendsto (fun k : ℕ => (agoSeq 1 ((r : ℂ) * I) (1 + k)).1) atTop
        (𝓝 (ago 1 ((r : ℂ) * I))) := by
      simpa only [add_comm 1] using (tendsto_add_atTop_iff_nat 1).mpr hL.1
    exact Complex.continuous_im.continuousAt.tendsto.comp hs1
  exact lt_of_lt_of_le hc (ge_of_tendsto htend (Eventually.of_forall fun k => (hquad k).2.1))

private lemma ago_conj_of_no_tie {a b : ℂ} (hv : IsValidPair a b)
    (h1 : 0 < ((agoSeq a b 1).2 / (agoSeq a b 1).1).re) :
    ago (conj a) (conj b) = conj (ago a b) := by
  have hvc : IsValidPair (conj a) (conj b) := by
    rcases hv with ⟨ha, hb, hne, hneg⟩
    refine ⟨star_ne_zero.mpr ha, star_ne_zero.mpr hb,
      fun h => hne ((starRingEnd ℂ).injective h),
      fun h => hneg (by apply (starRingEnd ℂ).injective; simpa using h)⟩
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < ((agoSeq a b n).2 / (agoSeq a b n).1).re := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simpa using h1
    | succ k _ =>
      have hvk := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (1 + k)
      have hs := agoSeq_isAGMSeq a b
      have hres := normalized_right_step hvk.1 hvk.2.1 (agoSeq_isRightChoice hv (by omega))
        (hs.2 (1 + k)).1 (hs.2 (1 + k)).2 (agoSeq_isRightChoice hv (by omega))
      rw [show 1 + (k + 1) = 1 + k + 1 by omega]
      exact hres.2.2.2.1
  have hseq : ∀ n : ℕ, agoSeq (conj a) (conj b) n =
      (conj (agoSeq a b n).1, conj (agoSeq a b n).2) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hvn := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) n
      have hvn1 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (n + 1)
      have ha'eq : (conj (agoSeq a b n).1 + conj (agoSeq a b n).2) / 2 =
          conj (agoSeq a b (n + 1)).1 := by
        rw [agoSeq_succ]; dsimp only [agoStep]
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, map_div₀, map_add, conj_ofReal]
      have ha' : (agoSeq (conj a) (conj b) (n + 1)).1 = conj (agoSeq a b (n + 1)).1 := by
        rw [agoSeq_succ, ih]; exact ha'eq
      refine Prod.ext ha' ?_
      rw [agoSeq_succ, ih]
      dsimp only [agoStep]
      symm
      apply optimalSqrt_unique
      · rw [ha'eq]; exact star_ne_zero.mpr hvn1.1
      · exact mul_ne_zero (star_ne_zero.mpr hvn.1) (star_ne_zero.mpr hvn.2.1)
      · rw [← map_pow, (agoSeq_isAGMSeq a b).2 n |>.2, map_mul]
      · have hdiv_c : conj (agoSeq a b (n + 1)).2 / conj (agoSeq a b (n + 1)).1 =
            conj ((agoSeq a b (n + 1)).2 / (agoSeq a b (n + 1)).1) := (map_div₀ _ _ _).symm
        have ha'2 : (conj (agoSeq a b n).1 + conj (agoSeq a b n).2) / 2 =
            conj (agoSeq a b (n + 1)).1 := ha'eq
        rw [isRightChoice_iff_div (by rw [ha'2]; exact star_ne_zero.mpr hvn1.1), ha'2, hdiv_c]
        exact Or.inl (by rw [conj_re]; exact hpos (n + 1) (by omega))
  have hL := (ago_isGood_and_converges hv).2.2.1
  have hLc : Tendsto (fun n => (agoSeq (conj a) (conj b) n).1) atTop (𝓝 (conj (ago a b))) := by
    have : (fun n => (agoSeq (conj a) (conj b) n).1) = fun n => conj (agoSeq a b n).1 :=
      funext fun n => congrArg Prod.fst (hseq n)
    rw [this]
    exact (continuous_conj.continuousAt.tendsto).comp hL
  exact hLc.limUnder_eq

/-- Strict modulus dominance of the optimal AGM on `D`: for every good AGM sequence `seq` starting
from `(a, b) ∈ D` with limit `L`, we have `‖L‖ ≤ ‖ago a b‖`, with equality if and only if either
`seq n = agoSeq a b n` for all `n`, or `(seq 1).2 = -(agoSeq a b 1).2` on the equidistant tie locus
`‖(agoSeq a b 1).1 - (agoSeq a b 1).2‖ = ‖(agoSeq a b 1).1 + (agoSeq a b 1).2‖` and `seq` makes
the right choice at every step `n ≥ 2` (in which case `L ≠ ago a b`). -/
theorem ago_modulus_dominance {a b L : ℂ} (hv : IsValidPair a b) {seq : ℕ → ℂ × ℂ}
    (hg : IsGoodAGMSeq a b seq) (hL : HasAGM seq L) :
    ‖L‖ ≤ ‖ago a b‖ ∧
      (‖L‖ = ‖ago a b‖ → (∀ n : ℕ, seq n = agoSeq a b n) ∨ L ≠ ago a b) := by
  have hs := hg.1
  have ho := agoSeq_isAGMSeq a b
  have hor : ∀ k, 1 ≤ k → IsRightChoice (agoSeq a b k).1 (agoSeq a b k).2 :=
    fun k hk => agoSeq_isRightChoice hv hk
  have hLo := (ago_isGood_and_converges hv).2.2
  -- First prove ‖L‖ ≤ ‖ago a b‖ via cone_propagate from n = 0 with c = 1
  have hle : ‖L‖ ≤ ‖ago a b‖ := by
    have h0 : ConeLE (pairTriple (seq 0)) (coneScale 1 (pairTriple (agoSeq a b 0))) := by
      rw [hs.1, ho.1]; dsimp [ConeLE, coneScale]; simp
    have hprop := cone_propagate hs ho hor zero_le_one h0
    have h1 : Tendsto (fun k => (pairTriple (seq k)).x) atTop (𝓝 (2 * ‖L‖ ^ 2)) := by
      simpa [pairTriple, two_mul] using (hL.1.norm.pow 2).add (hL.2.norm.pow 2)
    have h2 : Tendsto (fun k => (pairTriple (agoSeq a b k)).x) atTop
        (𝓝 (2 * ‖ago a b‖ ^ 2)) := by
      simpa [pairTriple, two_mul] using (hLo.1.norm.pow 2).add (hLo.2.norm.pow 2)
    have hlim := le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => by
      have hk := (hprop k).1; dsimp only [coneScale] at hk; rw [one_mul, zero_add] at hk; exact hk)
    have hsq : ‖L‖ ^ 2 ≤ ‖ago a b‖ ^ 2 := by linarith
    nlinarith [norm_nonneg L, norm_nonneg (ago a b)]
  refine ⟨hle, fun heq_norm => ?_⟩
  by_cases hall : ∀ n : ℕ, seq n = agoSeq a b n
  · exact Or.inl hall
  · right
    push Not at hall
    let n₀ := Nat.find hall
    have hn₀_ne : seq n₀ ≠ agoSeq a b n₀ := Nat.find_spec hall
    have hn₀_pos : 1 ≤ n₀ := by
      by_contra h0
      have hz : n₀ = 0 := by omega
      exact hn₀_ne (by rw [hz, hs.1, ho.1])
    obtain ⟨m, hm_eq⟩ : ∃ m, n₀ = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn₀_pos)
    have hprev : seq m = agoSeq a b m := not_not.mp (Nat.find_min hall (show m < n₀ by omega))
    rw [hm_eq] at hn₀_ne
    have ha_eq : (seq (m + 1)).1 = (agoSeq a b (m + 1)).1 := by
      rw [(hs.2 m).1, (ho.2 m).1, hprev]
    have hb_neg : (seq (m + 1)).2 = -(agoSeq a b (m + 1)).2 := by
      have hsq : (seq (m + 1)).2 ^ 2 = (agoSeq a b (m + 1)).2 ^ 2 := by
        rw [(hs.2 m).2, (ho.2 m).2, hprev]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact absurd (Prod.ext ha_eq h) hn₀_ne
      · exact h
    have hx_eq : (pairTriple (seq (m + 1))).x = (pairTriple (agoSeq a b (m + 1))).x := by
      simp [pairTriple, ha_eq, hb_neg]
    have hy_eq : (pairTriple (seq (m + 1))).y = (pairTriple (agoSeq a b (m + 1))).y := by
      simp [pairTriple, ha_eq, hb_neg]
    have hz_neg : (pairTriple (seq (m + 1))).z = -(pairTriple (agoSeq a b (m + 1))).z := by
      simp [pairTriple, ha_eq, hb_neg]; ring
    have hznn : 0 ≤ (pairTriple (agoSeq a b (m + 1))).z := by
      dsimp only [pairTriple]
      have := norm_sub_le_norm_add_iff.mp (isRightChoice_norm_le (hor (m + 1) (by omega)))
      linarith
    rcases lt_or_eq_of_le hznn with hzpos | hz0
    · exact absurd heq_norm (strict_loss_of_neg_z hv hs ho hor hL hLo hx_eq hy_eq hzpos hz_neg).ne
    · -- Tie-break case: z_{m+1}^O = 0, which can only happen at m = 0
      have hm0 : m = 0 := by
        by_contra hm_ne
        have hm1 : 1 ≤ m := by omega
        have hvm := isAGMSeq_isValidPair hv ho m
        have hvm1 := isAGMSeq_isValidPair hv ho (m + 1)
        have hpos := (normalized_right_step hvm.1 hvm.2.1 (hor m hm1)
          (ho.2 m).1 (ho.2 m).2 (hor (m + 1) (by omega))).2.2.2.1
        have hpos' := (div_re_pos_iff hvm1.1).mp hpos
        dsimp only [pairTriple] at hz0
        linarith
      subst hm0
      -- Now (agoSeq a b 1) = (a₁, a₁ * (i r)) with r > 0, and seq 1 = (a₁, a₁ * (-i r))
      have hv1 := isAGMSeq_isValidPair hv ho 1
      let a₁ := (agoSeq a b 1).1
      let b₁ := (agoSeq a b 1).2
      have hre0 : (b₁ / a₁).re = 0 :=
        (div_re_eq_zero_iff hv1.1).mpr (by dsimp only [pairTriple] at hz0; linarith)
      have him_pos : 0 < (b₁ / a₁).im :=
        ((isRightChoice_iff_div hv1.1).mp (hor 1 le_rfl)).resolve_left (by linarith) |>.2
      let r : ℝ := (b₁ / a₁).im
      have hq : b₁ / a₁ = (r : ℂ) * I := by apply Complex.ext <;> simp [hre0, r]
      have hb₁_eq : b₁ = a₁ * ((r : ℂ) * I) := by rw [← hq, mul_div_cancel₀ _ hv1.1]
      -- Compare shifted sequence seq' k = seq (1 + k) against agoSeq a₁ (-b₁)
      let seq' : ℕ → ℂ × ℂ := fun k => seq (1 + k)
      have hv_flip : IsValidPair a₁ (-b₁) :=
        ⟨hv1.1, neg_ne_zero.mpr hv1.2.1, hv1.2.2.2, fun h => hv1.2.2.1 (by simpa using h)⟩
      have hs' : IsAGMSeq a₁ (-b₁) seq' :=
        ⟨Prod.ext ha_eq hb_neg, fun k => by
          dsimp only [seq']
          rw [show 1 + (k + 1) = 1 + k + 1 by omega]
          exact hs.2 (1 + k)⟩
      have hL' : HasAGM seq' L :=
        ⟨by simpa only [seq', add_comm 1] using (tendsto_add_atTop_iff_nat 1).mpr hL.1,
         by simpa only [seq', add_comm 1] using (tendsto_add_atTop_iff_nat 1).mpr hL.2⟩
      have hLo_pos : ago a b = ago a₁ b₁ := by
        have ht : Tendsto (fun k => (agoSeq a₁ b₁ k).1) atTop (𝓝 (ago a b)) := by
          have heq_s : ∀ k, agoSeq a₁ b₁ k = agoSeq a b (1 + k) := fun k => by
            dsimp only [agoSeq, a₁, b₁]
            rw [add_comm, Function.iterate_add_apply]
          simp_rw [heq_s]
          simpa only [add_comm 1] using (tendsto_add_atTop_iff_nat 1).mpr hLo.1
        exact ht.limUnder_eq.symm
      have hvir : IsValidPair 1 ((r : ℂ) * I) := by
        refine ⟨one_ne_zero, mul_ne_zero (ofReal_ne_zero.mpr him_pos.ne') I_ne_zero, ?_, ?_⟩
        · intro h; have := congrArg im h; simp at this; linarith
        · intro h; have := congrArg im h; simp at this; linarith
      have hconj_ago : ago 1 (-((r : ℂ) * I)) = conj (ago 1 ((r : ℂ) * I)) := by
        have hstep1_re : 0 < ((agoSeq 1 ((r : ℂ) * I) 1).2 / (agoSeq 1 ((r : ℂ) * I) 1).1).re := by
          let s : ℝ := √(r / 2)
          have hs_p : 0 < s := Real.sqrt_pos.mpr (by positivity)
          have hw : principalSqrt ((r : ℂ) * I) = (s : ℂ) * (1 + I) := by
            symm; apply principalSqrt_unique
            · calc ((s : ℂ) * (1 + I)) ^ 2 = (s ^ 2 : ℂ) * (1 + 2 * I + I ^ 2) := by ring
                _ = (s ^ 2 : ℂ) * (2 * I) := by rw [I_sq]; ring
                _ = (r : ℂ) * I := by
                    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
            · exact Or.inl (by simp [hs_p])
          have ha10 : ((1 : ℂ) + (r : ℂ) * I) / 2 ≠ 0 := by
            intro h; have := congrArg re h; simp at this
          have hpos_m : 0 < (((1 + (r : ℂ) * I) / 2) * conj ((s : ℂ) * (1 + I))).re := by
            have : (((1 + (r : ℂ) * I) / 2) * conj ((s : ℂ) * (1 + I))).re =
                s * (1 + r) / 2 := by simp [mul_re]; ring
            rw [this]; positivity
          have hb1_eq : (agoSeq 1 ((r : ℂ) * I) 1).2 = (s : ℂ) * (1 + I) := by
            change optimalSqrt ((1 + (r : ℂ) * I) / 2) (1 * ((r : ℂ) * I)) = _; symm
            apply optimalSqrt_unique ha10
              (mul_ne_zero one_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr him_pos.ne') I_ne_zero))
              (by rw [one_mul, ← hw, principalSqrt_sq])
              (Or.inl (norm_sub_lt_norm_add_iff.mpr hpos_m))
          have ha1_eq : (agoSeq 1 ((r : ℂ) * I) 1).1 = (1 + (r : ℂ) * I) / 2 := rfl
          rw [ha1_eq, hb1_eq, div_re_pos_iff ha10]; exact hpos_m
        have := ago_conj_of_no_tie hvir hstep1_re
        simpa using this
      have hvir_neg : IsValidPair 1 (-((r : ℂ) * I)) := by
        rcases hvir with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, neg_ne_zero.mpr h2, h4, fun h => h3 (by rw [neg_neg] at h; exact h)⟩
      have hflip_eq : ago a₁ (-b₁) = a₁ * conj (ago 1 ((r : ℂ) * I)) := by
        calc ago a₁ (-b₁) = ago (a₁ * 1) (a₁ * (-((r : ℂ) * I))) := by
              rw [hb₁_eq, mul_one, mul_neg]
          _ = a₁ * ago 1 (-((r : ℂ) * I)) := ago_mul_left hv1.1 hvir_neg
          _ = a₁ * conj (ago 1 ((r : ℂ) * I)) := by rw [hconj_ago]
      have hpos_eq : ago a b = a₁ * ago 1 ((r : ℂ) * I) := by
        calc ago a b = ago (a₁ * 1) (a₁ * ((r : ℂ) * I)) := by rw [hLo_pos, hb₁_eq, mul_one]
          _ = a₁ * ago 1 ((r : ℂ) * I) := ago_mul_left hv1.1 hvir
      have hnorm_tie : ‖ago a₁ (-b₁)‖ = ‖ago a b‖ := by
        rw [hflip_eq, hpos_eq, norm_mul, norm_mul, norm_conj]
      by_cases hall' : ∀ k : ℕ, seq' k = agoSeq a₁ (-b₁) k
      · have hLeq : L = ago a₁ (-b₁) := by
          have ht := (ago_isGood_and_converges hv_flip).2.2.1
          have hL1 : Tendsto (fun k => (agoSeq a₁ (-b₁) k).1) atTop (𝓝 L) :=
            hL'.1.congr fun k => congrArg Prod.fst (hall' k)
          exact tendsto_nhds_unique hL1 ht
        rw [hLeq, hflip_eq, hpos_eq]
        intro heq_c
        have hc_eq := mul_left_cancel₀ hv1.1 heq_c
        have him_eq := congrArg im hc_eq
        rw [conj_im] at him_eq
        linarith [ago_one_mul_I_im_pos him_pos]
      · -- Further divergence inside seq' forces ‖L‖ < ‖ago a₁ (-b₁)‖ = ‖ago a b‖, contradiction!
        exfalso
        push Not at hall'
        let k₀ := Nat.find hall'
        have hk₀_ne : seq' k₀ ≠ agoSeq a₁ (-b₁) k₀ := Nat.find_spec hall'
        have hk₀_pos : 1 ≤ k₀ := by
          by_contra h0; have hz : k₀ = 0 := by omega
          exact hk₀_ne (by rw [hz, hs'.1]; rfl)
        obtain ⟨j, hj_eq⟩ : ∃ j, k₀ = j + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk₀_pos)
        have hprev' : seq' j = agoSeq a₁ (-b₁) j :=
          not_not.mp (Nat.find_min hall' (show j < k₀ by omega))
        rw [hj_eq] at hk₀_ne
        have ho' := agoSeq_isAGMSeq a₁ (-b₁)
        have hor' : ∀ k, 1 ≤ k → IsRightChoice (agoSeq a₁ (-b₁) k).1 (agoSeq a₁ (-b₁) k).2 :=
          fun k hk => agoSeq_isRightChoice hv_flip hk
        have ha' : (seq' (j + 1)).1 = (agoSeq a₁ (-b₁) (j + 1)).1 := by
          rw [(hs'.2 j).1, (ho'.2 j).1, hprev']
        have hb' : (seq' (j + 1)).2 = -(agoSeq a₁ (-b₁) (j + 1)).2 := by
          have hsq : (seq' (j + 1)).2 ^ 2 = (agoSeq a₁ (-b₁) (j + 1)).2 ^ 2 := by
            rw [(hs'.2 j).2, (ho'.2 j).2, hprev']
          exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left
            fun h => hk₀_ne (Prod.ext ha' h)
        -- Every step j + 1 ≥ 1 of agoSeq a₁ (-b₁) has strictly positive z!
        have hz'_pos : 0 < (pairTriple (agoSeq a₁ (-b₁) (j + 1))).z := by
          have hvj1 := isAGMSeq_isValidPair hv_flip ho' (j + 1)
          suffices 0 < ((agoSeq a₁ (-b₁) (j + 1)).2 / (agoSeq a₁ (-b₁) (j + 1)).1).re by
            have := (div_re_pos_iff hvj1.1).mp this
            dsimp only [pairTriple]; linarith
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · -- j = 0: ratio of step 1 of (1, -i r) has re > 0
            have hsc := agoSeq_mul_left hv1.1 (show IsValidPair 1 (-((r : ℂ) * I)) by
              rcases hvir with ⟨h1, h2, h3, h4⟩
              exact ⟨h1, neg_ne_zero.mpr h2, h4, fun h => h3 (by simpa using h)⟩) 1
            have heq1 : agoSeq a₁ (-b₁) 1 =
                (a₁ * (agoSeq 1 (-((r : ℂ) * I)) 1).1,
                 a₁ * (agoSeq 1 (-((r : ℂ) * I)) 1).2) := by
              rw [hb₁_eq, show -(a₁ * ((r : ℂ) * I)) = a₁ * (-((r : ℂ) * I)) by ring]
              simpa using hsc
            rw [heq1, mul_div_mul_left _ _ hv1.1]
            let s : ℝ := √(r / 2)
            have hs_p : 0 < s := Real.sqrt_pos.mpr (by positivity)
            have ha10 : ((1 : ℂ) + -((r : ℂ) * I)) / 2 ≠ 0 := by
              intro h; have := congrArg re h; simp at this
            have hpos_m : 0 < (((1 + -((r : ℂ) * I)) / 2) * conj ((s : ℂ) * (1 - I))).re := by
              have : (((1 + -((r : ℂ) * I)) / 2) * conj ((s : ℂ) * (1 - I))).re =
                  s * (1 + r) / 2 := by simp [mul_re]; ring
              rw [this]; positivity
            have hb1_f : (agoSeq 1 (-((r : ℂ) * I)) 1).2 = (s : ℂ) * (1 - I) := by
              change optimalSqrt ((1 + -((r : ℂ) * I)) / 2) (1 * -((r : ℂ) * I)) = _; symm
              apply optimalSqrt_unique ha10
                (by rw [one_mul, neg_ne_zero]
                    exact mul_ne_zero (ofReal_ne_zero.mpr him_pos.ne') I_ne_zero)
                (by calc ((s : ℂ) * (1 - I)) ^ 2 = (s ^ 2 : ℂ) * (1 - 2 * I + I ^ 2) := by ring
                      _ = (s ^ 2 : ℂ) * (-2 * I) := by rw [I_sq]; ring
                      _ = 1 * -((r : ℂ) * I) := by
                          rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring)
                (Or.inl (norm_sub_lt_norm_add_iff.mpr hpos_m))
            have ha1_f : (agoSeq 1 (-((r : ℂ) * I)) 1).1 = (1 + -((r : ℂ) * I)) / 2 := rfl
            rw [ha1_f, hb1_f, div_re_pos_iff ha10]; exact hpos_m
          · have hvj := isAGMSeq_isValidPair hv_flip ho' j
            exact (normalized_right_step hvj.1 hvj.2.1 (hor' j hjpos)
              (ho'.2 j).1 (ho'.2 j).2 (hor' (j + 1) (by omega))).2.2.2.1
        have hlt := strict_loss_of_neg_z hv_flip hs' ho' hor' hL'
          (ago_isGood_and_converges hv_flip).2.2
          (by simp [pairTriple, ha', hb']) (by simp [pairTriple, ha', hb'])
          hz'_pos (by simp [pairTriple, ha', hb']; ring)
        linarith

/-- Sign-history injectivity at the optimal AGM: a good AGM sequence starting from `(a, b) ∈ D`
converges to `ago a b` if and only if it agrees with `agoSeq a b` at every step. -/
theorem good_limit_eq_ago_iff {a b L : ℂ} (hv : IsValidPair a b) {seq : ℕ → ℂ × ℂ}
    (hg : IsGoodAGMSeq a b seq) (hL : HasAGM seq L) :
    L = ago a b ↔ ∀ n : ℕ, seq n = agoSeq a b n := by
  constructor
  · intro heq
    have hdom := (ago_modulus_dominance hv hg hL).2 (congrArg norm heq)
    exact hdom.resolve_right (not_not.mpr heq)
  · intro hall
    have hLo := (ago_isGood_and_converges hv).2.2.1
    have hL1 : Tendsto (fun n => (agoSeq a b n).1) atTop (𝓝 L) :=
      hL.1.congr fun n => congrArg Prod.fst (hall n)
    exact tendsto_nhds_unique hL1 hLo

/-- All-step sign characterization of `agp a b = ago a b`: on `D`, the principal and optimal AGMs
coincide if and only if every geometric-mean iterate `(agoSeq a b n).2` (`n ≥ 1`) lies in `H_+`. -/
theorem agp_eq_ago_iff_forall_step {a b : ℂ} (hv : IsValidPair a b) :
    agp a b = ago a b ↔ ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2 := by
  obtain ⟨hg, _, hL⟩ := agp_isGood_and_converges hv
  rw [good_limit_eq_ago_iff hv hg hL]
  constructor
  · intro hall n hn
    rw [← hall n]
    exact agpSeq_inPrincipalHalfPlane hv hn
  · intro hall n
    induction n with
    | zero => rfl
    | succ n ih =>
      have ha : (agpSeq a b (n + 1)).1 = (agoSeq a b (n + 1)).1 := by
        rw [agpSeq_succ, agoSeq_succ, ih]; rfl
      refine Prod.ext ha ?_
      rw [agpSeq_succ, ih]
      dsimp only [agpStep]
      exact (principalSqrt_unique ((agoSeq_isAGMSeq a b).2 n).2 (hall (n + 1) (by omega))).symm

/-! ## Section 5: Universal Finite First-Crossing and Phase-Extrema Theorem -/

private noncomputable def agoRatio (a b : ℂ) (k : ℕ) : ℂ :=
  (agoSeq a b k).2 / (agoSeq a b k).1

private lemma agoRatio_step {a b : ℂ} (hv : IsValidPair a b) {k : ℕ} (hk : 1 ≤ k) :
    let z := agoRatio a b k
    let w := principalSqrt z
    (agoSeq a b (k + 1)).1 = (agoSeq a b k).1 * ((1 + z) / 2) ∧
      (agoSeq a b (k + 1)).2 = (agoSeq a b k).1 * w ∧
      0 < w.re ∧ 0 < (agoRatio a b (k + 1)).re ∧
      agoRatio a b (k + 1) = 2 * w / (1 + z) := by
  have hvk := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) k
  have hs := agoSeq_isAGMSeq a b
  exact normalized_right_step hvk.1 hvk.2.1 (agoSeq_isRightChoice hv hk)
    (hs.2 k).1 (hs.2 k).2 (agoSeq_isRightChoice hv (by omega))

private lemma agoRatio_inPrincipalHalfPlane {a b : ℂ} (hv : IsValidPair a b) {k : ℕ}
    (hk : 1 ≤ k) : inPrincipalHalfPlane (agoRatio a b k) := by
  have hvk := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) k
  exact (isRightChoice_iff_div hvk.1).mp (agoSeq_isRightChoice hv hk)

private lemma agoRatio_im_sign {a b : ℂ} (hv : IsValidPair a b) {k : ℕ} (hk : 1 ≤ k) :
    let z := agoRatio a b k
    let w := principalSqrt z
    (agoRatio a b (k + 1)).im = 2 * w.im * (1 - ‖z‖) / ‖1 + z‖ ^ 2 ∧
      (0 < z.im ↔ 0 < w.im) ∧ (z.im < 0 ↔ w.im < 0) ∧ (z.im = 0 ↔ w.im = 0) := by
  intro z w
  obtain ⟨_, _, hwre, _, hq⟩ := agoRatio_step hv hk
  obtain ⟨_, _, him⟩ := ratio_step_identity hwre
  have hwsq : w ^ 2 = z := principalSqrt_sq z
  have hnw : ‖w‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hwsq]
  have hzim : z.im = 2 * w.re * w.im := by rw [← hwsq]; simp [sq]; ring
  have hpos : 0 < 2 * w.re := by linarith
  refine ⟨by
      have h1 : 2 * w / (1 + z) = 2 * w / (1 + w ^ 2) := by rw [hwsq]
      rw [hq, h1, him, hnw, hwsq], ?_, ?_, ?_⟩
  · rw [hzim, mul_pos_iff_of_pos_left hpos]
  · rw [hzim]; constructor <;> intro h <;> nlinarith
  · rw [hzim, mul_eq_zero, or_iff_right hpos.ne']

private lemma agoRatio_tendsto_one {a b : ℂ} (hv : IsValidPair a b) :
    Tendsto (agoRatio a b) atTop (𝓝 1) := by
  obtain ⟨_, hL0, hLa, hLb⟩ := ago_isGood_and_converges hv
  have ht := hLb.div hLa hL0
  rw [div_self hL0] at ht
  exact ht

private lemma cayley_ratio_eq {w : ℂ} (hwre : 0 < w.re) (h1w : 1 + w ≠ 0) :
    let u := (1 - w) / (1 + w)
    1 + u ^ 2 ≠ 0 ∧ 2 * w / (1 + w ^ 2) = (1 - u ^ 2) / (1 + u ^ 2) := by
  intro u
  have h1w2 := (ratio_step_identity hwre).2.1
  have hnum : 1 + u ^ 2 = 2 * (1 + w ^ 2) / (1 + w) ^ 2 := by
    dsimp only [u]; rw [div_pow, one_add_div (pow_ne_zero 2 h1w)]; congr 1; ring
  have h1u2 : 1 + u ^ 2 ≠ 0 := by
    rw [hnum]; exact div_ne_zero (mul_ne_zero two_ne_zero h1w2) (pow_ne_zero 2 h1w)
  have hsub : 1 - u ^ 2 = 4 * w / (1 + w) ^ 2 := by
    dsimp only [u]; rw [div_pow, one_sub_div (pow_ne_zero 2 h1w)]; congr 1; ring
  refine ⟨h1u2, ?_⟩
  rw [hsub, hnum, div_div_div_cancel_right₀ (pow_ne_zero 2 h1w) _ _,
    show (4 : ℂ) * w = 2 * (2 * w) by ring,
    mul_div_mul_left _ _ (two_ne_zero' ℂ)]

private lemma cayley_v_slope {u : ℂ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hρ : 0 < u.re) (hρ4 : u.re < 1 / 4) (hq : 0 < -(σ * u.im)) (hql : -(σ * u.im) < u.re)
    (h1u2 : 1 + u ^ 2 ≠ 0) :
    let v : ℂ := 2 * u ^ 2 / (1 + u ^ 2)
    0 < v.re ∧ 0 < -(σ * v.im) ∧ (8 / 5 : ℝ) * (-(σ * u.im) / u.re) ≤ -(σ * v.im) / v.re := by
  intro v
  let sk : ℝ := -(σ * u.im) / u.re
  have hsk_pos : 0 < sk := div_pos hq hρ
  have hsk_lt1 : sk < 1 := (div_lt_one hρ).mpr hql
  have huim : u.im = -(σ * (u.re * sk)) := by
    have h1 : u.re * sk = -(σ * u.im) := mul_div_cancel₀ _ hρ.ne'
    rw [h1]; linear_combination -u.im * hσ
  have hns_u : 0 < normSq (1 + u ^ 2) := normSq_pos.mpr h1u2
  let num : ℂ := 2 * u ^ 2 * conj (1 + u ^ 2)
  have hv_eq : v = num * (((normSq (1 + u ^ 2))⁻¹ : ℝ) : ℂ) := by
    dsimp only [v, num]; rw [div_eq_mul_inv, inv_def, ← mul_assoc]
  let D : ℝ := (1 - sk ^ 2) + u.re ^ 2 * (1 + sk ^ 2) ^ 2
  have hD_pos : 0 < D := by
    have : 0 < 1 - sk ^ 2 := by nlinarith
    dsimp only [D]; positivity
  have hD_le : D ≤ 5 / 4 := by
    have hsk2 : 0 ≤ sk ^ 2 ∧ sk ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
    have h2 : (1 + sk ^ 2) ^ 2 ≤ 4 := by nlinarith [hsk2.1, hsk2.2]
    have h3 : u.re ^ 2 ≤ 1 / 16 := by nlinarith
    dsimp only [D]; nlinarith [sq_nonneg (1 + sk ^ 2)]
  have hre2 : (u ^ 2).re = u.re ^ 2 * (1 - sk ^ 2) := by
    simp only [sq, mul_re, huim]; linear_combination -u.re ^ 2 * sk ^ 2 * hσ
  have him2 : (u ^ 2).im = -(2 * σ * u.re ^ 2 * sk) := by
    simp only [sq, mul_im, huim]; ring
  have hnum_re : num.re = 2 * u.re ^ 2 * D := by
    have hcalc : num.re = 2 * ((u ^ 2).re + (u ^ 2).re ^ 2 + (u ^ 2).im ^ 2) := by
      let z2 := u ^ 2
      change (2 * z2 * conj (1 + z2)).re = 2 * (z2.re + z2.re ^ 2 + z2.im ^ 2)
      simp only [map_add, map_one, mul_re, mul_im, add_re, add_im, one_re, one_im,
        conj_re, conj_im, re_ofNat, im_ofNat]; ring
    rw [hcalc, hre2, him2]; dsimp only [D]; linear_combination 8 * u.re ^ 4 * sk ^ 2 * hσ
  have hnum_im : -(σ * num.im) = 4 * u.re ^ 2 * sk := by
    have hcalc : num.im = 2 * (u ^ 2).im := by
      let z2 := u ^ 2
      change (2 * z2 * conj (1 + z2)).im = 2 * z2.im
      simp only [map_add, map_one, mul_re, mul_im, add_re, add_im, one_re, one_im,
        conj_re, conj_im, re_ofNat, im_ofNat]; ring
    rw [hcalc, him2]; linear_combination 4 * u.re ^ 2 * sk * hσ
  have hv_re : v.re = 2 * u.re ^ 2 * D * (normSq (1 + u ^ 2))⁻¹ := by
    rw [hv_eq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hnum_re]
  have hv_im : -(σ * v.im) = 4 * u.re ^ 2 * sk * (normSq (1 + u ^ 2))⁻¹ := by
    rw [hv_eq, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    rw [show -(σ * (num.im * (normSq (1 + u ^ 2))⁻¹)) =
      -(σ * num.im) * (normSq (1 + u ^ 2))⁻¹ by ring, hnum_im]
  refine ⟨by rw [hv_re]; positivity, by rw [hv_im]; positivity, ?_⟩
  rw [hv_im, hv_re, mul_div_mul_right _ _ (inv_ne_zero hns_u.ne'),
    show 4 * u.re ^ 2 * sk = 2 * u.re ^ 2 * (2 * sk) by ring,
    mul_div_mul_left _ _ (by positivity : 2 * u.re ^ 2 ≠ 0), le_div_iff₀ hD_pos]
  nlinarith

private lemma cayley_slope_step {u u1 w1 : ℂ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hρ : 0 < u.re) (hρ4 : u.re < 1 / 4) (hq : 0 < -(σ * u.im)) (hql : -(σ * u.im) < u.re)
    (h1u2 : 1 + u ^ 2 ≠ 0) (hw1re : 0 < w1.re) (hw1im : 0 < σ * w1.im) (hw1n : ‖w1‖ < 1)
    (hw1ne : 1 + w1 ≠ 0) (hrec : u1 = (2 * u ^ 2 / (1 + u ^ 2)) / (1 + w1) ^ 2)
    (hρ1 : 0 < u1.re) :
    (8 / 5 : ℝ) * (-(σ * u.im) / u.re) ≤ -(σ * u1.im) / u1.re := by
  obtain ⟨hvre_pos, hvim_pos, hv_slope⟩ := cayley_v_slope hσ hρ hρ4 hq hql h1u2
  set v : ℂ := 2 * u ^ 2 / (1 + u ^ 2)
  let g : ℂ := conj ((1 + w1) ^ 2)
  have hns_g : 0 < normSq ((1 + w1) ^ 2) := normSq_pos.mpr (pow_ne_zero 2 hw1ne)
  have hgre_pos : 0 < g.re := by
    have heq : g.re = (1 + w1.re) ^ 2 - w1.im ^ 2 := by
      dsimp only [g]; simp only [conj_re, sq, mul_re, add_re, add_im, one_re, one_im]; ring
    have him1 : |w1.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm w1) hw1n
    have him2 : w1.im ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w1.im]
    rw [heq]; nlinarith
  have hgim_pos : 0 < -(σ * g.im) := by
    have heq : -(σ * g.im) = 2 * (1 + w1.re) * (σ * w1.im) := by
      dsimp only [g]; simp only [conj_im, sq, mul_im, add_re, add_im, one_re, one_im]; ring
    rw [heq]; positivity
  have hu1_eq : u1 = (v * g) * (((normSq ((1 + w1) ^ 2))⁻¹ : ℝ) : ℂ) := by
    rw [hrec, div_eq_mul_inv, inv_def, ← mul_assoc]
  have hu1_re : u1.re = (v.re * g.re - (-(σ * v.im)) * (-(σ * g.im))) *
      (normSq ((1 + w1) ^ 2))⁻¹ := by
    rw [hu1_eq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_re]
    congr 1; linear_combination v.im * g.im * hσ
  have hu1_im : -(σ * u1.im) = ((-(σ * v.im)) * g.re + v.re * (-(σ * g.im))) *
      (normSq ((1 + w1) ^ 2))⁻¹ := by
    rw [hu1_eq, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, mul_im]; ring
  have hden_pos : 0 < v.re * g.re - (-(σ * v.im)) * (-(σ * g.im)) := by
    rw [hu1_re, mul_pos_iff_of_pos_right (inv_pos.mpr hns_g)] at hρ1; exact hρ1
  have hsl_ge : -(σ * v.im) / v.re ≤ -(σ * u1.im) / u1.re := by
    rw [hu1_im, hu1_re, mul_div_mul_right _ _ (inv_ne_zero hns_g.ne'),
      div_le_div_iff₀ hvre_pos hden_pos]
    have h1 : 0 ≤ (-(σ * v.im)) * (-(σ * v.im)) * (-(σ * g.im)) := by positivity
    have h2 : 0 ≤ v.re * v.re * (-(σ * g.im)) := by positivity
    linarith
  exact le_trans hv_slope hsl_ge

/-- Universal finite first-crossing theorem: for every `(a, b) ∈ D` whose initial optimal ratio
`b_1^O / a_1^O` has nonzero imaginary part, there exists `k ≥ 1` with `‖a_k^O‖ ≤ ‖b_k^O‖`, so
`1 ≤ firstCrossing a b` and `‖(agoSeq a b m).1‖ ≤ ‖(agoSeq a b m).2‖` at `m = firstCrossing a b`. -/
theorem firstCrossing_nonempty {a b : ℂ} (hv : IsValidPair a b)
    (him : ((agoSeq a b 1).2 / (agoSeq a b 1).1).im ≠ 0) :
    {k : ℕ | 1 ≤ k ∧ ‖(agoSeq a b k).1‖ ≤ ‖(agoSeq a b k).2‖}.Nonempty ∧
      1 ≤ firstCrossing a b ∧
      ‖(agoSeq a b (firstCrossing a b)).1‖ ≤ ‖(agoSeq a b (firstCrossing a b)).2‖ ∧
      ∀ j : ℕ, 1 ≤ j → j < firstCrossing a b → ‖(agoSeq a b j).2‖ < ‖(agoSeq a b j).1‖ := by
  suffices hne : {k : ℕ | 1 ≤ k ∧ ‖(agoSeq a b k).1‖ ≤ ‖(agoSeq a b k).2‖}.Nonempty by
    have hmem := Nat.sInf_mem hne
    refine ⟨hne, hmem.1, hmem.2, fun j hj1 hjlt => lt_of_not_ge fun hle => ?_⟩
    exact not_le.mpr hjlt (Nat.sInf_le ⟨hj1, hle⟩)
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hlt_all : ∀ k : ℕ, 1 ≤ k → ‖agoRatio a b k‖ < 1 := by
    intro k hk
    have hvk := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) k
    rw [agoRatio, norm_div, div_lt_one (norm_pos_iff.mpr hvk.1)]
    by_contra hge
    have hmem : k ∈ {k : ℕ | 1 ≤ k ∧ ‖(agoSeq a b k).1‖ ≤ ‖(agoSeq a b k).2‖} :=
      ⟨hk, not_lt.mp hge⟩
    rw [hemp] at hmem; exact hmem
  -- Handle z_1.im > 0 and z_1.im < 0 uniformly via signed imaginary part `σ ∈ {1, -1}`
  let σ : ℝ := if 0 < (agoRatio a b 1).im then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hzim_pos : ∀ k : ℕ, 1 ≤ k → 0 < σ * (agoRatio a b k).im := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero =>
      simp only [add_zero]; dsimp only [σ]
      split_ifs with h
      · linarith
      · have hneg : (agoRatio a b 1).im < 0 := lt_of_le_of_ne (not_lt.mp h) him
        exact mul_pos_of_neg_of_neg (by norm_num) hneg
    | succ j ih =>
      have hform := (agoRatio_im_sign hv (k := 1 + j) (by omega)).1
      have hlt := hlt_all (1 + j) (by omega)
      have h1z : 0 < ‖1 + agoRatio a b (1 + j)‖ ^ 2 := by
        have hre := inPrincipalHalfPlane_re_nonneg
          (agoRatio_inPrincipalHalfPlane hv (k := 1 + j) (by omega))
        have hne : 1 + agoRatio a b (1 + j) ≠ 0 := by
          intro h0; have := congrArg re h0; simp at this; linarith
        exact sq_pos_of_pos (norm_pos_iff.mpr hne)
      have ihj := ih (by omega)
      rw [show 1 + (j + 1) = 1 + j + 1 by omega, hform]
      have h1lt : 0 < 1 - ‖agoRatio a b (1 + j)‖ := sub_pos.mpr hlt
      by_cases h : 0 < (agoRatio a b 1).im
      · have hσ1 : σ = 1 := if_pos h
        rw [hσ1, one_mul] at ihj ⊢
        have hwim : 0 < (principalSqrt (agoRatio a b (1 + j))).im :=
          (agoRatio_im_sign hv (k := 1 + j) (by omega)).2.1.mp ihj
        exact div_pos (mul_pos (by linarith) h1lt) h1z
      · have hσ1 : σ = -1 := if_neg h
        rw [hσ1] at ihj ⊢
        have hzn : (agoRatio a b (1 + j)).im < 0 := by linarith
        have hwim : (principalSqrt (agoRatio a b (1 + j))).im < 0 :=
          (agoRatio_im_sign hv (k := 1 + j) (by omega)).2.2.1.mp hzn
        have hdn : 2 * (principalSqrt (agoRatio a b (1 + j))).im *
            (1 - ‖agoRatio a b (1 + j)‖) / ‖1 + agoRatio a b (1 + j)‖ ^ 2 < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) h1lt) h1z
        linarith
  -- Cayley variable u_k = (1 - w_k) / (1 + w_k) with w_k = principalSqrt (z_k)
  let w : ℕ → ℂ := fun k => principalSqrt (agoRatio a b k)
  let u : ℕ → ℂ := fun k => (1 - w k) / (1 + w k)
  have hw_props : ∀ k : ℕ, 1 ≤ k → 0 < (w k).re ∧ 0 < σ * (w k).im ∧ ‖w k‖ < 1 ∧
      1 + w k ≠ 0 := by
    intro k hk
    have hwre := (agoRatio_step hv hk).2.2.1
    have hwim : 0 < σ * (w k).im := by
      have hz := hzim_pos k hk
      by_cases h : 0 < (agoRatio a b 1).im
      · have hσ1 : σ = 1 := if_pos h
        rw [hσ1, one_mul] at hz ⊢
        exact (agoRatio_im_sign hv hk).2.1.mp hz
      · have hσ1 : σ = -1 := if_neg h
        rw [hσ1] at hz ⊢
        have hzn : (agoRatio a b k).im < 0 := by linarith
        have hwn : (w k).im < 0 := (agoRatio_im_sign hv hk).2.2.1.mp hzn
        linarith
    have hnw : ‖w k‖ < 1 := by
      rw [norm_principalSqrt, Real.sqrt_lt' one_pos]; simpa using hlt_all k hk
    have h1w : 1 + w k ≠ 0 := by intro h0; have := congrArg re h0; simp at this; linarith
    exact ⟨hwre, hwim, hnw, h1w⟩
  have hu_props : ∀ k : ℕ, 1 ≤ k → 0 < (u k).re ∧ 0 < -(σ * (u k).im) ∧
      -(σ * (u k).im) < (u k).re := by
    intro k hk
    obtain ⟨hwre, hwim, hnw, h1w⟩ := hw_props k hk
    have hns : 0 < normSq (1 + w k) := normSq_pos.mpr h1w
    have hure : (u k).re = (1 - ‖w k‖ ^ 2) / normSq (1 + w k) := by
      dsimp only [u]
      rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero, Complex.sq_norm, div_eq_mul_inv]
      simp only [normSq_apply, map_add, map_one, sub_re, sub_im, add_re, add_im,
        one_re, one_im, mul_re, conj_re, conj_im]
      ring
    have huim : (u k).im = -2 * (w k).im / normSq (1 + w k) := by
      dsimp only [u]
      rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_im, ofReal_re, ofReal_im,
        mul_zero, zero_add, div_eq_mul_inv]
      simp only [map_add, map_one, sub_re, sub_im, add_re, add_im, one_re, one_im,
        mul_im, conj_re, conj_im]
      ring
    have hnw2 : ‖w k‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w k)]
    have hure_pos : 0 < (u k).re := by rw [hure]; exact div_pos (by linarith) hns
    have huim_pos : 0 < -(σ * (u k).im) := by
      rw [huim, show -(σ * (-2 * (w k).im / normSq (1 + w k))) =
        2 * (σ * (w k).im) / normSq (1 + w k) by ring]
      exact div_pos (by linarith) hns
    -- z_{k+1} = (1 - u_k^2) / (1 + u_k^2) and ‖z_{k+1}‖ < 1 gives 0 < (u_k^2).re
    obtain ⟨h1u2, hcay⟩ := cayley_ratio_eq hwre h1w
    have hzk1 : agoRatio a b (k + 1) = (1 - u k ^ 2) / (1 + u k ^ 2) := by
      have hst := (agoRatio_step hv hk).2.2.2.2
      have hsq : (w k) ^ 2 = agoRatio a b k := principalSqrt_sq _
      calc agoRatio a b (k + 1) = 2 * w k / (1 + agoRatio a b k) := hst
        _ = 2 * w k / (1 + w k ^ 2) := by rw [hsq]
        _ = (1 - u k ^ 2) / (1 + u k ^ 2) := hcay
    have hlt1 : ‖1 - u k ^ 2‖ < ‖1 + u k ^ 2‖ := by
      have := hlt_all (k + 1) (by omega)
      rwa [hzk1, norm_div, div_lt_one (norm_pos_iff.mpr h1u2)] at this
    have hu2re : 0 < (u k ^ 2).re := by
      have h := norm_sub_lt_norm_add_iff.mp hlt1
      rwa [one_mul, conj_re] at h
    have hdiff : (u k).re ^ 2 - (-(σ * (u k).im)) ^ 2 = (u k ^ 2).re := by
      have : (-(σ * (u k).im)) ^ 2 = σ ^ 2 * (u k).im ^ 2 := by ring
      rw [this, hσ_sq, one_mul]; simp [sq]
    exact ⟨hure_pos, huim_pos, by nlinarith⟩
  -- u_k → 0 since z_k → 1 ∈ slitPlane implies w_k → 1
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have hw_t : Tendsto w atTop (𝓝 1) := by
      have h1s : (1 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl one_pos)
      have ht := (continuousAt_principalSqrt h1s).tendsto.comp (agoRatio_tendsto_one hv)
      have hp1 : principalSqrt 1 = 1 := by
        simpa using principalSqrt_ofReal (zero_le_one' ℝ)
      rwa [hp1] at ht
    have hnum : Tendsto (fun k => 1 - w k) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub hw_t
    have hden : Tendsto (fun k => 1 + w k) atTop (𝓝 (1 + 1)) := tendsto_const_nhds.add hw_t
    have hq := hnum.div hden (by norm_num)
    rw [sub_self, zero_div] at hq
    exact hq
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hu_tendsto) (1 / 4) (by norm_num)
  let K := max 1 K₀
  have hK1 : 1 ≤ K := le_max_left _ _
  -- Slope s_k = -(σ * (u k).im) / (u k).re ∈ (0, 1) satisfies s_{k+1} > (8/5) * s_k for k ≥ K
  let s : ℕ → ℝ := fun k => -(σ * (u k).im) / (u k).re
  have hs_step : ∀ k : ℕ, K ≤ k → (8 / 5 : ℝ) * s k ≤ s (k + 1) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hK1 hk
    obtain ⟨hρ, hq, hql⟩ := hu_props k hk1
    obtain ⟨hρ1, _, _⟩ := hu_props (k + 1) (by omega)
    obtain ⟨hw1re, hw1im, hw1n, hw1ne⟩ := hw_props (k + 1) (by omega)
    obtain ⟨hwre, _, _, hwne⟩ := hw_props k hk1
    have hρ4 : (u k).re < 1 / 4 := by
      have hd : ‖u k‖ < 1 / 4 := by simpa using hK₀ k (le_trans (le_max_right _ _) hk)
      exact lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) hd
    obtain ⟨h1u2, hcay⟩ := cayley_ratio_eq hwre hwne
    have hzk1 : agoRatio a b (k + 1) = (1 - u k ^ 2) / (1 + u k ^ 2) := by
      have hst := (agoRatio_step hv hk1).2.2.2.2
      have hsq : (w k) ^ 2 = agoRatio a b k := principalSqrt_sq _
      calc agoRatio a b (k + 1) = 2 * w k / (1 + agoRatio a b k) := hst
        _ = 2 * w k / (1 + w k ^ 2) := by rw [hsq]
        _ = (1 - u k ^ 2) / (1 + u k ^ 2) := hcay
    have hrec : u (k + 1) = (2 * u k ^ 2 / (1 + u k ^ 2)) / (1 + w (k + 1)) ^ 2 := by
      have h1 : u (k + 1) = (1 - w (k + 1) ^ 2) / (1 + w (k + 1)) ^ 2 := by
        dsimp only [u]
        rw [div_eq_div_iff hw1ne (pow_ne_zero 2 hw1ne)]; ring
      have h2 : w (k + 1) ^ 2 = agoRatio a b (k + 1) := principalSqrt_sq _
      have h3 : 1 - (1 - u k ^ 2) / (1 + u k ^ 2) = 2 * u k ^ 2 / (1 + u k ^ 2) := by
        rw [one_sub_div h1u2]; congr 1; ring
      rw [h1, h2, hzk1, h3]
    exact cayley_slope_step hσ_sq hρ hρ4 hq hql h1u2 hw1re hw1im hw1n hw1ne hrec hρ1
  -- Geometric growth contradicts s (K + j) < 1
  have hs_grow : ∀ j : ℕ, (8 / 5 : ℝ) ^ j * s K ≤ s (K + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hst := hs_step (K + j) (by omega)
      rw [show K + (j + 1) = K + j + 1 by omega, pow_succ]
      nlinarith
  have hsK_pos : 0 < s K := div_pos (hu_props K hK1).2.1 (hu_props K hK1).1
  have htend_inf : Tendsto (fun j : ℕ => (8 / 5 : ℝ) ^ j * s K) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hsK_pos
  obtain ⟨j, hj⟩ := (tendsto_atTop.mp htend_inf 1).exists
  have hlt1 : s (K + j) < 1 :=
    (div_lt_one (hu_props (K + j) (by omega)).1).mpr (hu_props (K + j) (by omega)).2.2
  linarith [hs_grow j]

private lemma agoRelArg_identities {a b : ℂ} (hv : IsValidPair a b) {k : ℕ} (hk : 1 ≤ k) :
    agoRelArgA a b (k + 1) = agoRelArgA a b k + (1 + agoRatio a b k).arg ∧
      agoRelArgB a b (k + 1) = (agoRelArgA a b k + agoRelArgB a b k) / 2 ∧
      (agoSeq a b k).1 = (‖(agoSeq a b k).1‖ : ℂ) *
        exp ((((agoSeq a b 1).1.arg + agoRelArgA a b k : ℝ) : ℂ) * I) ∧
      (agoSeq a b k).2 = (‖(agoSeq a b k).2‖ : ℂ) *
        exp ((((agoSeq a b 1).1.arg + agoRelArgB a b k : ℝ) : ℂ) * I) := by
  have ha_rec : agoRelArgA a b (k + 1) = agoRelArgA a b k + (1 + agoRatio a b k).arg := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (by omega))
    rfl
  have hb_rec : agoRelArgB a b (k + 1) = (agoRelArgA a b k + agoRelArgB a b k) / 2 := by
    dsimp only [agoRelArgB]
    rw [ha_rec]
    obtain ⟨_, _, _, hqre, hq⟩ := agoRatio_step hv hk
    have hz := agoRatio_inPrincipalHalfPlane hv hk
    have hz0 := inPrincipalHalfPlane_ne_zero hz
    have h1z_re : 0 < (1 + agoRatio a b k).re := by
      have := inPrincipalHalfPlane_re_nonneg hz; simp; linarith
    have h1z_arg : |(1 + agoRatio a b k).arg| < Real.pi / 2 :=
      abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1z_re)
    have hq_arg : |(agoRatio a b (k + 1)).arg| < Real.pi / 2 :=
      abs_arg_lt_pi_div_two_iff.mpr (Or.inl hqre)
    have hsum_mem : (1 + agoRatio a b k).arg + (agoRatio a b (k + 1)).arg ∈
        Ioc (-Real.pi) Real.pi := by
      rw [abs_lt] at h1z_arg hq_arg
      exact ⟨by linarith, by linarith⟩
    have h1z0 : 1 + agoRatio a b k ≠ 0 := by intro h; simp [h] at h1z_re
    have hq0 : agoRatio a b (k + 1) ≠ 0 := by intro h; simp [h] at hqre
    have hprod : (1 + agoRatio a b k) * agoRatio a b (k + 1) =
        2 * principalSqrt (agoRatio a b k) := by
      rw [hq, mul_div_cancel₀ _ h1z0]
    have harg_prod : ((1 + agoRatio a b k) * agoRatio a b (k + 1)).arg =
        (1 + agoRatio a b k).arg + (agoRatio a b (k + 1)).arg := by
      have hpol : (1 + agoRatio a b k) * agoRatio a b (k + 1) =
          ((‖1 + agoRatio a b k‖ * ‖agoRatio a b (k + 1)‖ : ℝ) : ℂ) *
            exp ((((1 + agoRatio a b k).arg + (agoRatio a b (k + 1)).arg : ℝ) : ℂ) * I) := by
        calc (1 + agoRatio a b k) * agoRatio a b (k + 1)
            = (‖1 + agoRatio a b k‖ * exp ((1 + agoRatio a b k).arg * I)) *
              (‖agoRatio a b (k + 1)‖ * exp ((agoRatio a b (k + 1)).arg * I)) := by
              conv_lhs => rw [← norm_mul_exp_arg_mul_I (1 + agoRatio a b k),
                ← norm_mul_exp_arg_mul_I (agoRatio a b (k + 1))]
          _ = _ := by
              rw [show (‖1 + agoRatio a b k‖ : ℂ) * exp ((1 + agoRatio a b k).arg * I) *
                (‖agoRatio a b (k + 1)‖ * exp ((agoRatio a b (k + 1)).arg * I)) =
                (‖1 + agoRatio a b k‖ * ‖agoRatio a b (k + 1)‖) *
                (exp ((1 + agoRatio a b k).arg * I) * exp ((agoRatio a b (k + 1)).arg * I)) by
                  ring, ← exp_add]
              push_cast; ring
      rw [hpol, exp_mul_I, arg_mul_cos_add_sin_mul_I
        (mul_pos (norm_pos_iff.mpr h1z0) (norm_pos_iff.mpr hq0)) hsum_mem]
    have harg_rhs : (2 * principalSqrt (agoRatio a b k)).arg = (agoRatio a b k).arg / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_real_mul _ two_pos, arg_principalSqrt hz0]
    rw [hprod, harg_rhs] at harg_prod
    change agoRelArgA a b k + (1 + agoRatio a b k).arg + (agoRatio a b (k + 1)).arg =
      (agoRelArgA a b k + (agoRelArgA a b k + (agoRatio a b k).arg)) / 2
    linarith
  have hpol_a : ∀ m : ℕ, 1 ≤ m → (agoSeq a b m).1 = (‖(agoSeq a b m).1‖ : ℂ) *
      exp ((((agoSeq a b 1).1.arg + agoRelArgA a b m : ℝ) : ℂ) * I) := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction j with
    | zero =>
      simp only [add_zero, agoRelArgA]
      exact (norm_mul_exp_arg_mul_I _).symm
    | succ j ih =>
      have ha1 := (agoRatio_step hv (k := 1 + j) (by omega)).1
      have hrec : agoRelArgA a b (1 + j + 1) =
          agoRelArgA a b (1 + j) + (1 + agoRatio a b (1 + j)).arg := by
        rw [show 1 + j = j + 1 by omega]; rfl
      have hhalf : (1 + agoRatio a b (1 + j)) / 2 =
          (‖(1 + agoRatio a b (1 + j)) / 2‖ : ℂ) *
            exp (((1 + agoRatio a b (1 + j)).arg : ℂ) * I) := by
        have harg : ((1 + agoRatio a b (1 + j)) / 2).arg = (1 + agoRatio a b (1 + j)).arg := by
          rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
            arg_mul_real (by norm_num : (0 : ℝ) < 2⁻¹)]
        conv_lhs => rw [← norm_mul_exp_arg_mul_I ((1 + agoRatio a b (1 + j)) / 2), harg]
      have ih' := ih (by omega)
      rw [show 1 + (j + 1) = 1 + j + 1 by omega, ha1, norm_mul, hrec]
      conv_lhs => rw [ih', hhalf]
      rw [← mul_mul_mul_comm, ← exp_add, ofReal_mul]
      exact congrArg _ (congrArg exp (by push_cast; ring))
  have hpa := hpol_a k hk
  have hpb : (agoSeq a b k).2 = (‖(agoSeq a b k).2‖ : ℂ) *
      exp ((((agoSeq a b 1).1.arg + agoRelArgB a b k : ℝ) : ℂ) * I) := by
    have hvk := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) k
    have hbeq : (agoSeq a b k).2 = (agoSeq a b k).1 * agoRatio a b k := by
      dsimp only [agoRatio]; rw [mul_div_cancel₀ _ hvk.1]
    have hnb : ‖(agoSeq a b k).2‖ = ‖(agoSeq a b k).1‖ * ‖agoRatio a b k‖ := by
      rw [hbeq, norm_mul]
    rw [hnb]
    calc (agoSeq a b k).2 = (agoSeq a b k).1 *
          ((‖agoRatio a b k‖ : ℂ) * exp (((agoRatio a b k).arg : ℂ) * I)) := by
            rw [hbeq, norm_mul_exp_arg_mul_I]
      _ = _ := by
          conv_lhs => rw [hpa]
          rw [← mul_mul_mul_comm, ← exp_add, ofReal_mul, agoRelArgB]
          change (‖(agoSeq a b k).1‖ : ℂ) * ↑‖agoRatio a b k‖ * _ =
            ↑‖(agoSeq a b k).1‖ * ↑‖agoRatio a b k‖ *
              exp (((((agoSeq a b 1).1.arg +
                (agoRelArgA a b k + (agoRatio a b k).arg)) : ℝ) : ℂ) * I)
          exact congrArg _ (congrArg exp (by push_cast; ring))
  exact ⟨ha_rec, hb_rec, hpa, hpb⟩

private lemma arg_one_add_between {z : ℂ} (hz : inPrincipalHalfPlane z) :
    (0 < z.im → 0 < (1 + z).arg ∧ (1 + z).arg < z.arg) ∧
      (z.im < 0 → z.arg < (1 + z).arg ∧ (1 + z).arg < 0) ∧
      (z.im = 0 → (1 + z).arg = 0 ∧ z.arg = 0) := by
  have hzre := inPrincipalHalfPlane_re_nonneg hz
  have h1re : 0 < (1 + z).re := by simp; linarith
  have h10 : 1 + z ≠ 0 := by intro h; simp [h] at h1re
  have hz0 := inPrincipalHalfPlane_ne_zero hz
  refine ⟨fun hp => ?_, fun hn => ?_, fun h0 => ?_⟩
  · have h1im : 0 < (1 + z).im := by simp [hp]
    have h1pos : 0 < (1 + z).arg := lt_of_le_of_ne (arg_nonneg_iff.mpr h1im.le)
      fun heq => h1im.ne' (arg_eq_zero_iff.mp heq.symm).2
    have h1lt : (1 + z).arg < Real.pi / 2 :=
      (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1re))).2
    have hzle : z.arg ≤ Real.pi / 2 := (inPrincipalHalfPlane_iff_arg.mp hz).2.2
    have hzpos : 0 < z.arg := lt_of_le_of_ne (arg_nonneg_iff.mpr hp.le)
      fun heq => hp.ne' (arg_eq_zero_iff.mp heq.symm).2
    -- Compare sin(z.arg - (1+z).arg) = (z * conj(1+z)).im / (‖z‖ * ‖1+z‖) = z.im / (...) > 0
    have hsin : Real.sin (z.arg - (1 + z).arg) = z.im / (‖z‖ * ‖1 + z‖) := by
      have h1 : z * conj (1 + z) = ((‖z‖ * ‖1 + z‖ : ℝ) : ℂ) *
          exp (((z.arg - (1 + z).arg : ℝ) : ℂ) * I) := by
        have hc : conj (1 + z) = (‖1 + z‖ : ℂ) * exp (((-(1 + z).arg : ℝ) : ℂ) * I) := by
          conv_lhs => rw [← norm_mul_exp_arg_mul_I (1 + z)]
          rw [map_mul, conj_ofReal, ← exp_conj]; simp [neg_mul]
        calc z * conj (1 + z) =
              (‖z‖ * exp (z.arg * I)) * (‖1 + z‖ * exp (((-(1 + z).arg : ℝ) : ℂ) * I)) := by
              rw [hc, norm_mul_exp_arg_mul_I]
          _ = _ := by
              rw [show (‖z‖ : ℂ) * exp (z.arg * I) *
                (‖1 + z‖ * exp (((-(1 + z).arg : ℝ) : ℂ) * I)) =
                (‖z‖ * ‖1 + z‖) * (exp (z.arg * I) * exp (((-(1 + z).arg : ℝ) : ℂ) * I)) by ring,
                ← exp_add]
              rw [ofReal_mul]; exact congrArg _ (congrArg exp (by push_cast; ring))
      have him_eq := congrArg im h1
      have hlhs : (z * conj (1 + z)).im = z.im := by simp [mul_im]; ring
      rw [hlhs, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, exp_ofReal_mul_I_im] at him_eq
      have hpos : 0 < ‖z‖ * ‖1 + z‖ := mul_pos (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr h10)
      rw [eq_div_iff hpos.ne']; linarith
    have hspos : 0 < Real.sin (z.arg - (1 + z).arg) := by
      rw [hsin]; exact div_pos hp (mul_pos (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr h10))
    refine ⟨h1pos, ?_⟩
    by_contra hge
    have hnonpos : Real.sin (z.arg - (1 + z).arg) ≤ 0 := by
      rw [← neg_neg (z.arg - (1 + z).arg), Real.sin_neg]
      have : 0 ≤ (1 + z).arg - z.arg := by linarith
      rcases eq_or_lt_of_le this with h0' | hlt'
      · simp [show -(z.arg - (1 + z).arg) = 0 by linarith]
      · linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < -(z.arg - (1 + z).arg) by linarith)
          (by linarith)]
    linarith
  · have h1im : (1 + z).im < 0 := by simp [hn]
    have h1neg : (1 + z).arg < 0 := arg_neg_iff.mpr h1im
    have h1gt : -(Real.pi / 2) < (1 + z).arg :=
      (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1re))).1
    have hzgt : -(Real.pi / 2) < z.arg := (inPrincipalHalfPlane_iff_arg.mp hz).2.1
    have hsin : Real.sin ((1 + z).arg - z.arg) = -z.im / (‖z‖ * ‖1 + z‖) := by
      have h1 : (1 + z) * conj z = ((‖z‖ * ‖1 + z‖ : ℝ) : ℂ) *
          exp ((((1 + z).arg - z.arg : ℝ) : ℂ) * I) := by
        have hc : conj z = (‖z‖ : ℂ) * exp (((-z.arg : ℝ) : ℂ) * I) := by
          conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
          rw [map_mul, conj_ofReal, ← exp_conj]; simp [neg_mul]
        calc (1 + z) * conj z =
              (‖1 + z‖ * exp ((1 + z).arg * I)) * (‖z‖ * exp (((-z.arg : ℝ) : ℂ) * I)) := by
              conv_lhs => rw [← norm_mul_exp_arg_mul_I (1 + z)]
              rw [hc]
          _ = _ := by
              rw [show (‖1 + z‖ : ℂ) * exp ((1 + z).arg * I) *
                (‖z‖ * exp (((-z.arg : ℝ) : ℂ) * I)) =
                (‖z‖ * ‖1 + z‖) * (exp ((1 + z).arg * I) * exp (((-z.arg : ℝ) : ℂ) * I)) by ring,
                ← exp_add]
              rw [ofReal_mul]; exact congrArg _ (congrArg exp (by push_cast; ring))
      have him_eq := congrArg im h1
      have hlhs : ((1 + z) * conj z).im = -z.im := by simp [mul_im]; ring
      rw [hlhs, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, exp_ofReal_mul_I_im] at him_eq
      have hpos : 0 < ‖z‖ * ‖1 + z‖ := mul_pos (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr h10)
      rw [eq_div_iff hpos.ne']; linarith
    have hspos : 0 < Real.sin ((1 + z).arg - z.arg) := by
      rw [hsin]
      exact div_pos (neg_pos.mpr hn) (mul_pos (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr h10))
    refine ⟨?_, h1neg⟩
    by_contra hge
    have hnonpos : Real.sin ((1 + z).arg - z.arg) ≤ 0 := by
      rw [← neg_neg ((1 + z).arg - z.arg), Real.sin_neg]
      have : 0 ≤ z.arg - (1 + z).arg := by linarith
      rcases eq_or_lt_of_le this with h0' | hlt'
      · simp [show -((1 + z).arg - z.arg) = 0 by linarith]
      · have hzu : z.arg < 0 := arg_neg_iff.mpr hn
        linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < -((1 + z).arg - z.arg) by linarith)
          (by linarith [Real.pi_pos])]
    linarith
  · exact ⟨arg_eq_zero_iff.mpr ⟨h1re.le, by simp [h0]⟩,
      arg_eq_zero_iff.mpr ⟨hzre, h0⟩⟩

private lemma phase_interval_trap {a b : ℂ} (hv : IsValidPair a b) {L U : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (ha : agoRelArgA a b k ∈ Icc L U) (hb : agoRelArgB a b k ∈ Icc L U) :
    ∀ j : ℕ, agoRelArgA a b (k + j) ∈ Icc L U ∧ agoRelArgB a b (k + j) ∈ Icc L U
  | 0 => by simpa using ⟨ha, hb⟩
  | j + 1 => by
    obtain ⟨iha, ihb⟩ := phase_interval_trap hv hk ha hb j
    obtain ⟨harec, hbrec, _, _⟩ := agoRelArg_identities hv (k := k + j) (by omega)
    have hbet := arg_one_add_between (agoRatio_inPrincipalHalfPlane hv (k := k + j) (by omega))
    have hdiff : agoRelArgB a b (k + j) - agoRelArgA a b (k + j) = (agoRatio a b (k + j)).arg := by
      simp [agoRelArgB, agoRatio]
    rw [show k + (j + 1) = k + j + 1 by omega]
    refine ⟨?_, ⟨by linarith [iha.1, ihb.1], by linarith [iha.2, ihb.2]⟩⟩
    rw [harec]
    rcases lt_trichotomy (agoRatio a b (k + j)).im 0 with hn | h0 | hp
    · have ⟨h1, h2⟩ := hbet.2.1 hn
      exact ⟨by linarith [ihb.1], by linarith [iha.2]⟩
    · have ⟨h1, _⟩ := hbet.2.2 h0
      exact ⟨by linarith [iha.1], by linarith [iha.2]⟩
    · have ⟨h1, h2⟩ := hbet.1 hp
      exact ⟨by linarith [iha.1], by linarith [ihb.2]⟩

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
  intro m β
  have hz1 := agoRatio_inPrincipalHalfPlane hv (k := 1) le_rfl
  have hβ1 : β 1 = (agoRatio a b 1).arg := by simp [β, agoRelArgB, agoRelArgA, agoRatio]
  have hα1 : agoRelArgA a b 1 = 0 := rfl
  have hcase_zero : (agoRatio a b 1).im = 0 → ∀ k : ℕ, 1 ≤ k → β k = 0 := by
    intro h0
    have hall : ∀ j : ℕ, (agoRatio a b (1 + j)).im = 0 ∧ agoRelArgA a b (1 + j) = 0 ∧
        β (1 + j) = 0 := by
      intro j
      induction j with
      | zero =>
        have harg0 := (arg_one_add_between hz1).2.2 h0 |>.2
        exact ⟨h0, rfl, by simpa [hβ1] using harg0⟩
      | succ j ih =>
        obtain ⟨hform, _, _, hiff⟩ := agoRatio_im_sign hv (k := 1 + j) (by omega)
        have hw0 := hiff.mp ih.1
        have him1 : (agoRatio a b (1 + (j + 1))).im = 0 := by
          rw [show 1 + (j + 1) = 1 + j + 1 by omega, hform, hw0]; ring
        obtain ⟨harec, hbrec, _, _⟩ := agoRelArg_identities hv (k := 1 + j) (by omega)
        have h1arg := (arg_one_add_between (agoRatio_inPrincipalHalfPlane hv
          (k := 1 + j) (by omega))).2.2 ih.1 |>.1
        rw [show 1 + (j + 1) = 1 + j + 1 by omega]
        refine ⟨him1, by rw [harec, ih.2.1, h1arg, add_zero], ?_⟩
        dsimp only [β] at ih ⊢; rw [hbrec, ih.2.1, ih.2.2]; ring
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact (hall j).2.2
  have hcase_pos : 0 < (agoRatio a b 1).im →
      0 < β (m + 1) ∧ β (m + 1) < β 1 ∧ β 1 ≤ Real.pi / 2 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m → β (j + 1) < β j) ∧
      (∀ k : ℕ, m + 1 ≤ k → β (m + 1) ≤ β k ∧ β k ≤ β m) := by
    intro hp
    obtain ⟨_, hm1, hm_ge, hm_lt⟩ := firstCrossing_nonempty hv hp.ne'
    have hm_norm : 1 ≤ ‖agoRatio a b m‖ := by
      have hvm := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) m
      rwa [agoRatio, norm_div, one_le_div (norm_pos_iff.mpr hvm.1)]
    -- Induction for 1 ≤ j ≤ m: 0 < z_j.im, 0 ≤ α_j < β_j
    have hpre_d : ∀ d : ℕ, 1 + d ≤ m →
        0 < (agoRatio a b (1 + d)).im ∧ 0 ≤ agoRelArgA a b (1 + d) ∧
          agoRelArgA a b (1 + d) < β (1 + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [add_zero]
        have hz1pos : 0 < β 1 := by
          rw [hβ1]
          exact lt_of_le_of_ne (arg_nonneg_iff.mpr hp.le)
            fun heq => hp.ne' (arg_eq_zero_iff.mp heq.symm).2
        exact ⟨hp, le_rfl, hz1pos⟩
      | succ d ih =>
        intro hjm
        obtain ⟨himd, hαd, hlt_d⟩ := ih (by omega)
        have hvm := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (1 + d)
        have hn_lt : ‖agoRatio a b (1 + d)‖ < 1 := by
          rw [agoRatio, norm_div, div_lt_one (norm_pos_iff.mpr hvm.1)]
          exact hm_lt (1 + d) (by omega) (by omega)
        obtain ⟨hform, hpiff, _, _⟩ := agoRatio_im_sign hv (k := 1 + d) (by omega)
        have h1z0 : 1 + agoRatio a b (1 + d) ≠ 0 := by
          have := inPrincipalHalfPlane_re_nonneg (agoRatio_inPrincipalHalfPlane hv
            (k := 1 + d) (by omega))
          intro h0; have := congrArg re h0; simp at this; linarith
        have him1 : 0 < (agoRatio a b (1 + d + 1)).im := by
          rw [hform]
          exact div_pos (mul_pos (by linarith [hpiff.mp himd]) (by linarith))
            (sq_pos_of_pos (norm_pos_iff.mpr h1z0))
        have harg1 : 0 < (agoRatio a b (1 + d + 1)).arg :=
          lt_of_le_of_ne (arg_nonneg_iff.mpr him1.le)
            fun heq => him1.ne' (arg_eq_zero_iff.mp heq.symm).2
        have h1pos := (arg_one_add_between (agoRatio_inPrincipalHalfPlane hv
          (k := 1 + d) (by omega))).1 himd |>.1
        have harec := (agoRelArg_identities hv (k := 1 + d) (by omega)).1
        rw [show 1 + (d + 1) = 1 + d + 1 by omega]
        refine ⟨him1, by rw [harec]; linarith, ?_⟩
        rw [show β (1 + d + 1) =
          agoRelArgA a b (1 + d + 1) + (agoRatio a b (1 + d + 1)).arg from rfl]
        linarith
    have hpre : ∀ j : ℕ, 1 ≤ j → j ≤ m →
        0 < (agoRatio a b j).im ∧ 0 ≤ agoRelArgA a b j ∧ agoRelArgA a b j < β j := by
      intro j hj1 hjm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
      exact hpre_d d hjm
    have hdec : ∀ j : ℕ, 1 ≤ j → j ≤ m → β (j + 1) < β j := by
      intro j hj1 hjm
      have hbrec := (agoRelArg_identities hv hj1).2.1
      have hlt := (hpre j hj1 hjm).2.2
      dsimp only [β] at hlt ⊢; linarith
    obtain ⟨himm, hαm, hltm⟩ := hpre m hm1 le_rfl
    obtain ⟨harecm, hbrecm, _, _⟩ := agoRelArg_identities hv hm1
    have hβm1_pos : 0 < β (m + 1) := by dsimp only [β] at hltm ⊢; linarith
    -- At step m: ‖z_m‖ ≥ 1 and z_m.im > 0 implies z_{m+1}.im ≤ 0, so β_{m+1} ≤ α_{m+1} < β_m
    have hzim_m1 : (agoRatio a b (m + 1)).im ≤ 0 := by
      obtain ⟨hform, hpiff, _, _⟩ := agoRatio_im_sign hv hm1
      rw [hform]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [hpiff.mp himm]) (by linarith))
        (sq_nonneg _)
    have harg_m1 : (agoRatio a b (m + 1)).arg ≤ 0 := by
      rcases lt_or_eq_of_le hzim_m1 with hn | h0
      · exact (arg_neg_iff.mpr hn).le
      · exact (arg_eq_zero_iff.mpr ⟨(agoRatio_step hv hm1).2.2.2.1.le, h0⟩).le
    have hα_ge : β (m + 1) ≤ agoRelArgA a b (m + 1) := by
      have : β (m + 1) = agoRelArgA a b (m + 1) + (agoRatio a b (m + 1)).arg := rfl
      linarith
    have hα_lt : agoRelArgA a b (m + 1) < β m := by
      have hlt1 := (arg_one_add_between (agoRatio_inPrincipalHalfPlane hv hm1)).1 himm |>.2
      change agoRelArgA a b (m + 1) < agoRelArgA a b m + (agoRatio a b m).arg
      change agoRelArgA a b (m + 1) = agoRelArgA a b m + (1 + agoRatio a b m).arg at harecm
      linarith
    have htrap : ∀ k : ℕ, m + 1 ≤ k → β (m + 1) ≤ β k ∧ β k ≤ β m := by
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact (phase_interval_trap hv (k := m + 1) (by omega)
        ⟨hα_ge, hα_lt.le⟩ ⟨le_rfl, (hdec m hm1 le_rfl).le⟩ j).2
    have hβm_le : ∀ d : ℕ, 1 + d ≤ m + 1 → β (1 + d) ≤ β 1 := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have h1 := hdec (1 + d) (by omega) (by omega)
        rw [show 1 + (d + 1) = 1 + d + 1 by omega]
        exact le_trans h1.le (ih (by omega))
    have hβm1_lt1 : β (m + 1) < β 1 :=
      lt_of_lt_of_le (hdec m hm1 le_rfl)
        (by have h := hβm_le (m - 1) (by omega); rwa [Nat.add_sub_of_le hm1] at h)
    have hβ1_le : β 1 ≤ Real.pi / 2 := by
      rw [hβ1]; exact (inPrincipalHalfPlane_iff_arg.mp hz1).2.2
    exact ⟨hβm1_pos, hβm1_lt1, hβ1_le, hdec, htrap⟩
  have hcase_neg : (agoRatio a b 1).im < 0 →
      -(Real.pi / 2) < β 1 ∧ β 1 < β (m + 1) ∧ β (m + 1) < 0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m → β j < β (j + 1)) ∧
      (∀ k : ℕ, m + 1 ≤ k → β m ≤ β k ∧ β k ≤ β (m + 1)) := by
    intro hn
    obtain ⟨_, hm1, hm_ge, hm_lt⟩ := firstCrossing_nonempty hv hn.ne
    have hm_norm : 1 ≤ ‖agoRatio a b m‖ := by
      have hvm := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) m
      rwa [agoRatio, norm_div, one_le_div (norm_pos_iff.mpr hvm.1)]
    have hpre_d : ∀ d : ℕ, 1 + d ≤ m →
        (agoRatio a b (1 + d)).im < 0 ∧ agoRelArgA a b (1 + d) ≤ 0 ∧
          β (1 + d) < agoRelArgA a b (1 + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [add_zero]
        exact ⟨hn, le_rfl, by rw [hβ1]; exact arg_neg_iff.mpr hn⟩
      | succ d ih =>
        intro hjm
        obtain ⟨himd, hαd, hlt_d⟩ := ih (by omega)
        have hvm := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (1 + d)
        have hn_lt : ‖agoRatio a b (1 + d)‖ < 1 := by
          rw [agoRatio, norm_div, div_lt_one (norm_pos_iff.mpr hvm.1)]
          exact hm_lt (1 + d) (by omega) (by omega)
        obtain ⟨hform, _, hniff, _⟩ := agoRatio_im_sign hv (k := 1 + d) (by omega)
        have h1z0 : 1 + agoRatio a b (1 + d) ≠ 0 := by
          have := inPrincipalHalfPlane_re_nonneg (agoRatio_inPrincipalHalfPlane hv
            (k := 1 + d) (by omega))
          intro h0; have := congrArg re h0; simp at this; linarith
        have him1 : (agoRatio a b (1 + d + 1)).im < 0 := by
          rw [hform]
          exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [hniff.mp himd])
            (by linarith)) (sq_pos_of_pos (norm_pos_iff.mpr h1z0))
        have harg1 : (agoRatio a b (1 + d + 1)).arg < 0 := arg_neg_iff.mpr him1
        have h1neg := (arg_one_add_between (agoRatio_inPrincipalHalfPlane hv
          (k := 1 + d) (by omega))).2.1 himd |>.2
        have harec := (agoRelArg_identities hv (k := 1 + d) (by omega)).1
        rw [show 1 + (d + 1) = 1 + d + 1 by omega]
        refine ⟨him1, by rw [harec]; linarith, ?_⟩
        rw [show β (1 + d + 1) =
          agoRelArgA a b (1 + d + 1) + (agoRatio a b (1 + d + 1)).arg from rfl]
        linarith
    have hpre : ∀ j : ℕ, 1 ≤ j → j ≤ m →
        (agoRatio a b j).im < 0 ∧ agoRelArgA a b j ≤ 0 ∧ β j < agoRelArgA a b j := by
      intro j hj1 hjm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
      exact hpre_d d hjm
    have hinc : ∀ j : ℕ, 1 ≤ j → j ≤ m → β j < β (j + 1) := by
      intro j hj1 hjm
      have hbrec := (agoRelArg_identities hv hj1).2.1
      have hlt := (hpre j hj1 hjm).2.2
      dsimp only [β] at hlt ⊢; linarith
    obtain ⟨himm, hαm, hltm⟩ := hpre m hm1 le_rfl
    obtain ⟨harecm, hbrecm, _, _⟩ := agoRelArg_identities hv hm1
    have hβm1_neg : β (m + 1) < 0 := by dsimp only [β] at hltm ⊢; linarith
    have hzim_m1 : 0 ≤ (agoRatio a b (m + 1)).im := by
      obtain ⟨hform, _, hniff, _⟩ := agoRatio_im_sign hv hm1
      rw [hform]
      exact div_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (by linarith [hniff.mp himm]) (by linarith))
        (sq_nonneg _)
    have harg_m1 : 0 ≤ (agoRatio a b (m + 1)).arg := arg_nonneg_iff.mpr hzim_m1
    have hα_le : agoRelArgA a b (m + 1) ≤ β (m + 1) := by
      have : β (m + 1) = agoRelArgA a b (m + 1) + (agoRatio a b (m + 1)).arg := rfl
      linarith
    have hα_gt : β m < agoRelArgA a b (m + 1) := by
      have hgt1 := (arg_one_add_between (agoRatio_inPrincipalHalfPlane hv hm1)).2.1 himm |>.1
      change agoRelArgA a b m + (agoRatio a b m).arg < agoRelArgA a b (m + 1)
      change agoRelArgA a b (m + 1) = agoRelArgA a b m + (1 + agoRatio a b m).arg at harecm
      linarith
    have htrap : ∀ k : ℕ, m + 1 ≤ k → β m ≤ β k ∧ β k ≤ β (m + 1) := by
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact (phase_interval_trap hv (k := m + 1) (by omega)
        ⟨hα_gt.le, hα_le⟩ ⟨(hinc m hm1 le_rfl).le, le_rfl⟩ j).2
    have hβm_ge : ∀ d : ℕ, 1 + d ≤ m + 1 → β 1 ≤ β (1 + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have h1 := hinc (1 + d) (by omega) (by omega)
        rw [show 1 + (d + 1) = 1 + d + 1 by omega]
        exact le_trans (ih (by omega)) h1.le
    have hβ1_lt : β 1 < β (m + 1) :=
      lt_of_le_of_lt
        (by have h := hβm_ge (m - 1) (by omega); rwa [Nat.add_sub_of_le hm1] at h)
        (hinc m hm1 le_rfl)
    have hβ1_gt : -(Real.pi / 2) < β 1 := by
      rw [hβ1]; exact (inPrincipalHalfPlane_iff_arg.mp hz1).2.1
    exact ⟨hβ1_gt, hβ1_lt, hβm1_neg, hinc, htrap⟩
  refine ⟨?_, ?_, hcase_pos, hcase_neg, hcase_zero⟩
  · intro k hk
    rcases lt_trichotomy (agoRatio a b 1).im 0 with hn | h0 | hp
    · obtain ⟨_, hlt, _, hinc, htrap⟩ := hcase_neg hn
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      have hstep_le : ∀ a' d : ℕ, 1 ≤ a' → a' + d ≤ m + 1 → β a' ≤ β (a' + d) := by
        intro a' d
        induction d with
        | zero => intros; simp
        | succ d ih =>
          intro ha' had
          rw [show a' + (d + 1) = a' + d + 1 by omega]
          exact le_trans (ih ha' (by omega)) (hinc (a' + d) (by omega) (by omega)).le
      have hmon : ∀ j, 1 ≤ j → j ≤ m + 1 → β 1 ≤ β j ∧ β j ≤ β (m + 1) := fun j hj1 hjm =>
        ⟨by simpa [Nat.add_sub_of_le hj1] using hstep_le 1 (j - 1) le_rfl (by omega),
         by simpa [Nat.add_sub_of_le hjm] using hstep_le j (m + 1 - j) hj1 (by omega)⟩
      by_cases hkm : k ≤ m + 1
      · exact hmon k hk hkm
      · obtain ⟨h1, h2⟩ := htrap k (by omega)
        have hm1 : 1 ≤ m := (firstCrossing_nonempty hv hn.ne).2.1
        exact ⟨le_trans (hmon m hm1 (by omega)).1 h1, h2⟩
    · have hz := hcase_zero h0
      rw [hz 1 le_rfl, hz (m + 1) (by omega), hz k hk]; simp
    · obtain ⟨_, hlt, _, hdec, htrap⟩ := hcase_pos hp
      rw [min_eq_right hlt.le, max_eq_left hlt.le]
      have hstep_ge : ∀ a' d : ℕ, 1 ≤ a' → a' + d ≤ m + 1 → β (a' + d) ≤ β a' := by
        intro a' d
        induction d with
        | zero => intros; simp
        | succ d ih =>
          intro ha' had
          rw [show a' + (d + 1) = a' + d + 1 by omega]
          exact le_trans (hdec (a' + d) (by omega) (by omega)).le (ih ha' (by omega))
      have hmon : ∀ j, 1 ≤ j → j ≤ m + 1 → β (m + 1) ≤ β j ∧ β j ≤ β 1 := fun j hj1 hjm =>
        ⟨by simpa [Nat.add_sub_of_le hjm] using hstep_ge j (m + 1 - j) hj1 (by omega),
         by simpa [Nat.add_sub_of_le hj1] using hstep_ge 1 (j - 1) le_rfl (by omega)⟩
      by_cases hkm : k ≤ m + 1
      · exact hmon k hk hkm
      · obtain ⟨h1, h2⟩ := htrap k (by omega)
        have hm1 : 1 ≤ m := (firstCrossing_nonempty hv hp.ne').2.1
        exact ⟨h1, le_trans h2 (hmon m hm1 (by omega)).2⟩
  · rcases lt_trichotomy (agoRatio a b 1).im 0 with hn | h0 | hp
    · obtain ⟨h1, h2, h3, _, _⟩ := hcase_neg hn
      rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    · rw [hcase_zero h0 1 le_rfl, hcase_zero h0 (m + 1) (by omega), sub_self, abs_zero]
      positivity
    · obtain ⟨h1, h2, h3, _, _⟩ := hcase_pos hp
      rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ## Section 6: Exact Two-Index Characterization & Two-Step Radical Regime -/

private lemma exp_inPrincipalHalfPlane_iff (θ : ℝ) :
    inPrincipalHalfPlane (exp ((θ : ℂ) * I)) ↔
      ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Ioc (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · intro h
    have harg := (inPrincipalHalfPlane_iff_arg.mp h).2
    let φ := (exp ((θ : ℂ) * I)).arg
    have heq : exp ((θ : ℂ) * I) = exp ((φ : ℂ) * I) := by
      have := norm_mul_exp_arg_mul_I (exp ((θ : ℂ) * I))
      rw [norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rw [exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have hre : θ = φ + k * (2 * Real.pi) := by
      have him := congrArg im hk
      simpa using him
    exact ⟨k, by rw [show θ - k * (2 * Real.pi) = φ by linarith]; exact harg⟩
  · rintro ⟨k, hk⟩
    let φ := θ - k * (2 * Real.pi)
    have heq : exp ((θ : ℂ) * I) = exp ((φ : ℂ) * I) := by
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨k, ?_⟩
      dsimp only [φ]; push_cast; ring
    rw [heq, inPrincipalHalfPlane_iff_arg]
    refine ⟨exp_ne_zero _, ?_⟩
    rw [exp_mul_I, arg_cos_add_sin_mul_I
      ⟨by linarith [hk.1, Real.pi_pos], by linarith [hk.2, Real.pi_pos]⟩]
    exact hk

private lemma short_arc_inPrincipalHalfPlane {θ₁ θ₂ θ : ℝ}
    (h1 : inPrincipalHalfPlane (exp ((θ₁ : ℂ) * I)))
    (h2 : inPrincipalHalfPlane (exp ((θ₂ : ℂ) * I)))
    (hspan : θ₂ - θ₁ < Real.pi) (hθ : θ ∈ Icc θ₁ θ₂) :
    inPrincipalHalfPlane (exp ((θ : ℂ) * I)) := by
  obtain ⟨k₁, hk₁⟩ := (exp_inPrincipalHalfPlane_iff θ₁).mp h1
  obtain ⟨k₂, hk₂⟩ := (exp_inPrincipalHalfPlane_iff θ₂).mp h2
  refine (exp_inPrincipalHalfPlane_iff θ).mpr ⟨k₁, ?_⟩
  have hgt : -(Real.pi / 2) < θ - k₁ * (2 * Real.pi) := by linarith [hk₁.1, hθ.1]
  have hle2 : θ₂ - k₁ * (2 * Real.pi) ≤ Real.pi / 2 := by
    have hlt3 : θ₂ - k₁ * (2 * Real.pi) < 3 * Real.pi / 2 := by linarith [hk₁.2, hspan]
    have hge1 : -(Real.pi / 2) < θ₂ - k₁ * (2 * Real.pi) := by linarith [hk₁.1, hθ.1, hθ.2]
    have hdiff : ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) =
        (θ₂ - k₁ * (2 * Real.pi)) - (θ₂ - k₂ * (2 * Real.pi)) := by push_cast; ring
    have hkl : ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      linarith [hk₂.1, hlt3]
    have hkg : -(2 * Real.pi) < ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
      linarith [hk₂.2, hge1]
    have hpi : 0 < 2 * Real.pi := by positivity
    have hku : ((k₂ - k₁ : ℤ) : ℝ) < 1 := by nlinarith
    have hkd : (-1 : ℝ) < ((k₂ - k₁ : ℤ) : ℝ) := by nlinarith
    have hk_eq : k₂ = k₁ := by
      have h1' : k₂ - k₁ < 1 := by exact_mod_cast hku
      have h2' : -1 < k₂ - k₁ := by exact_mod_cast hkd
      omega
    subst hk_eq; exact hk₂.2
  exact ⟨hgt, by linarith [hθ.2]⟩

/-- **Main Theorem (Exact Equality Locus of the Principal and Optimal Complex AGMs,
MathOverflow 386363).** For every `(a, b) ∈ ℂ²` with `a ≠ 0`, `b ≠ 0`, `a ≠ b`, and `a ≠ -b`,
both `agp a b` and `ago a b` exist as nonzero complex limits, and
`agp a b = ago a b ↔ inPrincipalHalfPlane (agoSeq a b 1).2 ∧
  inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2`. -/
theorem mathoverflow_386363 {a b : ℂ} (hv : IsValidPair a b) :
    agp a b = ago a b ↔
      inPrincipalHalfPlane (agoSeq a b 1).2 ∧
        inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2 := by
  rw [agp_eq_ago_iff_forall_step hv]
  constructor
  · intro h
    exact ⟨h 1 le_rfl, h (firstCrossing a b + 1) (by omega)⟩
  · rintro ⟨hb1, hbm⟩ k hk
    obtain ⟨hext, hspan, _, _, _⟩ := phase_extrema_at_one_and_firstCrossing_succ hv
    let m := firstCrossing a b
    let α₀ := (agoSeq a b 1).1.arg
    let β := agoRelArgB a b
    have hexp : ∀ j : ℕ, 1 ≤ j →
        (inPrincipalHalfPlane (agoSeq a b j).2 ↔
          inPrincipalHalfPlane (exp (((α₀ + β j : ℝ) : ℂ) * I))) := by
      intro j hj
      have hpol := (agoRelArg_identities hv hj).2.2.2
      have hnj : 0 < ‖(agoSeq a b j).2‖ :=
        norm_pos_iff.mpr (isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) j).2.1
      conv_lhs => rw [hpol]
      exact inPrincipalHalfPlane_ofReal_mul hnj
    have he1 := (hexp 1 le_rfl).mp hb1
    have hem := (hexp (m + 1) (by omega)).mp hbm
    rw [hexp k hk]
    have ⟨hlo, hhi⟩ := hext k hk
    have hsp : max (β 1) (β (m + 1)) - min (β 1) (β (m + 1)) < Real.pi := by
      have : max (β 1) (β (m + 1)) - min (β 1) (β (m + 1)) = |β 1 - β (m + 1)| := by
        rcases le_total (β 1) (β (m + 1)) with h | h
        · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
        · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
      rw [this]; linarith [Real.pi_pos]
    have hmin_p : inPrincipalHalfPlane (exp (((α₀ + min (β 1) (β (m + 1)) : ℝ) : ℂ) * I)) := by
      rcases min_cases (β 1) (β (m + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact he1
      · exact hem
    have hmax_p : inPrincipalHalfPlane (exp (((α₀ + max (β 1) (β (m + 1)) : ℝ) : ℂ) * I)) := by
      rcases max_cases (β 1) (β (m + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact he1
      · exact hem
    exact short_arc_inPrincipalHalfPlane hmin_p hmax_p (by linarith)
      ⟨by linarith, by linarith⟩

/-- Purely algebraic two-step radical criterion in the dominant geometric-mean regime
`‖a + b‖ ≤ 2 √(‖a‖ ‖b‖)` (where `firstCrossing a b = 1`): `agp a b = ago a b` holds if and only
if the first two optimal geometric-mean iterates `(agoSeq a b 1).2` and `(agoSeq a b 2).2` lie in
`H_+`. -/
theorem agp_eq_ago_iff_two_step {a b : ℂ} (hv : IsValidPair a b)
    (hdom : ‖a + b‖ ≤ 2 * √(‖a‖ * ‖b‖)) :
    firstCrossing a b = 1 ∧
      (agp a b = ago a b ↔
        inPrincipalHalfPlane (agoSeq a b 1).2 ∧ inPrincipalHalfPlane (agoSeq a b 2).2) := by
  have hm : firstCrossing a b = 1 := by
    have h1 : ‖(agoSeq a b 1).1‖ ≤ ‖(agoSeq a b 1).2‖ := by
      have ha1 : ‖(agoSeq a b 1).1‖ = ‖a + b‖ / 2 := by
        change ‖(a + b) / 2‖ = _; rw [norm_div, Complex.norm_ofNat]
      have hb1 : ‖(agoSeq a b 1).2‖ = √(‖a‖ * ‖b‖) := by
        have hsq : ‖(agoSeq a b 1).2‖ ^ 2 = ‖a‖ * ‖b‖ := by
          rw [← norm_pow, ((agoSeq_isAGMSeq a b).2 0).2]; exact norm_mul a b
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      rw [ha1, hb1]; linarith
    refine le_antisymm (Nat.sInf_le ⟨le_rfl, h1⟩) ?_
    exact (Nat.sInf_mem
      (s := {k : ℕ | 1 ≤ k ∧ ‖(agoSeq a b k).1‖ ≤ ‖(agoSeq a b k).2‖}) ⟨1, le_rfl, h1⟩).1
  exact ⟨hm, by simpa [hm] using mathoverflow_386363 hv⟩

private lemma ago_eq_agp_of_step_inPrincipalHalfPlane {a b : ℂ} (hv : IsValidPair a b)
    {N : ℕ} (hN : 1 ≤ N) (hprev : ∀ j, 1 ≤ j → j ≤ N → inPrincipalHalfPlane (agoSeq a b j).2)
    (haN : inPrincipalHalfPlane (agoSeq a b N).1) :
    agp a b = ago a b := by
  rw [agp_eq_ago_iff_forall_step hv]
  have htail : ∀ k : ℕ, inPrincipalHalfPlane (agoSeq a b (N + k)).1 ∧
      inPrincipalHalfPlane (agoSeq a b (N + k)).2 := by
    intro k
    induction k with
    | zero => exact ⟨haN, hprev N hN le_rfl⟩
    | succ k ih =>
      obtain ⟨ha1, hb1, hr1⟩ := step_right_of_inPrincipalHalfPlane ih.1 ih.2
      have hvk := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (N + k)
      have hvk1 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (N + k + 1)
      have ha_eq : (agoSeq a b (N + k + 1)).1 =
          ((agoSeq a b (N + k)).1 + (agoSeq a b (N + k)).2) / 2 := by
        rw [agoSeq_succ]; rfl
      have hb_eq : (agoSeq a b (N + k + 1)).2 =
          principalSqrt ((agoSeq a b (N + k)).1 * (agoSeq a b (N + k)).2) := by
        rw [agoSeq_succ]; dsimp only [agoStep]
        exact (optimalSqrt_unique (ha_eq ▸ hvk1.1) (mul_ne_zero hvk.1 hvk.2.1)
          (principalSqrt_sq _) hr1).symm
      rw [show N + (k + 1) = N + k + 1 by omega, ha_eq, hb_eq]
      exact ⟨ha1, hb1⟩
  intro n hn
  by_cases hle : n ≤ N
  · exact hprev n hn hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
    exact (htail k).2

/-- Every nondegenerate pair `(a, b) ∈ D` with both `a ∈ H_+` and `b ∈ H_+` satisfies
`agp a b = ago a b`, and this containment is strict (witnessed by `(i, -2 i) ∈ D`). -/
theorem agp_eq_ago_of_both_inPrincipalHalfPlane :
    (∀ a b : ℂ, IsValidPair a b → inPrincipalHalfPlane a → inPrincipalHalfPlane b →
      agp a b = ago a b) ∧
    (IsValidPair I (-(2 : ℂ) * I) ∧ ¬ inPrincipalHalfPlane (-(2 : ℂ) * I) ∧
      agp I (-(2 : ℂ) * I) = ago I (-(2 : ℂ) * I)) := by
  refine ⟨fun a b hv ha hb => ?_, ?_⟩
  · obtain ⟨ha1, hb1, hr1⟩ := step_right_of_inPrincipalHalfPlane ha hb
    have hv1 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) 1
    have hb1_eq : (agoSeq a b 1).2 = principalSqrt (a * b) := by
      rw [agoSeq_succ]; dsimp only [agoStep]
      exact (optimalSqrt_unique hv1.1 (mul_ne_zero hv.1 hv.2.1) (principalSqrt_sq _) hr1).symm
    exact ago_eq_agp_of_step_inPrincipalHalfPlane hv le_rfl
      (fun j hj1 hjm => (show j = 1 by omega) ▸ (hb1_eq.symm ▸ hb1)) ha1
  · have hv : IsValidPair I (-(2 : ℂ) * I) := by
      refine ⟨I_ne_zero, by simp [I_ne_zero], ?_, ?_⟩
      · intro h; have := congrArg im h; norm_num [I_im] at this
      · intro h; have := congrArg im h; norm_num [I_im] at this
    have hnot : ¬ inPrincipalHalfPlane (-(2 : ℂ) * I) := by
      simp [inPrincipalHalfPlane]
    refine ⟨hv, hnot, ?_⟩
    have hdom : ‖I + -(2 : ℂ) * I‖ ≤ 2 * √(‖I‖ * ‖-(2 : ℂ) * I‖) := by
      have h1 : I + -(2 : ℂ) * I = -I := by ring
      rw [h1, norm_neg, norm_I, norm_mul, norm_neg, Complex.norm_ofNat, norm_I, one_mul, mul_one]
      have : (1 : ℝ) ≤ √2 := by
        rw [show (1 : ℝ) = √1 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    rw [(agp_eq_ago_iff_two_step hv hdom).2]
    have ha1 : (agoSeq I (-(2 : ℂ) * I) 1).1 = -I / 2 := by
      change (I + -(2 : ℂ) * I) / 2 = _; ring
    have hprod : I * (-(2 : ℂ) * I) = ((2 : ℝ) : ℂ) := by
      calc I * (-(2 : ℂ) * I) = -(2 : ℂ) * I ^ 2 := by ring
        _ = ((2 : ℝ) : ℂ) := by simp [I_sq]
    have hb1 : (agoSeq I (-(2 : ℂ) * I) 1).2 = (√2 : ℂ) := by
      change optimalSqrt ((I + -(2 : ℂ) * I) / 2) (I * (-(2 : ℂ) * I)) = _; symm
      have ha10 : (I + -(2 : ℂ) * I) / 2 ≠ 0 := by
        rw [show (I + -(2 : ℂ) * I) / 2 = -I / 2 by ring]; simp [I_ne_zero]
      apply optimalSqrt_unique ha10 (by rw [hprod]; norm_num)
        (by rw [hprod, ← ofReal_pow, Real.sq_sqrt (by norm_num)])
      rw [show (I + -(2 : ℂ) * I) / 2 = -I / 2 by ring, isRightChoice_iff_div (by simp [I_ne_zero])]
      have : (√2 : ℂ) / (-I / 2) = ((2 * √2 : ℝ) : ℂ) * I := by
        rw [div_eq_iff (by simp [I_ne_zero])]
        calc (√2 : ℂ) = -(√2 : ℂ) * I ^ 2 := by rw [I_sq]; ring
          _ = ((2 * √2 : ℝ) : ℂ) * I * (-I / 2) := by push_cast; ring
      rw [this]; exact Or.inr ⟨by simp, by rw [mul_I_im, ofReal_re]; positivity⟩
    have hb1_p : inPrincipalHalfPlane (agoSeq I (-(2 : ℂ) * I) 1).2 := by
      rw [hb1]; exact Or.inl (by simp)
    refine ⟨hb1_p, ?_⟩
    have hv1 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq I (-(2 : ℂ) * I)) 1
    have hb2 : (agoSeq I (-(2 : ℂ) * I) 2).2 =
        (-I / 2) * principalSqrt (((2 * √2 : ℝ) : ℂ) * I) := by
      have hst := (agoRatio_step hv (k := 1) le_rfl).2.1
      rw [hst]; dsimp only [agoRatio]; rw [ha1, hb1]
      congr 2
      rw [div_eq_iff (by simp [I_ne_zero])]
      calc (√2 : ℂ) = -(√2 : ℂ) * I ^ 2 := by rw [I_sq]; ring
        _ = ((2 * √2 : ℝ) : ℂ) * I * (-I / 2) := by push_cast; ring
    let c : ℝ := √(√2)
    have hc : 0 < c := by positivity
    have hsq2 : principalSqrt (((2 * √2 : ℝ) : ℂ) * I) = (c : ℂ) * (1 + I) := by
      symm; apply principalSqrt_unique
      · calc ((c : ℂ) * (1 + I)) ^ 2 = (c ^ 2 : ℂ) * (1 + 2 * I + I ^ 2) := by ring
          _ = (c ^ 2 : ℂ) * (2 * I) := by rw [I_sq]; ring
          _ = ((2 * √2 : ℝ) : ℂ) * I := by
            rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
      · exact Or.inl (by simpa using hc)
    rw [hb2, hsq2]
    exact Or.inl (by
      have : ((-I / 2) * ((c : ℂ) * (1 + I))).re = c / 2 := by simp [mul_re]; ring
      rw [this]; positivity)


/-! ## Section 7: Unbounded-Depth Open Stratification & Exact Circle-Orbit Measure -/

private noncomputable def ratioMap (z : ℂ) : ℂ :=
  2 * principalSqrt z / (1 + z)

private lemma ratioMap_props {z : ℂ} (hre : 0 < z.re) :
    0 < (ratioMap z).re ∧
      (0 < z.im → ‖z‖ < 1 → 0 < (ratioMap z).im) ∧
      (0 < z.im → ‖z‖ = 1 → 1 < ‖ratioMap z‖) ∧
      (0 < z.im → 1 < ‖z‖ → (ratioMap z).im < 0) := by
  let w := principalSqrt z
  have hzs : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hre)
  have hwre : 0 < w.re := principalSqrt_re_pos hzs
  have hwsq : w ^ 2 = z := principalSqrt_sq z
  have hnw : ‖w‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hwsq]
  obtain ⟨hqre, h1w, hqim⟩ := ratio_step_identity hwre
  have hreq : ratioMap z = 2 * w / (1 + w ^ 2) := by dsimp [ratioMap]; rw [hwsq]
  have hzim : z.im = 2 * w.re * w.im := by rw [← hwsq]; simp [sq]; ring
  have h1z_pos : 0 < ‖1 + w ^ 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1w)
  refine ⟨hreq ▸ hqre, fun hp hlt => ?_, fun hp heq => ?_, fun hp hgt => ?_⟩
  · have hwim : 0 < w.im := by nlinarith
    rw [hreq, hqim, hnw]; exact div_pos (mul_pos (by linarith) (by linarith)) h1z_pos
  · have hwim : 0 < w.im := by nlinarith
    have hnw1 : ‖w‖ = 1 := by
      have : ‖w‖ ^ 2 = 1 := by rw [hnw, heq]
      nlinarith [norm_nonneg w]
    have hre2_add : w.re ^ 2 + w.im ^ 2 = 1 := by
      have : ‖w‖ ^ 2 = 1 := by rw [hnw1]; norm_num
      rw [Complex.sq_norm, normSq_apply] at this; nlinarith
    have hwre_lt : w.re < 1 := by nlinarith [sq_pos_of_pos hwim]
    have hden_sq : ‖1 + w ^ 2‖ ^ 2 = (2 * w.re) ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      simp only [sq, add_re, add_im, one_re, one_im, mul_re, mul_im]
      nlinarith [hre2_add]
    have hden : ‖1 + w ^ 2‖ = 2 * w.re := by
      rw [← Real.sqrt_sq (norm_nonneg (1 + w ^ 2)), hden_sq, Real.sqrt_sq (by linarith)]
    rw [hreq, norm_div, norm_mul, Complex.norm_ofNat, hnw1, mul_one, hden,
      one_lt_div (by linarith)]
    linarith
  · have hwim : 0 < w.im := by nlinarith
    rw [hreq, hqim, hnw]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) h1z_pos

private lemma ratioMap_iter_re_pos {z : ℂ} (hre : 0 < z.re) :
    ∀ j : ℕ, 0 < (ratioMap^[j] z).re
  | 0 => hre
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact (ratioMap_props (ratioMap_iter_re_pos hre j)).1

private lemma continuousAt_ratioMap {z : ℂ} (hre : 0 < z.re) : ContinuousAt ratioMap z := by
  have hzs : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hre)
  have h1z : 1 + z ≠ 0 := by intro h; have := congrArg re h; simp at this; linarith
  exact (continuousAt_const.mul (continuousAt_principalSqrt hzs)).div
    (continuousAt_const.add continuousAt_id) h1z

private lemma continuousAt_ratioMap_iter {z : ℂ} (hre : 0 < z.re) :
    ∀ j : ℕ, ContinuousAt (ratioMap^[j]) z
  | 0 => continuousAt_id
  | j + 1 => by
    have ih := continuousAt_ratioMap_iter hre j
    have hstep := continuousAt_ratioMap (ratioMap_iter_re_pos hre j)
    simpa only [Function.iterate_succ'] using hstep.comp ih

private lemma exists_ratio_with_exact_crossing (K : ℕ) (hK : 1 ≤ K) :
    ∃ z₁ : ℂ, 0 < z₁.re ∧ 0 < z₁.im ∧
      (∀ j : ℕ, j < K - 1 → ‖ratioMap^[j] z₁‖ < 1) ∧ 1 < ‖ratioMap^[K - 1] z₁‖ := by
  rcases eq_or_lt_of_le hK with rfl | hK2
  · refine ⟨1 + I, by simp, by simp, fun j hj => by omega, ?_⟩
    simp only [Nat.sub_self, Function.iterate_zero, id_eq]
    have hsq : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, normSq_apply]; norm_num
    nlinarith [norm_nonneg ((1 : ℂ) + I)]
  · let M : ℕ := K - 1
    have hM : 1 ≤ M := by omega
    let γ : ℝ → ℂ := fun t => (1 / 2 : ℂ) + (t : ℂ) * I
    have hγ_re : ∀ t : ℝ, 0 < (γ t).re := fun t => by simp [γ]
    have hγ_cont : Continuous γ :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hiter_cont : ∀ j : ℕ, Continuous (fun t : ℝ => ratioMap^[j] (γ t)) := fun j =>
      continuous_iff_continuousAt.mpr fun t =>
        (continuousAt_ratioMap_iter (hγ_re t) j).comp hγ_cont.continuousAt
    -- At t = 0: ratioMap^[j] (1/2) ∈ (0, 1) for every j
    have ht0 : ∀ j : ℕ, ∃ x : ℝ, 0 < x ∧ x < 1 ∧ ratioMap^[j] (γ 0) = (x : ℂ) := by
      intro j
      induction j with
      | zero => exact ⟨1 / 2, by norm_num, by norm_num, by simp [γ]⟩
      | succ j ih =>
        obtain ⟨x, hx0, hx1, hxeq⟩ := ih
        refine ⟨2 * √x / (1 + x), by positivity, ?_, ?_⟩
        · rw [div_lt_one (by linarith)]
          have hsx1 : √x < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
          have hne : 1 - √x ≠ 0 := by linarith
          have hpos : 0 < (1 - √x) ^ 2 := sq_pos_of_ne_zero hne
          nlinarith [Real.sq_sqrt hx0.le]
        · rw [Function.iterate_succ_apply', hxeq]
          dsimp only [ratioMap]
          rw [principalSqrt_ofReal hx0.le]; push_cast; rfl
    have ht0_lt : ∀ j : ℕ, ‖ratioMap^[j] (γ 0)‖ < 1 := by
      intro j
      obtain ⟨x, hx0, hx1, hxeq⟩ := ht0 j
      rw [hxeq, Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
    let F : Set ℝ := Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range M,
      {t : ℝ | 1 ≤ ‖ratioMap^[j] (γ t)‖}
    have hF_closed : IsClosed F := by
      refine isClosed_Icc.inter ?_
      exact (Finset.range M).finite_toSet.isClosed_biUnion fun j _ =>
        isClosed_le continuous_const (hiter_cont j).norm
    have h1_mem : (1 : ℝ) ∈ F := by
      refine ⟨⟨zero_le_one, le_rfl⟩, Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hM, ?_⟩⟩
      simp only [Set.mem_ofPred, Function.iterate_zero, id_eq]
      have hsq : ‖γ 1‖ ^ 2 = 5 / 4 := by
        rw [Complex.sq_norm, normSq_apply]; simp [γ]; norm_num
      nlinarith [norm_nonneg (γ 1)]
    have hF_bdd : BddBelow F := ⟨0, fun t ht => ht.1.1⟩
    let ts : ℝ := sInf F
    have hts_mem : ts ∈ F := hF_closed.csInf_mem ⟨1, h1_mem⟩ hF_bdd
    have h0_not : (0 : ℝ) ∉ F := by
      rintro ⟨_, hu⟩
      obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hu
      exact not_lt.mpr hj (ht0_lt j)
    have hts_pos : 0 < ts := lt_of_le_of_ne hts_mem.1.1 fun h => h0_not (h ▸ hts_mem)
    have hex_j : ∃ j : ℕ, j < M ∧ 1 ≤ ‖ratioMap^[j] (γ ts)‖ := by
      obtain ⟨j, hjr, hj⟩ := Set.mem_iUnion₂.mp hts_mem.2
      exact ⟨j, Finset.mem_range.mp hjr, hj⟩
    let j₀ : ℕ := Nat.find hex_j
    obtain ⟨hj₀_lt, hj₀_ge⟩ := Nat.find_spec hex_j
    have hj₀_eq : ‖ratioMap^[j₀] (γ ts)‖ = 1 := by
      refine le_antisymm ?_ hj₀_ge
      by_contra hgt
      push Not at hgt
      have hopen : IsOpen {t : ℝ | 1 < ‖ratioMap^[j₀] (γ t)‖} :=
        isOpen_lt continuous_const (hiter_cont j₀).norm
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen ts hgt
      let t' : ℝ := ts - min (δ / 2) (ts / 2)
      have ht'_lt : t' < ts := sub_lt_self ts (lt_min (by linarith) (by linarith))
      have ht'_mem : t' ∈ F := by
        refine ⟨⟨by dsimp [t']; linarith [min_le_right (δ / 2) (ts / 2)],
          le_trans ht'_lt.le hts_mem.1.2⟩,
          Set.mem_iUnion₂.mpr ⟨j₀, Finset.mem_range.mpr hj₀_lt, ?_⟩⟩
        have hgt_t' : 1 < ‖ratioMap^[j₀] (γ t')‖ := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          dsimp [t']; linarith [min_le_left (δ / 2) (ts / 2)])
        exact hgt_t'.le
      exact not_le.mpr ht'_lt (csInf_le hF_bdd ht'_mem)
    have hj₀_im : ∀ i : ℕ, i ≤ j₀ → 0 < (ratioMap^[i] (γ ts)).im := by
      intro i
      induction i with
      | zero => intro _; simp [γ, hts_pos]
      | succ i ih =>
        intro hi
        have hlt_i : ‖ratioMap^[i] (γ ts)‖ < 1 :=
          lt_of_not_ge fun hge => Nat.find_min hex_j (show i < j₀ by omega) ⟨by omega, hge⟩
        rw [Function.iterate_succ_apply']
        exact (ratioMap_props (ratioMap_iter_re_pos (hγ_re ts) i)).2.1 (ih (by omega)) hlt_i
    have hnext_gt : 1 < ‖ratioMap^[j₀ + 1] (γ ts)‖ := by
      rw [Function.iterate_succ_apply']
      exact (ratioMap_props (ratioMap_iter_re_pos (hγ_re ts) j₀)).2.2.1
        (hj₀_im j₀ le_rfl) hj₀_eq
    have hj₀_last : j₀ + 1 = M := by
      by_contra hne
      have hltM : j₀ + 1 < M := by omega
      have hopen : IsOpen {t : ℝ | 1 < ‖ratioMap^[j₀ + 1] (γ t)‖} :=
        isOpen_lt continuous_const (hiter_cont (j₀ + 1)).norm
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen ts hnext_gt
      let t' : ℝ := ts - min (δ / 2) (ts / 2)
      have ht'_lt : t' < ts := sub_lt_self ts (lt_min (by linarith) (by linarith))
      have ht'_mem : t' ∈ F := by
        refine ⟨⟨by dsimp [t']; linarith [min_le_right (δ / 2) (ts / 2)],
          le_trans ht'_lt.le hts_mem.1.2⟩,
          Set.mem_iUnion₂.mpr ⟨j₀ + 1, Finset.mem_range.mpr hltM, ?_⟩⟩
        have hgt_t' : 1 < ‖ratioMap^[j₀ + 1] (γ t')‖ := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          dsimp [t']; linarith [min_le_left (δ / 2) (ts / 2)])
        exact hgt_t'.le
      exact not_le.mpr ht'_lt (csInf_le hF_bdd ht'_mem)
    rw [hj₀_last] at hnext_gt
    have hopenM : IsOpen {t : ℝ | 1 < ‖ratioMap^[M] (γ t)‖} :=
      isOpen_lt continuous_const (hiter_cont M).norm
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopenM ts hnext_gt
    let t₁ : ℝ := ts - min (δ / 2) (ts / 2)
    have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith [min_le_right (δ / 2) (ts / 2)]
    have ht₁_lt : t₁ < ts := sub_lt_self ts (lt_min (by linarith) (by linarith))
    have ht₁_le1 : t₁ ≤ 1 := le_trans ht₁_lt.le hts_mem.1.2
    refine ⟨γ t₁, hγ_re t₁, by simp [γ, ht₁_pos], fun j hj => ?_, ?_⟩
    · by_contra hge
      have hmem : t₁ ∈ F := ⟨⟨ht₁_pos.le, ht₁_le1⟩,
        Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, not_lt.mp hge⟩⟩
      exact not_le.mpr ht₁_lt (csInf_le hF_bdd hmem)
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      dsimp [t₁]; linarith [min_le_left (δ / 2) (ts / 2)]

private lemma pair_from_first_step {a₁ z₁ : ℂ} (ha₁ : a₁ ≠ 0)
    (hz₁ : inPrincipalHalfPlane z₁) (hz₁_ne : z₁ ≠ 1) :
    let s := principalSqrt (1 - z₁ ^ 2)
    let a := a₁ * (1 + s)
    let b := a₁ * (1 - s)
    IsValidPair a b ∧ agoSeq a b 1 = (a₁, a₁ * z₁) := by
  intro s a b
  have hz0 := inPrincipalHalfPlane_ne_zero hz₁
  have hz_n1 : z₁ ≠ -1 := by
    intro h; subst h; rcases hz₁ with h | ⟨h, _⟩ <;> norm_num at h
  have h1z2 : 1 - z₁ ^ 2 ≠ 0 := by
    intro h
    have : z₁ ^ 2 = 1 ^ 2 := by linear_combination -h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with rfl | rfl
    · exact hz₁_ne rfl
    · exact hz_n1 rfl
  have hs0 : s ≠ 0 := principalSqrt_ne_zero h1z2
  have hprod : a * b = a₁ ^ 2 * z₁ ^ 2 := by
    calc a * b = a₁ ^ 2 * (1 - s ^ 2) := by dsimp [a, b]; ring
      _ = a₁ ^ 2 * z₁ ^ 2 := by rw [principalSqrt_sq (1 - z₁ ^ 2)]; ring
  have hab0 : a * b ≠ 0 := by rw [hprod]; exact mul_ne_zero (pow_ne_zero 2 ha₁) (pow_ne_zero 2 hz0)
  have hsum : (a + b) / 2 = a₁ := by dsimp [a, b]; ring
  have hv : IsValidPair a b := by
    refine ⟨left_ne_zero_of_mul hab0, right_ne_zero_of_mul hab0, ?_, ?_⟩
    · intro h
      have : a - b = 2 * a₁ * s := by dsimp [a, b]; ring
      rw [h, sub_self] at this
      exact mul_ne_zero (mul_ne_zero two_ne_zero ha₁) hs0 this.symm
    · intro h
      have : a + b = 0 := add_eq_zero_iff_eq_neg.mpr h
      rw [this, zero_div] at hsum
      exact ha₁ hsum.symm
  refine ⟨hv, Prod.ext hsum ?_⟩
  change optimalSqrt ((a + b) / 2) (a * b) = a₁ * z₁
  symm
  apply optimalSqrt_unique (hsum ▸ ha₁) hab0 (by rw [hprod]; ring)
  rw [hsum, isRightChoice_iff_div ha₁, mul_div_cancel_left₀ _ ha₁]
  exact hz₁

private lemma agoRatio_eq_ratioMap_iter {a b : ℂ} (hv : IsValidPair a b) :
    ∀ j : ℕ, agoRatio a b (1 + j) = ratioMap^[j] (agoRatio a b 1)
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', ← agoRatio_eq_ratioMap_iter hv j,
      show 1 + (j + 1) = 1 + j + 1 by omega]
    exact (agoRatio_step hv (k := 1 + j) (by omega)).2.2.2.2

private lemma continuousAt_agoStep {p : ℂ × ℂ} (hv : IsValidPair p.1 p.2)
    (hre : 0 < ((agoStep p).2 / (agoStep p).1).re) :
    ContinuousAt agoStep p := by
  have hv1 := isValidPair_step hv (a' := (agoStep p).1) (b' := (agoStep p).2) rfl
    (optimalSqrt_sq _ _)
  let q : ℂ × ℂ → ℂ := fun x => x.1 * x.2 / ((x.1 + x.2) / 2) ^ 2
  have hq_eq : q p = ((agoStep p).2 / (agoStep p).1) ^ 2 := by
    symm
    calc ((agoStep p).2 / (agoStep p).1) ^ 2
        = (agoStep p).2 ^ 2 / (agoStep p).1 ^ 2 := div_pow _ _ 2
      _ = p.1 * p.2 / ((p.1 + p.2) / 2) ^ 2 := by
          dsimp only [agoStep]; rw [optimalSqrt_sq]
  have hq_slit : q p ∈ slitPlane := by
    rw [hq_eq, mem_slitPlane_iff]
    by_contra hnot
    push Not at hnot
    let u := (agoStep p).2 / (agoStep p).1
    have hu_im : 2 * u.re * u.im = 0 := by
      have : (u ^ 2).im = 0 := hnot.2; simp [sq] at this; linarith
    have hu_im0 : u.im = 0 := by nlinarith
    have hu_re2 : u.re ^ 2 ≤ 0 := by
      have : (u ^ 2).re ≤ 0 := hnot.1; simp [sq, hu_im0] at this; linarith
    nlinarith
  have ha_cont : ContinuousAt (fun x : ℂ × ℂ => (x.1 + x.2) / 2) p :=
    (continuousAt_fst.add continuousAt_snd).div_const 2
  have hp_cont : ContinuousAt (fun x : ℂ × ℂ => x.1 * x.2) p :=
    continuousAt_fst.mul continuousAt_snd
  have hq_cont : ContinuousAt q p :=
    hp_cont.div (ha_cont.pow 2) (pow_ne_zero 2 hv1.1)
  let f : ℂ × ℂ → ℂ × ℂ := fun x =>
    (((x.1 + x.2) / 2), ((x.1 + x.2) / 2) * principalSqrt (q x))
  have hf_cont : ContinuousAt f p :=
    ha_cont.prodMk (ha_cont.mul ((continuousAt_principalSqrt hq_slit).comp hq_cont))
  have heq : f =ᶠ[𝓝 p] agoStep := by
    have hopen : IsOpen {x : ℂ × ℂ | (x.1 + x.2) / 2 ≠ 0 ∧ x.1 * x.2 ≠ 0} :=
      (isOpen_ne.preimage ((continuous_fst.add continuous_snd).div_const 2)).inter
        (isOpen_ne.preimage (continuous_fst.mul continuous_snd))
    filter_upwards [hopen.mem_nhds ⟨hv1.1, mul_ne_zero hv.1 hv.2.1⟩] with x ⟨hax, hpx⟩
    dsimp only [f, agoStep, q]
    rw [← optimalSqrt_eq_mul_principalSqrt hax hpx]
  exact hf_cont.congr heq

private lemma continuousAt_agoSeq {p : ℂ × ℂ} (hv : IsValidPair p.1 p.2)
    (hre : 0 < ((agoSeq p.1 p.2 1).2 / (agoSeq p.1 p.2 1).1).re) :
    ∀ n : ℕ, ContinuousAt (fun x : ℂ × ℂ => agoSeq x.1 x.2 n) p
  | 0 => continuousAt_id
  | n + 1 => by
    have ih := continuousAt_agoSeq hv hre n
    have hvn := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq p.1 p.2) n
    have hrn : 0 < ((agoSeq p.1 p.2 (n + 1)).2 / (agoSeq p.1 p.2 (n + 1)).1).re := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact hre
      · exact (agoRatio_step hv hpos).2.2.2.1
    have hst : ContinuousAt agoStep (agoSeq p.1 p.2 n) :=
      continuousAt_agoStep hvn (by rwa [← agoSeq_succ])
    have hcomp : ContinuousAt (agoStep ∘ fun x : ℂ × ℂ => agoSeq x.1 x.2 n) p :=
      ContinuousAt.comp (g := agoStep) (f := fun x : ℂ × ℂ => agoSeq x.1 x.2 n) hst ih
    exact hcomp.congr (Eventually.of_forall fun x : ℂ × ℂ => (agoSeq_succ x.1 x.2 n).symm)

private lemma ago_re_pos_of_step_re_pos {a b : ℂ} (hv : IsValidPair a b) {N : ℕ}
    (ha : 0 < (agoSeq a b N).1.re) (hb : 0 < (agoSeq a b N).2.re) :
    0 < (ago a b).re := by
  let c : ℝ := min (agoSeq a b N).1.re (agoSeq a b N).2.re
  have hc : 0 < c := lt_min ha hb
  have hall : ∀ k : ℕ, c ≤ (agoSeq a b (N + k)).1.re ∧ c ≤ (agoSeq a b (N + k)).2.re := by
    intro k
    induction k with
    | zero => exact ⟨min_le_left _ _, min_le_right _ _⟩
    | succ k ih =>
      have har : 0 < (agoSeq a b (N + k)).1.re := lt_of_lt_of_le hc ih.1
      have hbr : 0 < (agoSeq a b (N + k)).2.re := lt_of_lt_of_le hc ih.2
      obtain ⟨_, hwr, hright⟩ := step_right_of_re_pos har hbr
      have hvk := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (N + k)
      have hvk1 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (N + k + 1)
      have ha_eq : (agoSeq a b (N + k + 1)).1 =
          ((agoSeq a b (N + k)).1 + (agoSeq a b (N + k)).2) / 2 := by rw [agoSeq_succ]; rfl
      have hb_eq : (agoSeq a b (N + k + 1)).2 =
          principalSqrt ((agoSeq a b (N + k)).1 * (agoSeq a b (N + k)).2) := by
        rw [agoSeq_succ]; dsimp only [agoStep]
        exact (optimalSqrt_unique (ha_eq ▸ hvk1.1) (mul_ne_zero hvk.1 hvk.2.1)
          (principalSqrt_sq _) hright).symm
      rw [show N + (k + 1) = N + k + 1 by omega]
      refine ⟨by rw [ha_eq]; simp; linarith [ih.1, ih.2], ?_⟩
      have hm := re_sqrt_ge_min har hbr (by rw [hb_eq]; exact hwr.le)
        ((agoSeq_isAGMSeq a b).2 (N + k)).2
      exact le_trans (le_min ih.1 ih.2) hm
  have hL := (ago_isGood_and_converges hv).2.2.1
  have hs1 : Tendsto (fun k : ℕ => (agoSeq a b (N + k)).1.re) atTop (𝓝 (ago a b).re) := by
    have ht : Tendsto (fun k : ℕ => (agoSeq a b (N + k)).1) atTop (𝓝 (ago a b)) := by
      simpa only [add_comm N] using (tendsto_add_atTop_iff_nat N).mpr hL
    exact Complex.continuous_re.continuousAt.tendsto.comp ht
  exact lt_of_lt_of_le hc (ge_of_tendsto hs1 (Eventually.of_forall fun k => (hall k).1))

private lemma isOpen_isValidPair : IsOpen {p : ℂ × ℂ | IsValidPair p.1 p.2} := by
  have h0 : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  have hopen : IsOpen ({p : ℂ × ℂ | p.1 ≠ 0} ∩ {p : ℂ × ℂ | p.2 ≠ 0} ∩
      ({p : ℂ × ℂ | p.1 - p.2 ≠ 0} ∩ {p : ℂ × ℂ | p.1 + p.2 ≠ 0})) :=
    ((h0.preimage continuous_fst).inter (h0.preimage continuous_snd)).inter
      ((h0.preimage (continuous_fst.sub continuous_snd)).inter
        (h0.preimage (continuous_fst.add continuous_snd)))
  convert hopen using 1
  ext p
  simp only [Set.mem_ofPred, Set.mem_inter_iff, IsValidPair, sub_ne_zero, add_eq_zero_iff_eq_neg,
    ne_eq]
  tauto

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
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · -- K = 0: b₁^O ∉ H_+ while a₂^O.re > 0 and b₂^O.re > 0 (so ago ∈ H_+)
    let z₁ : ℂ := 1 + I
    have hz₁_p : inPrincipalHalfPlane z₁ := Or.inl (by simp [z₁])
    have hz₁_ne : z₁ ≠ 1 := by intro h; have := congrArg im h; simp [z₁] at this
    have hz₁_im : 0 < z₁.im := by simp [z₁]
    obtain ⟨h1pos, h1lt⟩ := (arg_one_add_between hz₁_p).1 hz₁_im
    have hz₁_arg : z₁.arg ≤ Real.pi / 2 := (inPrincipalHalfPlane_iff_arg.mp hz₁_p).2.2
    let θ₀ : ℝ := Real.pi / 2 - (z₁.arg + (1 + z₁).arg) / 2
    have hθ₀_mem : θ₀ ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by dsimp [θ₀]; linarith [Real.pi_pos], by dsimp [θ₀]; linarith [Real.pi_pos]⟩
    let a₁ : ℂ := exp ((θ₀ : ℂ) * I)
    have ha₁_arg : a₁.arg = θ₀ := by
      dsimp only [a₁]; rw [exp_mul_I]; exact arg_cos_add_sin_mul_I hθ₀_mem
    obtain ⟨hv₀, hstep1⟩ := pair_from_first_step (exp_ne_zero _) hz₁_p hz₁_ne
    let p₀ : ℂ × ℂ := (a₁ * (1 + principalSqrt (1 - z₁ ^ 2)),
      a₁ * (1 - principalSqrt (1 - z₁ ^ 2)))
    have hrat1 : agoRatio p₀.1 p₀.2 1 = z₁ := by
      dsimp only [agoRatio, p₀]; rw [hstep1, mul_div_cancel_left₀ _ (exp_ne_zero _)]
    have hb1_neg : (agoSeq p₀.1 p₀.2 1).2.re < 0 := by
      have hpol := (agoRelArg_identities hv₀ (k := 1) le_rfl).2.2.2
      have hβ1 : agoRelArgB p₀.1 p₀.2 1 = z₁.arg := by
        simp [agoRelArgB, agoRelArgA, ← hrat1, agoRatio]
      have ha1_eq : (agoSeq p₀.1 p₀.2 1).1.arg = θ₀ := by
        rw [show (agoSeq p₀.1 p₀.2 1).1 = a₁ from congrArg Prod.fst hstep1, ha₁_arg]
      rw [hpol, ha1_eq, hβ1, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        exp_ofReal_mul_I_re]
      have hn : 0 < ‖(agoSeq p₀.1 p₀.2 1).2‖ :=
        norm_pos_iff.mpr (isAGMSeq_isValidPair hv₀ (agoSeq_isAGMSeq p₀.1 p₀.2) 1).2.1
      have hcos : Real.cos (θ₀ + z₁.arg) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by dsimp [θ₀]; linarith)
          (by dsimp [θ₀]; linarith [Real.pi_pos])
      exact mul_neg_of_pos_of_neg hn hcos
    have ha2_pos : 0 < (agoSeq p₀.1 p₀.2 2).1.re := by
      have hpol := (agoRelArg_identities hv₀ (k := 2) (by omega)).2.2.1
      have hα2 : agoRelArgA p₀.1 p₀.2 2 = (1 + z₁).arg := by
        simp [agoRelArgA, ← hrat1, agoRatio]
      have ha1_eq : (agoSeq p₀.1 p₀.2 1).1.arg = θ₀ := by
        rw [show (agoSeq p₀.1 p₀.2 1).1 = a₁ from congrArg Prod.fst hstep1, ha₁_arg]
      rw [hpol, ha1_eq, hα2, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        exp_ofReal_mul_I_re]
      exact mul_pos (norm_pos_iff.mpr (isAGMSeq_isValidPair hv₀ (agoSeq_isAGMSeq p₀.1 p₀.2) 2).1)
        (Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ₀]; linarith [Real.pi_pos],
          by dsimp [θ₀]; linarith⟩)
    have hb2_pos : 0 < (agoSeq p₀.1 p₀.2 2).2.re := by
      have hpol := (agoRelArg_identities hv₀ (k := 2) (by omega)).2.2.2
      have hβ2 : agoRelArgB p₀.1 p₀.2 2 = z₁.arg / 2 := by
        have hrec := (agoRelArg_identities hv₀ (k := 1) le_rfl).2.1
        have hβ1_eq : agoRelArgB p₀.1 p₀.2 1 = z₁.arg := by
          rw [agoRelArgB, agoRelArgA, zero_add, ← hrat1]; rfl
        have hα1_eq : agoRelArgA p₀.1 p₀.2 1 = 0 := rfl
        rw [hrec, hα1_eq, hβ1_eq, zero_add]
      have ha1_eq : (agoSeq p₀.1 p₀.2 1).1.arg = θ₀ := by
        rw [show (agoSeq p₀.1 p₀.2 1).1 = a₁ from congrArg Prod.fst hstep1, ha₁_arg]
      rw [hpol, ha1_eq, hβ2, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        exp_ofReal_mul_I_re]
      exact mul_pos (norm_pos_iff.mpr (isAGMSeq_isValidPair hv₀ (agoSeq_isAGMSeq p₀.1 p₀.2) 2).2.1)
        (Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ₀]; linarith [Real.pi_pos],
          by dsimp [θ₀]; linarith⟩)
    let S : Set (ℂ × ℂ) := {p | IsValidPair p.1 p.2 ∧ (agoSeq p.1 p.2 1).2.re < 0 ∧
      0 < (agoSeq p.1 p.2 2).1.re ∧ 0 < (agoSeq p.1 p.2 2).2.re}
    have hre1 : 0 < ((agoSeq p₀.1 p₀.2 1).2 / (agoSeq p₀.1 p₀.2 1).1).re := by
      change 0 < (agoRatio p₀.1 p₀.2 1).re; rw [hrat1]; simp [z₁]
    have hc1 := continuousAt_agoSeq hv₀ hre1 1
    have hc2 := continuousAt_agoSeq hv₀ hre1 2
    have hS_nhds : S ∈ 𝓝 p₀ := by
      refine Filter.inter_mem (isOpen_isValidPair.mem_nhds hv₀) (Filter.inter_mem ?_
        (Filter.inter_mem ?_ ?_))
      · exact (Complex.continuous_re.continuousAt.comp
          (continuousAt_snd.comp hc1)).preimage_mem_nhds
          (isOpen_Iio.mem_nhds hb1_neg)
      · exact (Complex.continuous_re.continuousAt.comp
          (continuousAt_fst.comp hc2)).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds ha2_pos)
      · exact (Complex.continuous_re.continuousAt.comp
          (continuousAt_snd.comp hc2)).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hb2_pos)
    refine ⟨interior S, isOpen_interior, ⟨p₀, mem_interior_iff_mem_nhds.mpr hS_nhds⟩,
      fun p hp => ?_⟩
    obtain ⟨hvp, h1, h2a, h2b⟩ := interior_subset hp
    have hnot1 : ¬ inPrincipalHalfPlane (agoSeq p.1 p.2 1).2 := by
      rintro (h | ⟨h, _⟩) <;> linarith
    refine ⟨hvp, fun n hn1 hn0 => by omega,
      Or.inl (ago_re_pos_of_step_re_pos hvp h2a h2b), hnot1,
      fun heq => hnot1 ((mathoverflow_386363 hvp).mp heq).1, fun h => by omega⟩
  · -- K ≥ 1: exact first crossing at K with 1 < ‖z_K‖
    obtain ⟨z₁, hz₁_re, hz₁_im, hpre_lt, hK_gt⟩ := exists_ratio_with_exact_crossing K hKpos
    have hz₁_p : inPrincipalHalfPlane z₁ := Or.inl hz₁_re
    have hz₁_ne : z₁ ≠ 1 := by intro h; have := congrArg im h; simp [h] at hz₁_im
    -- First inspect relative phases using dummy a₁ = 1 (phases are rotation-invariant)
    obtain ⟨hv_ref, hstep_ref⟩ := pair_from_first_step one_ne_zero hz₁_p hz₁_ne
    let a_r := (1 : ℂ) * (1 + principalSqrt (1 - z₁ ^ 2))
    let b_r := (1 : ℂ) * (1 - principalSqrt (1 - z₁ ^ 2))
    have hrat_ref : agoRatio a_r b_r 1 = z₁ := by
      dsimp only [agoRatio, a_r, b_r]; rw [hstep_ref, mul_div_cancel_left₀ _ one_ne_zero]
    have hfc_ref : firstCrossing a_r b_r = K := by
      have hK_mem : K ∈ {k : ℕ | 1 ≤ k ∧ ‖(agoSeq a_r b_r k).1‖ ≤ ‖(agoSeq a_r b_r k).2‖} := by
        refine ⟨hKpos, ?_⟩
        have hvK := isAGMSeq_isValidPair hv_ref (agoSeq_isAGMSeq a_r b_r) K
        have hq : 1 < ‖agoRatio a_r b_r K‖ := by
          rw [show K = 1 + (K - 1) by omega, agoRatio_eq_ratioMap_iter hv_ref, hrat_ref]
          exact hK_gt
        rw [agoRatio, norm_div, one_lt_div (norm_pos_iff.mpr hvK.1)] at hq
        exact hq.le
      refine le_antisymm (Nat.sInf_le hK_mem) ?_
      by_contra hlt
      push Not at hlt
      have hmem := Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧
        ‖(agoSeq a_r b_r k).1‖ ≤ ‖(agoSeq a_r b_r k).2‖}) ⟨K, hK_mem⟩
      let j := firstCrossing a_r b_r
      have hj1 : 1 ≤ j := hmem.1
      have hjlt : j - 1 < K - 1 := by omega
      have hqlt : ‖agoRatio a_r b_r j‖ < 1 := by
        rw [show j = 1 + (j - 1) by omega, agoRatio_eq_ratioMap_iter hv_ref, hrat_ref]
        exact hpre_lt (j - 1) hjlt
      have hvj := isAGMSeq_isValidPair hv_ref (agoSeq_isAGMSeq a_r b_r) j
      rw [agoRatio, norm_div, div_lt_one (norm_pos_iff.mpr hvj.1)] at hqlt
      exact not_le.mpr hqlt hmem.2
    let β := agoRelArgB a_r b_r
    let α := agoRelArgA a_r b_r
    obtain ⟨_, _, hpos_ext, _, _⟩ := phase_extrema_at_one_and_firstCrossing_succ hv_ref
    obtain ⟨hβK1_pos, hβK1_lt1, hβ1_le, hdec, _⟩ :=
      hpos_ext (by change 0 < (agoRatio a_r b_r 1).im; rw [hrat_ref]; exact hz₁_im)
    rw [hfc_ref] at hβK1_pos hβK1_lt1 hdec
    have hβ1_lt : β 1 < Real.pi / 2 := by
      have : β 1 = z₁.arg := by simp [β, agoRelArgB, agoRelArgA, ← hrat_ref, agoRatio]
      rw [this]; exact (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₁_re))).2
    -- Strict inequality β (K + 1) < α (K + 1) because 1 < ‖z_K‖ makes z_{K+1}.im < 0
    have hzK_im : 0 < (agoRatio a_r b_r K).im := by
      have : ∀ j : ℕ, j ≤ K - 1 → 0 < (ratioMap^[j] z₁).im := by
        intro j
        induction j with
        | zero => intro _; exact hz₁_im
        | succ j ih =>
          intro hj
          rw [Function.iterate_succ_apply']
          exact (ratioMap_props (ratioMap_iter_re_pos hz₁_re j)).2.1
            (ih (by omega)) (hpre_lt j (by omega))
      rw [show K = 1 + (K - 1) by omega, agoRatio_eq_ratioMap_iter hv_ref, hrat_ref]
      exact this (K - 1) le_rfl
    have hzK1_im : (agoRatio a_r b_r (K + 1)).im < 0 := by
      rw [show K + 1 = 1 + K by omega, agoRatio_eq_ratioMap_iter hv_ref, hrat_ref,
        show K = (K - 1) + 1 by omega, Function.iterate_succ_apply']
      refine (ratioMap_props (ratioMap_iter_re_pos hz₁_re (K - 1))).2.2.2 ?_ hK_gt
      rw [← hrat_ref, ← agoRatio_eq_ratioMap_iter hv_ref, show 1 + (K - 1) = K by omega]
      exact hzK_im
    have hαK1_gt : β (K + 1) < α (K + 1) := by
      have harg_neg : (agoRatio a_r b_r (K + 1)).arg < 0 := arg_neg_iff.mpr hzK1_im
      have : β (K + 1) = α (K + 1) + (agoRatio a_r b_r (K + 1)).arg := rfl
      linarith
    have hαK1_lt : α (K + 1) < β 1 := by
      have hlt_m : α (K + 1) < β K := by
        have h1 := (arg_one_add_between (agoRatio_inPrincipalHalfPlane hv_ref hKpos)).1 hzK_im |>.2
        have hrec := (agoRelArg_identities hv_ref hKpos).1
        change α (K + 1) = α K + (1 + agoRatio a_r b_r K).arg at hrec
        have hβK : β K = α K + (agoRatio a_r b_r K).arg := rfl
        linarith
      have hβK_le1 : β K ≤ β 1 := by
        have hch : ∀ d : ℕ, 1 + d ≤ K → β (1 + d) ≤ β 1 := by
          intro d; induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            rw [show 1 + (d + 1) = 1 + d + 1 by omega]
            exact le_trans (hdec (1 + d) (by omega) (by omega)).le (ih (by omega))
        have h := hch (K - 1) (by omega); rwa [Nat.add_sub_of_le hKpos] at h
      exact lt_of_lt_of_le hlt_m hβK_le1
    -- At step K + 2: both α (K + 2) and β (K + 2) are strictly > β (K + 1) and ≤ β 1
    have hβK2_gt : β (K + 1) < β (K + 2) := by
      have hrec := (agoRelArg_identities hv_ref (k := K + 1) (by omega)).2.1
      change β (K + 2) = (α (K + 1) + β (K + 1)) / 2 at hrec; linarith
    have hβK2_le : β (K + 2) ≤ β 1 := by
      have hrec := (agoRelArg_identities hv_ref (k := K + 1) (by omega)).2.1
      change β (K + 2) = (α (K + 1) + β (K + 1)) / 2 at hrec; linarith
    have hαK2_gt : β (K + 1) < α (K + 2) := by
      have h1 := (arg_one_add_between (agoRatio_inPrincipalHalfPlane hv_ref
        (k := K + 1) (by omega))).2.1 hzK1_im |>.1
      have hrec := (agoRelArg_identities hv_ref (k := K + 1) (by omega)).1
      change α (K + 2) = α (K + 1) + (1 + agoRatio a_r b_r (K + 1)).arg at hrec
      have hβK1 : β (K + 1) = α (K + 1) + (agoRatio a_r b_r (K + 1)).arg := rfl
      linarith
    have hαK2_le : α (K + 2) ≤ β 1 := by
      have h1 := (arg_one_add_between (agoRatio_inPrincipalHalfPlane hv_ref
        (k := K + 1) (by omega))).2.1 hzK1_im |>.2
      have hrec := (agoRelArg_identities hv_ref (k := K + 1) (by omega)).1
      change α (K + 2) = α (K + 1) + (1 + agoRatio a_r b_r (K + 1)).arg at hrec
      linarith
    have hpre_gt : ∀ n : ℕ, 1 ≤ n → n ≤ K → β (K + 1) < β n ∧ β n ≤ β 1 := by
      intro n hn1 hnK
      have hch : ∀ a' d : ℕ, 1 ≤ a' → a' + d ≤ K + 1 → d ≥ 1 → β (a' + d) < β a' := by
        intro a' d; induction d with
        | zero => intros; omega
        | succ d ih =>
          intro ha' had _
          rw [show a' + (d + 1) = a' + d + 1 by omega]
          rcases Nat.eq_zero_or_pos d with rfl | hdpos
          · exact hdec a' ha' (by omega)
          · exact lt_trans (hdec (a' + d) (by omega) (by omega)) (ih ha' (by omega) hdpos)
      refine ⟨?_, ?_⟩
      · have h := hch n (K + 1 - n) hn1 (by omega) (by omega)
        rwa [Nat.add_sub_of_le (by omega : n ≤ K + 1)] at h
      · rcases eq_or_lt_of_le hn1 with rfl | hgt1
        · exact le_rfl
        · have h := hch 1 (n - 1) le_rfl (by omega) (by omega)
          rw [Nat.add_sub_of_le hn1] at h; exact h.le
    let c : ℝ := min (min (α (K + 2)) (β (K + 2))) (β K)
    have hc_gt : β (K + 1) < c := lt_min (lt_min hαK2_gt hβK2_gt) (hdec K hKpos le_rfl)
    have hc_le : c ≤ β 1 := le_trans (min_le_right _ _) (hpre_gt K hKpos le_rfl).2
    let θ₀ : ℝ := -(Real.pi / 2) - (β (K + 1) + c) / 2
    have hθ₀_mem : θ₀ ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by dsimp [θ₀]; linarith [Real.pi_pos], by dsimp [θ₀]; linarith [Real.pi_pos]⟩
    let rot : ℂ := exp ((θ₀ : ℂ) * I)
    let p₀ : ℂ × ℂ := (rot * a_r, rot * b_r)
    have hv₀ : IsValidPair p₀.1 p₀.2 := isValidPair_mul_left (exp_ne_zero _) hv_ref
    have hrot_seq : ∀ n : ℕ, agoSeq p₀.1 p₀.2 n =
        (rot * (agoSeq a_r b_r n).1, rot * (agoSeq a_r b_r n).2) :=
      agoSeq_mul_left (exp_ne_zero _) hv_ref
    have ha1_ref_arg : (agoSeq a_r b_r 1).1.arg = 0 := by
      rw [show (agoSeq a_r b_r 1).1 = 1 from congrArg Prod.fst hstep_ref, arg_one]
    have hre_a : ∀ n : ℕ, 1 ≤ n → (agoSeq p₀.1 p₀.2 n).1.re =
        ‖(agoSeq a_r b_r n).1‖ * Real.cos (θ₀ + α n) := by
      intro n hn
      have hp := (agoRelArg_identities hv_ref hn).2.2.1
      rw [ha1_ref_arg, zero_add] at hp
      have heq : (agoSeq p₀.1 p₀.2 n).1 =
          (‖(agoSeq a_r b_r n).1‖ : ℂ) * exp (((θ₀ + α n : ℝ) : ℂ) * I) := by
        conv_lhs => rw [congrArg Prod.fst (hrot_seq n), hp]
        dsimp only [rot, α, a_r, b_r]
        rw [mul_left_comm, ← exp_add]
        exact congrArg _ (congrArg exp (by push_cast; ring))
      rw [heq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]
    have hre_b : ∀ n : ℕ, 1 ≤ n → (agoSeq p₀.1 p₀.2 n).2.re =
        ‖(agoSeq a_r b_r n).2‖ * Real.cos (θ₀ + β n) := by
      intro n hn
      have hp := (agoRelArg_identities hv_ref hn).2.2.2
      rw [ha1_ref_arg, zero_add] at hp
      have heq : (agoSeq p₀.1 p₀.2 n).2 =
          (‖(agoSeq a_r b_r n).2‖ : ℂ) * exp (((θ₀ + β n : ℝ) : ℂ) * I) := by
        conv_lhs => rw [congrArg Prod.snd (hrot_seq n), hp]
        dsimp only [rot, β, a_r, b_r]
        rw [mul_left_comm, ← exp_add]
        exact congrArg _ (congrArg exp (by push_cast; ring))
      rw [heq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]
    have hbn_pos : ∀ n : ℕ, 1 ≤ n → n ≤ K → 0 < (agoSeq p₀.1 p₀.2 n).2.re := by
      intro n hn1 hnK
      rw [hre_b n hn1]
      have hge : c ≤ β n := by
        rcases eq_or_lt_of_le hnK with rfl | hlt
        · exact min_le_right _ _
        · exact le_trans (min_le_right _ _) (by
            have h1 := (hpre_gt n hn1 hnK).2
            -- β K < β n for n < K
            have hch : ∀ d : ℕ, d ≥ 1 → n + d ≤ K → β (n + d) < β n := by
              intro d; induction d with
              | zero => intros; omega
              | succ d ih =>
                intro _ hnd
                rw [show n + (d + 1) = n + d + 1 by omega]
                rcases Nat.eq_zero_or_pos d with rfl | hdp
                · exact hdec n hn1 (by omega)
                · exact lt_trans (hdec (n + d) (by omega) (by omega)) (ih hdp (by omega))
            have h2 := hch (K - n) (by omega) (by omega)
            rw [Nat.add_sub_of_le hnK] at h2; exact h2.le)
      have hle := (hpre_gt n hn1 hnK).2
      exact mul_pos (norm_pos_iff.mpr (isAGMSeq_isValidPair hv_ref
          (agoSeq_isAGMSeq a_r b_r) n).2.1)
        (Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith [Real.pi_pos]⟩)
    have hbK1_neg : (agoSeq p₀.1 p₀.2 (K + 1)).2.re < 0 := by
      rw [hre_b (K + 1) (by omega)]
      have hcos : Real.cos (θ₀ + β (K + 1)) < 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by dsimp [θ₀]; linarith)
          (by dsimp [θ₀]; linarith [Real.pi_pos])
      exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr (isAGMSeq_isValidPair hv_ref
        (agoSeq_isAGMSeq a_r b_r) (K + 1)).2.1) hcos
    have haK2_pos : 0 < (agoSeq p₀.1 p₀.2 (K + 2)).1.re := by
      rw [hre_a (K + 2) (by omega)]
      have hge : c ≤ α (K + 2) := le_trans (min_le_left _ _) (min_le_left _ _)
      exact mul_pos (norm_pos_iff.mpr (isAGMSeq_isValidPair hv_ref
          (agoSeq_isAGMSeq a_r b_r) (K + 2)).1)
        (Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith [Real.pi_pos]⟩)
    have hbK2_pos : 0 < (agoSeq p₀.1 p₀.2 (K + 2)).2.re := by
      rw [hre_b (K + 2) (by omega)]
      have hge : c ≤ β (K + 2) := le_trans (min_le_left _ _) (min_le_right _ _)
      exact mul_pos (norm_pos_iff.mpr (isAGMSeq_isValidPair hv_ref
          (agoSeq_isAGMSeq a_r b_r) (K + 2)).2.1)
        (Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith [Real.pi_pos]⟩)
    let S : Set (ℂ × ℂ) := {p | IsValidPair p.1 p.2 ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ K → 0 < (agoSeq p.1 p.2 n).2.re) ∧
      (∀ n : ℕ, 1 ≤ n → n < K → ‖(agoSeq p.1 p.2 n).2‖ < ‖(agoSeq p.1 p.2 n).1‖) ∧
      ‖(agoSeq p.1 p.2 K).1‖ < ‖(agoSeq p.1 p.2 K).2‖ ∧
      (agoSeq p.1 p.2 (K + 1)).2.re < 0 ∧
      0 < (agoSeq p.1 p.2 (K + 2)).1.re ∧ 0 < (agoSeq p.1 p.2 (K + 2)).2.re}
    have hre1 : 0 < ((agoSeq p₀.1 p₀.2 1).2 / (agoSeq p₀.1 p₀.2 1).1).re := by
      rw [congrArg Prod.fst (hrot_seq 1), congrArg Prod.snd (hrot_seq 1),
        mul_div_mul_left _ _ (exp_ne_zero _)]
      change 0 < (agoRatio a_r b_r 1).re; rw [hrat_ref]; exact hz₁_re
    have hcont : ∀ n, ContinuousAt (fun x : ℂ × ℂ => agoSeq x.1 x.2 n) p₀ :=
      continuousAt_agoSeq hv₀ hre1
    have hnorm_eq : ∀ n, ‖(agoSeq p₀.1 p₀.2 n).1‖ = ‖(agoSeq a_r b_r n).1‖ ∧
        ‖(agoSeq p₀.1 p₀.2 n).2‖ = ‖(agoSeq a_r b_r n).2‖ := by
      intro n
      have hnr : ‖rot‖ = 1 := norm_exp_ofReal_mul_I θ₀
      rw [congrArg Prod.fst (hrot_seq n), congrArg Prod.snd (hrot_seq n),
        norm_mul, norm_mul, hnr, one_mul, one_mul]
      exact ⟨rfl, rfl⟩
    have hfin1 : {p : ℂ × ℂ | ∀ n, 1 ≤ n → n ≤ K → 0 < (agoSeq p.1 p.2 n).2.re} ∈ 𝓝 p₀ := by
      have : {p : ℂ × ℂ | ∀ n, 1 ≤ n → n ≤ K → 0 < (agoSeq p.1 p.2 n).2.re} =
          ⋂ n ∈ Finset.Icc 1 K, {p : ℂ × ℂ | 0 < (agoSeq p.1 p.2 n).2.re} := by
        ext p; simp [Finset.mem_Icc]
      rw [this]; refine (Filter.biInter_finset_mem _).mpr ?_
      intro n hn
      rw [Finset.mem_Icc] at hn
      exact (Complex.continuous_re.continuousAt.comp
        (continuousAt_snd.comp (hcont n))).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (hbn_pos n hn.1 hn.2))
    have hfin2 : {p : ℂ × ℂ | ∀ n, 1 ≤ n → n < K →
        ‖(agoSeq p.1 p.2 n).2‖ < ‖(agoSeq p.1 p.2 n).1‖} ∈ 𝓝 p₀ := by
      have : {p : ℂ × ℂ | ∀ n, 1 ≤ n → n < K →
          ‖(agoSeq p.1 p.2 n).2‖ < ‖(agoSeq p.1 p.2 n).1‖} =
          ⋂ n ∈ Finset.Ico 1 K,
            {p : ℂ × ℂ | 0 < ‖(agoSeq p.1 p.2 n).1‖ - ‖(agoSeq p.1 p.2 n).2‖} := by
        ext p; simp [Finset.mem_Ico, sub_pos]
      rw [this]; refine (Filter.biInter_finset_mem _).mpr ?_
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hlt_n : ‖(agoSeq p₀.1 p₀.2 n).2‖ < ‖(agoSeq p₀.1 p₀.2 n).1‖ := by
        rw [(hnorm_eq n).1, (hnorm_eq n).2]
        have hvn := isAGMSeq_isValidPair hv_ref (agoSeq_isAGMSeq a_r b_r) n
        have hq : ‖agoRatio a_r b_r n‖ < 1 := by
          rw [show n = 1 + (n - 1) by omega, agoRatio_eq_ratioMap_iter hv_ref, hrat_ref]
          exact hpre_lt (n - 1) (by omega)
        rwa [agoRatio, norm_div, div_lt_one (norm_pos_iff.mpr hvn.1)] at hq
      exact (((continuousAt_fst.comp (hcont n)).norm).sub
        ((continuousAt_snd.comp (hcont n)).norm)).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (sub_pos.mpr hlt_n))
    have hK_p0 : ‖(agoSeq p₀.1 p₀.2 K).1‖ < ‖(agoSeq p₀.1 p₀.2 K).2‖ := by
      rw [(hnorm_eq K).1, (hnorm_eq K).2]
      have hvK := isAGMSeq_isValidPair hv_ref (agoSeq_isAGMSeq a_r b_r) K
      have hq : 1 < ‖agoRatio a_r b_r K‖ := by
        rw [show K = 1 + (K - 1) by omega, agoRatio_eq_ratioMap_iter hv_ref, hrat_ref]
        exact hK_gt
      rwa [agoRatio, norm_div, one_lt_div (norm_pos_iff.mpr hvK.1)] at hq
    have hS_nhds : S ∈ 𝓝 p₀ := by
      refine Filter.inter_mem (isOpen_isValidPair.mem_nhds hv₀)
        (Filter.inter_mem hfin1 (Filter.inter_mem hfin2 (Filter.inter_mem ?_
          (Filter.inter_mem ?_ (Filter.inter_mem ?_ ?_)))))
      · have hf : ContinuousAt
            (fun p : ℂ × ℂ => ‖(agoSeq p.1 p.2 K).2‖ - ‖(agoSeq p.1 p.2 K).1‖) p₀ :=
          ContinuousAt.sub (ContinuousAt.norm (continuousAt_snd.comp (hcont K)))
            (ContinuousAt.norm (continuousAt_fst.comp (hcont K)))
        refine Filter.mem_of_superset
          (hf.preimage_mem_nhds (isOpen_Ioi.mem_nhds (sub_pos.mpr hK_p0))) ?_
        intro p hp
        have hp' : 0 < ‖(agoSeq p.1 p.2 K).2‖ - ‖(agoSeq p.1 p.2 K).1‖ := hp
        exact sub_pos.mp hp'
      · exact (Complex.continuous_re.continuousAt.comp
          (continuousAt_snd.comp (hcont (K + 1)))).preimage_mem_nhds
          (isOpen_Iio.mem_nhds hbK1_neg)
      · exact (Complex.continuous_re.continuousAt.comp
          (continuousAt_fst.comp (hcont (K + 2)))).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds haK2_pos)
      · exact (Complex.continuous_re.continuousAt.comp
          (continuousAt_snd.comp (hcont (K + 2)))).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hbK2_pos)
    refine ⟨interior S, isOpen_interior, ⟨p₀, mem_interior_iff_mem_nhds.mpr hS_nhds⟩,
      fun p hp => ?_⟩
    obtain ⟨hvp, hpos_le, hlt_pre, hgt_K, hneg_K1, hpos_a2, hpos_b2⟩ := interior_subset hp
    have hnotK1 : ¬ inPrincipalHalfPlane (agoSeq p.1 p.2 (K + 1)).2 := by
      rintro (h | ⟨h, _⟩) <;> linarith
    have hfc_p : firstCrossing p.1 p.2 = K := by
      have hmemK : K ∈ {k : ℕ | 1 ≤ k ∧ ‖(agoSeq p.1 p.2 k).1‖ ≤ ‖(agoSeq p.1 p.2 k).2‖} :=
        ⟨hKpos, hgt_K.le⟩
      refine le_antisymm (Nat.sInf_le hmemK) ?_
      by_contra hlt
      push Not at hlt
      have hm := Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧
        ‖(agoSeq p.1 p.2 k).1‖ ≤ ‖(agoSeq p.1 p.2 k).2‖}) ⟨K, hmemK⟩
      exact not_lt.mpr hm.2 (hlt_pre _ hm.1 hlt)
    refine ⟨hvp, fun n hn1 hnK => Or.inl (hpos_le n hn1 hnK),
      Or.inl (ago_re_pos_of_step_re_pos hvp hpos_a2 hpos_b2),
      hnotK1, fun heq => hnotK1 ((agp_eq_ago_iff_forall_step hvp).mp heq (K + 1) (by omega)),
      fun _ => hfc_p⟩

private lemma volume_periodic_Ioc {c d : ℝ} (hcd : c ≤ d) (hlen : d - c ≤ 2 * Real.pi) :
    volume {θ ∈ Ioc (-Real.pi) Real.pi | ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Ioc c d} =
      ENNReal.ofReal (d - c) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k₀ : ℤ := ⌊(c + Real.pi) / (2 * Real.pi)⌋
  have hk_le : (k₀ : ℝ) * (2 * Real.pi) ≤ c + Real.pi := by
    have := Int.floor_le ((c + Real.pi) / (2 * Real.pi))
    rwa [le_div_iff₀ h2pi] at this
  have hk_gt : c + Real.pi < ((k₀ : ℝ) + 1) * (2 * Real.pi) := by
    have := Int.lt_floor_add_one ((c + Real.pi) / (2 * Real.pi))
    rwa [div_lt_iff₀ h2pi] at this
  let c' : ℝ := c - k₀ * (2 * Real.pi)
  let d' : ℝ := d - k₀ * (2 * Real.pi)
  have hc'_ge : -Real.pi ≤ c' := by dsimp [c']; linarith
  have hc'_lt : c' < Real.pi := by dsimp [c']; linarith
  have hd'_ge : c' ≤ d' := by dsimp [c', d']; linarith
  have hdiff : d' - c' = d - c := by dsimp [c', d']; ring
  have hshift : {θ ∈ Ioc (-Real.pi) Real.pi | ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Ioc c d} =
      {θ ∈ Ioc (-Real.pi) Real.pi | ∃ m : ℤ, θ - m * (2 * Real.pi) ∈ Ioc c' d'} := by
    ext θ; simp only [mem_ofPred, mem_Ioc, and_congr_right_iff]
    intro _
    have hc'_def : c' = c - (k₀ : ℝ) * (2 * Real.pi) := rfl
    have hd'_def : d' = d - (k₀ : ℝ) * (2 * Real.pi) := rfl
    constructor
    · rintro ⟨k, h1, h2⟩
      refine ⟨k + k₀, ?_, ?_⟩ <;> (push_cast; linarith)
    · rintro ⟨m, h1, h2⟩
      refine ⟨m - k₀, ?_, ?_⟩ <;> (push_cast; linarith)
  rw [hshift, ← hdiff]
  by_cases hd_le : d' ≤ Real.pi
  · have hset : {θ ∈ Ioc (-Real.pi) Real.pi | ∃ m : ℤ, θ - m * (2 * Real.pi) ∈ Ioc c' d'} =
        Ioc c' d' := by
      ext θ; simp only [mem_ofPred, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, m, hm1, hm2⟩
        have hm0 : m = 0 := by
          have hu : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
          have hl : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith
          have h1' : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
          have h2' : -1 < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith)
          omega
        subst hm0; simp only [Int.cast_zero, zero_mul, sub_zero] at hm1 hm2; exact ⟨hm1, hm2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by linarith, by linarith⟩, 0, by simp [h1, h2]⟩
    rw [hset, Real.volume_Ioc]
  · push Not at hd_le
    have hset : {θ ∈ Ioc (-Real.pi) Real.pi | ∃ m : ℤ, θ - m * (2 * Real.pi) ∈ Ioc c' d'} =
        Ioc c' Real.pi ∪ Ioc (-Real.pi) (d' - 2 * Real.pi) := by
      ext θ; simp only [mem_ofPred, mem_union, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, m, hm1, hm2⟩
        have hu : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
        have hl : -(4 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith
        have h1' : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
        have h2' : -2 < m := by exact_mod_cast (show (-2 : ℝ) < (m : ℝ) by nlinarith)
        have hcases : m = 0 ∨ m = -1 := by omega
        rcases hcases with rfl | rfl
        · simp only [Int.cast_zero, zero_mul, sub_zero] at hm1; exact Or.inl ⟨hm1, h2⟩
        · push_cast at hm1 hm2; exact Or.inr ⟨h1, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨⟨by linarith, h2⟩, 0, ?_⟩
          simp only [Int.cast_zero, zero_mul, sub_zero]; exact ⟨h1, by linarith⟩
        · exact ⟨⟨h1, by linarith⟩, -1, by push_cast; exact ⟨by linarith, by linarith⟩⟩
    have hdisj : Disjoint (Ioc c' Real.pi) (Ioc (-Real.pi) (d' - 2 * Real.pi)) := by
      rw [Set.disjoint_left]
      intro θ h1 h2; linarith [h1.1, h2.2]
    rw [hset, measure_union hdisj measurableSet_Ioc, Real.volume_Ioc, Real.volume_Ioc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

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
  intro Δ
  have hspan : Δ < Real.pi / 2 := (phase_extrema_at_one_and_firstCrossing_succ hv).2.1
  have hΔ_nn : 0 ≤ Δ := abs_nonneg _
  refine ⟨by linarith, by linarith, ?_⟩
  let m := firstCrossing a b
  let α₀ := (agoSeq a b 1).1.arg
  let φ₁ := α₀ + min (agoRelArgB a b 1) (agoRelArgB a b (m + 1))
  let φ₂ := α₀ + max (agoRelArgB a b 1) (agoRelArgB a b (m + 1))
  have hφ_diff : φ₂ - φ₁ = Δ := by
    dsimp only [φ₁, φ₂, Δ, m]
    rcases le_total (agoRelArgB a b 1) (agoRelArgB a b (firstCrossing a b + 1)) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]; ring
  have hset : {θ ∈ Ioc (-Real.pi) Real.pi |
      agp (exp ((θ : ℂ) * I) * a) (exp ((θ : ℂ) * I) * b) =
        ago (exp ((θ : ℂ) * I) * a) (exp ((θ : ℂ) * I) * b)} =
      {θ ∈ Ioc (-Real.pi) Real.pi |
        ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Ioc (-(Real.pi / 2) - φ₁) (Real.pi / 2 - φ₂)} := by
    ext θ; simp only [mem_ofPred, and_congr_right_iff]
    intro _
    let eθ := exp ((θ : ℂ) * I)
    have heθ : eθ ≠ 0 := exp_ne_zero _
    have hvt := isValidPair_mul_left heθ hv
    have hfc : firstCrossing (eθ * a) (eθ * b) = m := by
      dsimp only [firstCrossing, m]
      congr 1; ext k
      have hfst : (agoSeq (eθ * a) (eθ * b) k).1 = eθ * (agoSeq a b k).1 :=
        congrArg Prod.fst (agoSeq_mul_left heθ hv k)
      have hsnd : (agoSeq (eθ * a) (eθ * b) k).2 = eθ * (agoSeq a b k).2 :=
        congrArg Prod.snd (agoSeq_mul_left heθ hv k)
      have hn1 : ‖eθ‖ = 1 := norm_exp_ofReal_mul_I θ
      simp only [mem_ofPred, hfst, hsnd, norm_mul, hn1, one_mul]
    rw [mathoverflow_386363 hvt, hfc]
    have hstep_p : ∀ j : ℕ, 1 ≤ j →
        (inPrincipalHalfPlane (agoSeq (eθ * a) (eθ * b) j).2 ↔
          inPrincipalHalfPlane (exp (((θ + α₀ + agoRelArgB a b j : ℝ) : ℂ) * I))) := by
      intro j hj
      have hk := congrArg Prod.snd (agoSeq_mul_left heθ hv j)
      have hp := (agoRelArg_identities hv hj).2.2.2
      have hnj : 0 < ‖(agoSeq a b j).2‖ :=
        norm_pos_iff.mpr (isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) j).2.1
      have heq : (agoSeq (eθ * a) (eθ * b) j).2 =
          (‖(agoSeq a b j).2‖ : ℂ) * exp (((θ + α₀ + agoRelArgB a b j : ℝ) : ℂ) * I) := by
        conv_lhs => rw [hk, hp]
        dsimp only [eθ, α₀]
        rw [mul_left_comm, ← exp_add]
        exact congrArg _ (congrArg exp (by push_cast; ring))
      rw [heq]; exact inPrincipalHalfPlane_ofReal_mul hnj
    rw [hstep_p 1 le_rfl, hstep_p (m + 1) (by omega)]
    have hpair : (inPrincipalHalfPlane (exp (((θ + α₀ + agoRelArgB a b 1 : ℝ) : ℂ) * I)) ∧
        inPrincipalHalfPlane (exp (((θ + α₀ + agoRelArgB a b (m + 1) : ℝ) : ℂ) * I))) ↔
        (inPrincipalHalfPlane (exp (((θ + φ₁ : ℝ) : ℂ) * I)) ∧
          inPrincipalHalfPlane (exp (((θ + φ₂ : ℝ) : ℂ) * I))) := by
      dsimp only [φ₁, φ₂]
      rcases le_total (agoRelArgB a b 1) (agoRelArgB a b (m + 1)) with h | h
      · rw [min_eq_left h, max_eq_right h, ← add_assoc, ← add_assoc]
      · rw [min_eq_right h, max_eq_left h, ← add_assoc, ← add_assoc, and_comm]
    rw [hpair, exp_inPrincipalHalfPlane_iff, exp_inPrincipalHalfPlane_iff]
    constructor
    · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      refine ⟨k₁, by linarith [hk₁.1], ?_⟩
      have hk_eq : k₂ = k₁ := by
        have hlt3 : θ + φ₂ - k₁ * (2 * Real.pi) < 3 * Real.pi / 2 := by
          linarith [hk₁.2, hφ_diff, hspan, Real.pi_pos]
        have hgt1 : -(Real.pi / 2) < θ + φ₂ - k₁ * (2 * Real.pi) := by
          linarith [hk₁.1, hφ_diff, hΔ_nn]
        have hu : ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
          push_cast; linarith [hk₂.1, hlt3]
        have hl : -(2 * Real.pi) < ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; linarith [hk₂.2, hgt1]
        have h2pi : 0 < 2 * Real.pi := by positivity
        have h1' : k₂ - k₁ < 1 := by exact_mod_cast (show ((k₂ - k₁ : ℤ) : ℝ) < 1 by nlinarith)
        have h2' : -1 < k₂ - k₁ := by
          exact_mod_cast (show (-1 : ℝ) < ((k₂ - k₁ : ℤ) : ℝ) by nlinarith)
        omega
      subst hk_eq; linarith [hk₂.2]
    · rintro ⟨k, h1, h2⟩
      exact ⟨⟨k, by linarith, by linarith [hφ_diff, hΔ_nn]⟩,
        ⟨k, by linarith [hφ_diff, hΔ_nn], by linarith⟩⟩
  rw [hset, volume_periodic_Ioc (by linarith [hφ_diff, hspan])
    (by linarith [hφ_diff, hΔ_nn, Real.pi_pos])]
  congr 1; linarith [hφ_diff]

private lemma small_ratio_phase_decay :
    ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ a b : ℂ, IsValidPair a b → ‖agoRatio a b 1‖ < r₀ →
        |agoRelArgA a b (1 + k)| < δ ∧
          |agoRelArgB a b (1 + k)| < Real.pi / 2 ^ (k + 1) + δ
  | 0, δ, hδ => ⟨1, one_pos, fun a b hv _ => by
      have hz := (inPrincipalHalfPlane_iff_arg.mp (agoRatio_inPrincipalHalfPlane hv le_rfl)).2
      simp only [Nat.add_zero, agoRelArgA, abs_zero, hδ, true_and, pow_one, agoRelArgB, zero_add]
      dsimp only [agoRatio] at hz
      rw [abs_lt]
      exact ⟨by linarith [hz.1, Real.pi_pos], by linarith [hz.2, Real.pi_pos]⟩⟩
  | k + 1, δ, hδ => by
    obtain ⟨r₁, hr₁, ih⟩ := small_ratio_phase_decay k (δ / 2) (by positivity)
    -- Also ensure ‖agoRatio a b (1 + k)‖ is small so |(1 + z_{1+k}).arg| < δ / 2
    have hnorm_small : ∀ j : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ a b : ℂ, IsValidPair a b → ‖agoRatio a b 1‖ < ρ → ‖agoRatio a b (1 + j)‖ < η := by
      intro j
      induction j with
      | zero => exact fun η hη => ⟨η, hη, fun _ _ _ h => h⟩
      | succ j ihj =>
        intro η hη
        let η' : ℝ := min (1 / 2) ((η / 4) ^ 2)
        obtain ⟨ρ, hρ, hj⟩ := ihj η' (by positivity)
        refine ⟨ρ, hρ, fun a b hv h => ?_⟩
        have hlt := hj a b hv h
        have hst := (agoRatio_step hv (k := 1 + j) (by omega)).2.2.2.2
        have hre := inPrincipalHalfPlane_re_nonneg
          (agoRatio_inPrincipalHalfPlane hv (k := 1 + j) (by omega))
        have hden : (1 : ℝ) ≤ ‖1 + agoRatio a b (1 + j)‖ := by
          have := Complex.abs_re_le_norm (1 + agoRatio a b (1 + j))
          simp only [add_re, one_re] at this
          rw [abs_of_pos (by linarith)] at this; linarith
        have hnw : √‖agoRatio a b (1 + j)‖ < η / 4 := by
          have h1 : ‖agoRatio a b (1 + j)‖ < (η / 4) ^ 2 :=
            lt_of_lt_of_le hlt (min_le_right _ _)
          exact (Real.sqrt_lt' (by positivity)).mpr h1
        rw [show 1 + (j + 1) = 1 + j + 1 by omega, hst, norm_div, norm_mul, Complex.norm_ofNat,
          norm_principalSqrt]
        have h1ne : 0 < ‖1 + agoRatio a b (1 + j)‖ := by linarith
        rw [div_lt_iff₀ h1ne]
        nlinarith
    have harg_cont : ContinuousAt Complex.arg 1 :=
      Complex.continuousAt_arg (mem_slitPlane_iff.mpr (Or.inl (by norm_num)))
    obtain ⟨η, hη, hη_arg⟩ := Metric.continuousAt_iff.mp harg_cont (δ / 2) (by positivity)
    obtain ⟨r₂, hr₂, hr₂_spec⟩ := hnorm_small k η hη
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a b hv hr => ?_⟩
    obtain ⟨hα, hβ⟩ := ih a b hv (lt_of_lt_of_le hr (min_le_left _ _))
    have hzk := hr₂_spec a b hv (lt_of_lt_of_le hr (min_le_right _ _))
    have h1arg : |(1 + agoRatio a b (1 + k)).arg| < δ / 2 := by
      have := hη_arg (x := 1 + agoRatio a b (1 + k)) (by simpa [dist_eq_norm] using hzk)
      simpa [arg_one, Real.dist_eq] using this
    obtain ⟨harec, hbrec, _, _⟩ := agoRelArg_identities hv (k := 1 + k) (by omega)
    rw [show 1 + (k + 1) = 1 + k + 1 by omega, harec, hbrec]
    refine ⟨lt_of_le_of_lt (abs_add_le _ _) (by linarith), ?_⟩
    rw [abs_lt] at hα hβ ⊢
    have hpow : (Real.pi / 2 ^ (k + 1)) / 2 = Real.pi / 2 ^ (k + 1 + 1) := by
      rw [pow_succ]; ring
    exact ⟨by linarith, by linarith⟩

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
  refine ⟨?_, fun ε hε => ?_⟩
  · have hv : IsValidPair 1 2 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
    refine ⟨hv, ?_⟩
    rw [(circle_orbit_measure_eq hv).2.2]
    have him0 : ((agoSeq 1 2 1).2 / (agoSeq 1 2 1).1).im = 0 := by
      have ha1 : (agoSeq 1 2 1).1 = ((3 / 2 : ℝ) : ℂ) := by
        change ((1 : ℂ) + 2) / 2 = _; norm_num
      have hb1 : (agoSeq 1 2 1).2 = (√2 : ℂ) := by
        change optimalSqrt (((1 : ℂ) + 2) / 2) (1 * 2) = _; symm
        apply optimalSqrt_unique (by norm_num) (by norm_num)
          (by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
        rw [isRightChoice_iff_div (by norm_num)]
        exact Or.inl (by
          rw [show ((1 : ℂ) + 2) / 2 = ((3 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_div, ofReal_re]
          positivity)
      rw [ha1, hb1, ← ofReal_div, ofReal_im]
    have hz := (phase_extrema_at_one_and_firstCrossing_succ hv).2.2.2.2 him0
    rw [hz 1 le_rfl, hz (firstCrossing 1 2 + 1) (by omega), sub_self, abs_zero, sub_zero]
  · -- Pick k with π / 2 ^ (k + 1) < ε / 2 and z₁ = (r : ℂ) * I with 0 < r < r₀
    have ht : Tendsto (fun k : ℕ => Real.pi * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul Real.pi
      simpa using (tendsto_add_atTop_iff_nat 1).mpr h0
    obtain ⟨k, hk⟩ := ((tendsto_order.mp ht).2 (ε / 2) (by positivity)).exists
    have hk' : Real.pi / 2 ^ (k + 1) < ε / 2 := by
      have : Real.pi / 2 ^ (k + 1) = Real.pi * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      linarith
    obtain ⟨r₀, hr₀, hdec⟩ := small_ratio_phase_decay k (ε / 2) (by positivity)
    let r : ℝ := r₀ / 2
    have hr : 0 < r := by positivity
    let z₁ : ℂ := (r : ℂ) * I
    have hz₁_p : inPrincipalHalfPlane z₁ := Or.inr ⟨by simp [z₁], by simp [z₁, hr]⟩
    have hz₁_ne : z₁ ≠ 1 := by intro h; have := congrArg re h; simp [z₁] at this
    obtain ⟨hv, hstep⟩ := pair_from_first_step one_ne_zero hz₁_p hz₁_ne
    let a := (1 : ℂ) * (1 + principalSqrt (1 - z₁ ^ 2))
    let b := (1 : ℂ) * (1 - principalSqrt (1 - z₁ ^ 2))
    have hrat : agoRatio a b 1 = z₁ := by
      dsimp only [agoRatio, a, b]; rw [hstep, mul_div_cancel_left₀ _ one_ne_zero]
    have hnr : ‖agoRatio a b 1‖ < r₀ := by
      rw [hrat]; simp [z₁, abs_of_pos hr]; dsimp [r]; linarith
    have hβk_lt : agoRelArgB a b (1 + k) < ε := by
      have := (abs_lt.mp (hdec a b hv hnr).2).2; linarith
    obtain ⟨hext, _, hpos_c, _, _⟩ := phase_extrema_at_one_and_firstCrossing_succ hv
    obtain ⟨hβm_pos, hβm_lt1, _, _, _⟩ :=
      hpos_c (by change 0 < (agoRatio a b 1).im; rw [hrat]; simp [z₁, hr])
    have hβm_le : agoRelArgB a b (firstCrossing a b + 1) ≤ agoRelArgB a b (1 + k) := by
      have := (hext (1 + k) (by omega)).1
      rwa [min_eq_right hβm_lt1.le] at this
    have hβ1_eq : agoRelArgB a b 1 = Real.pi / 2 := by
      have : agoRelArgB a b 1 = z₁.arg := by simp [agoRelArgB, agoRelArgA, ← hrat, agoRatio]
      rw [this]; exact arg_eq_pi_div_two_iff.mpr ⟨by simp [z₁], by simp [z₁, hr]⟩
    refine ⟨a, b, hv, ?_⟩
    rw [(circle_orbit_measure_eq hv).2.2]
    refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
    rw [abs_of_pos (by linarith), hβ1_eq]; linarith

/-! ## Section 8: Exact Normalized Slice `S₁`, Wane's Examples, & Fungrim Entry `a2b0f9` -/

private lemma slice_one_b1_eq_principalSqrt {b : ℂ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbn1 : b ≠ -1)
    (hnot_ray : ¬ (b.im = 0 ∧ b.re < -1)) :
    IsValidPair 1 b ∧ (agoSeq 1 b 1).1 = (1 + b) / 2 ∧ (agoSeq 1 b 1).2 = principalSqrt b ∧
      inPrincipalHalfPlane (agoSeq 1 b 1).2 := by
  have hv : IsValidPair 1 b := ⟨one_ne_zero, hb0, hb1.symm,
    fun h => hbn1 (by rw [← neg_neg b, ← h])⟩
  have hv1 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq 1 b) 1
  have ha1 : (agoSeq 1 b 1).1 = (1 + b) / 2 := rfl
  have hb1_eq : (agoSeq 1 b 1).2 = principalSqrt b := by
    change optimalSqrt ((1 + b) / 2) (1 * b) = _; symm
    apply optimalSqrt_unique (ha1 ▸ hv1.1) (by simp [hb0]) (by rw [one_mul, principalSqrt_sq])
    by_cases hslit : b ∈ slitPlane
    · let w := principalSqrt b
      have hwre : 0 < w.re := principalSqrt_re_pos hslit
      have hwsq : w ^ 2 = b := principalSqrt_sq b
      refine Or.inl (norm_sub_lt_norm_add_iff.mpr ?_)
      have hcalc : (((1 + w ^ 2) / 2) * conj w).re = w.re * (1 + ‖w‖ ^ 2) / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sq, div_ofNat_re, add_re, add_im, one_re, one_im, mul_re, mul_im,
          conj_re, conj_im, div_ofNat_im]
        ring
      change 0 < (((1 + b) / 2) * conj w).re
      rw [← hwsq, hcalc]; positivity
    · rw [mem_slitPlane_iff] at hslit; push Not at hslit
      have him0 : b.im = 0 := hslit.2
      have hre_neg : b.re < 0 := lt_of_le_of_ne hslit.1 fun hr0 => hb0 (Complex.ext hr0 him0)
      have hre_gt : -1 < b.re := by
        have hge : -1 ≤ b.re := by by_contra h; exact hnot_ray ⟨him0, lt_of_not_ge h⟩
        exact lt_of_le_of_ne hge fun h => hbn1 (Complex.ext (by simp [h]) (by simp [him0]))
      have hbeq : b = -(((-b.re : ℝ) : ℂ)) := by apply Complex.ext <;> simp [him0]
      have hneg_re_pos : 0 < -b.re := neg_pos.mpr hre_neg
      have hw : principalSqrt b = (√(-b.re) : ℂ) * I := by
        conv_lhs => rw [hbeq]
        exact principalSqrt_neg_ofReal hneg_re_pos
      have ha1_eq : (1 + b) / 2 = (((1 + b.re) / 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him0]
      rw [isRightChoice_iff_div (ha1 ▸ hv1.1), hw, ha1_eq]
      have hq : ((√(-b.re) : ℂ) * I) / (((1 + b.re) / 2 : ℝ) : ℂ) =
          ((√(-b.re) / ((1 + b.re) / 2) : ℝ) : ℂ) * I := by push_cast; ring
      rw [hq]
      refine Or.inr ⟨by rw [mul_I_re, ofReal_im, neg_zero], ?_⟩
      rw [mul_I_im, ofReal_re]
      exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
  exact ⟨hv, ha1, hb1_eq, hb1_eq ▸ principalSqrt_inPrincipalHalfPlane hb0⟩

/-- Closed half-plane inclusion for the normalized slice `S₁`: for every `b ∈ ℂ \ {0, 1, -1}` with
`-1 ≤ Re b`, `agp 1 b = ago 1 b`. -/
theorem slice_one_of_re_ge_neg_one {b : ℂ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbn1 : b ≠ -1)
    (hre : -1 ≤ b.re) :
    agp 1 b = ago 1 b := by
  obtain ⟨hv, ha1, hb1_eq, hb1_p⟩ :=
    slice_one_b1_eq_principalSqrt hb0 hb1 hbn1 (fun ⟨_, h⟩ => by linarith)
  rcases lt_or_eq_of_le hre with hgt | heq
  · exact ago_eq_agp_of_step_inPrincipalHalfPlane hv le_rfl
      (fun j hj1 hjm => (show j = 1 by omega) ▸ hb1_p)
      (Or.inl (by rw [ha1]; simp; linarith))
  · have him_ne : b.im ≠ 0 := fun hi => hbn1 (Complex.ext (by simp [← heq]) (by simp [hi]))
    rcases lt_or_gt_of_ne him_ne with hneg | hpos
    · -- b = -1 + i y with y < 0: arg a₁ = -π / 2 and Im(b₁^O / a₁) > 0, so 0 < β_{m+1} ≤ π / 2
      rw [mathoverflow_386363 hv]
      refine ⟨hb1_p, ?_⟩
      have hslit : b ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hneg.ne)
      have hwre : 0 < (principalSqrt b).re := principalSqrt_re_pos hslit
      have ha1_eq : (agoSeq 1 b 1).1 = (((b.im / 2 : ℝ) : ℂ)) * I := by
        rw [ha1]; apply Complex.ext <;> simp [← heq]
      have ha1_arg : (agoSeq 1 b 1).1.arg = -(Real.pi / 2) :=
        arg_eq_neg_pi_div_two_iff.mpr ⟨by rw [ha1_eq]; simp, by rw [ha1_eq]; simp; linarith⟩
      have hzim : 0 < ((agoSeq 1 b 1).2 / (agoSeq 1 b 1).1).im := by
        rw [hb1_eq, ha1_eq]
        have hq : principalSqrt b / (((b.im / 2 : ℝ) : ℂ) * I) =
            principalSqrt b * (((2 / (-b.im) : ℝ) : ℂ) * I) := by
          have hne_i : ((b.im / 2 : ℝ) : ℂ) * I ≠ 0 :=
            mul_ne_zero (ofReal_ne_zero.mpr (by linarith)) I_ne_zero
          rw [div_eq_iff hne_i]
          calc principalSqrt b = -principalSqrt b * I ^ 2 := by rw [I_sq]; ring
            _ = principalSqrt b * (((2 / (-b.im) : ℝ) : ℂ) * I) *
                (((b.im / 2 : ℝ) : ℂ) * I) := by
              have hmul : (2 / (-b.im)) * (b.im / 2) = -1 := by field_simp
              calc -principalSqrt b * I ^ 2 =
                    principalSqrt b * (((-1 : ℝ) : ℂ) * I ^ 2) := by push_cast; ring
                _ = principalSqrt b * ((((2 / (-b.im)) * (b.im / 2) : ℝ) : ℂ) * I ^ 2) := by
                    rw [hmul]
                _ = _ := by push_cast; ring
        rw [hq]; simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
          sub_zero, mul_one, add_zero]
        exact mul_pos hwre (div_pos two_pos (by linarith))
      obtain ⟨_, _, hpos_c, _, _⟩ := phase_extrema_at_one_and_firstCrossing_succ hv
      obtain ⟨hβm_pos, hβm_lt1, hβ1_le, _, _⟩ := hpos_c hzim
      let m := firstCrossing 1 b
      have hpol := (agoRelArg_identities hv (k := m + 1) (by omega)).2.2.2
      rw [hpol, ha1_arg, inPrincipalHalfPlane_ofReal_mul
        (norm_pos_iff.mpr (isAGMSeq_isValidPair hv (agoSeq_isAGMSeq 1 b) (m + 1)).2.1)]
      exact Or.inl (by
        rw [exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩)
    · exact ago_eq_agp_of_step_inPrincipalHalfPlane hv le_rfl
        (fun j hj1 hjm => (show j = 1 by omega) ▸ hb1_p)
        (Or.inr ⟨by rw [ha1]; simp [← heq], by rw [ha1]; simp; linarith⟩)

/-- Sharp closed-unit-disk theorem on `S₁`: `agp 1 b = ago 1 b` holds for every `b ∈ ℂ` with
`‖b‖ ≤ 1` and `b ∉ {0, 1, -1}`, and radius `1` is sharp since `agp 1 (-r) ≠ ago 1 (-r)` for every
real `r > 1`. -/
theorem slice_one_closed_unit_disk_sharp :
    (∀ b : ℂ, ‖b‖ ≤ 1 → b ≠ 0 → b ≠ 1 → b ≠ -1 → agp 1 b = ago 1 b) ∧
    (∀ r : ℝ, 1 < r → IsValidPair 1 (-(r : ℂ)) ∧ agp 1 (-(r : ℂ)) ≠ ago 1 (-(r : ℂ))) := by
  refine ⟨fun b hnb hb0 hb1 hbn1 => ?_, fun r hr => ?_⟩
  · have hre : -1 ≤ b.re := by
      have := (abs_le.mp (le_trans (Complex.abs_re_le_norm b) hnb)).1; linarith
    exact slice_one_of_re_ge_neg_one hb0 hb1 hbn1 hre
  · have hv : IsValidPair 1 (-(r : ℂ)) := by
      refine ⟨one_ne_zero, by simp; linarith, ?_, ?_⟩
      · intro h; have := congrArg re h; simp at this; linarith
      · intro h; have := congrArg re h; simp at this; linarith
    refine ⟨hv, fun heq => ?_⟩
    have hb1_p := ((mathoverflow_386363 hv).mp heq).1
    have hb1_eq : (agoSeq 1 (-(r : ℂ)) 1).2 = -((√r : ℂ) * I) := by
      change optimalSqrt ((1 + -(r : ℂ)) / 2) (1 * -(r : ℂ)) = _; symm
      have ha10 : (1 + -(r : ℂ)) / 2 ≠ 0 := by
        intro h; have := congrArg re h; simp at this; linarith
      apply optimalSqrt_unique ha10 (by simp; linarith)
        (by rw [neg_sq, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by linarith)]; ring)
      rw [isRightChoice_iff_div ha10]
      have hq : -((√r : ℂ) * I) / ((1 + -(r : ℂ)) / 2) =
          ((2 * √r / (r - 1) : ℝ) : ℂ) * I := by
        rw [div_eq_iff ha10]
        have hr1 : ((r : ℂ) - 1) ≠ 0 := by
          intro h; have := congrArg re h; simp at this; linarith
        push_cast; symm
        calc ((2 * (√r : ℂ) / ((r : ℂ) - 1)) * I) * ((1 + -(r : ℂ)) / 2)
            = -((2 * (√r : ℂ) / ((r : ℂ) - 1)) * ((r : ℂ) - 1)) * (I / 2) := by ring
          _ = -(2 * (√r : ℂ)) * (I / 2) := by rw [div_mul_cancel₀ _ hr1]
          _ = -((√r : ℂ) * I) := by ring
      rw [hq]; refine Or.inr ⟨by rw [mul_I_re, ofReal_im, neg_zero], ?_⟩
      rw [mul_I_im, ofReal_re]; exact div_pos (by positivity) (by linarith)
    rw [hb1_eq] at hb1_p
    rcases hb1_p with h | ⟨_, h⟩
    · simp at h
    · simp at h; linarith [Real.sqrt_pos.mpr (show 0 < r by linarith)]

private lemma strip_radius_bounds {x r : ℝ} (hx_ge : -3 ≤ x) (hx_lt : x < -1)
    (hr : 2 + √(3 - 2 * x) < r) :
    x ^ 2 + 1 < 2 * r ∧ -(1 + 2 * x) < r := by
  have hs_pos : 0 < 3 - 2 * x := by linarith
  have hsqrt_pos : 0 < √(3 - 2 * x) := Real.sqrt_pos.mpr hs_pos
  have hsqrt_sq : √(3 - 2 * x) ^ 2 = 3 - 2 * x := Real.sq_sqrt hs_pos.le
  refine ⟨?_, ?_⟩
  · by_cases hx3 : x ^ 2 - 3 ≤ 0
    · linarith
    · push Not at hx3
      have hpoly : (x ^ 2 - 3) ^ 2 ≤ 4 * (3 - 2 * x) := by
        have hid : 4 * (3 - 2 * x) - (x ^ 2 - 3) ^ 2 = (x + 3) * (1 - x) ^ 3 := by ring
        have hnn : 0 ≤ (x + 3) * (1 - x) ^ 3 :=
          mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)
        linarith
      have hsq_le : x ^ 2 - 3 ≤ 2 * √(3 - 2 * x) := by
        by_contra hgt; push Not at hgt
        have : (2 * √(3 - 2 * x)) ^ 2 < (x ^ 2 - 3) ^ 2 :=
          sq_lt_sq' (by linarith) hgt
        rw [mul_pow, hsqrt_sq] at this
        linarith
      linarith
  · by_cases h3 : -(3 + 2 * x) ≤ 0
    · linarith
    · push Not at h3
      have hpoly : (-(3 + 2 * x)) ^ 2 ≤ 3 - 2 * x := by
        have hid : 3 - 2 * x - (-(3 + 2 * x)) ^ 2 = 2 * (x + 3) * (-1 - 2 * x) := by ring
        have hnn : 0 ≤ 2 * (x + 3) * (-1 - 2 * x) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hle : -(3 + 2 * x) ≤ √(3 - 2 * x) := by
        by_contra hgt; push Not at hgt
        have : √(3 - 2 * x) ^ 2 < (-(3 + 2 * x)) ^ 2 :=
          sq_lt_sq' (by linarith) hgt
        linarith
      linarith

private lemma slice_one_b2_im_sign {x y r : ℝ} {a2 u w : ℂ}
    (hx_ge : -3 ≤ x) (hx_lt : x < -1) (hwre : 0 < w.re)
    (hre_sq : w.re ^ 2 = (r + x) / 2) (hprod_im : 2 * w.re * w.im = y)
    (hw_diff : w.re ^ 2 - w.im ^ 2 = x)
    (ha2_r : a2.re = ((1 + x) / 2 + w.re) / 2) (ha2_i : a2.im = (y / 2 + w.im) / 2)
    (hdot_pos : 0 < a2.re * u.re + a2.im * u.im)
    (hu_diff : u.re ^ 2 - u.im ^ 2 = ((1 + x) * w.re - y * w.im) / 2)
    (hu_prod : 2 * u.re * u.im = w.im * (1 + 2 * x + r) / 2) :
    (0 < y → 0 < u.im) ∧ (y < 0 → u.im < 0) := by
  have ha2_pos_of_r : 0 < 1 + 2 * x + r → 0 < a2.re := fun h12 => by
    have hsq : (-(1 + x) / 2) ^ 2 < w.re ^ 2 := by
      have hid : w.re ^ 2 - (-(1 + x) / 2) ^ 2 =
          (1 + 2 * x + r) / 2 + (-(1 + x)) * (x + 3) / 4 := by rw [hre_sq]; ring
      have hnn : 0 ≤ (-(1 + x)) * (x + 3) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hgt : -(1 + x) / 2 < w.re := by
      by_contra hle; push Not at hle
      have := sq_le_sq' (by linarith) hle; linarith
    linarith
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have hwi : 0 < w.im := by
      by_contra hle; push Not at hle
      have := mul_nonpos_of_nonneg_of_nonpos hwre.le hle; linarith
    have hw_lt : w.re < w.im := by
      by_contra hge; push Not at hge
      have := sq_le_sq' (by linarith) hge; linarith
    have ha2_i_pos : 0 < a2.im := by linarith
    have ha2_lt : a2.re < a2.im := by linarith
    have hu_sq : u.re ^ 2 < u.im ^ 2 := by
      have : (1 + x) * w.re < 0 := mul_neg_of_neg_of_pos (by linarith) hwre
      have : 0 < y * w.im := mul_pos hy hwi
      linarith
    by_contra hui; push Not at hui
    have hui_neg : u.im < 0 := lt_of_le_of_ne hui fun h0 => by
      rw [h0] at hu_sq; linarith [sq_nonneg u.re]
    rcases le_or_gt 0 u.re with hur | hur
    · have hu_lt : u.re < -u.im := by
        by_contra hge; push Not at hge
        have := sq_le_sq' (by linarith) hge; linarith
      have h1 : a2.re * u.re ≤ a2.im * u.re := mul_le_mul_of_nonneg_right ha2_lt.le hur
      have h2 : a2.im * u.re < a2.im * (-u.im) := mul_lt_mul_of_pos_left hu_lt ha2_i_pos
      linarith
    · have hprod_pos : 0 < 2 * u.re * u.im := mul_pos_of_neg_of_neg (by linarith) hui_neg
      have h12 : 0 < 1 + 2 * x + r := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos hwi.le hle; linarith
      have : a2.re * u.re < 0 := mul_neg_of_pos_of_neg (ha2_pos_of_r h12) hur
      have : a2.im * u.im < 0 := mul_neg_of_pos_of_neg ha2_i_pos hui_neg
      linarith
  · have hwi : w.im < 0 := by
      by_contra hge; push Not at hge
      have := mul_nonneg hwre.le hge; linarith
    have hw_lt : w.re < -w.im := by
      by_contra hge; push Not at hge
      have := sq_le_sq' (by linarith) hge; linarith
    have ha2_i_neg : a2.im < 0 := by linarith
    have ha2_lt : a2.re < -a2.im := by linarith
    have hu_sq : u.re ^ 2 < u.im ^ 2 := by
      have : (1 + x) * w.re < 0 := mul_neg_of_neg_of_pos (by linarith) hwre
      have : 0 < y * w.im := mul_pos_of_neg_of_neg hy hwi
      linarith
    by_contra hui; push Not at hui
    have hui_pos : 0 < u.im := lt_of_le_of_ne hui fun h0 => by
      rw [← h0] at hu_sq; linarith [sq_nonneg u.re]
    rcases le_or_gt 0 u.re with hur | hur
    · have hu_lt : u.re < u.im := by
        by_contra hge; push Not at hge
        have := sq_le_sq' (by linarith) hge; linarith
      have h1 : a2.re * u.re ≤ (-a2.im) * u.re := mul_le_mul_of_nonneg_right ha2_lt.le hur
      have h2 : (-a2.im) * u.re < (-a2.im) * u.im :=
        mul_lt_mul_of_pos_left hu_lt (by linarith)
      linarith
    · have hprod_neg : 2 * u.re * u.im < 0 := mul_neg_of_neg_of_pos (by linarith) hui_pos
      have h12 : 0 < 1 + 2 * x + r := by
        by_contra hle; push Not at hle
        have := mul_nonneg_of_nonpos_of_nonpos hwi.le hle; linarith
      have : a2.re * u.re < 0 := mul_neg_of_pos_of_neg (ha2_pos_of_r h12) hur
      have : a2.im * u.im < 0 := mul_neg_of_neg_of_pos ha2_i_neg hui_pos
      linarith

private lemma sign_iff_of_two_mul_mul {u_r u_i wi t : ℝ} (heq : 2 * u_r * u_i = wi * t / 2) :
    (u_i < 0 → wi < 0 → ((0 < u_r ∨ u_r = 0 ∧ 0 < u_i) ↔ 0 < t)) ∧
      (0 < u_i → 0 < wi → ((0 < u_r ∨ u_r = 0 ∧ 0 < u_i) ↔ 0 < t ∨ t = 0)) :=
  ⟨fun hui hwi => ⟨fun h => by rcases h with hr | ⟨_, hp⟩ <;> nlinarith,
      fun ht => Or.inl (by nlinarith)⟩,
   fun hui hwi => ⟨fun h => by
        rcases h with hr | ⟨hr0, _⟩
        · exact Or.inl (by nlinarith)
        · exact Or.inr (by nlinarith),
      fun h => by
        rcases h with ht | ht0
        · exact Or.inl (by nlinarith)
        · exact Or.inr ⟨by nlinarith, hui⟩⟩⟩

private lemma hyperbola_radius_iffs {x y r : ℝ} (hx_lt : x < -1) (hr_nn : 0 ≤ r)
    (hr_sq : r ^ 2 = x ^ 2 + y ^ 2) :
    (0 < 1 + 2 * x + r ↔ (x + 1) * (3 * x + 1) < y ^ 2) ∧
      (1 + 2 * x + r = 0 ↔ y ^ 2 = (x + 1) * (3 * x + 1)) := by
  have hpos : 0 < -(1 + 2 * x) := by linarith
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩

/-- Exact hyperbolic boundary of the slice `S₁` on the strip `-3 ≤ Re b < -1`: for every
`x ∈ [-3, -1)` and `y ∈ ℝ`, setting `b = x + i y`, `(1, b) ∈ D` and
`agp 1 b = ago 1 b ↔ (x + 1) * (3 * x + 1) < y ^ 2 ∨ (0 < y ∧ y ^ 2 = (x + 1) * (3 * x + 1))`. -/
theorem slice_one_hyperbola_iff {x y : ℝ} (hx_ge : -3 ≤ x) (hx_lt : x < -1) :
    let b : ℂ := (x : ℂ) + (y : ℂ) * I
    IsValidPair 1 b ∧
      (agp 1 b = ago 1 b ↔
        (x + 1) * (3 * x + 1) < y ^ 2 ∨ (0 < y ∧ y ^ 2 = (x + 1) * (3 * x + 1))) := by
  intro b
  have hhyp_pos : 0 < (x + 1) * (3 * x + 1) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  by_cases hy0 : y = 0
  · subst hy0
    have hbeq : b = -(((-x : ℝ) : ℂ)) := by dsimp [b]; simp
    obtain ⟨hv, hne⟩ := slice_one_closed_unit_disk_sharp.2 (-x) (by linarith)
    rw [← hbeq] at hv hne
    refine ⟨hv, iff_of_false hne ?_⟩
    rintro (h | ⟨h, _⟩) <;> linarith
  · have hb_re : b.re = x := by simp [b]
    have hb_im : b.im = y := by simp [b]
    obtain ⟨hv, ha1, hb1_eq, hb1_p⟩ := slice_one_b1_eq_principalSqrt (b := b)
      (fun h => hy0 (by rw [← hb_im, h, zero_im]))
      (fun h => by have := congrArg re h; rw [hb_re, one_re] at this; linarith)
      (fun h => by have := congrArg re h; rw [hb_re, neg_re, one_re] at this; linarith)
      (fun h => hy0 (hb_im ▸ h.1))
    refine ⟨hv, ?_⟩
    let r : ℝ := ‖b‖
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := by
      dsimp [r, b]; rw [Complex.sq_norm, normSq_apply]; simp; ring
    have hr_gt1 : 1 < r := by
      have : 1 < r ^ 2 := by nlinarith [sq_nonneg y]
      nlinarith [norm_nonneg b]
    let w := principalSqrt b
    have hslit : b ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp [b, hy0]))
    have hwre : 0 < w.re := principalSqrt_re_pos hslit
    have hwsq : w ^ 2 = b := principalSqrt_sq b
    have hre_sq : 2 * w.re ^ 2 = r + x := by
      have := re_sq_of_sq_eq hwsq; simpa [r, b] using this
    have him_rel : 2 * w.re * w.im = y := by
      have := congrArg im hwsq; simp [b, sq] at this; linarith
    let p : ℂ := ((1 + b) / 2) * w
    have hp_im : p.im = w.im * (1 + 2 * x + r) / 2 := by
      have h1 : p.im = ((1 + x) * w.im + y * w.re) / 2 := by
        dsimp [p, b]; simp [mul_im]; ring
      rw [h1, ← him_rel]
      have : (1 + x) * w.im + 2 * w.re * w.im * w.re =
          w.im * (1 + x + 2 * w.re ^ 2) := by ring
      rw [this, hre_sq]; ring
    obtain ⟨hr_iff_gt, hr_iff_eq⟩ := hyperbola_radius_iffs hx_lt (norm_nonneg b) hr_sq
    -- Characterize b₂^O ∈ H_+ in terms of (x + 1)(3 x + 1) and y
    have hb2_iff : inPrincipalHalfPlane (agoSeq 1 b 2).2 ↔
        (x + 1) * (3 * x + 1) < y ^ 2 ∨ (0 < y ∧ y ^ 2 = (x + 1) * (3 * x + 1)) := by
      have hv2 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq 1 b) 2
      have ha2_eq : (agoSeq 1 b 2).1 = ((1 + b) / 2 + w) / 2 := by
        rw [agoSeq_succ]; dsimp only [agoStep]; rw [ha1, hb1_eq]
      have hb2_sq : (agoSeq 1 b 2).2 ^ 2 = p := by
        rw [agoSeq_succ]; dsimp only [agoStep]; rw [ha1, hb1_eq]; exact optimalSqrt_sq _ _
      have hpim_b2 : 2 * (agoSeq 1 b 2).2.re * (agoSeq 1 b 2).2.im =
          w.im * (1 + 2 * x + r) / 2 := by
        have h1 : ((agoSeq 1 b 2).2 ^ 2).im = p.im := congrArg im hb2_sq
        rw [sq, mul_im, hp_im] at h1
        exact (show 2 * (agoSeq 1 b 2).2.re * (agoSeq 1 b 2).2.im =
          (agoSeq 1 b 2).2.re * (agoSeq 1 b 2).2.im +
            (agoSeq 1 b 2).2.im * (agoSeq 1 b 2).2.re by ring).trans h1
      have hb2_im_sign : (0 < y → 0 < (agoSeq 1 b 2).2.im) ∧
          (y < 0 → (agoSeq 1 b 2).2.im < 0) := by
        have ha2_r : (agoSeq 1 b 2).1.re = ((1 + x) / 2 + w.re) / 2 := by
          rw [ha2_eq, div_ofNat_re, add_re, div_ofNat_re, add_re, one_re, hb_re]
        have ha2_i : (agoSeq 1 b 2).1.im = (y / 2 + w.im) / 2 := by
          rw [ha2_eq, div_ofNat_im, add_im, div_ofNat_im, add_im, one_im, zero_add, hb_im]
        have hdot_pos : 0 < (agoSeq 1 b 2).1.re * (agoSeq 1 b 2).2.re +
            (agoSeq 1 b 2).1.im * (agoSeq 1 b 2).2.im := by
          have h1 := (div_re_pos_iff hv2.1).mp (agoRatio_step hv (k := 1) le_rfl).2.2.2.1
          rw [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add] at h1; exact h1
        have hu_diff : (agoSeq 1 b 2).2.re ^ 2 - (agoSeq 1 b 2).2.im ^ 2 =
            ((1 + x) * w.re - y * w.im) / 2 := by
          have h1 : ((agoSeq 1 b 2).2 ^ 2).re = p.re := congrArg re hb2_sq
          rw [sq, mul_re, ← sq, ← sq] at h1
          refine h1.trans ?_
          dsimp only [p]
          rw [mul_re, div_ofNat_re, div_ofNat_im, add_re, add_im, one_re, one_im,
            zero_add, hb_re, hb_im]
          ring
        have hw_diff : w.re ^ 2 - w.im ^ 2 = x := by
          have h1 : (w ^ 2).re = b.re := congrArg re hwsq
          rw [sq, mul_re, ← sq, ← sq, hb_re] at h1; exact h1
        have hre_div : w.re ^ 2 = (r + x) / 2 := by
          rw [eq_div_iff two_ne_zero, mul_comm]; exact hre_sq
        exact slice_one_b2_im_sign hx_ge hx_lt hwre hre_div him_rel hw_diff
          ha2_r ha2_i hdot_pos hu_diff hpim_b2
      rcases lt_or_gt_of_ne hy0 with hyn | hyp
      · have hwi : w.im < 0 := by
          by_contra hge
          have hnn := mul_nonneg hwre.le (not_lt.mp hge)
          have : 0 ≤ y := by rw [← him_rel, mul_assoc]; exact mul_nonneg two_pos.le hnn
          exact not_le.mpr hyn this
        change (0 < (agoSeq 1 b 2).2.re ∨ (agoSeq 1 b 2).2.re = 0 ∧ 0 < (agoSeq 1 b 2).2.im) ↔ _
        rw [(sign_iff_of_two_mul_mul hpim_b2).1 (hb2_im_sign.2 hyn) hwi, hr_iff_gt]
        exact ⟨Or.inl, fun h => h.elim id fun ⟨hp, _⟩ => absurd hp (not_lt.mpr hyn.le)⟩
      · have hwi : 0 < w.im := by
          by_contra hle
          have hnp := mul_nonpos_of_nonneg_of_nonpos hwre.le (not_lt.mp hle)
          have : y ≤ 0 := by
            rw [← him_rel, mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos two_pos.le hnp
          exact not_le.mpr hyp this
        change (0 < (agoSeq 1 b 2).2.re ∨ (agoSeq 1 b 2).2.re = 0 ∧ 0 < (agoSeq 1 b 2).2.im) ↔ _
        rw [(sign_iff_of_two_mul_mul hpim_b2).2 (hb2_im_sign.1 hyp) hwi, hr_iff_gt, hr_iff_eq]
        exact ⟨fun h => h.elim Or.inl fun he => Or.inr ⟨hyp, he⟩,
          fun h => h.elim Or.inl fun ⟨_, he⟩ => Or.inr he⟩
    -- Now split on ‖1 + b‖ ≤ 2 √r (where m = 1) vs ‖1 + b‖ > 2 √r (where a₂.re > 0 and b₂ ∈ H_+)
    by_cases hdom : ‖(1 : ℂ) + b‖ ≤ 2 * √(‖(1 : ℂ)‖ * ‖b‖)
    · rw [(agp_eq_ago_iff_two_step hv hdom).2, and_iff_right hb1_p, hb2_iff]
    · push Not at hdom
      rw [norm_one, one_mul] at hdom
      have h1b_sq : 4 * r < (1 + x) ^ 2 + y ^ 2 := by
        have h1 : (2 * √r) ^ 2 < ‖(1 : ℂ) + b‖ ^ 2 := by nlinarith [Real.sqrt_nonneg r]
        rw [mul_pow, Real.sq_sqrt (norm_nonneg b), Complex.sq_norm, normSq_apply] at h1
        dsimp [b, r] at h1; simp at h1; linarith
      have hr_quad : 4 * r < r ^ 2 + 2 * x + 1 := by linarith [hr_sq]
      have hr_lb : 2 + √(3 - 2 * x) < r := by
        have hsub : 3 - 2 * x < (r - 2) ^ 2 := by linarith
        have hr2 : 0 < r - 2 := by
          by_contra hle
          have : (r - 2) ^ 2 ≤ 1 := by nlinarith
          linarith
        have := (Real.sqrt_lt' hr2).mpr hsub
        linarith
      obtain ⟨h2r, hr_above⟩ := strip_radius_bounds hx_ge hx_lt hr_lb
      have ha2_re_pos : 0 < (agoSeq 1 b 2).1.re := by
        have ha2_r : (agoSeq 1 b 2).1.re = ((1 + x) / 2 + w.re) / 2 := by
          rw [agoSeq_succ]; dsimp only [agoStep]
          rw [ha1, hb1_eq, div_ofNat_re, add_re, div_ofNat_re, add_re, one_re, hb_re]
        rw [ha2_r]
        have hsq_lt : (-(1 + x) / 2) ^ 2 < w.re ^ 2 := by
          have : w.re ^ 2 - (-(1 + x) / 2) ^ 2 = (2 * r - (x ^ 2 + 1)) / 4 := by
            linarith [hre_sq]
          linarith
        have hwre_gt : -(1 + x) / 2 < w.re := by
          by_contra hle; push Not at hle
          have : w.re ^ 2 ≤ (-(1 + x) / 2) ^ 2 := sq_le_sq' (by linarith) hle
          linarith
        linarith
      have hy_above : (x + 1) * (3 * x + 1) < y ^ 2 :=
        hr_iff_gt.mp (by change 0 < 1 + 2 * x + r; linarith)
      have hb2_p : inPrincipalHalfPlane (agoSeq 1 b 2).2 := hb2_iff.mpr (Or.inl hy_above)
      refine iff_of_true ?_ (Or.inl hy_above)
      exact ago_eq_agp_of_step_inPrincipalHalfPlane hv (N := 2) (by omega)
        (fun j hj1 hj2 => by
          have : j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl
          · exact hb1_p
          · exact hb2_p)
        (Or.inl ha2_re_pos)

private lemma departure_step1_bounds :
    let b : ℂ := -4 + 6 * I
    let w1 : ℂ := principalSqrt b
    IsValidPair 1 b ∧ (agoSeq 1 b 1).1 = -(3 / 2 : ℂ) + 3 * I ∧ (agoSeq 1 b 1).2 = w1 ∧
      inPrincipalHalfPlane (agoSeq 1 b 1).2 ∧ ‖(agoSeq 1 b 1).2‖ < ‖(agoSeq 1 b 1).1‖ ∧
      ((126 / 100 : ℝ) < w1.re ∧ w1.re < 127 / 100) ∧
      ((236 / 100 : ℝ) < w1.im ∧ w1.im < 237 / 100) := by
  intro b w1
  obtain ⟨hv, ha1, hb1_eq, hb1_p⟩ := slice_one_b1_eq_principalSqrt (b := b)
    (by intro h; have := congrArg im h; norm_num [b] at this)
    (by intro h; have := congrArg re h; norm_num [b] at this)
    (by intro h; have := congrArg re h; norm_num [b] at this)
    (fun ⟨hi, _⟩ => by norm_num [b] at hi)
  have hw1_sq : w1 ^ 2 = b := principalSqrt_sq b
  have hw1_re_pos : 0 < w1.re :=
    principalSqrt_re_pos (mem_slitPlane_iff.mpr (Or.inr (by norm_num [b])))
  have hw1_diff : w1.re ^ 2 - w1.im ^ 2 = -4 := by
    have h := congrArg re hw1_sq; rw [sq, mul_re] at h; norm_num [b] at h; linarith
  have hw1_prod : w1.re * w1.im = 3 := by
    have h := congrArg im hw1_sq; rw [sq, mul_im] at h; norm_num [b] at h; linarith
  have hnb_sq : ‖b‖ ^ 2 = 52 := by rw [Complex.sq_norm, normSq_apply]; norm_num [b]
  have hnb_b : (72 / 10 : ℝ) < ‖b‖ ∧ ‖b‖ < 722 / 100 :=
    ⟨by nlinarith [norm_nonneg b], by nlinarith [norm_nonneg b]⟩
  have hw1_sum : w1.re ^ 2 + w1.im ^ 2 = ‖b‖ := by
    have h1 := Complex.sq_norm w1; rw [normSq_apply] at h1
    have h2 : ‖w1‖ ^ 2 = ‖b‖ := by rw [← norm_pow, hw1_sq]
    linarith
  have hw1_re_b : (126 / 100 : ℝ) < w1.re ∧ w1.re < 127 / 100 := ⟨by nlinarith, by nlinarith⟩
  have hw1_im_b : (236 / 100 : ℝ) < w1.im ∧ w1.im < 237 / 100 := ⟨by nlinarith, by nlinarith⟩
  have ha1_val : (agoSeq 1 b 1).1 = -(3 / 2 : ℂ) + 3 * I := by rw [ha1]; dsimp [b]; ring
  have hnb1_lt : ‖(agoSeq 1 b 1).2‖ < ‖(agoSeq 1 b 1).1‖ := by
    have hna1_sq : ‖(agoSeq 1 b 1).1‖ ^ 2 = 45 / 4 := by
      rw [ha1_val, Complex.sq_norm, normSq_apply]; norm_num
    have hnb1_sq : ‖(agoSeq 1 b 1).2‖ ^ 2 = ‖b‖ := by rw [hb1_eq, ← norm_pow, hw1_sq]
    nlinarith [norm_nonneg (agoSeq 1 b 1).1, norm_nonneg (agoSeq 1 b 1).2]
  exact ⟨hv, ha1_val, hb1_eq, hb1_p, hnb1_lt, hw1_re_b, hw1_im_b⟩

private lemma departure_step2_bounds :
    let b : ℂ := -4 + 6 * I
    IsValidPair 1 b ∧ inPrincipalHalfPlane (agoSeq 1 b 1).2 ∧
      ‖(agoSeq 1 b 1).2‖ < ‖(agoSeq 1 b 1).1‖ ∧
      (-(12 / 100 : ℝ) < (agoSeq 1 b 2).1.re ∧ (agoSeq 1 b 2).1.re < -(11 / 100)) ∧
      ((268 / 100 : ℝ) < (agoSeq 1 b 2).1.im ∧ (agoSeq 1 b 2).1.im < 269 / 100) ∧
      (0 < (agoSeq 1 b 2).2.re ∧ (agoSeq 1 b 2).2.re < 5 / 100) ∧
      (299 / 100 : ℝ) < (agoSeq 1 b 2).2.im := by
  intro b
  obtain ⟨hv, ha1_val, hb1_eq, hb1_p, hnb1_lt, hw1_re_b, hw1_im_b⟩ := departure_step1_bounds
  let w1 := principalSqrt b
  let p2 : ℂ := (agoSeq 1 b 1).1 * w1
  have hp2_re : p2.re = -(3 / 2) * w1.re - 3 * w1.im := by
    dsimp only [p2]; rw [ha1_val, mul_re]; norm_num
  have hp2_im : p2.im = 3 * w1.re - (3 / 2) * w1.im := by
    dsimp only [p2]; rw [ha1_val, mul_im]; norm_num; ring
  have hp2_im_b : 0 < p2.im ∧ p2.im < 27 / 100 := ⟨by linarith, by linarith⟩
  have hp2_re_b : -(902 / 100 : ℝ) < p2.re ∧ p2.re < -(897 / 100) := ⟨by linarith, by linarith⟩
  let w2 := principalSqrt p2
  have hw2_sq : w2 ^ 2 = p2 := principalSqrt_sq p2
  have hw2_re_pos : 0 < w2.re :=
    principalSqrt_re_pos (mem_slitPlane_iff.mpr (Or.inr hp2_im_b.1.ne'))
  have hw2_diff : w2.re ^ 2 - w2.im ^ 2 = p2.re := by
    have h := congrArg re hw2_sq; rw [sq, mul_re] at h; linarith
  have hw2_prod : 2 * w2.re * w2.im = p2.im := by
    have h := congrArg im hw2_sq; rw [sq, mul_im] at h; linarith
  have hw2_im_pos : 0 < w2.im := by nlinarith
  have hw2_im_gt : (299 / 100 : ℝ) < w2.im := by nlinarith [sq_nonneg w2.re]
  have hw2_re_lt : w2.re < 5 / 100 := by nlinarith
  have ha2_eq : (agoSeq 1 b 2).1 = ((agoSeq 1 b 1).1 + w1) / 2 := by
    rw [agoSeq_succ]; dsimp only [agoStep]; rw [hb1_eq]
  have ha2_re_b : -(12 / 100 : ℝ) < (agoSeq 1 b 2).1.re ∧ (agoSeq 1 b 2).1.re < -(11 / 100) := by
    have : (agoSeq 1 b 2).1.re = (-(3 / 2) + w1.re) / 2 := by rw [ha2_eq, ha1_val]; norm_num
    exact ⟨by linarith, by linarith⟩
  have ha2_im_b : (268 / 100 : ℝ) < (agoSeq 1 b 2).1.im ∧ (agoSeq 1 b 2).1.im < 269 / 100 := by
    have : (agoSeq 1 b 2).1.im = (3 + w1.im) / 2 := by rw [ha2_eq, ha1_val]; norm_num
    exact ⟨by linarith, by linarith⟩
  have hv2 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq 1 b) 2
  have hp2_0 : p2 ≠ 0 := fun h => hp2_im_b.1.ne' (by rw [h, zero_im])
  have hb2_eq : (agoSeq 1 b 2).2 = w2 := by
    rw [agoSeq_succ]; dsimp only [agoStep]
    have ha2_def : ((agoSeq 1 b 1).1 + (agoSeq 1 b 1).2) / 2 = (agoSeq 1 b 2).1 := by
      rw [ha2_eq, hb1_eq]
    rw [ha2_def, show (agoSeq 1 b 1).1 * (agoSeq 1 b 1).2 = p2 by rw [hb1_eq]]
    refine (optimalSqrt_unique hv2.1 hp2_0 hw2_sq ?_).symm
    refine Or.inl (norm_sub_lt_norm_add_iff.mpr ?_)
    rw [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add]
    nlinarith
  rw [hb2_eq]
  exact ⟨hv, hb1_p, hnb1_lt, ha2_re_b, ha2_im_b, ⟨hw2_re_pos, hw2_re_lt⟩, hw2_im_gt⟩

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
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := (slice_one_hyperbola_iff (x := -3) (y := 4) le_rfl (by norm_num)).2
    have hbeq : ((-3 : ℝ) : ℂ) + ((4 : ℝ) : ℂ) * I = -3 + 4 * I := by norm_num
    rw [hbeq] at h; exact h.mpr (Or.inr ⟨by norm_num, by norm_num⟩)
  · have h := (slice_one_hyperbola_iff (x := -3) (y := -4) le_rfl (by norm_num)).2
    have hbeq : ((-3 : ℝ) : ℂ) + ((-4 : ℝ) : ℂ) * I = -3 - 4 * I := by push_cast; ring
    rw [hbeq] at h; exact fun heq => by have := h.mp heq; norm_num at this
  · intro b
    obtain ⟨hv, hb1_p, hnb1_lt, ha2_re_b, ha2_im_b, ⟨hw2_re_pos, hw2_re_lt⟩, hw2_im_gt⟩ :=
      departure_step2_bounds
    let w2 := (agoSeq 1 b 2).2
    have hb2_eq : (agoSeq 1 b 2).2 = w2 := rfl
    have hb2_p : inPrincipalHalfPlane (agoSeq 1 b 2).2 := Or.inl hw2_re_pos
    have hnb2_gt : ‖(agoSeq 1 b 2).1‖ < ‖(agoSeq 1 b 2).2‖ := by
      have hsq_lt : ‖(agoSeq 1 b 2).1‖ ^ 2 < ‖(agoSeq 1 b 2).2‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
        nlinarith [mul_self_nonneg (agoSeq 1 b 2).2.re]
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt
    have hfc2 : firstCrossing 1 b = 2 := by
      have hmem2 : (2 : ℕ) ∈ {k : ℕ | 1 ≤ k ∧ ‖(agoSeq 1 b k).1‖ ≤ ‖(agoSeq 1 b k).2‖} :=
        ⟨by omega, hnb2_gt.le⟩
      refine le_antisymm (Nat.sInf_le hmem2) ?_
      by_contra hlt
      have hm : firstCrossing 1 b ∈
          {k : ℕ | 1 ≤ k ∧ ‖(agoSeq 1 b k).1‖ ≤ ‖(agoSeq 1 b k).2‖} :=
        Nat.sInf_mem ⟨2, hmem2⟩
      have h1 : firstCrossing 1 b = 1 := by
        have hge1 : 1 ≤ firstCrossing 1 b := hm.1
        omega
      have hle1 : ‖(agoSeq 1 b 1).1‖ ≤ ‖(agoSeq 1 b 1).2‖ := by
        have h2 := hm.2; rwa [h1] at h2
      exact not_le.mpr hnb1_lt hle1
    -- Step 3: p3 = a₂ * w2 has p3.im < 0, so w3 = principalSqrt p3 has re > 0, im < 0,
    -- while a₃ has re < 0 and im > 0, giving (a₃ * conj w3).re < 0, hence b₃^O = -w3 ∉ H_+!
    let p3 : ℂ := (agoSeq 1 b 2).1 * w2
    have hp3_im_neg : p3.im < 0 := by
      rw [show p3.im = (agoSeq 1 b 2).1.re * w2.im + (agoSeq 1 b 2).1.im * w2.re from mul_im _ _]
      exact (fun {ar ai wr wi : ℝ} (h1 : ar < -(11 / 100)) (h2 : ai < 269 / 100)
        (h3 : 0 < ai) (h4 : 0 < wr) (h5 : wr < 5 / 100) (h6 : 299 / 100 < wi) =>
        show ar * wi + ai * wr < 0 by nlinarith)
        ha2_re_b.2 ha2_im_b.2 (lt_trans (by norm_num) ha2_im_b.1) hw2_re_pos hw2_re_lt hw2_im_gt
    have hp3_0 : p3 ≠ 0 := fun h => hp3_im_neg.ne (by rw [h, zero_im])
    let w3 := principalSqrt p3
    have hw3_re_pos : 0 < w3.re :=
      principalSqrt_re_pos (mem_slitPlane_iff.mpr (Or.inr hp3_im_neg.ne))
    have hw3_im_neg : w3.im < 0 := by
      have h1 : (w3 ^ 2).im = p3.im := congrArg im (principalSqrt_sq p3)
      rw [sq, mul_im] at h1
      by_contra hge
      have hnn := mul_nonneg hw3_re_pos.le (not_lt.mp hge)
      have : 0 ≤ p3.im := by rw [← h1, mul_comm w3.im]; exact add_nonneg hnn hnn
      exact not_le.mpr hp3_im_neg this
    have ha3_re_neg : (agoSeq 1 b 3).1.re < 0 := by
      have : (agoSeq 1 b 3).1.re = ((agoSeq 1 b 2).1.re + w2.re) / 2 := by
        rw [show (3 : ℕ) = 2 + 1 by omega, agoSeq_succ]; dsimp [agoStep]; rw [hb2_eq]; simp
      linarith
    have ha3_im_pos : 0 < (agoSeq 1 b 3).1.im := by
      have : (agoSeq 1 b 3).1.im = ((agoSeq 1 b 2).1.im + w2.im) / 2 := by
        rw [show (3 : ℕ) = 2 + 1 by omega, agoSeq_succ]; dsimp [agoStep]; rw [hb2_eq]; simp
      linarith
    have hb3_not : ¬ inPrincipalHalfPlane (agoSeq 1 b 3).2 := by
      have hb3_eq : (agoSeq 1 b 3).2 = optimalSqrt (agoSeq 1 b 3).1 p3 := by
        rw [show (3 : ℕ) = 2 + 1 by omega, agoSeq_succ]; rfl
      rw [hb3_eq, optimalSqrt_inPrincipalHalfPlane_iff hp3_0]
      have hneg_dot : ((agoSeq 1 b 3).1 * conj w3).re < 0 := by
        rw [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add]
        exact add_neg (mul_neg_of_neg_of_pos ha3_re_neg hw3_re_pos)
          (mul_neg_of_pos_of_neg ha3_im_pos hw3_im_neg)
      rintro (hlt | ⟨heq, _⟩)
      · linarith [norm_sub_lt_norm_add_iff.mp hlt]
      · linarith [norm_sub_eq_norm_add_iff.mp heq]
    exact ⟨hv, by norm_num, hb1_p, hb2_p, hfc2, hb3_not,
      fun heq => hb3_not ((agp_eq_ago_iff_forall_step hv).mp heq 3 (by omega))⟩

/-- Superlinear departure of the boundary of `S₁` as `Re b → -∞`: `S₁` omits every sector around
the negative real axis — for every slope `M > 0`, there exists `X₀ < -3` such that
`agp 1 (x + i y) ≠ ago 1 (x + i y)` whenever `x ≤ X₀` and `|y| ≤ M * (-x)`. -/
theorem slice_one_no_sector (M : ℝ) (hM : 0 < M) :
    ∃ X₀ : ℝ, X₀ < -3 ∧ ∀ x y : ℝ, x ≤ X₀ → |y| ≤ M * (-x) →
      IsValidPair 1 ((x : ℂ) + (y : ℂ) * I) ∧
        agp 1 ((x : ℂ) + (y : ℂ) * I) ≠ ago 1 ((x : ℂ) + (y : ℂ) * I) := by
  let zM : ℂ := (M : ℂ) + I
  let η : ℝ := zM.arg
  have hη_pos : 0 < η := lt_of_le_of_ne (arg_nonneg_iff.mpr (by simp [zM]))
    fun h0 => by have := (arg_eq_zero_iff.mp h0.symm).2; simp [zM] at this
  have hη_lt : η < Real.pi / 2 :=
    (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [zM, hM])))).2
  -- Choose k with π / 2^(k+1) < η / 4 and r₀ from small_ratio_phase_decay
  have ht : Tendsto (fun k : ℕ => Real.pi * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul Real.pi
    simpa using (tendsto_add_atTop_iff_nat 1).mpr h0
  obtain ⟨k, hk⟩ := ((tendsto_order.mp ht).2 (η / 4) (by positivity)).exists
  have hk' : Real.pi / 2 ^ (k + 1) < η / 4 := by
    have : Real.pi / 2 ^ (k + 1) = Real.pi * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    linarith
  obtain ⟨r₀, hr₀, hdec⟩ := small_ratio_phase_decay k (η / 4) (by positivity)
  have harg1_c : ContinuousAt Complex.arg 1 :=
    Complex.continuousAt_arg (mem_slitPlane_iff.mpr (Or.inl (by norm_num)))
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp harg1_c (η / 4) (by positivity)
  let ρ : ℝ := min (min (1 / 4) δ₁) ((r₀ / 4) ^ 2)
  have hρ_pos : 0 < ρ := by positivity
  let X₀ : ℝ := min (-4) (-(1 / ρ) - 1)
  refine ⟨X₀, lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun x y hx hy => ?_⟩
  have hx_lt : x < -3 := lt_of_le_of_lt hx (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  let b : ℂ := (x : ℂ) + (y : ℂ) * I
  by_cases hy0 : y = 0
  · subst hy0
    have hbeq : b = -(((-x : ℝ) : ℂ)) := by dsimp [b]; simp
    simpa [← hbeq] using slice_one_closed_unit_disk_sharp.2 (-x) (by linarith)
  · have hv : IsValidPair 1 b := by
      refine ⟨one_ne_zero, ?_, ?_, ?_⟩
      · intro h; have := congrArg re h; simp [b] at this; linarith
      · intro h; have := congrArg re h; simp [b] at this; linarith
      · intro h; have := congrArg re h; simp [b] at this; linarith
    refine ⟨hv, fun heq => ?_⟩
    have hagp_nn : 0 ≤ (agp 1 b).re := by
      have ht1 := Complex.continuous_re.continuousAt.tendsto.comp
        ((tendsto_add_atTop_iff_nat 1).mpr (agp_isGood_and_converges hv).2.2.2)
      exact ge_of_tendsto ht1 (Eventually.of_forall fun n =>
        inPrincipalHalfPlane_re_nonneg (agpSeq_inPrincipalHalfPlane hv (by omega)))
    let w : ℂ := b⁻¹
    have hnb_gt : 1 / ρ < ‖b‖ := by
      have h1 : 1 / ρ < -x := by
        have := le_trans hx (min_le_right _ _); linarith
      have h2 : -x ≤ ‖b‖ := by
        have := Complex.abs_re_le_norm b
        have hbre : b.re = x := by simp [b]
        rw [hbre, abs_of_neg (by linarith)] at this; exact this
      linarith
    have hnw_lt : ‖w‖ < ρ := by
      dsimp [w]; rw [norm_inv]
      rw [one_div] at hnb_gt
      exact inv_lt_of_inv_lt₀ hρ_pos hnb_gt
    have hnw_4 : ‖w‖ < 1 / 4 := lt_of_lt_of_le hnw_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    have hnw_δ : ‖w‖ < δ₁ := lt_of_lt_of_le hnw_lt (le_trans (min_le_left _ _) (min_le_right _ _))
    have hw0 : w ≠ 0 := inv_ne_zero hv.2.1
    have hvw : IsValidPair 1 w := by
      refine ⟨one_ne_zero, hw0, ?_, ?_⟩
      · intro h; rw [← h, norm_one] at hnw_4; linarith
      · intro h; have : w = -1 := by rw [← neg_neg w, ← h]
        rw [this, norm_neg, norm_one] at hnw_4; linarith
    obtain ⟨_, ha1w, hb1w, _⟩ := slice_one_b1_eq_principalSqrt hw0 hvw.2.2.1.symm
      (fun h => hvw.2.2.2 (by rw [h, neg_neg])) (fun ⟨_, hr⟩ => by
        have := (abs_le.mp (le_trans (Complex.abs_re_le_norm w) hnw_4.le)).1; linarith)
    have hrat_w : ‖agoRatio 1 w 1‖ < r₀ := by
      rw [agoRatio, ha1w, hb1w, norm_div, norm_principalSqrt]
      have hden : (3 / 8 : ℝ) ≤ ‖(1 + w) / 2‖ := by
        have hre : (3 / 8 : ℝ) ≤ ((1 + w) / 2).re := by
          have := (abs_le.mp (le_trans (Complex.abs_re_le_norm w) hnw_4.le)).1
          simp; linarith
        exact le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      have hnum : √‖w‖ < r₀ / 4 :=
        (Real.sqrt_lt' (by positivity)).mpr (lt_of_lt_of_le hnw_lt (min_le_right _ _))
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    obtain ⟨hαk, hβk⟩ := hdec 1 w hvw hrat_w
    have hα0 : |(agoSeq 1 w 1).1.arg| < η / 4 := by
      have heq_a : ((agoSeq 1 w 1).1).arg = (1 + w).arg := by
        rw [ha1w, div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
          arg_mul_real (by norm_num : (0 : ℝ) < 2⁻¹)]
      rw [heq_a]
      have := hδ₁_spec (x := 1 + w) (by simpa [dist_eq_norm] using hnw_δ)
      simpa [arg_one, Real.dist_eq] using this
    -- By phase_interval_trap from 1 + k, every j ≥ 0 has |α₀ + α_{1+k+j}| < 3 η / 4 < η!
    have htrap := phase_interval_trap hvw (L := -(η / 2)) (U := η / 2) (k := 1 + k) (by omega)
      ⟨by linarith [(abs_lt.mp hαk).1], by linarith [(abs_lt.mp hαk).2]⟩
      ⟨by linarith [(abs_lt.mp hβk).1], by linarith [(abs_lt.mp hβk).2]⟩
    -- Rotate: ago 1 b = b * ago 1 w, and (b * agoSeq 1 w (1 + k + j).1).re < 0 with gap!
    have hago_rel : ago 1 b = b * ago 1 w := by
      have h1 := ago_mul_left hv.2.1 hvw
      rw [mul_one, show b * w = 1 from mul_inv_cancel₀ hv.2.1] at h1
      rw [← h1]; exact (agp_and_ago_symm 1 b).2
    -- Angle of b is in [π/2 + η, π) (if y > 0) or (-π, -(π/2 + η)] (if y < 0)
    have hbre_neg : b.re < 0 := by simp [b]; linarith
    have hb_cos : ∀ φ : ℝ, |φ| ≤ 3 * η / 4 → Real.cos (b.arg + φ) ≤ -Real.sin (η / 4) := by
      intro φ hφ
      rw [abs_le] at hφ
      -- Note cos(arg b) = x / ‖b‖ = -(-x)/‖b‖ and |arg b| ≥ π / 2 + η!
      have habs_b : Real.pi / 2 + η ≤ |b.arg| ∧ |b.arg| < Real.pi := by
        have hlt_pi : |b.arg| < Real.pi := by
          rcases lt_or_gt_of_ne hy0 with hyn | hyp
          · have h1 : b.arg < 0 := arg_neg_iff.mpr (by simp [b, hyn])
            rw [abs_of_neg h1]; linarith [(arg_mem_Ioc b).1]
          · have h1 : 0 ≤ b.arg := arg_nonneg_iff.mpr (by simp [b, hyp.le])
            rw [abs_of_nonneg h1]
            exact arg_lt_pi_iff.mpr (Or.inr (by simp [b, hy0]))
        refine ⟨?_, hlt_pi⟩
        have hsin_eq : Real.sin (|b.arg| - Real.pi / 2) = (-x) / ‖b‖ := by
          rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, zero_sub, mul_one,
            Real.cos_abs, Complex.cos_arg hv.2.1]
          simp [b, neg_div]
        have hsin_η : Real.sin η ≤ (-x) / ‖b‖ := by
          have hzM_pos : 0 < ‖zM‖ := norm_pos_iff.mpr (by
            intro h0; have := congrArg im h0; simp [zM] at this)
          have hsin_zM : Real.sin η = 1 / ‖zM‖ := by
            dsimp only [η]; rw [Complex.sin_arg]; simp [zM]
          rw [hsin_zM, div_le_div_iff₀ hzM_pos (norm_pos_iff.mpr hv.2.1), one_mul]
          have hnx_pos : 0 < -x := by linarith
          have hy_sq : y ^ 2 ≤ (M * (-x)) ^ 2 := by
            rw [← sq_abs y]; exact sq_le_sq' (by linarith [abs_nonneg y]) hy
          have hnb_sq : ‖b‖ ^ 2 ≤ ((-x) * ‖zM‖) ^ 2 := by
            rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
            simp only [b, zM, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
              I_re, I_im, mul_zero, sub_zero, mul_one, add_zero, zero_add]
            nlinarith
          by_contra hgt; push Not at hgt
          have hnn_rhs : 0 ≤ (-x) * ‖zM‖ := mul_nonneg hnx_pos.le hzM_pos.le
          have : ((-x) * ‖zM‖) ^ 2 < ‖b‖ ^ 2 := sq_lt_sq' (by linarith) hgt
          linarith
        have hgt_half : Real.pi / 2 < |b.arg| := by
          by_contra hle; push Not at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · rcases abs_arg_lt_pi_div_two_iff.mp hlt with hr | h0
            · linarith
            · exact hv.2.1 h0
          · rcases eq_or_eq_neg_of_abs_eq heq with hp | hn
            · linarith [(arg_eq_pi_div_two_iff.mp hp).1]
            · linarith [(arg_eq_neg_pi_div_two_iff.mp hn).1]
        by_contra hlt; push Not at hlt
        have hstrict := Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (show -(Real.pi / 2) ≤ |b.arg| - Real.pi / 2 by linarith [Real.pi_pos])
          hη_lt.le (show |b.arg| - Real.pi / 2 < η by linarith)
        linarith
      rcases lt_or_gt_of_ne hy0 with hyn | hyp
      · have hbn : b.arg < 0 := arg_neg_iff.mpr (by simp [b, hyn])
        rw [abs_of_neg hbn] at habs_b
        have h1 : -(b.arg + φ) - Real.pi / 2 ∈ Icc (η / 4) (Real.pi - η / 4) :=
          ⟨by linarith, by linarith [Real.pi_pos]⟩
        have hcos_eq : Real.cos (b.arg + φ) = -Real.sin (-(b.arg + φ) - Real.pi / 2) := by
          have hid : -(b.arg + φ) = (-(b.arg + φ) - Real.pi / 2) + Real.pi / 2 := by ring
          conv_lhs => rw [← Real.cos_neg (b.arg + φ), hid]
          exact Real.cos_add_pi_div_two _
        rw [hcos_eq, neg_le_neg_iff]
        by_cases hhalf : -(b.arg + φ) - Real.pi / 2 ≤ Real.pi / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf h1.1
        · rw [← Real.sin_pi_sub (-(b.arg + φ) - Real.pi / 2)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith) (by linarith [h1.2])
      · have hbp : 0 ≤ b.arg := arg_nonneg_iff.mpr (by simp [b, hyp.le])
        rw [abs_of_nonneg hbp] at habs_b
        have h1 : (b.arg + φ) - Real.pi / 2 ∈ Icc (η / 4) (Real.pi - η / 4) :=
          ⟨by linarith, by linarith [Real.pi_pos]⟩
        have hcos_eq : Real.cos (b.arg + φ) = -Real.sin ((b.arg + φ) - Real.pi / 2) := by
          have hid : b.arg + φ = ((b.arg + φ) - Real.pi / 2) + Real.pi / 2 := by ring
          conv_lhs => rw [hid]
          exact Real.cos_add_pi_div_two _
        rw [hcos_eq, neg_le_neg_iff]
        by_cases hhalf : (b.arg + φ) - Real.pi / 2 ≤ Real.pi / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf h1.1
        · rw [← Real.sin_pi_sub ((b.arg + φ) - Real.pi / 2)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith) (by linarith [h1.2])
    have hstep_re : ∀ j : ℕ, (b * (agoSeq 1 w (1 + k + j)).1).re ≤
        -Real.sin (η / 4) * (‖b‖ * ‖(agoSeq 1 w (1 + k + j)).1‖) := by
      intro j
      have hpol := (agoRelArg_identities hvw (k := 1 + k + j) (by omega)).2.2.1
      let φ := (agoSeq 1 w 1).1.arg + agoRelArgA 1 w (1 + k + j)
      have hφ : |φ| ≤ 3 * η / 4 := by
        have ht_j := (htrap j).1
        rw [abs_lt] at hα0
        exact abs_le.mpr ⟨by dsimp [φ]; linarith [ht_j.1], by dsimp [φ]; linarith [ht_j.2]⟩
      have hprod : b * (agoSeq 1 w (1 + k + j)).1 =
          ((‖b‖ * ‖(agoSeq 1 w (1 + k + j)).1‖ : ℝ) : ℂ) *
            exp (((b.arg + φ : ℝ) : ℂ) * I) := by
        conv_lhs => rw [← norm_mul_exp_arg_mul_I b, hpol]
        dsimp only [φ]
        rw [← mul_mul_mul_comm, ← exp_add, ofReal_mul]
        exact congrArg _ (congrArg exp (by push_cast; ring))
      rw [hprod, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]
      have hc := hb_cos φ hφ
      have hnn : 0 ≤ ‖b‖ * ‖(agoSeq 1 w (1 + k + j)).1‖ := by positivity
      nlinarith
    have hLw := (ago_isGood_and_converges hvw).2.2.1
    have hshift : Tendsto (fun j : ℕ => (agoSeq 1 w (1 + k + j)).1) atTop (𝓝 (ago 1 w)) := by
      simpa only [add_comm (1 + k)] using (tendsto_add_atTop_iff_nat (1 + k)).mpr hLw
    have hlim_le : (b * ago 1 w).re ≤ -Real.sin (η / 4) * (‖b‖ * ‖ago 1 w‖) :=
      le_of_tendsto_of_tendsto
        (Complex.continuous_re.continuousAt.tendsto.comp (hshift.const_mul b))
        ((hshift.norm.const_mul ‖b‖).const_mul (-Real.sin (η / 4)))
        (Eventually.of_forall hstep_re)
    have hsin_pos : 0 < Real.sin (η / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hpos_norm : 0 < ‖b‖ * ‖ago 1 w‖ :=
      mul_pos (norm_pos_iff.mpr hv.2.1)
        (norm_pos_iff.mpr (ago_isGood_and_converges hvw).2.1)
    have hago_neg : (ago 1 b).re < 0 := by rw [hago_rel]; nlinarith
    rw [heq] at hagp_nn; linarith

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
  refine ⟨?_, ?_, ?_⟩
  · have hv : IsValidPair (2 + 3 * I) (1 + I) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg re h; norm_num at this)
    exact ⟨hv, agp_eq_ago_of_both_inPrincipalHalfPlane.1 _ _ hv
      (Or.inl (by norm_num)) (Or.inl (by norm_num))⟩
  · have h := slice_one_hyperbola_iff (x := -2) (y := -1) (by norm_num) (by norm_num)
    have hbeq : ((-2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I = -2 - I := by push_cast; ring
    obtain ⟨hv2, hiff2⟩ := h
    rw [hbeq] at hv2 hiff2
    exact ⟨hv2, fun heq => by have := hiff2.mp heq; norm_num at this⟩
  · intro a b
    have hv : IsValidPair a b := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg re h; norm_num [a, b] at this)
    have hna2 : ‖a‖ ^ 2 = 1325 / 1000 := by
      rw [Complex.sq_norm, normSq_apply]; norm_num [a]
    have hnb2 : ‖b‖ ^ 2 = 1024498 / 1000000 := by
      rw [Complex.sq_norm, normSq_apply]; norm_num [b]
    have hlt_n : ‖b‖ < ‖a‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
    have hnq : ‖b / a‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hv.1)]; exact hlt_n
    have hvq : IsValidPair 1 (b / a) := by
      refine ⟨one_ne_zero, div_ne_zero hv.2.1 hv.1, ?_, ?_⟩
      · intro h; rw [← h, norm_one] at hnq; linarith
      · intro h; have : b / a = -1 := by rw [← neg_neg (b / a), ← h]
        rw [this, norm_neg, norm_one] at hnq; linarith
    have heq_q : agp 1 (b / a) = ago 1 (b / a) :=
      slice_one_closed_unit_disk_sharp.1 (b / a) hnq.le hvq.2.1 hvq.2.2.1.symm
        (fun h => hvq.2.2.2 (by rw [h, neg_neg]))
    have hhom : a * agp 1 (b / a) = ago a b := by
      rw [heq_q, ← ago_mul_left hv.1 hvq, mul_one, mul_div_cancel₀ _ hv.1]
    have hneq : agp a b ≠ ago a b := by
      intro heq
      have hb1_p := ((mathoverflow_386363 hv).mp heq).1
      have hp_im : (a * b).im < 0 := by norm_num [a, b]
      have hp0 : a * b ≠ 0 := mul_ne_zero hv.1 hv.2.1
      let w := principalSqrt (a * b)
      have hw_re : 0 < w.re :=
        principalSqrt_re_pos (mem_slitPlane_iff.mpr (Or.inr hp_im.ne))
      have hw_im : w.im < 0 := by
        have : 2 * w.re * w.im = (a * b).im := by
          have h1 : (w ^ 2).im = (a * b).im := congrArg im (principalSqrt_sq (a * b))
          rw [sq, mul_im] at h1; linarith
        nlinarith
      have hb1_iff : inPrincipalHalfPlane (agoSeq a b 1).2 ↔
          IsRightChoice ((a + b) / 2) w :=
        optimalSqrt_inPrincipalHalfPlane_iff hp0
      rw [hb1_iff] at hb1_p
      have ha1_re : ((a + b) / 2).re < 0 := by norm_num [a, b]
      have ha1_im : 0 < ((a + b) / 2).im := by norm_num [a, b]
      have hdot : (((a + b) / 2) * conj w).re < 0 := by
        have : (((a + b) / 2) * conj w).re =
            ((a + b) / 2).re * w.re + ((a + b) / 2).im * w.im := by simp [mul_re]
        rw [this]; nlinarith
      rcases hb1_p with hlt | ⟨heq0, _⟩
      · linarith [norm_sub_lt_norm_add_iff.mp hlt]
      · linarith [norm_sub_eq_norm_add_iff.mp heq0]
    exact ⟨hv, hvq, hneq, hhom⟩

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
  -- Helper: fungrimStep agrees with agoStep whenever 0 ≠ (a' * conj y).re
  have hstep_agree : ∀ u v : ℂ, IsValidPair u v →
      (((u + v) / 2) * conj (principalSqrt (u * v))).re ≠ 0 →
      fungrimStep (u, v) = agoStep (u, v) := by
    intro u v hvu hne
    classical
    dsimp only [fungrimStep, agoStep, optimalSqrt]
    refine Prod.ext rfl ?_
    let x := (u + v) / 2
    let y := principalSqrt (u * v)
    have hy0 : y ≠ 0 := principalSqrt_ne_zero (mul_ne_zero hvu.1 hvu.2.1)
    have hre_iff : 0 ≤ (x / y).re ↔ 0 < (x * conj y).re := by
      have h1 : (x / y).re = (x * conj y).re * (normSq y)⁻¹ := by
        rw [div_re_eq_mul_conj]
        have : (y * conj x).re = (x * conj y).re := by simp [mul_re]; ring
        rw [this]
      have hpos : 0 < (normSq y)⁻¹ := inv_pos.mpr (normSq_pos.mpr hy0)
      rw [h1]
      constructor
      · intro h
        have hnn : 0 ≤ (x * conj y).re := by nlinarith
        exact lt_of_le_of_ne hnn hne.symm
      · intro h; exact mul_nonneg h.le hpos.le
    have hrc_iff : IsRightChoice x y ↔ 0 < (x * conj y).re := by
      rw [IsRightChoice, norm_sub_lt_norm_add_iff, norm_sub_eq_norm_add_iff]
      exact ⟨fun h => h.elim id fun h0 => absurd h0.1 hne, Or.inl⟩
    by_cases hp : 0 < (x * conj y).re
    · rw [if_pos (Or.inr (hre_iff.mpr hp)), if_pos (hrc_iff.mpr hp)]
    · rw [if_neg (fun h => h.elim hy0 fun hge => hp (hre_iff.mp hge)),
        if_neg (fun h => hp (hrc_iff.mp h))]
  -- Once fungrimSeq and agoSeq agree at step 1, all subsequent steps have strict re > 0!
  have hfull_of_step1 : fungrimSeq a b 1 = agoSeq a b 1 → fungrimSeq a b = agoSeq a b := by
    intro h1
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · exact h1
      · rw [fungrimSeq_succ, ih, agoSeq_succ]
        have hvn := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) n
        have hvn1 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) (n + 1)
        have hpos_r := (agoRatio_step hv hnpos).2.2.2.1
        have hpos_c := (div_re_pos_iff hvn1.1).mp hpos_r
        have hne_c : (((agoSeq a b n).1 + (agoSeq a b n).2) / 2 *
            conj (principalSqrt ((agoSeq a b n).1 * (agoSeq a b n).2))).re ≠ 0 := by
          have hsq : (agoSeq a b (n + 1)).2 ^ 2 =
              principalSqrt ((agoSeq a b n).1 * (agoSeq a b n).2) ^ 2 := by
            rw [((agoSeq_isAGMSeq a b).2 n).2, principalSqrt_sq]
          have ha_eq : (agoSeq a b (n + 1)).1 = ((agoSeq a b n).1 + (agoSeq a b n).2) / 2 := by
            rw [agoSeq_succ]; rfl
          rw [← ha_eq]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
          · rw [← heq]; exact hpos_c.ne'
          · have : principalSqrt ((agoSeq a b n).1 * (agoSeq a b n).2) = -(agoSeq a b (n + 1)).2 :=
              by rw [hneg, neg_neg]
            rw [this, map_neg, mul_neg, neg_re]; linarith
        exact hstep_agree _ _ hvn hne_c
  let a₁ := (a + b) / 2
  let y₁ := principalSqrt (a * b)
  have hv1 := isAGMSeq_isValidPair hv (agoSeq_isAGMSeq a b) 1
  have ha₁0 : a₁ ≠ 0 := hv1.1
  have hy₁0 : y₁ ≠ 0 := principalSqrt_ne_zero (mul_ne_zero hv.1 hv.2.1)
  by_cases hsame1 : fungrimSeq a b 1 = agoSeq a b 1
  · have hseq_eq : fungrimSeq a b = agoSeq a b := hfull_of_step1 hsame1
    have hlim_eq : fungrimAgo a b = ago a b := by simp [fungrimAgo, ago, hseq_eq]
    have hfc_eq : fungrimFirstCrossing a b = firstCrossing a b := by
      simp [fungrimFirstCrossing, firstCrossing, hseq_eq]
    obtain ⟨_, hLo0, hLo⟩ := ago_isGood_and_converges hv
    refine ⟨hlim_eq ▸ hLo0, by rwa [hseq_eq, hlim_eq], fun _ => ⟨hseq_eq, hlim_eq⟩, ?_⟩
    rw [hlim_eq, hseq_eq, hfc_eq]
    exact mathoverflow_386363 hv
  · -- Disagreement at step 1 happens iff (a₁ * conj y₁).re = 0 and (y₁ / a₁).im < 0!
    have hdot0 : (a₁ * conj y₁).re = 0 := by
      by_contra hne; exact hsame1 (hstep_agree a b hv hne)
    have hfg1 : fungrimSeq a b 1 = (a₁, y₁) := by
      classical
      change fungrimStep (a, b) = (a₁, y₁)
      dsimp only [fungrimStep]
      refine Prod.ext rfl (if_pos (Or.inr ?_))
      change 0 ≤ (a₁ / y₁).re
      rw [div_re_eq_mul_conj]
      have : (y₁ * conj a₁).re = (a₁ * conj y₁).re := by simp [mul_re]; ring
      rw [this, hdot0, zero_mul]
    have hago1 : agoSeq a b 1 = (a₁, -y₁) := by
      have hsq : (agoSeq a b 1).2 ^ 2 = y₁ ^ 2 := by
        rw [((agoSeq_isAGMSeq a b).2 0).2, principalSqrt_sq]; rfl
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · have heq1 : fungrimSeq a b 1 = agoSeq a b 1 :=
          hfg1.trans (Prod.ext rfl h.symm)
        exact absurd heq1 hsame1
      · exact Prod.ext rfl h
    have hre0 : (y₁ / a₁).re = 0 := (div_re_eq_zero_iff ha₁0).mpr hdot0
    have him_neg : (y₁ / a₁).im < 0 := by
      have hr := (isRightChoice_iff_div ha₁0).mp (agoSeq_isRightChoice hv le_rfl)
      have ha1_eq : (agoSeq a b 1).1 = a₁ := rfl
      have hb1_eq : (agoSeq a b 1).2 = -y₁ := congrArg Prod.snd hago1
      change inPrincipalHalfPlane ((agoSeq a b 1).2 / a₁) at hr
      rw [hb1_eq, neg_div] at hr
      rcases hr with hp | ⟨_, hip⟩
      · rw [neg_re, hre0] at hp; linarith
      · rw [neg_im] at hip; linarith
    -- Show a / b ∈ ℝ_{<0}: from y₁ / a₁ = -i s (s > 0), 4 a b = -s^2 (a + b)^2,
    -- hence (a - b)^2 = (1 + s^2) (a + b)^2, so (a - b)/(a + b) = ± √(1 + s^2) ∈ (-∞,-1)∪(1,∞)
    have hneg_ratio : ∃ r : ℝ, r < 0 ∧ a = (r : ℂ) * b := by
      let s : ℝ := -(y₁ / a₁).im
      have hs_pos : 0 < s := neg_pos.mpr him_neg
      have hq : y₁ / a₁ = -((s : ℂ) * I) := by apply Complex.ext <;> simp [hre0, s]
      have hy_eq : y₁ = a₁ * (-((s : ℂ) * I)) := by rw [← hq, mul_div_cancel₀ _ ha₁0]
      have hab : a * b = -((s ^ 2 : ℝ) : ℂ) * a₁ ^ 2 := by
        calc a * b = y₁ ^ 2 := (principalSqrt_sq _).symm
          _ = a₁ ^ 2 * (-((s : ℂ) * I)) ^ 2 := by rw [hy_eq]; ring
          _ = -((s ^ 2 : ℝ) : ℂ) * a₁ ^ 2 := by rw [neg_sq, mul_pow, I_sq]; push_cast; ring
      have hdiff_sq : ((a - b) / (2 * a₁)) ^ 2 = (((1 + s ^ 2 : ℝ) : ℂ)) ^ 1 := by
        have h2a : 2 * a₁ = a + b := by dsimp [a₁]; ring
        have h2a0 : 2 * a₁ ≠ 0 := mul_ne_zero two_ne_zero ha₁0
        rw [pow_one, div_pow, div_eq_iff (pow_ne_zero 2 h2a0)]
        calc (a - b) ^ 2 = (2 * a₁) ^ 2 - 4 * (a * b) := by rw [h2a]; ring
          _ = ((1 + s ^ 2 : ℝ) : ℂ) * (2 * a₁) ^ 2 := by rw [hab]; push_cast; ring
      let t : ℝ := √(1 + s ^ 2)
      have ht_gt1 : 1 < t := by
        rw [show (1 : ℝ) = √1 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
      have htsq : ((a - b) / (2 * a₁)) ^ 2 = (t : ℂ) ^ 2 := by
        rw [hdiff_sq, pow_one, ← ofReal_pow, Real.sq_sqrt (by positivity)]
      have h2a : 2 * a₁ = a + b := by dsimp [a₁]; ring
      have h2a0 : 2 * a₁ ≠ 0 := mul_ne_zero two_ne_zero ha₁0
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp htsq with hpos_t | hneg_t
      · have hrel : a - b = (t : ℂ) * (a + b) := by
          rw [div_eq_iff h2a0, h2a] at hpos_t; exact hpos_t
        refine ⟨(1 + t) / (1 - t), div_neg_of_pos_of_neg (by linarith) (by linarith), ?_⟩
        have h1t : (1 - (t : ℂ)) ≠ 0 := by
          intro h; have := congrArg re h; simp at this; linarith
        have ha_mul : (1 - (t : ℂ)) * a = (1 + (t : ℂ)) * b := by linear_combination hrel
        push_cast
        rw [div_mul_eq_mul_div, eq_div_iff h1t, mul_comm]; exact ha_mul
      · have hrel : a - b = -(t : ℂ) * (a + b) := by
          rw [div_eq_iff h2a0, h2a] at hneg_t; linear_combination hneg_t
        refine ⟨(1 - t) / (1 + t), div_neg_of_neg_of_pos (by linarith) (by linarith), ?_⟩
        have h1t : (1 + (t : ℂ)) ≠ 0 := by
          intro h; have := congrArg re h; simp at this; linarith
        have ha_mul : (1 + (t : ℂ)) * a = (1 - (t : ℂ)) * b := by linear_combination hrel
        push_cast
        rw [div_mul_eq_mul_div, eq_div_iff h1t, mul_comm]; exact ha_mul
    -- For k ≥ 0, fungrimSeq a b (1 + k) = agoSeq a₁ y₁ k, and agoSeq (conj a₁) (conj y₁) k is
    -- the exact conjugate of fungrimSeq a b (1 + k)!
    have hv_ay : IsValidPair a₁ y₁ := by
      have h1f : (agoSeq a b 1).1 = a₁ := congrArg Prod.fst hago1
      have h1s : (agoSeq a b 1).2 = -y₁ := congrArg Prod.snd hago1
      exact ⟨ha₁0, hy₁0, fun h => hv1.2.2.2 (by rw [h1f, h1s, h, neg_neg]),
        fun h => hv1.2.2.1 (by rw [h1f, h1s, h])⟩
    have hfg_tail : ∀ k : ℕ, fungrimSeq a b (1 + k) = agoSeq a₁ y₁ k := by
      intro k
      induction k with
      | zero => exact hfg1
      | succ k ih =>
        rw [show 1 + (k + 1) = 1 + k + 1 by omega, fungrimSeq_succ, ih, agoSeq_succ]
        have hvk := isAGMSeq_isValidPair hv_ay (agoSeq_isAGMSeq a₁ y₁) k
        have hvk1 := isAGMSeq_isValidPair hv_ay (agoSeq_isAGMSeq a₁ y₁) (k + 1)
        -- Step k + 1 of agoSeq a₁ y₁ has strict re > 0 (for k = 0 since y₁/a₁ = -i s; for k ≥ 1
        -- by agoRatio_step)
        have hre_pos : 0 < ((agoSeq a₁ y₁ (k + 1)).2 / (agoSeq a₁ y₁ (k + 1)).1).re := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · let s : ℝ := -(y₁ / a₁).im
            have hs_p : 0 < s := neg_pos.mpr him_neg
            have hy_s : y₁ = a₁ * (-((s : ℂ) * I)) := by
              have hq : y₁ / a₁ = -((s : ℂ) * I) := by apply Complex.ext <;> simp [hre0, s]
              rw [← hq, mul_div_cancel₀ _ ha₁0]
            have hvs : IsValidPair 1 (-((s : ℂ) * I)) := by
              refine ⟨one_ne_zero, by simp [hs_p.ne', I_ne_zero], ?_, ?_⟩
              · intro h; have := congrArg im h; simp at this; linarith
              · intro h; have := congrArg im h; simp at this; linarith
            have hsc := agoSeq_mul_left ha₁0 hvs 1
            rw [mul_one, ← hy_s] at hsc
            rw [congrArg Prod.fst hsc, congrArg Prod.snd hsc, mul_div_mul_left _ _ ha₁0]
            let r2 : ℝ := √(s / 2)
            have hr2 : 0 < r2 := Real.sqrt_pos.mpr (by positivity)
            have hx0 : ((1 : ℂ) + -((s : ℂ) * I)) / 2 ≠ 0 := by
              intro h; have := congrArg re h; simp at this
            have hm_pos : 0 < (((1 + -((s : ℂ) * I)) / 2) * conj ((r2 : ℂ) * (1 - I))).re := by
              have : (((1 + -((s : ℂ) * I)) / 2) * conj ((r2 : ℂ) * (1 - I))).re =
                  r2 * (1 + s) / 2 := by simp [mul_re]; ring
              rw [this]; positivity
            have hb_s : (agoSeq 1 (-((s : ℂ) * I)) 1).2 = (r2 : ℂ) * (1 - I) := by
              change optimalSqrt ((1 + -((s : ℂ) * I)) / 2) (1 * -((s : ℂ) * I)) = _; symm
              apply optimalSqrt_unique hx0 (by simp [hs_p.ne', I_ne_zero])
                (by calc ((r2 : ℂ) * (1 - I)) ^ 2 = (r2 ^ 2 : ℂ) * (1 - 2 * I + I ^ 2) := by ring
                      _ = (r2 ^ 2 : ℂ) * (-2 * I) := by rw [I_sq]; ring
                      _ = 1 * -((s : ℂ) * I) := by
                        rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring)
                (Or.inl (norm_sub_lt_norm_add_iff.mpr hm_pos))
            have ha_s : (agoSeq 1 (-((s : ℂ) * I)) 1).1 = (1 + -((s : ℂ) * I)) / 2 := rfl
            rw [ha_s, hb_s, div_re_pos_iff hx0]; exact hm_pos
          · exact (agoRatio_step hv_ay hkpos).2.2.2.1
        have hpos_c := (div_re_pos_iff hvk1.1).mp hre_pos
        have hsq : (agoSeq a₁ y₁ (k + 1)).2 ^ 2 =
            principalSqrt ((agoSeq a₁ y₁ k).1 * (agoSeq a₁ y₁ k).2) ^ 2 := by
          rw [((agoSeq_isAGMSeq a₁ y₁).2 k).2, principalSqrt_sq]
        have ha_eq : (agoSeq a₁ y₁ (k + 1)).1 =
            ((agoSeq a₁ y₁ k).1 + (agoSeq a₁ y₁ k).2) / 2 := by rw [agoSeq_succ]; rfl
        refine hstep_agree (agoSeq a₁ y₁ k).1 (agoSeq a₁ y₁ k).2 hvk ?_
        rw [← ha_eq]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · rw [← h]; exact hpos_c.ne'
        · have : principalSqrt ((agoSeq a₁ y₁ k).1 * (agoSeq a₁ y₁ k).2) =
              -(agoSeq a₁ y₁ (k + 1)).2 := by rw [h, neg_neg]
          rw [this, map_neg, mul_neg, neg_re]; linarith
    have hfg_good : IsGoodAGMSeq a b (fungrimSeq a b) := by
      refine ⟨fungrimSeq_isAGMSeq a b, 2, by omega, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
      rw [hfg_tail k]
      exact agoSeq_isRightChoice hv_ay (by omega)
    obtain ⟨_, Lf, hLf0, hLf⟩ := good_agm_converges hv hfg_good
    have hfg_eq : fungrimAgo a b = Lf := hLf.1.limUnder_eq
    rw [← hfg_eq] at hLf0 hLf
    -- Relate agoSeq a₁ y₁ k to conj (agoSeq (conj a) (conj b) (1 + k))!
    have hvc : IsValidPair (conj a) (conj b) :=
      ⟨star_ne_zero.mpr hv.1, star_ne_zero.mpr hv.2.1,
       fun h => hv.2.2.1 ((starRingEnd ℂ).injective h),
       fun h => hv.2.2.2 ((starRingEnd ℂ).injective (by simpa using h))⟩
    have hc1 : agoSeq (conj a) (conj b) 1 = (conj a₁, conj y₁) := by
      have ha_c : (conj a + conj b) / 2 = conj a₁ := by
        dsimp [a₁]; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, map_div₀, map_add, conj_ofReal]
      refine Prod.ext ha_c ?_
      change optimalSqrt ((conj a + conj b) / 2) (conj a * conj b) = conj y₁; symm
      have hca₁0 : conj a₁ ≠ 0 := star_ne_zero.mpr ha₁0
      apply optimalSqrt_unique (ha_c ▸ hca₁0)
        (mul_ne_zero (show conj a ≠ 0 from star_ne_zero.mpr hv.1)
          (show conj b ≠ 0 from star_ne_zero.mpr hv.2.1))
        (by rw [← map_pow, principalSqrt_sq, map_mul])
      rw [ha_c, isRightChoice_iff_div hca₁0, ← map_div₀]
      exact Or.inr ⟨by rw [conj_re, hre0], by rw [conj_im]; linarith⟩
    have hconj_tail : ∀ k : ℕ, fungrimSeq a b (1 + k) =
        (conj (agoSeq (conj a) (conj b) (1 + k)).1,
         conj (agoSeq (conj a) (conj b) (1 + k)).2) := by
      intro k
      rw [hfg_tail k]
      induction k with
      | zero =>
        change agoSeq a₁ y₁ 0 = (conj (agoSeq (conj a) (conj b) 1).1,
          conj (agoSeq (conj a) (conj b) 1).2)
        rw [hc1]; simp only [conj_conj]; rfl
      | succ k ih =>
        have hvk := isAGMSeq_isValidPair hvc (agoSeq_isAGMSeq (conj a) (conj b)) (1 + k)
        have hvk1 := isAGMSeq_isValidPair hvc (agoSeq_isAGMSeq (conj a) (conj b)) (1 + k + 1)
        have hpos_r := (agoRatio_step hvc (k := 1 + k) (by omega)).2.2.2.1
        have ha_eq : (agoSeq a₁ y₁ (k + 1)).1 =
            conj (agoSeq (conj a) (conj b) (1 + (k + 1))).1 := by
          rw [agoSeq_succ, ih, show 1 + (k + 1) = 1 + k + 1 by omega, agoSeq_succ]
          dsimp only [agoStep]
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, map_div₀, map_add, conj_ofReal]
        refine Prod.ext ha_eq ?_
        rw [agoSeq_succ, ih, show 1 + (k + 1) = 1 + k + 1 by omega]
        dsimp only [agoStep]; symm
        have ha_c : (conj (agoSeq (conj a) (conj b) (1 + k)).1 +
            conj (agoSeq (conj a) (conj b) (1 + k)).2) / 2 =
            conj (agoSeq (conj a) (conj b) (1 + k + 1)).1 := by
          rw [agoSeq_succ]; dsimp only [agoStep]
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, map_div₀, map_add, conj_ofReal]
        have hck1 : conj (agoSeq (conj a) (conj b) (1 + k + 1)).1 ≠ 0 :=
          star_ne_zero.mpr hvk1.1
        apply optimalSqrt_unique (ha_c ▸ hck1)
          (mul_ne_zero (show conj (agoSeq (conj a) (conj b) (1 + k)).1 ≠ 0 from
              star_ne_zero.mpr hvk.1)
            (show conj (agoSeq (conj a) (conj b) (1 + k)).2 ≠ 0 from
              star_ne_zero.mpr hvk.2.1))
          (by rw [← map_pow, ((agoSeq_isAGMSeq (conj a) (conj b)).2 (1 + k)).2, map_mul])
        rw [ha_c, isRightChoice_iff_div hck1, ← map_div₀]
        exact Or.inl (by rw [conj_re]; exact hpos_r)
    have hfc_c : fungrimFirstCrossing a b = firstCrossing (conj a) (conj b) := by
      dsimp only [fungrimFirstCrossing, firstCrossing]
      congr 1; ext n
      constructor <;> rintro ⟨hn1, hle⟩ <;> refine ⟨hn1, ?_⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn1
        have hc := hconj_tail k
        rw [congrArg Prod.fst hc, congrArg Prod.snd hc, norm_conj, norm_conj] at hle; exact hle
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn1
        have hc := hconj_tail k
        rw [congrArg Prod.fst hc, congrArg Prod.snd hc, norm_conj, norm_conj]; exact hle
    -- Sign-history characterization for agp a b = fungrimAgo a b: since (fungrimSeq a b 1).2 = y₁
    -- = (agpSeq a b 1).2 ALREADY agrees, shift by 1 and apply good_limit_eq_ago_iff to (a₁, y₁)!
    have hagp_eq_iff : agp a b = fungrimAgo a b ↔
        ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (fungrimSeq a b n).2 := by
      have hagp1 : agpSeq a b 1 = (a₁, y₁) := rfl
      have hagp_shift : ∀ k : ℕ, agpSeq a b (1 + k) = agpSeq a₁ y₁ k := fun k => by
        dsimp [agpSeq]; rw [add_comm, Function.iterate_add_apply]; rfl
      have hagp_lim : agp a b = agp a₁ y₁ := by
        have ht : Tendsto (fun k => (agpSeq a₁ y₁ k).1) atTop (𝓝 (agp a b)) := by
          simp_rw [← hagp_shift]
          simpa only [add_comm 1] using
            (tendsto_add_atTop_iff_nat 1).mpr (agp_isGood_and_converges hv).2.2.1
        exact ht.limUnder_eq.symm
      have hfg_lim : fungrimAgo a b = ago a₁ y₁ := by
        have ht : Tendsto (fun k => (agoSeq a₁ y₁ k).1) atTop (𝓝 (fungrimAgo a b)) := by
          simp_rw [← hfg_tail]
          simpa only [add_comm 1] using (tendsto_add_atTop_iff_nat 1).mpr hLf.1
        exact ht.limUnder_eq.symm
      have hy1_p : inPrincipalHalfPlane y₁ :=
        principalSqrt_inPrincipalHalfPlane (mul_ne_zero hv.1 hv.2.1)
      rw [hagp_lim, hfg_lim, agp_eq_ago_iff_forall_step hv_ay]
      constructor
      · intro hall n hn
        rcases eq_or_lt_of_le hn with rfl | hgt
        · rw [congrArg Prod.snd hfg1]; exact hy1_p
        · rw [show n = 1 + (n - 1) by omega, hfg_tail]; exact hall (n - 1) (by omega)
      · intro hall k hk
        rw [← hfg_tail k]; exact hall (1 + k) (by omega)
    refine ⟨hLf0, hLf,
      fun hno => by rcases hneg_ratio with ⟨r, hr, hrb⟩; exact absurd hrb (hno r hr),
      ?_⟩
    rw [hagp_eq_iff]
    constructor
    · intro hall; exact ⟨hall 1 le_rfl, hall (fungrimFirstCrossing a b + 1) (by omega)⟩
    · rintro ⟨hb1, hbm⟩ n hn
      let mc := firstCrossing (conj a) (conj b)
      rw [hfc_c] at hbm
      have hzim_c : 0 < ((agoSeq (conj a) (conj b) 1).2 / (agoSeq (conj a) (conj b) 1).1).im := by
        rw [hc1, ← map_div₀, conj_im]; linarith
      obtain ⟨hext, hspan, hpos_c, _, _⟩ := phase_extrema_at_one_and_firstCrossing_succ hvc
      obtain ⟨_, hlt_c, _, _, _⟩ := hpos_c hzim_c
      let αc := -(agoSeq (conj a) (conj b) 1).1.arg
      let βc : ℕ → ℝ := fun j => -agoRelArgB (conj a) (conj b) j
      have hexp_fg : ∀ j : ℕ, 1 ≤ j →
          (inPrincipalHalfPlane (fungrimSeq a b j).2 ↔
            inPrincipalHalfPlane (exp (((αc + βc j : ℝ) : ℂ) * I))) := by
        intro j hj
        have hpol := (agoRelArg_identities hvc hj).2.2.2
        have hcj : (fungrimSeq a b j).2 = conj (agoSeq (conj a) (conj b) j).2 := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
          exact congrArg Prod.snd (hconj_tail d)
        have hnj : 0 < ‖(agoSeq (conj a) (conj b) j).2‖ :=
          norm_pos_iff.mpr
            (isAGMSeq_isValidPair hvc (agoSeq_isAGMSeq (conj a) (conj b)) j).2.1
        have heq_j : (fungrimSeq a b j).2 =
            (‖(agoSeq (conj a) (conj b) j).2‖ : ℂ) *
              exp (((αc + βc j : ℝ) : ℂ) * I) := by
          conv_lhs => rw [hcj, hpol]
          rw [map_mul, conj_ofReal, ← exp_conj]
          refine congrArg _ (congrArg exp ?_)
          simp only [αc, βc, map_mul, conj_ofReal, conj_I]; push_cast; ring
        rw [heq_j]; exact inPrincipalHalfPlane_ofReal_mul hnj
      have he1 := (hexp_fg 1 le_rfl).mp hb1
      have hem := (hexp_fg (mc + 1) (by omega)).mp hbm
      rw [hexp_fg n hn]
      have ⟨hlo, hhi⟩ := hext n hn
      have hmin_c : min (agoRelArgB (conj a) (conj b) 1)
          (agoRelArgB (conj a) (conj b) (firstCrossing (conj a) (conj b) + 1)) =
          agoRelArgB (conj a) (conj b) (mc + 1) := min_eq_right hlt_c.le
      have hmax_c : max (agoRelArgB (conj a) (conj b) 1)
          (agoRelArgB (conj a) (conj b) (firstCrossing (conj a) (conj b) + 1)) =
          agoRelArgB (conj a) (conj b) 1 := max_eq_left hlt_c.le
      rw [hmin_c] at hlo; rw [hmax_c] at hhi
      have hsp' : (αc + βc (mc + 1)) - (αc + βc 1) < Real.pi := by
        rw [abs_of_pos (by linarith)] at hspan
        dsimp [βc]; linarith [Real.pi_pos]
      exact short_arc_inPrincipalHalfPlane he1 hem hsp'
        ⟨by dsimp [βc]; linarith, by dsimp [βc]; linarith⟩

end Mathoverflow386363

end
