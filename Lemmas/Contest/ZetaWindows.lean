/-
Verified-lemmas library: Lemmas/Contest/ZetaWindows.lean
Credit (as recorded in the harvest): @mucoucah #89652 (open PR).
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE); upstream per CREDIT header)
Original source: MISSING (no URL in local metadata)
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/89652
Original file sha256: c848d2486e2b703bd4634d616b8effe69bb384a2717556a815728b4f8f50f521
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import FormalConjectures.Paper.RiemannZetaZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-
OMALib.ZetaWindows — finiteness of the dyadic window of nontrivial zeta zeros,
clipped multiplicity counts, and a coarse density bound from a dyadic
Riemann–von Mangoldt formula with an O(log T) error.

Extracted from our open reduction riemannZeta.distinct_prop_lt.R3
https://github.com/lefttosolve2/open-math-agents/pull/89652 (@mucoucah).

CREDIT:
- @mucoucah, https://github.com/lefttosolve2/open-math-agents/pull/89652
- The coarse-density input is derived from the dyadic Riemann–von Mangoldt formula
  proved in proofs/riemannZeta.distinct_prop_lt.lean (port of Zeta23 / simple-zeros;
  see that file's provenance header).
-/

namespace OMALib.ZetaWindows

open ZetaZeros Filter Classical
open scoped BigOperators Topology

lemma finite_window {T : ℝ} (hT : 0 < T) :
    (nontrivialZeros riemannZeta T (2 * T)).Finite := by
  apply ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2 * T)).finite_riemannZeta_zeros).subset
  intro z hz
  obtain ⟨hz0, hr0, hr1, hi0, hi1⟩ := hz
  refine ⟨?_, hz0⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hr0, abs_of_pos (hT.trans hi0)] at h
  linarith

/-- Pointwise, the clipped cost is 3m - 2 + |m - 2|. At each marked
simple zero the absolute-value term cancels the unit simple-zero discount. -/
lemma clipped_counts {α : Type*} (Z : Finset α) (m : α → ℕ) (mark : α → Prop)
    [DecidablePred mark] (hm : ∀ z ∈ Z, mark z → m z = 1) :
    let W := ∑ z ∈ Z, (m z : ℝ)
    let Q := ∑ z ∈ Z, max (2 * (m z : ℝ)) (4 * m z - 4)
    2 * W ≤ Q ∧ 3 * W - 2 * Z.card + (Z.filter mark).card ≤ Q := by
  classical
  dsimp only
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => le_max_left _ _
  · have key := Finset.sum_le_sum (s := Z) (f := fun z => 3 * (m z : ℝ) - 2 +
        (if mark z then (1 : ℝ) else 0))
        (g := fun z => max (2 * (m z : ℝ)) (4 * m z - 4)) (by
          intro z hz
          by_cases h : mark z
          · norm_num [h, hm z hz h]
          · simp only [h, if_false, add_zero]
            linarith [le_max_left (2 * (m z : ℝ)) (4 * m z - 4),
              le_max_right (2 * (m z : ℝ)) (4 * m z - 4)])
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, mul_comm (↑Z.card : ℝ) 2] using key

lemma inv_constant_bound : montgomeryTaylorConst⁻¹ ≤ (3 : ℝ) / 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have ht := Real.lt_tan (show 0 < 1 / Real.sqrt 2 by positivity)
    (show 1 / Real.sqrt 2 < Real.pi / 2 by
      have : 1 / Real.sqrt 2 < 1 := (div_lt_one hs).2 hs1
      linarith [Real.pi_gt_three])
  have hp : 0 < Real.tan (1 / Real.sqrt 2) := lt_trans (by positivity) ht
  unfold montgomeryTaylorConst
  rw [inv_div]
  apply (div_le_iff₀ (mul_pos hs hp)).2
  have hmul := (div_lt_iff₀ hs).mp ht
  field_simp
  nlinarith [show Real.sqrt 2 ≤ 2 * Real.tan (1 / Real.sqrt 2) by
    nlinarith [mul_lt_mul_of_pos_right hmul hs,
      mul_eq_zero_of_left (sub_eq_zero.mpr hs2) (Real.tan (1 / Real.sqrt 2))]]


/-- The fine Riemann–von Mangoldt estimate implies the coarse dyadic density bound used below. -/
lemma coarse_density
    (h : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(N riemannZeta T (2 * T) : ℝ) - T / (2 * Real.pi) *
        (Real.log (T / (2 * Real.pi)) + 2 * Real.log 2 - 1)| ≤ C * Real.log T) :
    ∀ B : ℝ, ∀ᶠ T : ℝ in atTop, B ≤ N riemannZeta T (2 * T) ∧
      T * (Real.log T / (2 * Real.pi)) ≤ 3 / 2 * N riemannZeta T (2 * T) := by
  obtain ⟨C, T₀, hC⟩ := h
  intro B
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 42),
    eventually_ge_atTop (50 * (|C| + |B| + 1))] with T h0 h1 h2
  have hT : 0 < T := lt_of_lt_of_le (Real.exp_pos _) h1
  have hL : 42 ≤ Real.log T := by
    rw [← Real.log_exp 42]; exact Real.log_le_log (Real.exp_pos _) h1
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlog2pi : Real.log (2 * Real.pi) ≤ 6 := by
    have := Real.log_le_sub_one_of_pos h2pi; linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdiv : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
    Real.log_div hT.ne' h2pi.ne'
  set L := Real.log T with hLdef
  set P := T / (2 * Real.pi) with hPdef
  set W : ℝ := (N riemannZeta T (2 * T) : ℝ) with hW
  have hP0 : 0 < P := div_pos hT h2pi
  have hP7 : 7 * P ≥ T := by
    rw [hPdef, ge_iff_le, mul_div_assoc', le_div_iff₀ h2pi]; nlinarith
  have hab := (abs_le.mp (hC T h0)).1
  have hM : P * (L - 7) ≤ P * (Real.log (T / (2 * Real.pi)) + 2 * Real.log 2 - 1) :=
    mul_le_mul_of_nonneg_left (by rw [hdiv]; linarith) hP0.le
  have hCL : C * L ≤ |C| * L := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have hPC : 6 * |C| ≤ P := by nlinarith [abs_nonneg B]
  have hPB : |B| ≤ P := by nlinarith [abs_nonneg C]
  have k1 : 6 * |C| * L ≤ P * L := mul_le_mul_of_nonneg_right hPC (by linarith)
  have k2 : P * 42 ≤ P * L := mul_le_mul_of_nonneg_left hL hP0.le
  have hmain : P * L ≤ 3 / 2 * W := by nlinarith
  have hTL : T * (L / (2 * Real.pi)) = P * L := by rw [hPdef]; ring
  refine ⟨?_, by rw [hTL]; exact hmain⟩
  have := le_abs_self B
  nlinarith

end OMALib.ZetaWindows
