/-
Verified-lemmas library: Lemmas/Contest/CompletedXi.lean
Credit (as recorded in the harvest): @mucoucah #93890 (open PR).
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE); upstream per CREDIT header)
Original source: MISSING (no URL in local metadata)
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/93890
Original file sha256: 7c0f62511a411c0d57cb4be84494fd0fb3b5724ac6eb3f1f6245ca3e31b23fdd
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import Mathlib

/-
OMALib.CompletedXi — comparison of ξ(s) = (1/2)(s(s-1)Λ₀(s)+1) with the completed
Riemann zeta function, and the consequence that a vanishing ξ-value on the critical
line (under RH) has real part 1/2.

Extracted from our open reduction
wp-find-the-value-of-the-de-bruijn-newman-constant.R1
https://github.com/lefttosolve2/open-math-agents/pull/93890 (@mucoucah).

CREDIT: @mucoucah, https://github.com/lefttosolve2/open-math-agents/pull/93890
-/

namespace OMALib.CompletedXi

theorem xi_eq_of_ne (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s + 1) =
      (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta s) := by
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have e1 : s * (s - 1) * (1 / s) = s - 1 := by
    calc s * (s - 1) * (1 / s) = (s - 1) * (s * (1 / s)) := by ring
      _ = (s - 1) * 1 := by rw [mul_one_div_cancel h0]
      _ = s - 1 := mul_one _
  have e2 : s * (s - 1) * (1 / (1 - s)) = -s := by
    calc s * (s - 1) * (1 / (1 - s)) = -s * ((1 - s) * (1 / (1 - s))) := by ring
      _ = -s * 1 := by rw [mul_one_div_cancel h1']
      _ = -s := mul_one _
  have e3 : s * (s - 1) * (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) =
      s * (s - 1) * completedRiemannZeta₀ s - s * (s - 1) * (1 / s)
        - s * (s - 1) * (1 / (1 - s)) := by ring
  rw [completedRiemannZeta_eq, e3, e1, e2]
  ring

theorem xi_zero_imp_Lambda_zero {s : ℂ}
    (h : (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s + 1) = 0) :
    s ≠ 0 ∧ s ≠ 1 ∧ completedRiemannZeta s = 0 := by
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num at h
  have h1 : s ≠ 1 := by
    rintro rfl
    norm_num at h
  refine ⟨h0, h1, ?_⟩
  rw [xi_eq_of_ne s h0 h1] at h
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2 : s * (s - 1) * completedRiemannZeta s = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · norm_num at h'
    · exact h'
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 h0
    · exact absurd h4 h1'
  · exact h3

theorem Lambda_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s ≠ 0 := by
  have h0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  rw [riemannZeta_def_of_ne_zero h0] at hz
  intro hc
  rw [hc, zero_div] at hz
  exact hz rfl

theorem re_eq_half_of_xi_eq_zero (hRH : RiemannHypothesis) {s : ℂ}
    (h : (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s + 1) = 0) :
    s.re = 1 / 2 := by
  obtain ⟨h0, h1, hL⟩ := xi_zero_imp_Lambda_zero h
  refine hRH s ?_ ?_ h1
  · rw [riemannZeta_def_of_ne_zero h0, hL, zero_div]
  · rintro ⟨n, hn⟩
    have hre : (1 - s) = ((2 * (n : ℝ) + 3 : ℝ) : ℂ) := by
      rw [hn]
      push_cast
      ring
    have h3 : completedRiemannZeta (1 - s) ≠ 0 := by
      apply Lambda_ne_zero_of_one_lt_re
      rw [hre, Complex.ofReal_re]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [completedRiemannZeta_one_sub] at h3
    exact h3 hL

theorem half_add_I_mul_re (z : ℂ) : (1 / 2 + Complex.I * z / 2).re = 1 / 2 - z.im / 2 := by
  have key : (1 / 2 + Complex.I * z / 2) =
      (((1 / 2 - z.im / 2 : ℝ)) : ℂ) + ((z.re / 2 : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    linear_combination ((z.im : ℂ) / 2) * Complex.I_sq
  rw [key, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

end OMALib.CompletedXi
