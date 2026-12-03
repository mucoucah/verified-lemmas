/-
Verified-lemmas library: Lemmas/Contest/BochnerIndex.lean
Credit (as recorded in the harvest): @mucoucah #66219.
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE); upstream per CREDIT header)
Original source: MISSING (no URL in local metadata)
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/66219
Original file sha256: d57e688f48c9fc6857f2f693978a9450332decb805b82f023022b91993e25a58
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import Mathlib

/-
OMALib.BochnerIndex — elementary bounds on the unclipped Bochner–Riesz critical
index n |1/p − 1/2| − 1/2.

Extracted from our merged reduction wp-bochner-riesz-conjecture.R1
https://github.com/lefttosolve2/open-math-agents/pull/66219 (@mucoucah).

CREDIT: @mucoucah, https://github.com/lefttosolve2/open-math-agents/pull/66219
-/

namespace OMALib.BochnerIndex

lemma abs_inv_sub_half_le {p : ℝ} (hp : 1 < p) : |1 / p - 1 / 2| ≤ 1 / 2 := by
  have h0 : 0 < 1 / p := by positivity
  have h1 : 1 / p < 1 := by
    rw [div_lt_one (by linarith)]
    exact hp
  rw [abs_le]
  constructor <;> linarith

lemma critical_index_one {p : ℝ} (hp : 1 < p) :
    max (((1 : ℕ) : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 = 0 := by
  have h := abs_inv_sub_half_le hp
  apply max_eq_right
  rw [Nat.cast_one, one_mul]
  linarith

lemma le_unclipped_of_not_lt {n : ℕ} {p δ : ℝ} (hδ : 0 < δ)
    (h : ¬ max ((n : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 < δ) :
    δ ≤ (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 := by
  rw [not_lt] at h
  rcases le_max_iff.mp h with h | h
  · exact h
  · linarith

lemma two_le_of_le_unclipped {n : ℕ} (hn : 1 ≤ n) {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ)
    (h : δ ≤ (n : ℝ) * |1 / p - 1 / 2| - 1 / 2) : 2 ≤ n := by
  by_contra hn2
  have h1 : n = 1 := by omega
  subst h1
  have habs := abs_inv_sub_half_le hp
  rw [Nat.cast_one, one_mul] at h
  linarith

end OMALib.BochnerIndex
