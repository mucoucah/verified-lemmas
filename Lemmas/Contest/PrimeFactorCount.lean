/-
Verified-lemmas library: Lemmas/Contest/PrimeFactorCount.lean
Credit (as recorded in the harvest): ours (mucoucah / Math Research)
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE))
Original source: MISSING (no URL in local metadata)
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Original file sha256: c3c8e709f1315fddb75a558389454482b2b7b1e9be7f10ea077136adf5d9fc79
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import Mathlib

/- OMALib.PrimeFactorCount — omega(n) bounds (from accepted proof Erdos890…omega_limsup, PR #1138). -/

open Filter Finset Real
open scoped Nat.Prime ArithmeticFunction.omega

namespace OMALib

lemma omega_eq_card (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

/-- Splitting the prime factors of `n` at a real threshold `y > 1`. -/
lemma card_primeFactors_le (n : ℕ) (hn : n ≠ 0) (y : ℝ) (hy : 1 < y) :
    (n.primeFactors.card : ℝ) ≤ y + log n / log y := by
  classical
  have hylog : 0 < log y := Real.log_pos hy
  have hcard := Finset.card_filter_add_card_filter_not (s := n.primeFactors)
    (fun p : ℕ => (p : ℝ) ≤ y)
  have h1 : (((n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℕ) : ℝ) ≤ y := by
    have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y) ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      exact ⟨(Nat.prime_of_mem_primeFactors hp.1).one_le, Nat.le_floor hp.2⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    have h' : (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card ≤ ⌊y⌋₊ := by omega
    calc (((n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℕ) : ℝ)
        ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h'
      _ ≤ y := Nat.floor_le (by linarith)
  have h2 : (((n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℕ) : ℝ)
      ≤ log n / log y := by
    rw [le_div_iff₀ hylog]
    have hprod : ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), p ≤ n := by
      apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n)
    have hpow : y ^ (n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card ≤ (n : ℝ) := by
      calc y ^ (n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card
          = ∏ _p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), y := by simp
        _ ≤ ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), (p : ℝ) := by
            apply Finset.prod_le_prod
            · intro i _; linarith
            · intro i hi
              rw [Finset.mem_filter] at hi
              exact (not_le.mp hi.2).le
        _ = ((∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), p : ℕ) : ℝ) := by
            push_cast; rfl
        _ ≤ n := by exact_mod_cast hprod
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h
    exact h
  have hc : (n.primeFactors.card : ℝ)
      = (((n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℕ) : ℝ)
        + (((n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℕ) : ℝ) := by
    exact_mod_cast hcard.symm
  rw [hc]
  linarith

end OMALib
