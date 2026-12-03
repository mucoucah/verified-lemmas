/-
Verified-lemmas library: Lemmas/Contest/Mertens.lean
Credit (as recorded in the harvest): ours (mucoucah / Math Research)
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE))
Original source: MISSING (no URL in local metadata)
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Original file sha256: a4c3bf22bc7c4e0cb9bac7edf8356695900ed7a2292e66d36fd816516abd4308
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import Mathlib

/- OMALib.Mertens — Mertens' first and second theorems with explicit constants.
   First:  log n - (2 + log 2) ≤ ∑_{p ≤ n} log p / p ≤ log n + log 4   (n ≥ 1)
           (Legendre's formula for log n!, n log n - n ≤ log n! ≤ n log n, Chebyshev's θ n ≤ log 4 · n).
   Second: |∑_{p ≤ n} 1/p - log log n| ≤ 1 + |log log 2| + (3 + log 2)/log 2   (n ≥ 2)
           (discrete summation by parts from the first theorem; no integrals). -/

open Real Finset

namespace OMALib

/- `log n!` as a sum over the primes `≤ n` (Legendre). -/
lemma log_factorial_eq_sum_primesLE (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply Finset.sum_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    rw [Nat.mem_primesLE]
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨(hpp.dvd_factorial).mp (Nat.dvd_of_mem_primeFactors hp), hpp⟩
  · intro p _ hp
    rw [Finsupp.notMem_support_iff] at hp
    simp [hp]

/- `⌊n/p⌋ ≤ v_p(n!)`. -/
lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ (n.factorial).factorization p := by
  rw [Nat.factorization_factorial hp (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self p n))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 1 ∈ Finset.Ico 1 (n + 1) := by
      rw [Finset.mem_Ico]; omega
    have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
    simpa using this

/- Mertens' first theorem, upper bound, explicit constant `log 4`. -/
theorem mertens_first_upper_explicit (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log
    · exact_mod_cast Nat.factorial_pos n
    · exact_mod_cast Nat.factorial_le_pow n
  have h2 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p
      ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum_primesLE]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have h3 : ((n / p : ℕ) : ℝ) ≤ ((n.factorial).factorization p : ℝ) := by
      exact_mod_cast div_le_factorization_factorial hpp n
    have h4 : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by
      exact_mod_cast Nat.lt_div_mul_add hpp.pos
    have h5 : (n : ℝ) / p < ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp0]; linarith
    linarith
  have h6 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p
      = n * ∑ p ∈ Nat.primesLE n, Real.log p / p - ∑ p ∈ Nat.primesLE n, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have h7 : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have h8 : n * ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ n * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left h8 hn0

lemma mertens_log_succ_le (x : ℝ) (hx : 0 < x) : Real.log (x + 1) ≤ Real.log x + 1 / x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have h' : (x + 1) / x - 1 = 1 / x := by field_simp; ring
  linarith

lemma mertens_tail_step (x : ℝ) (hx : 1 < x) :
    Real.log x / (x * (x - 1)) + (Real.log (x + 1) + 1) / x ≤ (Real.log x + 1) / (x - 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have h1 : Real.log (x + 1) - Real.log x ≤ 1 / x := by
    have := mertens_log_succ_le x hx0; linarith
  have h2 : (x - 1) * (Real.log (x + 1) - Real.log x) ≤ (x - 1) * (1 / x) :=
    mul_le_mul_of_nonneg_left h1 hx1.le
  have h3 : (x - 1) * (1 / x) ≤ 1 := by
    rw [mul_one_div, div_le_one hx0]; linarith
  have key : (Real.log x + 1) / (x - 1) - Real.log x / (x * (x - 1))
      - (Real.log (x + 1) + 1) / x
      = (1 - (x - 1) * (Real.log (x + 1) - Real.log x)) / (x * (x - 1)) := by
    field_simp
    ring
  have h4 : 0 ≤ (1 - (x - 1) * (Real.log (x + 1) - Real.log x)) / (x * (x - 1)) := by
    apply div_nonneg
    · linarith
    · positivity
  linarith

/- `∑_{m=2}^{n+1} log m / (m (m-1)) ≤ log 2 + 1` (telescoping majorant). -/
lemma mertens_tail_bound (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 (n + 1), Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
      + (Real.log ((n : ℝ) + 2) + 1) / ((n : ℝ) + 1) ≤ Real.log 2 + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := mertens_tail_step ((k : ℝ) + 2) (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    have e0 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have e1 : (k : ℝ) + 2 - 1 = k + 1 := by ring
    have e2 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 2 + 1 := by push_cast; ring
    have e3 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [e0, e2, e3]
    rw [e1] at h ⊢
    linarith

/- Mertens' first theorem, lower bound, explicit constant `2 + log 2`. -/
theorem mertens_first_lower_explicit (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - (2 + Real.log 2) ≤ ∑ p ∈ Nat.primesLE n, Real.log p / p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : n * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn0.le n
    rw [div_le_iff₀ hf] at h
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h'
    linarith
  have h2 : Real.log (n.factorial : ℝ)
      ≤ ∑ p ∈ Nat.primesLE n, (n : ℝ) / ((p : ℝ) - 1) * Real.log p := by
    rw [log_factorial_eq_sum_primesLE]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have h3 : ((n.factorial).factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp n
    have h4 : ((n / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    rw [Nat.cast_sub hpp.one_le, Nat.cast_one] at h4
    linarith
  have h5 : ∑ p ∈ Nat.primesLE n, (n : ℝ) / ((p : ℝ) - 1) * Real.log p
      = n * ∑ p ∈ Nat.primesLE n, Real.log p / p
        + n * ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      linarith
    field_simp
    ring
  have h6 : ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ Real.log 2 + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hsub : Nat.primesLE (k + 1) ⊆ Finset.Icc 2 (k + 1) := by
      rw [Nat.primesLE_eq_filter_Icc_two]; exact Finset.filter_subset _ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun m : ℕ => Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) (fun m hm _ => by
        rw [Finset.mem_Icc] at hm
        have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
        apply div_nonneg (Real.log_nonneg (by linarith))
        apply mul_nonneg <;> linarith)
    have hb := mertens_tail_bound k
    have hpos : 0 ≤ (Real.log ((k : ℝ) + 2) + 1) / ((k : ℝ) + 1) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      apply div_nonneg
      · have := Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) + 2 by linarith)
        linarith
      · linarith
    linarith
  have h7 : n * (Real.log n - (2 + Real.log 2))
      ≤ n * ∑ p ∈ Nat.primesLE n, Real.log p / p := by
    have := mul_le_mul_of_nonneg_left h6 hn0.le
    nlinarith
  exact le_of_mul_le_mul_left h7 hn0

/- Mertens' first theorem with an explicit constant. -/
theorem mertens_first_explicit (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ Nat.primesLE n, Real.log p / p - Real.log n| ≤ 2 + Real.log 2 := by
  rw [abs_le]
  have h1 := mertens_first_upper_explicit n hn
  have h2 := mertens_first_lower_explicit n hn
  have h3 : Real.log 4 ≤ 2 + Real.log 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  constructor <;> linarith

theorem mertens_first_upper : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + C :=
  ⟨Real.log 4, fun n hn => mertens_first_upper_explicit n (by omega)⟩

theorem mertens_first_lower : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    Real.log n - C ≤ ∑ p ∈ Nat.primesLE n, Real.log p / p :=
  ⟨2 + Real.log 2, fun n hn => mertens_first_lower_explicit n (by omega)⟩

theorem mertens_first : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    |∑ p ∈ Nat.primesLE n, Real.log p / p - Real.log n| ≤ C :=
  ⟨2 + Real.log 2, fun n hn => mertens_first_explicit n (by omega)⟩

/- ===== Mertens' second theorem (discrete summation by parts from the first theorem) ===== -/

lemma primesLE_sum_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ Nat.primesLE (n + 1), f p
      = ∑ p ∈ Nat.primesLE n, f p + if (n + 1).Prime then f (n + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert (Nat.notMem_primesLE n)]; ring
  · simp

/- Summation by parts: `∑_{p ≤ n} 1/p = S(n)/log n + ∑_{2 ≤ m < n} S(m) (1/log m - 1/log (m+1))`
   where `S(m) = ∑_{p ≤ m} log p / p`. -/
lemma mertens_sum_by_parts (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p
      = (∑ p ∈ Nat.primesLE n, Real.log p / p) * (1 / Real.log (n : ℝ))
        + ∑ m ∈ Finset.Ico 2 n, (∑ p ∈ Nat.primesLE m, Real.log p / p)
            * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : Nat.primesLE 2 = {2} := by decide
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [h2]
    field_simp
  | succ n hn ih =>
    rw [primesLE_sum_succ, primesLE_sum_succ, Finset.sum_Ico_succ_top hn, ih]
    have hx : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hl : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := by
      have h1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
      exact (Real.log_pos h1).ne'
    split_ifs with hp
    · have e : (∑ p ∈ Nat.primesLE n, Real.log p / p
            + Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (1 / Real.log ((n + 1 : ℕ) : ℝ))
          = (∑ p ∈ Nat.primesLE n, Real.log p / p) * (1 / Real.log ((n + 1 : ℕ) : ℝ))
            + 1 / ((n + 1 : ℕ) : ℝ) := by
        field_simp
      rw [e]; ring
    · ring

lemma mertens_loglog_step (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ u + 1 / 2) :
    u * (1 / u - 1 / v) ≤ Real.log v - Real.log u
      ∧ Real.log v - Real.log u ≤ (u + 1 / 2) * (1 / u - 1 / v) := by
  have hv0 : 0 < v := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < v / u by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < v / u by positivity)
  rw [Real.log_div hv0.ne' hu.ne'] at h1 h2
  constructor
  · have e : u * (1 / u - 1 / v) = 1 - (v / u)⁻¹ := by field_simp
    linarith
  · have e : (u + 1 / 2) * (1 / u - 1 / v) - (v / u - 1)
        = (v - u) * (u + 1 / 2 - v) / (u * v) := by
      field_simp
    have h3 : 0 ≤ (v - u) * (u + 1 / 2 - v) / (u * v) := by
      apply div_nonneg
      · apply mul_nonneg <;> linarith
      · positivity
    linarith

lemma mertens_second_aux (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Finset.Ico 2 n, (∑ p ∈ Nat.primesLE m, Real.log p / p)
        * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))
      ≤ Real.log (Real.log n) - Real.log (Real.log 2)
        + (2 + Real.log 2) * (1 / Real.log 2 - 1 / Real.log n)
    ∧ Real.log (Real.log n) - Real.log (Real.log 2)
        - (2 + Real.log 2 + 1 / 2) * (1 / Real.log 2 - 1 / Real.log n)
      ≤ ∑ m ∈ Finset.Ico 2 n, (∑ p ∈ Nat.primesLE m, Real.log p / p)
        * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨ihU, ihL⟩ := ih
    rw [Finset.sum_Ico_succ_top hn]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hu : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have huv : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log (by linarith)
      rw [hcast]; linarith
    have hv : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 / 2 := by
      rw [hcast]
      have h1 := mertens_log_succ_le (n : ℝ) (by linarith)
      have h2 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      linarith
    obtain ⟨h_ii, h_iii⟩ := mertens_loglog_step _ _ hu huv hv
    have hw : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
      have := one_div_le_one_div_of_le hu huv
      linarith
    have hS := mertens_first_explicit n (by omega)
    rw [abs_le] at hS
    have hSw1 := mul_le_mul_of_nonneg_right
      (show ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + (2 + Real.log 2) by
        linarith [hS.2]) hw
    have hSw2 := mul_le_mul_of_nonneg_right
      (show Real.log n - (2 + Real.log 2) ≤ ∑ p ∈ Nat.primesLE n, Real.log p / p by
        linarith [hS.1]) hw
    constructor <;> linarith

/- Mertens' second theorem with an explicit constant. -/
theorem mertens_second_explicit (n : ℕ) (hn : 2 ≤ n) :
    |∑ p ∈ Nat.primesLE n, (1 : ℝ) / p - Real.log (Real.log n)|
      ≤ 1 + |Real.log (Real.log 2)| + (3 + Real.log 2) * (1 / Real.log 2) := by
  rw [mertens_sum_by_parts n hn]
  obtain ⟨hU, hL⟩ := mertens_second_aux n hn
  have hS := mertens_first_explicit n (by omega)
  rw [abs_le] at hS
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) = 1 := mul_one_div_cancel hu.ne'
  have e2 : Real.log 2 * (1 / Real.log 2) = 1 := mul_one_div_cancel hl2.ne'
  have ha : 0 < 1 / Real.log (n : ℝ) := by positivity
  have hb : 0 < 1 / Real.log 2 := by positivity
  have hSa1 := mul_le_mul_of_nonneg_right
    (show ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + (2 + Real.log 2) by
      linarith [hS.2]) ha.le
  have hSa2 := mul_le_mul_of_nonneg_right
    (show Real.log n - (2 + Real.log 2) ≤ ∑ p ∈ Nat.primesLE n, Real.log p / p by
      linarith [hS.1]) ha.le
  have h3 := neg_abs_le (Real.log (Real.log 2))
  have h4 := le_abs_self (Real.log (Real.log 2))
  rw [abs_le]
  constructor <;> linarith

/- Mertens' second theorem: `∑_{p ≤ n} 1/p = log log n + O(1)`. -/
theorem mertens_second : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    |∑ p ∈ Nat.primesLE n, (1 : ℝ) / p - Real.log (Real.log n)| ≤ C :=
  ⟨1 + |Real.log (Real.log 2)| + (3 + Real.log 2) * (1 / Real.log 2),
    fun n hn => mertens_second_explicit n (by omega)⟩

end OMALib
