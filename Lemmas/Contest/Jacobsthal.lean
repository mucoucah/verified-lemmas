/-
Verified-lemmas library: Lemmas/Contest/Jacobsthal.lean
Credit (as recorded in the harvest): openai/math JacobsthalFinite.lean (Apache-2.0, @3344da5) and @mucoucah #64452.
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE); upstream per CREDIT header)
Original source: MISSING (no URL in local metadata)
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/64452 https://github.com/openai/math,
Original file sha256: 2bc726442a93bdc772a1365b36be76692e246aa12adc134f026b9a18764e8b61
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import Mathlib

/-
OMALib.Jacobsthal — offsets, unique prime hits in progressions, factorial Jacobsthal
bounds, and large-prime deletion for a survivor sieve.

Extracted from our merged reduction erdos-970.R1
https://github.com/lefttosolve2/open-math-agents/pull/64452 (@mucoucah).

CREDIT:
- openai/math (authors OpenAI, license Apache-2.0, https://github.com/openai/math,
  commit 3344da59991ed94f9ba711217b29c1d760badfa6),
  file lean/OAI/NumberTheory/Jacobsthal/Conclusions/JacobsthalFinite.lean
  (block exists_offset_one ... quadratic_of_eventually_quadratic, definitions inlined).
- The large-prime deletion and pullback lemmas (isJacobsthalBound_of_sieve, deleted_card_le)
  are our own proofs in that PR.
- @mucoucah, https://github.com/lefttosolve2/open-math-agents/pull/64452
-/

namespace OMALib.Jacobsthal

theorem exists_offset_one (M : ℕ) (hM : 0 < M) (a : ℤ) :
    ∃ r : ℕ, r < M ∧ (M : ℤ) ∣ a + r - 1 := by
  let z : ℤ := (1 - a) % M
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hz0 : 0 ≤ z := Int.emod_nonneg _ (ne_of_gt hMz)
  have hzM : z < M := Int.emod_lt_of_pos _ hMz
  refine ⟨z.toNat, ?_, ?_⟩
  · exact_mod_cast (show (z.toNat : ℤ) < M by simpa only [Int.toNat_of_nonneg hz0] using hzM)
  · refine ⟨-((1 - a) / M), ?_⟩
    rw [Int.toNat_of_nonneg hz0]
    dsimp [z]
    rw [Int.emod_def]
    ring

theorem prime_not_dvd_of_dvd_step {p M : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) {b : ℤ} (hb : (M : ℤ) ∣ b - 1) :
    ¬ (p : ℤ) ∣ b := by
  intro hpb
  have hd : (p : ℤ) ∣ b - 1 :=
    (Int.natCast_dvd_natCast.mpr hpM).trans hb
  have hone : (p : ℤ) ∣ 1 := by
    have := dvd_sub hpb hd
    simpa using this
  exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hone))

theorem progression_prime_hit_unique {k p M : ℕ} (hp : p.Prime)
    (hkp : k < p) (hpM : ¬ p ∣ M) (b : ℤ)
    {j l : ℕ} (hj : j ≤ k) (hl : l ≤ k)
    (hpj : (p : ℤ) ∣ b + M * j) (hpl : (p : ℤ) ∣ b + M * l) :
    j = l := by
  wlog hjl : j ≤ l generalizing j l
  · exact (this hl hj hpl hpj (by omega)).symm
  have hd : (p : ℤ) ∣ (M * (l - j) : ℕ) := by
    have hd' : (p : ℤ) ∣ (b + M * l) - (b + M * j) := dvd_sub hpl hpj
    have heq : ((M * (l - j) : ℕ) : ℤ) = (b + M * l) - (b + M * j) := by
      push_cast [Nat.cast_sub hjl]; ring
    rw [heq]
    exact hd'
  have hdiff : p ∣ l - j :=
    (hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp hd)).resolve_left hpM
  have hlt : l - j < p := lt_of_le_of_lt (Nat.sub_le l j) (lt_of_le_of_lt hl hkp)
  have hz := Nat.eq_zero_of_dvd_of_lt hdiff hlt
  omega

theorem exists_coprime_progression (k n : ℕ) (hn : 0 < n)
    (hcard : n.primeFactors.card ≤ k) (b : ℤ)
    (hb : ((k + 1).factorial : ℤ) ∣ b - 1) :
    ∃ j : ℕ, j ≤ k ∧ (b + (k + 1).factorial * j).natAbs.Coprime n := by
  classical
  by_contra hnone
  have hbad : ∀ j : ℕ, j ∈ Finset.range (k + 1) →
      ∃ p : ℕ, p ∈ n.primeFactors ∧
        (p : ℤ) ∣ b + (k + 1).factorial * j := by
    intro j hj
    have hnc : ¬ (b + (k + 1).factorial * j).natAbs.Coprime n := by
      intro hc
      exact hnone ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), hc⟩
    obtain ⟨p, hp, hpd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, ne_of_gt hn⟩,
      Int.natCast_dvd.mpr hpd⟩
  choose f hfmem hfdvd using hbad
  let F : ℕ → ℕ := fun j => if hj : j ∈ Finset.range (k + 1) then f j hj else 0
  have hFmem : ∀ j ∈ Finset.range (k + 1), F j ∈ n.primeFactors := by
    intro j hj
    simpa only [F, dif_pos hj] using hfmem j hj
  have hFdvd : ∀ j ∈ Finset.range (k + 1),
      (F j : ℤ) ∣ b + (k + 1).factorial * j := by
    intro j hj
    simpa only [F, dif_pos hj] using hfdvd j hj
  have hinj : Set.InjOn F (Finset.range (k + 1) : Set ℕ) := by
    intro j hj l hl heq
    have hp := (Nat.mem_primeFactors.mp (hFmem j hj)).1
    have hpj := hFdvd j hj
    have hpl := hFdvd l hl
    rw [← heq] at hpl
    have hpM : ¬ F j ∣ (k + 1).factorial := by
      intro hpM
      have hbase : (F j : ℤ) ∣ b := by
        have hmul : (F j : ℤ) ∣ (k + 1).factorial * j :=
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpM) _
        simpa using dvd_sub hpj hmul
      exact prime_not_dvd_of_dvd_step hp hpM hb hbase
    have hlarge : k < F j := by
      have := not_le.mp (fun hle => hpM (Nat.dvd_factorial hp.pos hle))
      omega
    exact progression_prime_hit_unique hp hlarge hpM b
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hpj hpl
  have hcount := Finset.card_le_card_of_injOn F hFmem hinj
  simp only [Finset.card_range] at hcount
  omega

theorem factorial_isJacobsthalBound (k : ℕ) :
    (∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ, ∃ i : ℕ, i < (k + 1) * (k + 1).factorial ∧ (a + i).natAbs.Coprime n) := by
  intro n hn hcard a
  obtain ⟨r, hr, hres⟩ := exists_offset_one (k + 1).factorial (Nat.factorial_pos _) a
  obtain ⟨j, hj, hcop⟩ := exists_coprime_progression k n hn hcard (a + r) hres
  refine ⟨r + (k + 1).factorial * j, ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_left (k + 1).factorial hj
    nlinarith
  · simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using hcop

theorem quadratic_of_eventually_quadratic
    (hlarge : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
      ∃ m : ℕ, (∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n) ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2) :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∃ m : ℕ, (∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n) ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2) := by
  obtain ⟨C, hC, K, hK⟩ := hlarge
  let D : ℝ := max C (((K + 1) * (K + 1).factorial : ℕ) : ℝ)
  have hCD : C ≤ D := le_max_left _ _
  have hD : 0 < D := lt_of_lt_of_le hC hCD
  refine ⟨D, hD, ?_⟩
  intro k hk
  by_cases hKk : K ≤ k
  · obtain ⟨m, hm, hbound⟩ := hK k hKk hk
    exact ⟨m, hm, hbound.trans (mul_le_mul_of_nonneg_right hCD (sq_nonneg _))⟩
  · refine ⟨(k + 1) * (k + 1).factorial, factorial_isJacobsthalBound k, ?_⟩
    have hsmall : k + 1 ≤ K + 1 := by omega
    have hfac : (k + 1) * (k + 1).factorial ≤ (K + 1) * (K + 1).factorial :=
      Nat.mul_le_mul hsmall (Nat.factorial_le hsmall)
    have hfacR : (((k + 1) * (k + 1).factorial : ℕ) : ℝ) ≤
        (((K + 1) * (K + 1).factorial : ℕ) : ℝ) := by exact_mod_cast hfac
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    calc
      (((k + 1) * (k + 1).factorial : ℕ) : ℝ) ≤
          (((K + 1) * (K + 1).factorial : ℕ) : ℝ) := hfacR
      _ ≤ D := le_max_right _ _
      _ ≤ D * (k : ℝ) ^ 2 := by nlinarith


/-- Large prime deletion (own proof), with the survivor set abstracted as surv. -/
theorem isJacobsthalBound_of_sieve (surv : ℕ → ℕ → (ℕ → ℤ) → Finset ℕ)
    (hsurv : ∀ Y z r i, i ∈ surv Y z r ↔
      i < Y ∧ ∀ p : ℕ, p.Prime → p ≤ z → ¬ (p : ℤ) ∣ (i : ℤ) - r p)
    (Y z k : ℕ) {S R : ℝ} (hR : 0 ≤ R)
    (hlower : ∀ r : ℕ → ℤ, S ≤ ((surv Y z r).card : ℝ))
    (hupper : ∀ (r : ℕ → ℤ) (q : ℕ), q.Prime → z < q →
      (((surv Y z r).filter (fun i : ℕ => (q : ℤ) ∣ (i : ℤ) - r q)).card : ℝ) ≤ R)
    (hbudget : (k : ℝ) * R < S) :
    ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ, ∃ i : ℕ, i < Y ∧ (a + i).natAbs.Coprime n := by
  intro n hn hcard a
  classical
  by_contra hnone
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℤ, ∀ p, r p = -a := ⟨fun _ => -a, fun _ => rfl⟩
  have hdvd : ∀ (p i : ℕ), (p : ℤ) ∣ a + i → (p : ℤ) ∣ (i : ℤ) - r p := by
    intro p i h
    have h2 : (i : ℤ) - r p = a + i := by rw [hr p]; ring
    rw [h2]; exact h
  have hcover : surv Y z r ⊆
      (n.primeFactors.filter (fun q => z < q)).biUnion
        (fun q => (surv Y z r).filter (fun i : ℕ => (q : ℤ) ∣ (i : ℤ) - r q)) := by
    intro i hi
    obtain ⟨hiY, hismall⟩ := (hsurv Y z r i).mp hi
    have hnc : ¬ (a + (i : ℤ)).natAbs.Coprime n := fun hc => hnone ⟨i, hiY, hc⟩
    obtain ⟨p, hp, hpd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpdi : (p : ℤ) ∣ (i : ℤ) - r p := hdvd p i (Int.natCast_dvd.mpr hpd)
    have hzp : z < p := by
      by_contra hle
      exact hismall p hp (not_lt.mp hle) hpdi
    refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, hzp⟩
    · exact Finset.mem_filter.mpr ⟨hi, hpdi⟩
  have hcard1 : ((surv Y z r).card : ℝ) ≤
      ∑ q ∈ n.primeFactors.filter (fun q => z < q),
        (((surv Y z r).filter (fun i : ℕ => (q : ℤ) ∣ (i : ℤ) - r q)).card : ℝ) := by
    have h := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast h
  have hsum : ∑ q ∈ n.primeFactors.filter (fun q => z < q),
        (((surv Y z r).filter (fun i : ℕ => (q : ℤ) ∣ (i : ℤ) - r q)).card : ℝ) ≤
      ∑ _q ∈ n.primeFactors.filter (fun q => z < q), R := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqn, hqz⟩ := Finset.mem_filter.mp hq
    exact hupper r q (Nat.mem_primeFactors.mp hqn).1 hqz
  have hcnt : ((n.primeFactors.filter (fun q => z < q)).card : ℝ) ≤ (k : ℝ) := by
    have h := (Finset.card_filter_le n.primeFactors (fun q => z < q)).trans hcard
    exact_mod_cast h
  have hfinal : ((surv Y z r).card : ℝ) ≤ (k : ℝ) * R := by
    calc ((surv Y z r).card : ℝ)
        ≤ ∑ _q ∈ n.primeFactors.filter (fun q => z < q), R := hcard1.trans hsum
      _ = ((n.primeFactors.filter (fun q => z < q)).card : ℝ) * R := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * R := mul_le_mul_of_nonneg_right hcnt hR
  have hl := hlower r
  linarith

/-- Pullback of the survivors deleted by a prime q > z to a shorter run (own proof). -/
theorem deleted_card_le (surv : ℕ → ℕ → (ℕ → ℤ) → Finset ℕ)
    (hsurv : ∀ Y z r i, i ∈ surv Y z r ↔
      i < Y ∧ ∀ p : ℕ, p.Prime → p ≤ z → ¬ (p : ℤ) ∣ (i : ℤ) - r p)
    (Y z : ℕ) (r : ℕ → ℤ) {q : ℕ} (hq : q.Prime) (hzq : z < q) :
    ∃ r2 : ℕ → ℤ, ((surv Y z r).filter (fun i : ℕ => (q : ℤ) ∣ (i : ℤ) - r q)).card ≤
      (surv (Y / (z + 1) + 1) z r2).card := by
  classical
  have mem_deleted : ∀ i, i ∈ (surv Y z r).filter (fun i : ℕ => (q : ℤ) ∣ (i : ℤ) - r q) ↔
      i ∈ surv Y z r ∧ (q : ℤ) ∣ (i : ℤ) - r q := fun i => Finset.mem_filter
  by_cases hne : ((surv Y z r).filter (fun i : ℕ => (q : ℤ) ∣ (i : ℤ) - r q)).Nonempty
  · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ id hne
    have hkey : ∀ i ∈ (surv Y z r).filter (fun i : ℕ => (q : ℤ) ∣ (i : ℤ) - r q),
        i = i0 + q * ((i - i0) / q) := by
      intro i hi
      obtain ⟨-, hiq⟩ := (mem_deleted i).mp hi
      obtain ⟨-, hi0q⟩ := (mem_deleted i0).mp hi0
      have hle : i0 ≤ i := hmin i hi
      have hdiv : q ∣ i - i0 := by
        have h1 : (q : ℤ) ∣ ((i : ℤ) - r q) - ((i0 : ℤ) - r q) := dvd_sub hiq hi0q
        have h2 : ((i : ℤ) - r q) - ((i0 : ℤ) - r q) = ((i - i0 : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle]; ring
        rw [h2] at h1
        exact Int.natCast_dvd_natCast.mp h1
      have h3 : q * ((i - i0) / q) = i - i0 := Nat.mul_div_cancel' hdiv
      rw [h3]
      omega
    have hmem : ∀ i ∈ (surv Y z r).filter (fun i : ℕ => (q : ℤ) ∣ (i : ℤ) - r q),
        (fun i => (i - i0) / q) i ∈
        surv (Y / (z + 1) + 1) z
          (fun p => Int.gcdA (q : ℤ) (p : ℤ) * (r p - (i0 : ℤ))) := by
      intro i hi
      obtain ⟨his, -⟩ := (mem_deleted i).mp hi
      obtain ⟨hiY, hismall⟩ := (hsurv _ _ _ _).mp his
      have hk := hkey i hi
      have h3 : (i - i0) / q ≤ Y / (z + 1) :=
        Nat.div_le_div (by omega) (by omega) (by omega)
      refine (hsurv _ _ _ _).mpr ⟨Nat.lt_succ_of_le h3, ?_⟩
      intro p hp hpz hpd
      apply hismall p hp hpz
      have hcop : Int.gcd (q : ℤ) (p : ℤ) = 1 := by
        have h : Nat.gcd q p = 1 := (Nat.coprime_primes hq hp).mpr (by omega)
        exact h
      have hbez := Int.gcd_eq_gcd_ab (q : ℤ) (p : ℤ)
      rw [hcop] at hbez
      push_cast at hbez
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (i - i0) / q = j := ⟨_, rfl⟩
      rw [hj] at hk
      have hi_eq : (i : ℤ) = (i0 : ℤ) + (q : ℤ) * (j : ℤ) := by exact_mod_cast hk
      obtain ⟨t, ht⟩ := hpd
      have ht2 : (j : ℤ) - Int.gcdA (q : ℤ) (p : ℤ) * (r p - (i0 : ℤ)) = (p : ℤ) * t := by
        rw [← hj]; exact ht
      refine ⟨(q : ℤ) * t - Int.gcdB (q : ℤ) (p : ℤ) * (r p - (i0 : ℤ)), ?_⟩
      rw [hi_eq]
      linear_combination (q : ℤ) * ht2 - (r p - (i0 : ℤ)) * hbez
    have hinj : Set.InjOn (fun i => (i - i0) / q)
        (((surv Y z r).filter (fun i : ℕ => (q : ℤ) ∣ (i : ℤ) - r q)) : Set ℕ) := by
      intro i hi i2 hi2 heq
      have h1 := hkey i (Finset.mem_coe.mp hi)
      have h2 := hkey i2 (Finset.mem_coe.mp hi2)
      have heq2 : (i - i0) / q = (i2 - i0) / q := heq
      rw [heq2] at h1
      exact h1.trans h2.symm
    exact ⟨_, Finset.card_le_card_of_injOn _ hmem hinj⟩
  · refine ⟨fun _ => 0, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

end OMALib.Jacobsthal
