/-
Verified-lemmas library: Lemmas/Contest/Sieve.lean
Credit (as recorded in the harvest): ours (mucoucah / Math Research)
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE))
Original source: MISSING (no URL in local metadata)
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Original file sha256: b6f6ff8b97b5dc25898875c29364a4a20ba120de98ef94a197964dc869ccdfb8
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import Mathlib

/- OMALib.Sieve — covering/sieve helpers (from accepted proof CramerConjecture…westzynthius, PR #1057). -/

namespace OMALib

/-- One prime per survivor: if there are at least as many moduli as survivors, every survivor
gets its own modulus. -/
lemma one_by_one (S : Finset ℕ) : ∀ T : Finset ℕ, S.card ≤ T.card →
    ∃ a : ℕ → ℕ, ∀ j ∈ S, ∃ p ∈ T, j % p = a p := by
  classical
  induction S using Finset.induction_on with
  | empty => intro T _; exact ⟨fun _ => 0, by simp⟩
  | insert j S' hj ih =>
    intro T hT
    rw [Finset.card_insert_of_notMem hj] at hT
    obtain ⟨p, hp⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := ih (T.erase p) (by rw [Finset.card_erase_of_mem hp]; omega)
    refine ⟨Function.update a p (j % p), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with h | hi'
    · subst h
      exact ⟨p, hp, by simp⟩
    · obtain ⟨p', hp', h'⟩ := ha i hi'
      refine ⟨p', Finset.mem_of_mem_erase hp', ?_⟩
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hp')]
      exact h'

/-- Greedy stage: each modulus removes at least its fair share of the survivors. -/
lemma greedy (S : Finset ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) :
    ∃ a : ℕ → ℕ, ((S.filter (fun j => ∀ p ∈ T, j % p ≠ a p)).card : ℝ) ≤
      Real.exp (-(∑ p ∈ T, (1:ℝ) / p)) * S.card := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert q T' hq ih =>
    obtain ⟨a, ha⟩ := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
    have hqpos : 0 < q := hT q (Finset.mem_insert_self q T')
    have hq0 : (0:ℝ) < q := by exact_mod_cast hqpos
    obtain ⟨r, hr, hfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)) (t := Finset.range q)
      (f := fun j => j % q)
      (b := ((S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)).card : ℝ) / q)
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hqpos))
      ⟨0, Finset.mem_range.mpr hqpos⟩
      (by rw [Finset.card_range, nsmul_eq_mul]; exact le_of_eq (by field_simp))
    refine ⟨Function.update a q r, ?_⟩
    obtain ⟨S1, hS1⟩ : ∃ S1, S1 = S.filter (fun j => ∀ p ∈ T', j % p ≠ a p) := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = S1.filter (fun j => j % q = r) := ⟨_, rfl⟩
    obtain ⟨S2, hS2⟩ : ∃ S2, S2 = S.filter
      (fun j => ∀ p ∈ insert q T', j % p ≠ Function.update a q r p) := ⟨_, rfl⟩
    rw [← hS1] at ha hfib
    have hfib' : (S1.card : ℝ) / q ≤ F.card := by rw [hF]; exact hfib
    rw [← hS2]
    have hsub : S2 ∪ F ⊆ S1 := by
      intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · rw [hS2] at h
        obtain ⟨hjS, hjP⟩ := Finset.mem_filter.mp h
        rw [hS1]
        refine Finset.mem_filter.mpr ⟨hjS, fun p hp => ?_⟩
        have h3 := hjP p (Finset.mem_insert_of_mem hp)
        have hne : p ≠ q := by rintro rfl; exact hq hp
        rwa [Function.update_of_ne hne] at h3
      · rw [hF] at h
        exact (Finset.mem_filter.mp h).1
    have hdisj : Disjoint S2 F := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      rw [hS2] at h1
      rw [hF] at h2
      have h3 := (Finset.mem_filter.mp h1).2 q (Finset.mem_insert_self q T')
      rw [Function.update_self] at h3
      exact h3 (Finset.mem_filter.mp h2).2
    have hcard : S2.card + F.card ≤ S1.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hcardR : (S2.card : ℝ) + F.card ≤ S1.card := by exact_mod_cast hcard
    have h1 : (S2.card : ℝ) ≤ (1 - 1 / q) * S1.card := by
      have e : (1 - 1 / (q:ℝ)) * S1.card = S1.card - S1.card / q := by ring
      rw [e]; linarith
    have h2 : (1 - 1 / (q:ℝ)) ≤ Real.exp (-(1 / (q:ℝ))) := Real.one_sub_le_exp_neg _
    rw [Finset.sum_insert hq, neg_add, Real.exp_add]
    calc (S2.card : ℝ) ≤ (1 - 1 / q) * S1.card := h1
      _ ≤ Real.exp (-(1 / (q:ℝ))) * S1.card :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ Real.exp (-(1 / (q:ℝ))) * (Real.exp (-(∑ p ∈ T', (1:ℝ) / p)) * S.card) :=
          mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
      _ = _ := by ring


lemma crt (n : ℕ) (b : ℕ → ℕ) : ∃ A : ℕ, primorial n ≤ A ∧ A < 2 * primorial n ∧
    ∀ p, p.Prime → p ≤ n → A ≡ b p [MOD p] := by
  classical
  have hs : ∀ p ∈ Nat.primesLE n, (id p : ℕ) ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have pp : Set.Pairwise (Nat.primesLE n : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE (Finset.mem_coe.mp hp))
      (Nat.prime_of_mem_primesLE (Finset.mem_coe.mp hq))).mpr hne
  obtain ⟨A0, hA0⟩ := Nat.chineseRemainderOfFinset b id (Nat.primesLE n) hs pp
  refine ⟨A0 % primorial n + primorial n, Nat.le_add_left _ _, ?_, ?_⟩
  · have := Nat.mod_lt A0 (primorial_pos n)
    omega
  · intro p hp hpn
    have hmem : p ∈ Nat.primesLE n := Nat.mem_primesLE.mpr ⟨hpn, hp⟩
    have hdvd : p ∣ primorial n := (Nat.Prime.dvd_primorial_iff hp).mpr hpn
    have h1 : A0 % primorial n ≡ A0 [MOD p] := (Nat.mod_modEq A0 (primorial n)).of_dvd hdvd
    have h2 : A0 % primorial n + primorial n ≡ A0 % primorial n [MOD p] := by
      have h3 : primorial n ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr hdvd
      simpa using Nat.ModEq.add_left (A0 % primorial n) h3
    exact h2.trans (h1.trans (hA0 p hmem))

end OMALib
