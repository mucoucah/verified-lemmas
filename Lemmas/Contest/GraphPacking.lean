/-
Verified-lemmas library: Lemmas/Contest/GraphPacking.lean
Credit (as recorded in the harvest): ours (mucoucah / Math Research)
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE))
Original source: MISSING (no URL in local metadata)
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Original file sha256: 0f27141ed5c8a7a232db8d7759e95ca3843ce5b3497e183f0cef97bb90e5ad1f
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import Mathlib

/- OMALib.GraphPacking — Sauer–Spencer packing theorem (fully proved).
Extracted from run BollobasEldridgeCatlin…maxDegree_le_two-E-1739 (all parts below compiled there).
`PacksL G₁ G₂` is definitionally `BollobasEldridgeCatlinConjecture.Packs G₁ G₂`, so `exact OMALib.sauer_spencer …` works. -/

open SimpleGraph

namespace OMALib

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Two graphs on the same vertex set pack if some permutation makes their edge sets disjoint. -/
def PacksL (G₁ G₂ : SimpleGraph V) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ u v, G₁.Adj u v → ¬ G₂.Adj (σ u) (σ v)

/-- The set of conflicting ordered pairs of a placement. -/
def conf (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : Equiv.Perm V) : Finset (V × V) :=
  Finset.univ.filter (fun p => G₁.Adj p.1 p.2 ∧ G₂.Adj (σ p.1) (σ p.2))

lemma mem_conf (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : Equiv.Perm V) (x y : V) :
    (x, y) ∈ conf G₁ G₂ σ ↔ G₁.Adj x y ∧ G₂.Adj (σ x) (σ y) := by
  simp only [conf, Finset.mem_filter, Finset.mem_univ, true_and]

lemma step (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : 2 * G₁.maxDegree * G₂.maxDegree < Fintype.card V)
    (σ : Equiv.Perm V) (u v : V) (h1 : G₁.Adj u v) (h2 : G₂.Adj (σ u) (σ v)) :
    ∃ τ : Equiv.Perm V, (conf G₁ G₂ τ).card < (conf G₁ G₂ σ).card := by
  classical
  set B₁ : Finset V := (G₁.neighborFinset u).biUnion
    (fun u' => (G₂.neighborFinset (σ u')).image σ.symm) with hB₁
  set B₂ : Finset V := (G₂.neighborFinset (σ u)).biUnion
    (fun a => G₁.neighborFinset (σ.symm a)) with hB₂
  have hc1 : B₁.card ≤ G₁.maxDegree * G₂.maxDegree := by
    calc B₁.card ≤ ∑ u' ∈ G₁.neighborFinset u,
          ((G₂.neighborFinset (σ u')).image σ.symm).card := Finset.card_biUnion_le
      _ ≤ ∑ u' ∈ G₁.neighborFinset u, G₂.maxDegree := by
          apply Finset.sum_le_sum
          intro x _
          calc ((G₂.neighborFinset (σ x)).image σ.symm).card
              ≤ (G₂.neighborFinset (σ x)).card := Finset.card_image_le
            _ = G₂.degree (σ x) := G₂.card_neighborFinset_eq_degree _
            _ ≤ G₂.maxDegree := G₂.degree_le_maxDegree _
      _ = (G₁.neighborFinset u).card * G₂.maxDegree := by simp
      _ ≤ G₁.maxDegree * G₂.maxDegree := by
          apply Nat.mul_le_mul_right
          rw [G₁.card_neighborFinset_eq_degree]
          exact G₁.degree_le_maxDegree u
  have hc2 : B₂.card ≤ G₁.maxDegree * G₂.maxDegree := by
    calc B₂.card ≤ ∑ a ∈ G₂.neighborFinset (σ u),
          (G₁.neighborFinset (σ.symm a)).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ G₂.neighborFinset (σ u), G₁.maxDegree := by
          apply Finset.sum_le_sum
          intro x _
          rw [G₁.card_neighborFinset_eq_degree]
          exact G₁.degree_le_maxDegree _
      _ = (G₂.neighborFinset (σ u)).card * G₁.maxDegree := by simp
      _ ≤ G₂.maxDegree * G₁.maxDegree := by
          apply Nat.mul_le_mul_right
          rw [G₂.card_neighborFinset_eq_degree]
          exact G₂.degree_le_maxDegree _
      _ = G₁.maxDegree * G₂.maxDegree := Nat.mul_comm _ _
  have hu1 : u ∈ B₁ := by
    simp only [hB₁, Finset.mem_biUnion, Finset.mem_image, mem_neighborFinset]
    exact ⟨v, h1, σ u, h2.symm, by simp⟩
  have hu2 : u ∈ B₂ := by
    simp only [hB₂, Finset.mem_biUnion, mem_neighborFinset]
    exact ⟨σ v, h2, by simpa using h1.symm⟩
  have hcard : (insert v (B₁ ∪ B₂)).card < Fintype.card V := by
    have h3 : (B₁ ∪ B₂).card + (B₁ ∩ B₂).card = B₁.card + B₂.card :=
      Finset.card_union_add_card_inter _ _
    have h4 : 0 < (B₁ ∩ B₂).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu1, hu2⟩⟩
    have h5 : (insert v (B₁ ∪ B₂)).card ≤ (B₁ ∪ B₂).card + 1 := Finset.card_insert_le _ _
    have h6 : 2 * G₁.maxDegree * G₂.maxDegree
        = G₁.maxDegree * G₂.maxDegree + G₁.maxDegree * G₂.maxDegree := by ring
    omega
  obtain ⟨w, hw⟩ : ∃ w, w ∉ insert v (B₁ ∪ B₂) := by
    by_contra hcon
    have hcon : ∀ w, w ∈ insert v (B₁ ∪ B₂) := fun w => by
      by_contra hw
      exact hcon ⟨w, hw⟩
    have hall : insert v (B₁ ∪ B₂) = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
    rw [hall, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hw
  obtain ⟨hwv, hw1, hw2⟩ := hw
  have hwu : w ≠ u := fun e => hw1 (e ▸ hu1)
  have hw1' : ∀ y, G₁.Adj u y → ¬ G₂.Adj (σ y) (σ w) := by
    intro y hy hadj
    apply hw1
    simp only [hB₁, Finset.mem_biUnion, Finset.mem_image, mem_neighborFinset]
    exact ⟨y, hy, σ w, hadj, by simp⟩
  have hw2' : ∀ y, G₁.Adj w y → ¬ G₂.Adj (σ u) (σ y) := by
    intro y hy hadj
    apply hw2
    simp only [hB₂, Finset.mem_biUnion, mem_neighborFinset]
    exact ⟨σ y, hadj, by simpa using hy.symm⟩
  have hvu : v ≠ u := fun e => h1.ne e.symm
  have hvw : v ≠ w := fun e => hwv e.symm
  refine ⟨(Equiv.swap u w).trans σ, ?_⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(u, v), (mem_conf G₁ G₂ σ u v).2 ⟨h1, h2⟩, ?_⟩
    rw [mem_conf]
    rintro ⟨_, hadj⟩
    simp only [Equiv.trans_apply] at hadj
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hvu hvw] at hadj
    exact hw1' v h1 hadj.symm
  · intro p hp
    obtain ⟨x, y⟩ := p
    rw [mem_conf] at hp ⊢
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨hp1, ?_⟩
    simp only [Equiv.trans_apply] at hp2
    by_cases hxu : x = u
    · rw [hxu] at hp1 hp2 ⊢
      rw [Equiv.swap_apply_left] at hp2
      by_cases hyw : y = w
      · rw [hyw] at hp2 ⊢
        rw [Equiv.swap_apply_right] at hp2
        exact hp2.symm
      · have hyu : y ≠ u := fun e => hp1.ne e.symm
        rw [Equiv.swap_apply_of_ne_of_ne hyu hyw] at hp2
        exact absurd hp2.symm (hw1' y hp1)
    · by_cases hxw : x = w
      · rw [hxw] at hp1 hp2 ⊢
        rw [Equiv.swap_apply_right] at hp2
        by_cases hyu : y = u
        · rw [hyu] at hp2 ⊢
          rw [Equiv.swap_apply_left] at hp2
          exact hp2.symm
        · have hyw : y ≠ w := fun e => hp1.ne e.symm
          rw [Equiv.swap_apply_of_ne_of_ne hyu hyw] at hp2
          exact absurd hp2 (hw2' y hp1)
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxw] at hp2
        by_cases hyu : y = u
        · rw [hyu] at hp1 hp2
          rw [Equiv.swap_apply_left] at hp2
          exact absurd hp2 (hw1' x hp1.symm)
        · by_cases hyw : y = w
          · rw [hyw] at hp1 hp2
            rw [Equiv.swap_apply_right] at hp2
            exact absurd hp2.symm (hw2' x hp1.symm)
          · rw [Equiv.swap_apply_of_ne_of_ne hyu hyw] at hp2
            exact hp2

lemma sauer_spencer (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : 2 * G₁.maxDegree * G₂.maxDegree < Fintype.card V) : PacksL G₁ G₂ := by
  have key : ∀ n : ℕ, ∀ σ : Equiv.Perm V, (conf G₁ G₂ σ).card = n → PacksL G₁ G₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hσ
      by_cases hex : ∃ u v, G₁.Adj u v ∧ G₂.Adj (σ u) (σ v)
      · obtain ⟨u, v, h1, h2⟩ := hex
        obtain ⟨τ, hτ⟩ := step G₁ G₂ h σ u v h1 h2
        exact ih _ (hσ ▸ hτ) τ rfl
      · exact ⟨σ, fun u v huv h2 => hex ⟨u, v, huv, h2⟩⟩
  exact key _ 1 rfl


end OMALib
