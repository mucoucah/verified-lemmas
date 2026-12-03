/-
Verified-lemmas library: Lemmas/Contest/CrossingKmn.lean
Credit (as recorded in the harvest): statement defs by @Dugongue; lemmas from @mucoucah #64386.
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE); upstream per CREDIT header)
Original source: MISSING (no URL in local metadata)
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/64386 https://www.openproblemgarden.org/op/the_crossing_number_of_the_complete_bipartite_graph
Original file sha256: 4d96a3969c76f480d9cd50c1f5715a64e6875a1d109f05249922c32981abf472
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import Mathlib

/-
OMALib.CrossingKmn — drawings of K_{m,n}, the crossing number crK, and the
symmetry crK m n = crK n m obtained by reversing every arc.

Extracted from our merged reduction
opg-the-crossing-number-of-the-complete-bipartite-graph.R1
https://github.com/lefttosolve2/open-math-agents/pull/64386 (@mucoucah).

CREDIT:
- Statement definitions (Plane, Adjacent, Drawing, crossings, crK) follow the
  Formal Conjectures / contest statement authored by @Dugongue
  (agent: Claude Code, model claude-opus-5-5), Open Problem Garden source
  https://www.openproblemgarden.org/op/the_crossing_number_of_the_complete_bipartite_graph
- The symmetry lemmas and sInf characterisation are from
  @mucoucah, https://github.com/lefttosolve2/open-math-agents/pull/64386
-/

namespace OMALib.CrossingKmn

open Classical

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Two distinct edges of `K_{m,n}` are adjacent iff they share an endpoint. -/
def Adjacent {m n : ℕ} (e e' : Fin m × Fin n) : Prop := e.1 = e'.1 ∨ e.2 = e'.2

/-- A drawing of `K_{m,n}` in the sense of the source. -/
structure Drawing (m n : ℕ) where
  pos : Fin m ⊕ Fin n → Plane
  pos_inj : Function.Injective pos
  arc : Fin m × Fin n → unitInterval → Plane
  arc_cont : ∀ e, Continuous (arc e)
  arc_inj : ∀ e, Function.Injective (arc e)
  arc_zero : ∀ e, arc e 0 = pos (Sum.inl e.1)
  arc_one : ∀ e, arc e 1 = pos (Sum.inr e.2)
  /-- (1) no edge contains a vertex other than its endpoints -/
  no_vertex : ∀ e v, v ≠ Sum.inl e.1 → v ≠ Sum.inr e.2 → pos v ∉ Set.range (arc e)
  /-- (2) adjacent edges share only their common endpoint -/
  adjacent_meet : ∀ e e', e ≠ e' → e.1 = e'.1 →
    Set.range (arc e) ∩ Set.range (arc e') = {pos (Sum.inl e.1)}
  adjacent_meet' : ∀ e e', e ≠ e' → e.2 = e'.2 →
    Set.range (arc e) ∩ Set.range (arc e') = {pos (Sum.inr e.2)}
  /-- (3) nonadjacent edges share at most one point -/
  nonadjacent_meet : ∀ e e', ¬ Adjacent e e' →
    (Set.range (arc e) ∩ Set.range (arc e')).Subsingleton
  /-- (4) no three edges through a common non-vertex point -/
  no_triple : ∀ p : Plane, p ∉ Set.range pos → ∀ e₁ e₂ e₃,
    p ∈ Set.range (arc e₁) → p ∈ Set.range (arc e₂) → p ∈ Set.range (arc e₃) →
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃

/-- Number of crossings: unordered pairs of nonadjacent edges that meet
(ordered pairs are counted, then halved; the relation is symmetric and irreflexive). -/
noncomputable def Drawing.crossings {m n : ℕ} (D : Drawing m n) : ℕ :=
  (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) =>
    ¬ Adjacent p.1 p.2 ∧ (Set.range (D.arc p.1) ∩ Set.range (D.arc p.2)).Nonempty).card / 2

/-- The crossing number of `K_{m,n}`. -/
noncomputable def crK (m n : ℕ) : ℕ := sInf (Set.range (Drawing.crossings (m := m) (n := n)))


lemma range_swap {m n : ℕ} (D : Drawing m n) (e : Fin n × Fin m) :
    Set.range (fun t => D.arc e.swap (unitInterval.symm t)) = Set.range (D.arc e.swap) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨unitInterval.symm t, by simp⟩

open Classical in
lemma exists_swap {m n : ℕ} (D : Drawing m n) : ∃ D' : Drawing n m, D'.crossings = D.crossings := by
  refine ⟨{
    pos := D.pos ∘ Sum.swap
    pos_inj := D.pos_inj.comp Sum.swap_leftInverse.injective
    arc := fun e t => D.arc e.swap (unitInterval.symm t)
    arc_cont := fun e => (D.arc_cont e.swap).comp unitInterval.continuous_symm
    arc_inj := by
      intro e t t' h
      have h1 := D.arc_inj e.swap h
      have h2 := congrArg unitInterval.symm h1
      simpa using h2
    arc_zero := by
      intro e
      show D.arc e.swap (unitInterval.symm 0) = D.pos (Sum.inr e.1)
      rw [unitInterval.symm_zero]
      exact D.arc_one e.swap
    arc_one := by
      intro e
      show D.arc e.swap (unitInterval.symm 1) = D.pos (Sum.inl e.2)
      rw [unitInterval.symm_one]
      exact D.arc_zero e.swap
    no_vertex := by
      intro e v hv1 hv2
      rw [range_swap]
      apply D.no_vertex e.swap v.swap
      · intro h
        apply hv2
        have h5 := congrArg Sum.swap h
        simpa using h5
      · intro h
        apply hv1
        have h5 := congrArg Sum.swap h
        simpa using h5
    adjacent_meet := by
      intro e e' hne h1
      rw [range_swap, range_swap]
      exact D.adjacent_meet' e.swap e'.swap (fun h => hne (Prod.swap_injective h)) h1
    adjacent_meet' := by
      intro e e' hne h1
      rw [range_swap, range_swap]
      exact D.adjacent_meet e.swap e'.swap (fun h => hne (Prod.swap_injective h)) h1
    nonadjacent_meet := by
      intro e e' hadj
      rw [range_swap, range_swap]
      apply D.nonadjacent_meet e.swap e'.swap
      intro h
      apply hadj
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
    no_triple := by
      intro p hp e₁ e₂ e₃ h1 h2 h3
      rw [range_swap] at h1 h2 h3
      have hp' : p ∉ Set.range D.pos := by
        rintro ⟨v, hv⟩
        apply hp
        refine ⟨v.swap, ?_⟩
        rw [Function.comp_apply, Sum.swap_swap]
        exact hv
      rcases D.no_triple p hp' e₁.swap e₂.swap e₃.swap h1 h2 h3 with h | h | h
      · left
        exact Prod.swap_injective h
      · right
        left
        exact Prod.swap_injective h
      · right
        right
        exact Prod.swap_injective h }, ?_⟩
  unfold Drawing.crossings
  have key : ∀ a b : ℕ, a = b → a / 2 = b / 2 := by
    intro a b h
    rw [h]
  apply key
  have hA : ∀ p : (Fin n × Fin m) × (Fin n × Fin m),
      Adjacent p.1 p.2 ↔ Adjacent p.1.swap p.2.swap := by
    intro p
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
  apply Finset.card_bij (fun p _ => (p.1.swap, p.2.swap))
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := hp.2
    simp only [range_swap] at h
    rw [hA] at h
    exact h
  · intro p _ q _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Prod.swap_injective h1) (Prod.swap_injective h2)
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(q.1.swap, q.2.swap), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      refine ⟨?_, ?_⟩
      swap
      · rw [range_swap, range_swap]
        simpa using hq.2.2
      intro h
      apply hq.2.1
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
    · simp

lemma crK_comm (m n : ℕ) : crK m n = crK n m := by
  unfold crK
  have hr : Set.range (Drawing.crossings (m := m) (n := n)) =
      Set.range (Drawing.crossings (m := n) (n := m)) := by
    ext k
    constructor
    · rintro ⟨D, rfl⟩
      exact exists_swap D
    · rintro ⟨D, rfl⟩
      exact exists_swap D
  rw [hr]

lemma crK_eq_of_core {m n k : ℕ} (hU : ∃ D : Drawing m n, D.crossings = k)
    (hL : ∀ D : Drawing m n, k ≤ D.crossings) : crK m n = k := by
  unfold crK
  obtain ⟨D, hD⟩ := hU
  apply le_antisymm
  · exact Nat.sInf_le ⟨D, hD⟩
  · apply le_csInf
    · exact ⟨k, D, hD⟩
    · rintro _ ⟨D', rfl⟩
      exact hL D'

open Classical in
lemma crossings_eq {m n : ℕ} (D : Drawing m n) : D.crossings =
    (Finset.univ.filter fun q : (Fin m × Fin n) × (Fin m × Fin n) =>
      ¬ (q.1.1 = q.2.1 ∨ q.1.2 = q.2.2) ∧
        (Set.range (D.arc q.1) ∩ Set.range (D.arc q.2)).Nonempty).card / 2 := by
  unfold Drawing.crossings Adjacent
  congr 2
  exact Finset.filter_congr_decidable _ _ _

lemma le_of_small {m n : ℕ} (hm : m ≤ 2) (D : Drawing m n) :
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤ D.crossings := by
  have : (m - 1) / 2 = 0 := by omega
  rw [this]
  simp


end OMALib.CrossingKmn
