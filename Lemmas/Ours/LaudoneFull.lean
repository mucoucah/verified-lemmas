/-
Verified-lemmas library: Lemmas/Ours/LaudoneFull.lean
Original math authors: Statement: Robert Laudone (arXiv:2608.21351). Already proved informally by Umesh Shankar, arXiv:2608.30002v2, Corollary 4.2.
Lean formalization: Thiago Campos (ORCID 0009-0002-7393-953X); AI-assisted drafting. A formalization of a known informal proof, not a new result.
Licence: Apache-2.0 (Apache-2.0)
Original source: https://arxiv.org/abs/2608.21351 https://arxiv.org/abs/2608.30002v2
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: ledger row id for Laudone (local ledger; not yet public)
Original file sha256: 7e7d2469f375662afb77b58a585bdf0de72b7d47316eb2ce5c2875387302de60
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
/-
Closed Math problem 2608.21351-04 (source: Closed Math / Javiops/open-lemma @bd05c6f, Apache-2.0).
Problem due to Robert Laudone, "Pattern avoidance in canon permutations", arXiv:2608.21351,
final Conjecture (Section "Changing which parameter varies"):
  "For k ≥ 1, c_3^k(213,312) = 4 C_k where C_k is the k-th Catalan number."
Definitions (paper, Introduction):
 * S_n^k: permutations of the multiset {1^k,…,n^k} (k-regular words over [n]).
 * π contains σ = σ_1⋯σ_m if there are indices i_1 < ⋯ < i_m with π_{i_1}⋯π_{i_m} in the same
   relative order as σ; π avoids σ otherwise.
 * π ∈ S_n^k is a canon permutation if there is σ ∈ S_n such that for every j ∈ [k] the
   subsequence of π formed by the j-th copy of each entry (read from the left) is σ.
 * c_n^k(Λ) = number of canon permutations in S_n^k avoiding every pattern of Λ.
Letters are encoded as Fin 3 = {0,1,2} (letter i+1 ↦ i); patterns 213, 312 become [1,0,2], [2,0,1].
Statement written by us (Grok Bot executor); solver credit undecided (Thiago's decision).
-/
import Mathlib

namespace ClosedMath.Laudone

open scoped List

/-- `w` is k-regular over [n]: every letter occurs exactly k times. -/
def IsRegular (n k : ℕ) (w : List (Fin n)) : Prop := ∀ a : Fin n, w.count a = k

/-- The subsequence of `w` formed by the `j`-th copies (0-indexed `j`) of the letters. -/
def copySubseq {n : ℕ} (w : List (Fin n)) (j : ℕ) : List (Fin n) :=
  ((List.finRange w.length).filter fun i : Fin w.length => (w.take i).count (w.get i) = j).map w.get

/-- Canon permutation (Elizalde): some σ ∈ S_n is the j-th-copy subsequence for every j ∈ [k]. -/
def IsCanon (n k : ℕ) (w : List (Fin n)) : Prop :=
  IsRegular n k w ∧ ∃ σ : Equiv.Perm (Fin n), ∀ j < k, copySubseq w j = List.ofFn σ

/-- Classical containment of a pattern `τ` with distinct letters: some subsequence of `w`
of the same length is order-isomorphic to `τ`.
(`s ∈ w.sublists ↔ s <+ w` is `List.mem_sublists`; sublists = index sets i_1 < ⋯ < i_m.) -/
def Contains {n m : ℕ} (w : List (Fin n)) (τ : List (Fin m)) : Prop :=
  ∃ s ∈ w.sublists, ∃ h : s.length = τ.length,
    ∀ a b : Fin s.length, (s.get a < s.get b ↔ τ.get (a.cast h) < τ.get (b.cast h)) ∧
      (s.get a = s.get b ↔ τ.get (a.cast h) = τ.get (b.cast h))

instance (n k : ℕ) (w : List (Fin n)) : Decidable (IsRegular n k w) := by
  unfold IsRegular; infer_instance
instance (n k : ℕ) (w : List (Fin n)) : Decidable (IsCanon n k w) := by
  unfold IsCanon; infer_instance
instance {n m : ℕ} (w : List (Fin n)) (τ : List (Fin m)) : Decidable (Contains w τ) := by
  unfold Contains; infer_instance

def p213 : List (Fin 3) := [1, 0, 2]
def p312 : List (Fin 3) := [2, 0, 1]

/-- c_3^k(213, 312), counted over all words of length 3k. -/
def c3 (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (3 * k) → Fin 3)).filter fun f =>
    IsCanon 3 k (List.ofFn f) ∧ ¬ Contains (List.ofFn f) p213 ∧ ¬ Contains (List.ofFn f) p312).card

/-- Laudone's conjecture, arXiv:2608.21351 (Closed Math 2608.21351-04). -/
def Statement : Prop := ∀ k : ℕ, 1 ≤ k → c3 k = 4 * catalan k

/-! ### Sanity checks -/

lemma contains_iff_sublist {n m : ℕ} (w : List (Fin n)) (τ : List (Fin m)) :
    Contains w τ ↔ ∃ s : List (Fin n), s.Sublist w ∧ ∃ h : s.length = τ.length,
      ∀ a b : Fin s.length, (s.get a < s.get b ↔ τ.get (a.cast h) < τ.get (b.cast h)) ∧
        (s.get a = s.get b ↔ τ.get (a.cast h) = τ.get (b.cast h)) := by
  simp [Contains, List.mem_sublists]

/-- The paper's example 212312133 ∈ C_3^3 (letters shifted down by one) is canon, with σ = 213. -/
example : IsCanon 3 3 [1, 0, 1, 2, 0, 1, 0, 2, 2] :=
  ⟨by decide, Equiv.swap 0 1, by decide⟩

/-- The word 1 0 2 contains 213, while 0 1 0 does not. -/
example : Contains ([1, 0, 2] : List (Fin 3)) p213 ∧ ¬ Contains ([0, 1, 0] : List (Fin 3)) p213 := by
  decide

/-- A regular but non-canon word: first copies read 0 1 2, second copies read 1 0 2. -/
example : ¬ IsCanon 3 2 [0, 1, 1, 0, 2, 2] := by
  rintro ⟨-, σ, h⟩
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  rw [← h0] at h1
  exact absurd h1 (by decide)


/-! ## Proof skeleton (Grok Bot executor). Strategy (paper-free, elementary):
good canon words are exactly `build c p` for c : Fin 4 and a Dyck word p of semilength k. -/

open DyckStep in
/-- letter map for a Dyck step: `U ↦ a`, `D ↦ b`. -/
def stepTo (a b : Fin 3) : DyckStep → Fin 3
  | .U => a
  | .D => b

/-- The four families: zeros first (σ = 012 / 021) or zeros last (σ = 120 / 210). -/
def build (k : ℕ) (c : Fin 4) (p : DyckWord) : List (Fin 3) :=
  match c with
  | 0 => List.replicate k 0 ++ p.toList.map (stepTo 1 2)
  | 1 => List.replicate k 0 ++ p.toList.map (stepTo 2 1)
  | 2 => p.toList.map (stepTo 1 2) ++ List.replicate k 0
  | 3 => p.toList.map (stepTo 2 1) ++ List.replicate k 0

def Good (k : ℕ) (w : List (Fin 3)) : Prop :=
  IsCanon 3 k w ∧ ¬ Contains w p213 ∧ ¬ Contains w p312

/-! ### Helpers for `good_build` -/

/-- scan: elements `y` of `w` whose occurrence number (counting `pre` first) is `j`. -/
def csAux {α : Type} [DecidableEq α] : List α → List α → ℕ → List α
  | _, [], _ => []
  | pre, y :: w, j => (if pre.count y = j then [y] else []) ++ csAux (pre ++ [y]) w j

lemma cs_gen {α : Type} [DecidableEq α] (w : List α) :
    ∀ (pre : List α) (j : ℕ),
      ((List.finRange w.length).filter
        fun i : Fin w.length => (pre ++ w.take i).count (w.get i) = j).map w.get
        = csAux pre w j := by
  induction w with
  | nil => intro pre j; simp [csAux]
  | cons y w ih =>
    intro pre j
    have ih' := ih (pre ++ [y]) j
    erw [List.finRange_succ]
    simp only [csAux, ← ih']
    by_cases h0 : pre.count y = j
    · simp [h0, List.filter_map, Function.comp_def]
      first | rfl | simp [List.get_eq_getElem]
    · simp [h0, List.filter_map, Function.comp_def]
      first | rfl | simp [List.get_eq_getElem]

lemma copySubseq_eq {n : ℕ} (w : List (Fin n)) (j : ℕ) : copySubseq w j = csAux [] w j := by
  have := cs_gen w [] j
  simp only [List.nil_append] at this
  exact this

lemma csAux_append {α : Type} [DecidableEq α] (u v : List α) :
    ∀ (pre : List α) (j : ℕ), csAux pre (u ++ v) j = csAux pre u j ++ csAux (pre ++ u) v j := by
  induction u with
  | nil => intro pre j; simp [csAux]
  | cons y u ih => intro pre j; simp [csAux, ih]

lemma csAux_congr {α : Type} [DecidableEq α] (w : List α) :
    ∀ (pre pre' : List α) (j : ℕ), (∀ y ∈ w, pre.count y = pre'.count y) →
      csAux pre w j = csAux pre' w j := by
  induction w with
  | nil => intro pre pre' j _; simp [csAux]
  | cons y w ih =>
    intro pre pre' j h
    simp only [csAux]
    rw [h y (by simp)]
    rw [ih (pre ++ [y]) (pre' ++ [y]) j]
    intro z hz
    simp [List.count_append, h z (List.mem_cons_of_mem _ hz)]

lemma csAux_rep (m : ℕ) : ∀ (c j : ℕ),
    csAux (List.replicate c (0 : Fin 3)) (List.replicate m 0) j
      = if c ≤ j ∧ j < c + m then [0] else [] := by
  induction m with
  | zero =>
    intro c j
    have : ¬ (c ≤ j ∧ j < c + 0) := by omega
    simp [csAux, this]
  | succ m ih =>
    intro c j
    rw [List.replicate_succ]
    simp only [csAux]
    have e : List.replicate c (0 : Fin 3) ++ [0] = List.replicate (c + 1) 0 :=
      List.replicate_succ'.symm
    rw [e, ih (c + 1) j, List.count_replicate_self]
    split_ifs <;> first | rfl | (exfalso; omega)

lemma csAux_rep_zero (m j : ℕ) :
    csAux [] (List.replicate m (0 : Fin 3)) j = if j < m then [0] else [] := by
  have := csAux_rep m 0 j
  simpa using this

lemma count_UD (l : List DyckStep) : l.count DyckStep.U + l.count DyckStep.D = l.length := by
  induction l with
  | nil => simp
  | cons s t ih => cases s <;> simp <;> omega

lemma count_step (a b x : Fin 3) (hab : a ≠ b) (l : List DyckStep) :
    (l.map (stepTo a b)).count x
      = (if x = a then l.count DyckStep.U else 0) + (if x = b then l.count DyckStep.D else 0) := by
  induction l with
  | nil => simp
  | cons s t ih =>
    by_cases h1 : x = a
    · have h2 : x ≠ b := fun h => hab (h1.symm.trans h)
      subst h1
      cases s <;> simp [stepTo, List.count_cons, ih, h2, hab, Ne.symm h2, Ne.symm hab]
    · by_cases h2 : x = b
      · subst h2
        cases s <;> simp [stepTo, List.count_cons, ih, h1, hab, Ne.symm h1, Ne.symm hab]
      · cases s <;> simp [stepTo, List.count_cons, ih, h1, h2, Ne.symm h1, Ne.symm h2]

lemma cs_dyck (a b : Fin 3) (hab : a ≠ b) (l : List DyckStep) :
    ∀ (pre : List (Fin 3)) (j : ℕ),
      (∀ i, (l.take i).count DyckStep.D + pre.count b
          ≤ (l.take i).count DyckStep.U + pre.count a) →
      pre.count a + l.count DyckStep.U = pre.count b + l.count DyckStep.D →
      j < pre.count a + l.count DyckStep.U →
      csAux pre (l.map (stepTo a b)) j =
        if j < pre.count b then [] else if j < pre.count a then [b] else [a, b] := by
  induction l with
  | nil =>
    intro pre j _ htot hj
    simp only [List.count_nil, Nat.add_zero] at htot hj
    have hjb : j < pre.count b := by omega
    simp [csAux, hjb]
  | cons s t ih =>
    intro pre j hinv htot hj
    have h0 : pre.count b ≤ pre.count a := by simpa using hinv 0
    cases s with
    | U =>
      have eU : ∀ x : List DyckStep,
          (DyckStep.U :: x).count DyckStep.U = x.count DyckStep.U + 1 := by
        intro x; simp
      have eD : ∀ x : List DyckStep,
          (DyckStep.U :: x).count DyckStep.D = x.count DyckStep.D := by
        intro x; simp
      have e1 : (pre ++ [a]).count a = pre.count a + 1 := by simp
      have e2 : (pre ++ [a]).count b = pre.count b := by
        have : List.count b [a] = 0 := List.count_eq_zero.mpr (by simp [Ne.symm hab])
        rw [List.count_append, this, Nat.add_zero]
      have hinv' : ∀ i, (t.take i).count DyckStep.D + (pre ++ [a]).count b
          ≤ (t.take i).count DyckStep.U + (pre ++ [a]).count a := by
        intro i
        have := hinv (i + 1)
        have e : (DyckStep.U :: t).take (i + 1) = DyckStep.U :: t.take i := rfl
        rw [e, eU, eD] at this
        omega
      have htot' : (pre ++ [a]).count a + t.count DyckStep.U
          = (pre ++ [a]).count b + t.count DyckStep.D := by
        rw [eU, eD] at htot; omega
      have hj' : j < (pre ++ [a]).count a + t.count DyckStep.U := by
        rw [eU] at hj; omega
      have key := ih (pre ++ [a]) j hinv' htot' hj'
      simp only [List.map_cons, csAux, stepTo]
      rw [key, e1, e2]
      split_ifs <;> first | rfl | (exfalso; omega)
    | D =>
      have eU : ∀ x : List DyckStep,
          (DyckStep.D :: x).count DyckStep.U = x.count DyckStep.U := by
        intro x; simp
      have eD : ∀ x : List DyckStep,
          (DyckStep.D :: x).count DyckStep.D = x.count DyckStep.D + 1 := by
        intro x; simp
      have e1 : (pre ++ [b]).count b = pre.count b + 1 := by simp
      have e2 : (pre ++ [b]).count a = pre.count a := by
        have : List.count a [b] = 0 := List.count_eq_zero.mpr (by simp [hab])
        rw [List.count_append, this, Nat.add_zero]
      have h1 : pre.count b + 1 ≤ pre.count a := by
        have := hinv 1
        have e : (DyckStep.D :: t).take 1 = [DyckStep.D] := rfl
        rw [e] at this
        simp at this
        omega
      have hinv' : ∀ i, (t.take i).count DyckStep.D + (pre ++ [b]).count b
          ≤ (t.take i).count DyckStep.U + (pre ++ [b]).count a := by
        intro i
        have := hinv (i + 1)
        have e : (DyckStep.D :: t).take (i + 1) = DyckStep.D :: t.take i := rfl
        rw [e, eU, eD] at this
        omega
      have htot' : (pre ++ [b]).count a + t.count DyckStep.U
          = (pre ++ [b]).count b + t.count DyckStep.D := by
        rw [eU, eD] at htot; omega
      have hj' : j < (pre ++ [b]).count a + t.count DyckStep.U := by
        rw [eU] at hj; omega
      have key := ih (pre ++ [b]) j hinv' htot' hj'
      simp only [List.map_cons, csAux, stepTo]
      rw [key, e1, e2]
      split_ifs <;> first | rfl | (exfalso; omega)

lemma q_facts (k : ℕ) (a b : Fin 3) (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : DyckWord) (hp : p.semilength = k) :
    (∀ y ∈ p.toList.map (stepTo a b), y ≠ 0) ∧
    (∀ x : Fin 3, (p.toList.map (stepTo a b)).count x = if x = 0 then 0 else k) ∧
    (∀ j < k, csAux [] (p.toList.map (stepTo a b)) j = [a, b]) := by
  have hlen := count_UD p.toList
  have hUD := p.count_U_eq_count_D
  have h2 := DyckWord.two_mul_semilength_eq_length (p := p)
  have hU : p.toList.count DyckStep.U = k := by omega
  have hD : p.toList.count DyckStep.D = k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [List.mem_map] at hy
    obtain ⟨s, _, rfl⟩ := hy
    cases s <;> simp [stepTo, ha, hb]
  · intro x
    have hx3 : ∀ a' b' x' : Fin 3, a' ≠ b' → a' ≠ 0 → b' ≠ 0 → x' = 0 ∨ x' = a' ∨ x' = b' := by
      decide
    rw [count_step a b x hab]
    rcases hx3 a b x hab ha hb with h | h | h
    · subst h; simp [Ne.symm ha, Ne.symm hb]
    · subst h; simp [hab, Ne.symm hab, ha, hU, hD]
    · subst h; simp [hab, Ne.symm hab, hb, hU, hD]
  · intro j hj
    have := cs_dyck a b hab p.toList [] j
      (by intro i; simpa using p.count_D_le_count_U i)
      (by simpa using hUD)
      (by simp; omega)
    simpa using this

lemma dec3B : ∀ x y z : Fin 3, y < x → y < z → x ≠ z → y = 0 ∧ x ≠ 0 ∧ z ≠ 0 := by decide

lemma sub_A (u v : List (Fin 3)) (hu : ∀ a ∈ u, a = 0) (hv : ∀ a ∈ v, a ≠ 0) (x y z : Fin 3)
    (h : [x, y, z].Sublist (u ++ v)) (hy : y = 0) (hx : x ≠ 0) : False := by
  rw [List.sublist_append_iff] at h
  obtain ⟨l₁, l₂, heq, h1, h2⟩ := h
  cases l₁ with
  | nil =>
    rw [List.nil_append] at heq
    subst heq
    exact hv y (h2.subset (by simp)) hy
  | cons x' l₁' =>
    have hx' : x' ∈ u := h1.subset (by simp)
    have hxx : x = x' := by
      have := congrArg List.head? heq
      simpa using this
    exact hx (hxx ▸ hu x' hx')

lemma avoid_of (w : List (Fin 3))
    (h : ∀ x y z : Fin 3, [x, y, z].Sublist w → y < x → y < z → x ≠ z → False) :
    ¬ Contains w p213 ∧ ¬ Contains w p312 := by
  have key : ∀ τ : List (Fin 3), (τ = p213 ∨ τ = p312) → ¬ Contains w τ := by
    intro τ hτ hc
    obtain ⟨s, hs, hlen, hord⟩ := (contains_iff_sublist w τ).mp hc
    have hl : s.length = 3 := by
      rcases hτ with rfl | rfl <;> simpa [p213, p312] using hlen
    rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, s⟩⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · have h10 := (hord ⟨1, by simp⟩ ⟨0, by simp⟩).1
      have h12 := (hord ⟨1, by simp⟩ ⟨2, by simp⟩).1
      have h02 := (hord ⟨0, by simp⟩ ⟨2, by simp⟩).2
      rcases hτ with rfl | rfl <;> simp [p213, p312] at h10 h12 h02 <;>
        exact h x y z hs h10 h12 h02
    · simp at hl
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

lemma good_zero_first (k : ℕ) (a b : Fin 3) (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : DyckWord) (hp : p.semilength = k) (σ : Equiv.Perm (Fin 3))
    (hσ : List.ofFn σ = [0, a, b]) :
    Good k (List.replicate k 0 ++ p.toList.map (stepTo a b)) := by
  obtain ⟨hq0, hqcnt, hqcs⟩ := q_facts k a b hab ha hb p hp
  have hu : ∀ x ∈ List.replicate k (0 : Fin 3), x = 0 := fun x hx => (List.mem_replicate.mp hx).2
  have hh : ∀ x y z : Fin 3,
      [x, y, z].Sublist (List.replicate k 0 ++ p.toList.map (stepTo a b)) →
        y < x → y < z → x ≠ z → False := by
    intro x y z hs h1 h2 h3
    obtain ⟨hy, hx, hz⟩ := dec3B x y z h1 h2 h3
    exact sub_A _ _ hu hq0 x y z hs hy hx
  unfold Good IsCanon IsRegular
  refine ⟨⟨?_, σ, ?_⟩, (avoid_of _ hh).1, (avoid_of _ hh).2⟩
  · intro x
    rw [List.count_append, hqcnt x]
    by_cases hx : x = 0
    · simp [hx]
    · have : List.count x (List.replicate k (0 : Fin 3)) = 0 :=
        List.count_eq_zero.mpr (fun hm => hx (List.mem_replicate.mp hm).2)
      simp [hx, this]
  · intro j hj
    rw [copySubseq_eq, csAux_append, List.nil_append,
      csAux_congr _ (List.replicate k 0) [] j, csAux_rep_zero, hqcs j hj, hσ]
    · simp [hj]
    · intro y hy
      have hy0 := hq0 y hy
      simp [List.count_replicate, hy0, Ne.symm hy0]

lemma good_zero_last (k : ℕ) (a b : Fin 3) (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : DyckWord) (hp : p.semilength = k) (σ : Equiv.Perm (Fin 3))
    (hσ : List.ofFn σ = [a, b, 0]) :
    Good k (p.toList.map (stepTo a b) ++ List.replicate k 0) := by
  obtain ⟨hq0, hqcnt, hqcs⟩ := q_facts k a b hab ha hb p hp
  have hu : ∀ x ∈ (List.replicate k (0 : Fin 3)).reverse, x = 0 := by
    intro x hx
    rw [List.mem_reverse] at hx
    exact (List.mem_replicate.mp hx).2
  have hv : ∀ x ∈ (p.toList.map (stepTo a b)).reverse, x ≠ 0 := by
    intro x hx
    rw [List.mem_reverse] at hx
    exact hq0 x hx
  have hh : ∀ x y z : Fin 3,
      [x, y, z].Sublist (p.toList.map (stepTo a b) ++ List.replicate k 0) →
        y < x → y < z → x ≠ z → False := by
    intro x y z hs h1 h2 h3
    obtain ⟨hy, hx, hz⟩ := dec3B x y z h1 h2 h3
    have hs' : [z, y, x].Sublist
        ((List.replicate k (0 : Fin 3)).reverse ++ (p.toList.map (stepTo a b)).reverse) := by
      rw [← List.reverse_append]
      exact hs.reverse
    exact sub_A _ _ hu hv z y x hs' hy hz
  unfold Good IsCanon IsRegular
  refine ⟨⟨?_, σ, ?_⟩, (avoid_of _ hh).1, (avoid_of _ hh).2⟩
  · intro x
    rw [List.count_append, hqcnt x]
    by_cases hx : x = 0
    · simp [hx]
    · have : List.count x (List.replicate k (0 : Fin 3)) = 0 :=
        List.count_eq_zero.mpr (fun hm => hx (List.mem_replicate.mp hm).2)
      simp [hx, this]
  · intro j hj
    rw [copySubseq_eq, csAux_append, List.nil_append,
      csAux_congr (List.replicate k 0) (p.toList.map (stepTo a b)) [] j, csAux_rep_zero, hqcs j hj, hσ]
    · simp [hj]
    · intro y hy
      have hy0 : y = 0 := (List.mem_replicate.mp hy).2
      subst hy0
      simp [hqcnt 0]

lemma build_zero (k : ℕ) (p : DyckWord) : build k 0 p = List.replicate k 0 ++ p.toList.map (stepTo 1 2) := rfl
lemma build_one (k : ℕ) (p : DyckWord) : build k 1 p = List.replicate k 0 ++ p.toList.map (stepTo 2 1) := rfl
lemma build_two (k : ℕ) (p : DyckWord) : build k 2 p = p.toList.map (stepTo 1 2) ++ List.replicate k 0 := rfl
lemma build_three (k : ℕ) (p : DyckWord) : build k 3 p = p.toList.map (stepTo 2 1) ++ List.replicate k 0 := rfl

lemma fin4_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  revert c; decide

lemma stepTo_inj (a b : Fin 3) (hab : a ≠ b) : Function.Injective (stepTo a b) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [stepTo]

lemma map_stepTo_inj (a b : Fin 3) (hab : a ≠ b) :
    Function.Injective (List.map (stepTo a b)) :=
  List.map_injective_iff.mpr (stepTo_inj a b hab)

lemma toList_length_eq (p : DyckWord) (k : ℕ) (hp : p.semilength = k) : p.toList.length = 2 * k := by
  have h := DyckWord.two_mul_semilength_eq_length (p := p)
  rw [hp] at h
  exact h.symm

lemma length_build (k : ℕ) (c : Fin 4) (p : DyckWord) (hp : p.semilength = k) :
    (build k c p).length = 3 * k := by
  have hl := toList_length_eq p k hp
  rcases fin4_cases c with rfl | rfl | rfl | rfl
  · rw [build_zero]; simp only [List.length_append, List.length_replicate, List.length_map, hl]; omega
  · rw [build_one]; simp only [List.length_append, List.length_replicate, List.length_map, hl]; omega
  · rw [build_two]; simp only [List.length_append, List.length_replicate, List.length_map, hl]; omega
  · rw [build_three]; simp only [List.length_append, List.length_replicate, List.length_map, hl]; omega

/-- (⇐) every `build` word is good. -/
lemma good_build (k : ℕ) (c : Fin 4) (p : DyckWord) (hp : p.semilength = k) :
    Good k (build k c p) := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by revert c; decide
  rcases hc with rfl | rfl | rfl | rfl
  · exact good_zero_first k 1 2 (by decide) (by decide) (by decide) p hp (Equiv.refl _) (by decide)
  · exact good_zero_first k 2 1 (by decide) (by decide) (by decide) p hp
      (Equiv.swap (1 : Fin 3) 2) (by decide)
  · exact good_zero_last k 1 2 (by decide) (by decide) (by decide) p hp
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) (by decide)
  · exact good_zero_last k 2 1 (by decide) (by decide) (by decide) p hp
      (Equiv.swap (0 : Fin 3) 2) (by decide)

/-! ### Helpers for `exists_build_of_good` -/

/-- letter ↦ Dyck step: `a ↦ U`, otherwise `D`. -/
def toStep (a : Fin 3) (x : Fin 3) : DyckStep := if x = a then DyckStep.U else DyckStep.D

lemma dec1 : ∀ (w : List (Fin 3)) (i : ℕ) (a : Fin 3), w[i]? = some a →
    ∃ A B, w = A ++ a :: B ∧ w.take i = A
  | [], i, a, h => by simp at h
  | x :: w, 0, a, h => by
      simp at h
      exact ⟨[], w, by simp [h], by simp⟩
  | x :: w, i+1, a, h => by
      simp at h
      obtain ⟨A, B, hw, hA⟩ := dec1 w i a h
      exact ⟨x :: A, B, by simp [hw], by simp [hA]⟩

lemma dec2 : ∀ (w : List (Fin 3)) (i l : ℕ) (a b : Fin 3), i < l → w[i]? = some a → w[l]? = some b →
    ∃ A B C, w = A ++ a :: (B ++ b :: C) ∧ w.take i = A ∧ w.take l = A ++ a :: B
  | [], i, l, a, b, _, h, _ => by simp at h
  | x :: w, 0, l, a, b, hil, h, h2 => by
      simp at h
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      simp at h2
      obtain ⟨B, C, hw, hB⟩ := dec1 w l' b h2
      exact ⟨[], B, C, by simp [h, hw], by simp, by simp [hB, h]⟩
  | x :: w, i+1, l, a, b, hil, h, h2 => by
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      simp at h h2
      obtain ⟨A, B, C, hw, hA, hB⟩ := dec2 w i l' a b (by omega) h h2
      exact ⟨x :: A, B, C, by simp [hw], by simp [hA], by simp [hB]⟩

lemma dec3 : ∀ (w : List (Fin 3)) (i l m : ℕ) (a b c : Fin 3), i < l → l < m →
    w[i]? = some a → w[l]? = some b → w[m]? = some c →
    ∃ A B C D, w = A ++ a :: (B ++ b :: (C ++ c :: D)) ∧ w.take i = A ∧
      w.take l = A ++ a :: B ∧ w.take m = A ++ a :: (B ++ b :: C)
  | [], i, l, m, a, b, c, _, _, h, _, _ => by simp at h
  | x :: w, 0, l, m, a, b, c, hil, hlm, h, h2, h3 => by
      simp at h
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp at h2 h3
      obtain ⟨B, C, D, hw, hB, hC⟩ := dec2 w l' m' b c (by omega) h2 h3
      exact ⟨[], B, C, D, by simp [h, hw], by simp, by simp [hB, h], by simp [hC, h]⟩
  | x :: w, i+1, l, m, a, b, c, hil, hlm, h, h2, h3 => by
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp at h h2 h3
      obtain ⟨A, B, C, D, hw, hA, hB, hC⟩ := dec3 w i l' m' a b c (by omega) (by omega) h h2 h3
      exact ⟨x :: A, B, C, D, by simp [hw], by simp [hA], by simp [hB], by simp [hC]⟩

lemma copy_extract (w : List (Fin 3)) (j : ℕ) (σ : Equiv.Perm (Fin 3))
    (h : copySubseq w j = List.ofFn σ) :
    ∃ i0 i1 i2 : ℕ, i0 < i1 ∧ i1 < i2 ∧ w[i0]? = some (σ 0) ∧ w[i1]? = some (σ 1) ∧
      w[i2]? = some (σ 2) ∧ (w.take i0).count (σ 0) = j ∧ (w.take i1).count (σ 1) = j ∧
      (w.take i2).count (σ 2) = j := by
  have hσ : List.ofFn σ = [σ 0, σ 1, σ 2] := by
    first | rfl | simp [List.ofFn_succ]
  obtain ⟨L, hLeq, hsorted, hmem⟩ : ∃ L : List (Fin w.length), copySubseq w j = L.map w.get ∧
      L.Pairwise (· < ·) ∧ ∀ i ∈ L, (w.take i).count (w.get i) = j := by
    refine ⟨(List.finRange w.length).filter _, rfl, (List.pairwise_lt_finRange _).filter _, ?_⟩
    intro i hi
    rw [List.mem_filter] at hi
    simpa using hi.2
  rw [hLeq, hσ] at h
  rcases L with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, L⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    obtain ⟨e0, e1, e2⟩ := h
    obtain ⟨hA, hB⟩ := List.pairwise_cons.1 hsorted
    obtain ⟨hC, -⟩ := List.pairwise_cons.1 hB
    have h01 : i0 < i1 := hA i1 (by simp)
    have h12 : i1 < i2 := hC i2 (by simp)
    have g0 := hmem i0 (by simp)
    have g1 := hmem i1 (by simp)
    have g2 := hmem i2 (by simp)
    rw [e0] at g0
    rw [e1] at g1
    rw [e2] at g2
    refine ⟨i0, i1, i2, h01, h12, ?_, ?_, ?_, g0, g1, g2⟩
    · rw [List.getElem?_eq_getElem i0.isLt]; simpa using e0
    · rw [List.getElem?_eq_getElem i1.isLt]; simpa using e1
    · rw [List.getElem?_eq_getElem i2.isLt]; simpa using e2
  · simp at h

abbrev Dec (k : ℕ) (w : List (Fin 3)) (x y z : Fin 3) : Prop :=
  ∀ j < k, ∃ A B C D : List (Fin 3), w = A ++ x :: (B ++ y :: (C ++ z :: D)) ∧
    A.count x = j ∧ (A ++ x :: B).count y = j ∧ (A ++ x :: (B ++ y :: C)).count z = j

lemma canon_dec (w : List (Fin 3)) (σ : Equiv.Perm (Fin 3)) (j : ℕ)
    (h : copySubseq w j = List.ofFn σ) :
    ∃ A B C D : List (Fin 3), w = A ++ σ 0 :: (B ++ σ 1 :: (C ++ σ 2 :: D)) ∧
      A.count (σ 0) = j ∧ (A ++ σ 0 :: B).count (σ 1) = j ∧
      (A ++ σ 0 :: (B ++ σ 1 :: C)).count (σ 2) = j := by
  obtain ⟨i0, i1, i2, h01, h12, e0, e1, e2, c0, c1, c2⟩ := copy_extract w j σ h
  obtain ⟨A, B, C, D, hw, hA, hB, hC⟩ := dec3 w i0 i1 i2 _ _ _ h01 h12 e0 e1 e2
  refine ⟨A, B, C, D, hw, ?_, ?_, ?_⟩
  · rw [← hA]; exact c0
  · rw [← hB]; exact c1
  · rw [← hC]; exact c2

lemma contains_213 (w : List (Fin 3)) (h : ([1, 0, 2] : List (Fin 3)) <+ w) : Contains w p213 :=
  ⟨[1, 0, 2], List.mem_sublists.2 h, rfl, by decide⟩

lemma contains_312 (w : List (Fin 3)) (h : ([2, 0, 1] : List (Fin 3)) <+ w) : Contains w p312 :=
  ⟨[2, 0, 1], List.mem_sublists.2 h, rfl, by decide⟩

lemma forb (w : List (Fin 3)) (h1 : ¬ Contains w p213) (h2 : ¬ Contains w p312) :
    ∀ u r : Fin 3, u ≠ 0 → r ≠ 0 → u ≠ r → ¬ ([u, 0, r] : List (Fin 3)) <+ w := by
  intro u r hu hr hur hs
  have key : ∀ u r : Fin 3, u ≠ 0 → r ≠ 0 → u ≠ r → (u = 1 ∧ r = 2) ∨ (u = 2 ∧ r = 1) := by
    decide
  rcases key u r hu hr hur with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1 (contains_213 w hs)
  · exact h2 (contains_312 w hs)

lemma sub3 {α : Type} (A T : List α) (u b r : α) (hu : u ∈ A) (hr : r ∈ T) :
    [u, b, r] <+ A ++ b :: T := by
  have h1 : [u] <+ A := List.singleton_sublist.2 hu
  have h2 : [b, r] <+ b :: T := List.Sublist.cons₂ b (List.singleton_sublist.2 hr)
  exact h1.append h2

lemma pre_key {a b : Fin 3} {w U C V R Q : List (Fin 3)} {j : ℕ}
    (hw : w = U ++ a :: (C ++ b :: V)) (hU : U.count a = j) (hC : (U ++ a :: C).count b = j)
    (hRQ : w = R ++ Q) (hlt : j < R.count b) : j < R.count a := by
  have hp1 : (U ++ [a]) <+: w := ⟨C ++ b :: V, by rw [hw]; simp⟩
  have hp2 : R <+: w := ⟨Q, hRQ.symm⟩
  rcases List.prefix_or_prefix_of_prefix hp2 hp1 with h | h
  · exfalso
    have hs : U ++ [a] <+ U ++ a :: C :=
      (List.Sublist.refl U).append (List.Sublist.cons₂ a (List.nil_sublist C))
    have h3 : R <+ U ++ a :: C := h.sublist.trans hs
    have := h3.count_le b
    omega
  · have h4 : (U ++ [a]).count a = j + 1 := by simp [List.count_append, hU]
    have := h.sublist.count_le a
    omega

lemma prefix_ok (k : ℕ) (w : List (Fin 3)) (a b : Fin 3) (hb : w.count b = k)
    (hpair : ∀ j < k, ∃ U C V : List (Fin 3), w = U ++ a :: (C ++ b :: V) ∧
      U.count a = j ∧ (U ++ a :: C).count b = j)
    (R Q : List (Fin 3)) (hRQ : w = R ++ Q) : R.count b ≤ R.count a := by
  by_contra hlt
  push_neg at hlt
  have hle : R.count b ≤ k := by
    have h1 : R <+ w := by rw [hRQ]; exact List.sublist_append_left _ _
    have := h1.count_le b
    omega
  obtain ⟨U, C, V, hw, hU, hC⟩ := hpair (R.count a) (by omega)
  have := pre_key hw hU hC hRQ hlt
  omega

lemma count_rep0 (n : ℕ) (u : List (Fin 3)) (c : Fin 3) (hc : c ≠ 0) :
    (List.replicate n 0 ++ u).count c = u.count c := by
  have h0 : (List.replicate n (0 : Fin 3)).count c = 0 :=
    List.count_eq_zero.2 (by simp [List.mem_replicate, hc])
  rw [List.count_append, h0]; simp

lemma count_rep0' (n : ℕ) (u : List (Fin 3)) (c : Fin 3) (hc : c ≠ 0) :
    (u ++ List.replicate n 0).count c = u.count c := by
  have h0 : (List.replicate n (0 : Fin 3)).count c = 0 :=
    List.count_eq_zero.2 (by simp [List.mem_replicate, hc])
  rw [List.count_append, h0]; simp

lemma length_two (a b : Fin 3) (hab : a ≠ b) (v : List (Fin 3))
    (hv : ∀ x ∈ v, x = a ∨ x = b) : v.length = v.count a + v.count b := by
  induction v with
  | nil => simp
  | cons x v ih =>
    have ih' := ih (fun y hy => hv y (by simp [hy]))
    rcases hv x (by simp) with h | h
    · subst h
      simp [List.count_cons, hab, hab.symm]
      omega
    · subst h
      simp [List.count_cons, hab, hab.symm]
      omega

lemma finish (k : ℕ) (a b : Fin 3) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (v : List (Fin 3))
    (hv0 : v.count 0 = 0) (hca : v.count a = k) (hcb : v.count b = k)
    (hpre : ∀ i, (v.take i).count b ≤ (v.take i).count a) :
    ∃ p : DyckWord, p.semilength = k ∧ p.toList.map (stepTo a b) = v := by
  have hv : ∀ x ∈ v, x = a ∨ x = b := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact (List.count_eq_zero.1 hv0) hx
    have key : ∀ x a b : Fin 3, x ≠ 0 → a ≠ 0 → b ≠ 0 → a ≠ b → x = a ∨ x = b := by decide
    exact key x a b hx0 ha hb hab
  have hmap : ∀ u : List (Fin 3), (∀ x ∈ u, x = a ∨ x = b) →
      (u.map (toStep a)).map (stepTo a b) = u := by
    intro u hu
    induction u with
    | nil => rfl
    | cons x u ih =>
      have hx := hu x (by simp)
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih (fun y hy => hu y (by simp [hy]))⟩
      rcases hx with h | h
      · subst h; simp [toStep, stepTo]
      · subst h; simp [toStep, stepTo, hab.symm]
  have hcnt : ∀ u : List (Fin 3), (∀ x ∈ u, x = a ∨ x = b) →
      (u.map (toStep a)).count DyckStep.U = u.count a ∧
      (u.map (toStep a)).count DyckStep.D = u.count b := by
    intro u hu
    induction u with
    | nil => simp
    | cons x u ih =>
      obtain ⟨ih1, ih2⟩ := ih (fun y hy => hu y (by simp [hy]))
      rcases hu x (by simp) with h | h
      · subst h
        simp [toStep, List.count_cons, ih1, ih2, hab, hab.symm]
      · subst h
        simp [toStep, List.count_cons, ih1, ih2, hab, hab.symm]
  have hlen : v.length = 2 * k := by
    have := length_two a b hab v hv
    omega
  have hUD : (v.map (toStep a)).count DyckStep.U = (v.map (toStep a)).count DyckStep.D := by
    obtain ⟨h1, h2⟩ := hcnt v hv
    rw [h1, h2, hca, hcb]
  have hpre' : ∀ i, ((v.map (toStep a)).take i).count DyckStep.D ≤
      ((v.map (toStep a)).take i).count DyckStep.U := by
    intro i
    have e : (v.map (toStep a)).take i = (v.take i).map (toStep a) := by
      simp [List.map_take]
    rw [e]
    have hu : ∀ x ∈ v.take i, x = a ∨ x = b := fun x hx => hv x (List.mem_of_mem_take hx)
    obtain ⟨h1, h2⟩ := hcnt _ hu
    rw [h1, h2]
    exact hpre i
  let p : DyckWord := ⟨v.map (toStep a), hUD, hpre'⟩
  refine ⟨p, ?_, hmap v hv⟩
  have h3 : p.toList.length = 2 * k := by
    show (v.map (toStep a)).length = 2 * k
    rw [List.length_map]; exact hlen
  first
    | (have h2 := p.two_mul_semilength_eq_length; omega)
    | (simp only [DyckWord.semilength]; omega)

lemma zero_first (k : ℕ) (hk : 1 ≤ k) (w : List (Fin 3)) (hreg : ∀ a : Fin 3, w.count a = k)
    (y z : Fin 3) (hy : y ≠ 0) (hz : z ≠ 0) (hyz : y ≠ z) (hD : Dec k w 0 y z)
    (hf : ∀ u r : Fin 3, u ≠ 0 → r ≠ 0 → u ≠ r → ¬ ([u, 0, r] : List (Fin 3)) <+ w) :
    ∃ p : DyckWord, p.semilength = k ∧ w = List.replicate k 0 ++ p.toList.map (stepTo y z) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨A, B, C, D, hw, hA, -, -⟩ := hD m (by omega)
  have hAall : ∀ u ∈ A, u = 0 := by
    intro u hu
    by_contra hu0
    by_cases huy : u = y
    · have h3 := sub3 A (B ++ y :: (C ++ z :: D)) u 0 z hu (by simp)
      rw [← hw] at h3
      exact hf u z hu0 hz (by rw [huy]; exact hyz) h3
    · have h3 := sub3 A (B ++ y :: (C ++ z :: D)) u 0 y hu (by simp)
      rw [← hw] at h3
      exact hf u y hu0 hy huy h3
  have hAlen : A = List.replicate m 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨?_, hAall⟩
    exact ((List.count_eq_length.2 (fun b hb => (hAall b hb).symm)).symm).trans hA
  obtain ⟨v, hv⟩ : ∃ v, v = B ++ y :: (C ++ z :: D) := ⟨_, rfl⟩
  rw [← hv] at hw
  have hwv : w = List.replicate (m + 1) 0 ++ v := by
    rw [hw, hAlen, List.replicate_succ']; simp
  have hv0 : v.count 0 = 0 := by
    have := hreg 0
    rw [hwv, List.count_append, List.count_replicate_self] at this
    omega
  have hcy : v.count y = m + 1 := by
    have := hreg y
    rw [hwv, count_rep0 _ _ _ hy] at this
    exact this
  have hcz : v.count z = m + 1 := by
    have := hreg z
    rw [hwv, count_rep0 _ _ _ hz] at this
    exact this
  have hpair : ∀ j < m + 1, ∃ U C V : List (Fin 3), w = U ++ y :: (C ++ z :: V) ∧
      U.count y = j ∧ (U ++ y :: C).count z = j := by
    intro j hj
    obtain ⟨A, B, C, D, hw, h1, h2, h3⟩ := hD j hj
    exact ⟨A ++ 0 :: B, C, D, by rw [hw]; simp, h2, by simpa using h3⟩
  have hpre : ∀ i, (v.take i).count z ≤ (v.take i).count y := by
    intro i
    have := prefix_ok (m + 1) w y z (hreg z) hpair (List.replicate (m + 1) 0 ++ v.take i)
      (v.drop i) (by rw [hwv, List.append_assoc, List.take_append_drop])
    rwa [count_rep0 _ _ _ hy, count_rep0 _ _ _ hz] at this
  obtain ⟨p, hp, hpv⟩ := finish (m + 1) y z hy hz hyz v hv0 hcy hcz hpre
  exact ⟨p, hp, by rw [hpv]; exact hwv⟩

lemma zero_last (k : ℕ) (hk : 1 ≤ k) (w : List (Fin 3)) (hreg : ∀ a : Fin 3, w.count a = k)
    (x y : Fin 3) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hD : Dec k w x y 0)
    (hf : ∀ u r : Fin 3, u ≠ 0 → r ≠ 0 → u ≠ r → ¬ ([u, 0, r] : List (Fin 3)) <+ w) :
    ∃ p : DyckWord, p.semilength = k ∧ w = p.toList.map (stepTo x y) ++ List.replicate k 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨A, B, C, D, hw, -, -, hC⟩ := hD 0 (by omega)
  obtain ⟨P, hP⟩ : ∃ P, P = A ++ x :: (B ++ y :: C) := ⟨_, rfl⟩
  have hw' : w = P ++ 0 :: D := by rw [hw, hP]; simp
  have hP0 : P.count 0 = 0 := by rw [hP]; exact hC
  have hxP : x ∈ P := by rw [hP]; simp
  have hyP : y ∈ P := by rw [hP]; simp
  have hDall : ∀ u ∈ D, u = 0 := by
    intro u hu
    by_contra hu0
    by_cases hux : u = x
    · have h3 := sub3 P D y 0 u hyP hu
      rw [← hw'] at h3
      exact hf y u hy hu0 (by rw [hux]; exact hxy.symm) h3
    · have h3 := sub3 P D x 0 u hxP hu
      rw [← hw'] at h3
      exact hf x u hx hu0 (fun h => hux h.symm) h3
  have hDc : D.count 0 = m := by
    have := hreg 0
    rw [hw', List.count_append, hP0, List.count_cons_self] at this
    omega
  have hDlen : D = List.replicate m 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨?_, hDall⟩
    exact ((List.count_eq_length.2 (fun b hb => (hDall b hb).symm)).symm).trans hDc
  have hwv : w = P ++ List.replicate (m + 1) 0 := by
    rw [hw', hDlen, List.replicate_succ]
  have hcx : P.count x = m + 1 := by
    have := hreg x
    rw [hwv, count_rep0' _ _ _ hx] at this
    exact this
  have hcy : P.count y = m + 1 := by
    have := hreg y
    rw [hwv, count_rep0' _ _ _ hy] at this
    exact this
  have hpair : ∀ j < m + 1, ∃ U C V : List (Fin 3), w = U ++ x :: (C ++ y :: V) ∧
      U.count x = j ∧ (U ++ x :: C).count y = j := by
    intro j hj
    obtain ⟨A, B, C, D, hw, h1, h2, h3⟩ := hD j hj
    exact ⟨A, B, C ++ 0 :: D, by rw [hw]; try simp, h1, h2⟩
  have hpre : ∀ i, (P.take i).count y ≤ (P.take i).count x := by
    intro i
    exact prefix_ok (m + 1) w x y (hreg y) hpair (P.take i)
      (P.drop i ++ List.replicate (m + 1) 0)
      (by rw [hwv, ← List.append_assoc, List.take_append_drop])
  obtain ⟨p, hp, hpv⟩ := finish (m + 1) x y hx hy hxy P hP0 hcx hcy hpre
  exact ⟨p, hp, by rw [hpv]; exact hwv⟩

lemma main_letters (k : ℕ) (hk : 1 ≤ k) (w : List (Fin 3)) (hreg : ∀ a : Fin 3, w.count a = k)
    (x y z : Fin 3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h0 : x = 0 ∨ y = 0 ∨ z = 0) (hD : Dec k w x y z)
    (hf : ∀ u r : Fin 3, u ≠ 0 → r ≠ 0 → u ≠ r → ¬ ([u, 0, r] : List (Fin 3)) <+ w) :
    ∃ c p, p.semilength = k ∧ w = build k c p := by
  have key : ∀ y z : Fin 3, y ≠ 0 → z ≠ 0 → y ≠ z → (y = 1 ∧ z = 2) ∨ (y = 2 ∧ z = 1) := by
    decide
  rcases h0 with rfl | rfl | rfl
  · have hy : y ≠ 0 := hxy.symm
    have hz : z ≠ 0 := hxz.symm
    obtain ⟨p, hp, hwp⟩ := zero_first k hk w hreg y z hy hz hyz hD hf
    rcases key y z hy hz hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, p, hp, by first | exact hwp | simpa [build] using hwp⟩
    · exact ⟨1, p, hp, by first | exact hwp | simpa [build] using hwp⟩
  · exfalso
    obtain ⟨A, B, C, D, hw, -, -, -⟩ := hD 0 (by omega)
    have h3 := sub3 (A ++ x :: B) (C ++ z :: D) x 0 z (by simp) (by simp)
    have e : (A ++ x :: B) ++ 0 :: (C ++ z :: D) = w := by rw [hw]; simp
    rw [e] at h3
    exact hf x z hxy hyz.symm hxz h3
  · have hx : x ≠ 0 := hxz
    have hy : y ≠ 0 := hyz
    obtain ⟨p, hp, hwp⟩ := zero_last k hk w hreg x y hx hy hxy hD hf
    rcases key x y hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨2, p, hp, by first | exact hwp | simpa [build] using hwp⟩
    · exact ⟨3, p, hp, by first | exact hwp | simpa [build] using hwp⟩

/-- (⇒) every good word of length 3k (k ≥ 1) is a `build` word. -/
lemma exists_build_of_good (k : ℕ) (hk : 1 ≤ k) (w : List (Fin 3)) (hw : Good k w) :
    ∃ c p, p.semilength = k ∧ w = build k c p := by
  obtain ⟨hcanon, h1, h2⟩ := hw
  obtain ⟨hreg, σ, hσ⟩ := hcanon
  have hreg' : ∀ a : Fin 3, w.count a = k := hreg
  have hD : Dec k w (σ 0) (σ 1) (σ 2) := fun j hj => canon_dec w σ j (hσ j hj)
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  obtain ⟨t, ht⟩ := σ.surjective 0
  have ht3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  have h0 : σ 0 = 0 ∨ σ 1 = 0 ∨ σ 2 = 0 := by
    rcases ht3 t with rfl | rfl | rfl
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  exact main_letters k hk w hreg' (σ 0) (σ 1) (σ 2) h01 h12 h02 h0 hD (forb w h1 h2)

/-- `build` is injective on pairs (k ≥ 1). -/
lemma build_injective (k : ℕ) (hk : 1 ≤ k) (c c' : Fin 4) (p p' : DyckWord)
    (hp : p.semilength = k) (hp' : p'.semilength = k) (h : build k c p = build k c' p') :
    c = c' ∧ p = p' := by
  have hU : ∀ q : DyckWord, q.semilength = k → ∃ t, q.toList = DyckStep.U :: t := by
    intro q hq
    have hl : q.toList ≠ [] := by
      intro h0
      have := toList_length_eq q k hq
      rw [h0] at this
      simp at this
      omega
    obtain ⟨s, t, hst⟩ := List.exists_cons_of_ne_nil hl
    cases s with
    | U => exact ⟨t, hst⟩
    | D =>
      exfalso
      have h1 := q.count_D_le_count_U 1
      rw [hst] at h1
      simp at h1
  obtain ⟨t, hpe⟩ := hU p hp
  obtain ⟨t', hqe⟩ := hU p' hp'
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have inj12 := map_stepTo_inj 1 2 (by decide)
  have inj21 := map_stepTo_inj 2 1 (by decide)
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rcases fin4_cases c' with rfl | rfl | rfl | rfl <;>
    simp only [build_zero, build_one, build_two, build_three] at h
  all_goals first
    | exact ⟨rfl, DyckWord.ext (inj12 (List.append_cancel_left h))⟩
    | exact ⟨rfl, DyckWord.ext (inj21 (List.append_cancel_left h))⟩
    | exact ⟨rfl, DyckWord.ext (inj12 (List.append_cancel_right h))⟩
    | exact ⟨rfl, DyckWord.ext (inj21 (List.append_cancel_right h))⟩
    | (exfalso
       have h' := congrArg List.head? h
       simp [hpe, hqe, stepTo, List.replicate_succ] at h'
       done)
    | (exfalso
       have h' := congrArg List.head? (List.append_cancel_left h)
       simp [hpe, hqe, stepTo, List.replicate_succ] at h'
       done)
    | (exfalso
       have h' := congrArg List.head? (List.append_cancel_right h)
       simp [hpe, hqe, stepTo, List.replicate_succ] at h'
       done)

theorem statement_true : Statement := by
  intro k hk
  classical
  let F : Fin 4 × {p : DyckWord // p.semilength = k} → (Fin (3 * k) → Fin 3) :=
    fun x i => (build k x.1 x.2.1).get (i.cast (length_build k x.1 x.2.1 x.2.2).symm)
  have hF : ∀ x, List.ofFn (F x) = build k x.1 x.2.1 := by
    intro x
    apply List.ext_get
    · simp [length_build k x.1 x.2.1 x.2.2]
    · intro n h1 h2; simp [F]
  have hinj : Function.Injective F := by
    intro x y hxy
    have h := congrArg List.ofFn hxy
    rw [hF, hF] at h
    obtain ⟨h1, h2⟩ := build_injective k hk _ _ _ _ x.2.2 y.2.2 h
    exact Prod.ext h1 (Subtype.ext h2)
  have himg : (Finset.univ.filter fun f : Fin (3 * k) → Fin 3 =>
      IsCanon 3 k (List.ofFn f) ∧ ¬ Contains (List.ofFn f) p213 ∧ ¬ Contains (List.ofFn f) p312)
      = Finset.univ.image F := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      obtain ⟨c, p, hp, hw⟩ := exists_build_of_good k hk (List.ofFn f) hf
      refine ⟨(c, ⟨p, hp⟩), ?_⟩
      apply List.ofFn_injective
      rw [hF]; exact hw.symm
    · rintro ⟨x, rfl⟩
      have := good_build k x.1 x.2.1 x.2.2
      rw [hF]; exact this
  unfold c3
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, DyckWord.card_dyckWord_semilength_eq_catalan]

end ClosedMath.Laudone

#print axioms ClosedMath.Laudone.statement_true
