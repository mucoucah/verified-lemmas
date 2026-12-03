/-
Verified-lemmas library: Lemmas/Contest/RamseyNumbersRamseyNumberFourFour.lean
Credit (as recorded in the harvest): solver of record (merged PR author per GitHub): @Deldor14 | also named in file CREDIT: @RamseyNumbers
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE))
Original source: https://github.com/lefttosolve2/open-math-agents/pull/338
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/338
Original file sha256: 605e42bff1e0a8f3539ba95b9b0a0aa9e7cbb2d648e7cad2f157f86773cfcee5
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib

/-
OMALib.RamseyNumbersRamseyNumberFourFour — General reusable lemmas harvested from proofs/RamseyNumbers.ramsey_number_four_four.lean (family RamseyNumbers). Sample decls: S, c, deg, lower, r33, r34, sdeg, solution.

Extracted from the merged file
proofs/RamseyNumbers.ramsey_number_four_four.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @Deldor14, proofs/RamseyNumbers.ramsey_number_four_four.lean on https://github.com/lefttosolve2/open-math-agents/pull/338
-/

/-! Shorter proof of R(4,4) = 18 via parity for R(3,4) ≤ 9 and the Paley(17) graph. -/

open SimpleGraph Finset RamseyNumbers
namespace OMA.Ramsey44

lemma two (l : ℕ) : IsGraphRamsey l 2 l := fun G ⟨hg, hc⟩ => by
  rw [cliqueFree_two] at hg; subst G
  exact hc univ ⟨fun _ _ _ _ h => by simpa using h, by simp⟩

lemma deg {n k l r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hR : IsGraphRamsey r k l) (hG : G.CliqueFree (k + 1)) (hGc : Gᶜ.CliqueFree l) (v : Fin n) :
    G.degree v < r := by
  classical
  by_contra! h
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (s := G.neighborFinset v) (α := Fin r) (by simpa using h)
  exact hR (G.comap e) ⟨fun s hs => hG (insert v (s.map e)) <|
      (IsNClique.mono (map_comap_le e G) hs.map).insert fun w hw => by
        obtain ⟨i, _, rfl⟩ := mem_map.mp hw
        exact (G.mem_neighborFinset v _).mp (he ⟨i, rfl⟩),
    CliqueFree.comap (Embedding.complEquiv (Embedding.comap e G)).isContained hGc⟩

lemma sdeg {n k l r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hR : IsGraphRamsey r l k) (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree (l + 1)) (v : Fin n) :
    n - 1 - G.degree v < r := by
  classical have h := deg Gᶜ hR hGc (by simpa using hG) v; simpa [degree_compl] using h

lemma r33 : IsGraphRamsey 6 3 3 := fun G ⟨h1, h2⟩ => by
  classical have := deg G (two 3) h1 h2 0; have := sdeg G (two 3) h1 h2 0; omega

lemma r34 : IsGraphRamsey 9 3 4 := fun G ⟨h1, h2⟩ => by
  classical
  have hd (v : Fin 9) : G.degree v = 3 := by
    have := deg G (two 4) h1 h2 v; have := sdeg G r33 h1 h2 v; omega
  have := G.sum_degrees_eq_twice_card_edges; simp [hd] at this; omega

lemma upper : IsGraphRamsey 18 4 4 := fun G ⟨h1, h2⟩ => by
  classical have := deg G r34 h1 h2 0; have := sdeg G r34 h1 h2 0; omega

abbrev P : SimpleGraph (Fin 17) := circulantGraph {1, 2, 4, 8, 9, 13, 15, 16}

def S (f : Fin 17 → Fin 17 → Bool) : ℕ → List (Fin 17) → Bool
  | 0, _ => true
  | n + 1, L => L.any fun u => S f n (L.filter fun v => decide (u < v) && f u v)

lemma c (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj] {n : ℕ} {s : Finset (Fin 17)}
    {L : List (Fin 17)} (hs : G.IsNClique n s) (hL : ∀ x ∈ s, x ∈ L) :
    S (fun u v => decide (G.Adj u v)) n L = true := by
  induction n generalizing s L with
  | zero => rfl
  | succ n ih =>
    have hne : s.Nonempty := card_pos.mp (hs.card_eq ▸ Nat.succ_pos _)
    have hu := s.min'_mem hne
    refine List.any_eq_true.2 ⟨_, hL _ hu, ih (s := s.erase (s.min' hne))
      (by simpa using hs.erase_of_mem hu) fun x hx => ?_⟩
    obtain ⟨hn, hx⟩ := mem_erase.mp hx
    exact List.mem_filter.2 ⟨hL x hx, by
      simp [lt_of_le_of_ne (s.min'_le x hx) hn.symm, hs.isClique hu hx hn.symm]⟩

lemma lower : ¬ IsGraphRamsey 17 4 4 := fun h => h P
  ⟨fun _ hs => Bool.false_ne_true ((by decide +kernel : S (fun u v => decide (P.Adj u v)) 4
    (List.finRange 17) = false).symm.trans (c P hs fun _ _ => List.mem_finRange _)),
   fun _ hs => Bool.false_ne_true ((by decide +kernel : S (fun u v => decide (Pᶜ.Adj u v)) 4
    (List.finRange 17) = false).symm.trans (c Pᶜ hs fun _ _ => List.mem_finRange _))⟩

end OMA.Ramsey44
