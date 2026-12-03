/-
Verified-lemmas library: Lemmas/Contest/Arxiv260512342Conjecture1Rank33.lean
Credit (as recorded in the harvest): solver of record (merged PR author per GitHub): @jlgmaarav | also named in file CREDIT: @Arxiv; @jlgmaarav
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE))
Original source: https://github.com/lefttosolve2/open-math-agents/pull/502
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/502
Original file sha256: a786af207b9d879e10ab513661b519b1b05ad3f2645b827d67e028d52c3ef7bb
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import FormalConjectures.Arxiv.«2605.12342».Conjecture1
import Mathlib

/-
OMALib.Arxiv260512342Conjecture1Rank33 — General reusable lemmas harvested from proofs/Arxiv.2605.12342.conjecture_1.variants.rank_3_3.lean (family Arxiv). Sample decls: checked, dihedral, dihedral_case, entries, evenPart, mem_gamma, odd_exists, odd_square.

Extracted from the merged file
proofs/Arxiv.2605.12342.conjecture_1.variants.rank_3_3.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @jlgmaarav, proofs/Arxiv.2605.12342.conjecture_1.variants.rank_3_3.lean on https://github.com/lefttosolve2/open-math-agents/pull/502
-/

/-! Verify the six-element dihedral carriers directly. They contain either
two given generators, or an even generator and an odd generator. The original
dihedral proof is credited to @jlgmaarav. -/

namespace OMA.Rank33

open Equiv Equiv.Perm Arxiv.«2605.12342»

abbrev G := Perm (Fin 3) × Perm (Fin 3)
abbrev IsEv (x : G) := sign x.1 = 1 ∧ sign x.2 = 1
abbrev IsOd (x : G) := sign x.1 = -1 ∧ sign x.2 = -1

def entries (r a : G) : List G := [1, a, a * a, r, r * a, r * a * a]

set_option maxRecDepth 4096 in
theorem checked : ∀ r a : G, IsOd r → IsEv a →
    (entries r a).all (fun x => decide (x⁻¹ ∈ entries r a)) = true ∧
    (entries r a).all (fun x => (entries r a).all (fun y => decide (x * y ∈ entries r a))) = true ∧
    ∃ b : G, IsEv b ∧ b ∉ entries r a := by decide +kernel

lemma odd_square : ∀ r : G, IsOd r → r * r = 1 := by decide
lemma odd_exists : ∃ r : G, IsOd r := by decide

lemma mem_gamma {x : G} : x ∈ gammaSubgroup 3 3 ↔ sign x.1 = sign x.2 := by
  simp only [gammaSubgroup, signDiffHom, MonoidHom.mem_ker, MonoidHom.mul_apply,
    MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, MonoidHom.inv_apply,
    mul_inv_eq_one]

lemma signs (x : gammaSubgroup 3 3) : IsEv x.val ∨ IsOd x.val := by
  have hx := mem_gamma.mp x.property
  rcases Int.units_eq_one_or (sign x.val.1) with h | h
  · exact Or.inl ⟨h, hx ▸ h⟩
  · exact Or.inr ⟨h, hx ▸ h⟩

def evenPart : Subgroup G where
  carrier := {x | IsEv x}
  one_mem' := by simp [IsEv]
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    simp [IsEv, Equiv.Perm.sign_mul, hx1, hx2, hy1, hy2]
  inv_mem' := by
    rintro x ⟨hx1, hx2⟩
    simp [IsEv, hx1, hx2]

def dihedral (r a : G) (hr : IsOd r) (ha : IsEv a) : Subgroup G where
  carrier := {x | x ∈ entries r a}
  one_mem' := by simp [entries]
  mul_mem' := fun {x y} hx hy => of_decide_eq_true <|
    List.all_eq_true.mp (List.all_eq_true.mp (checked r a hr ha).2.1 x hx) y hy
  inv_mem' := fun {x} hx => of_decide_eq_true <| List.all_eq_true.mp (checked r a hr ha).1 x hx

lemma proper (L : Subgroup G) (u v : gammaSubgroup 3 3) (hu : u.val ∈ L) (hv : v.val ∈ L)
    (b : gammaSubgroup 3 3) (hb : b.val ∉ L) : Subgroup.closure {u, v} ≠ ⊤ := by
  intro h
  have hle : Subgroup.closure {u, v} ≤ L.comap (gammaSubgroup 3 3).subtype := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hu
    · exact hv
  exact hb (hle (h ▸ Subgroup.mem_top b))

lemma dihedral_case (r a : G) (hr : IsOd r) (ha : IsEv a)
    (u v : gammaSubgroup 3 3) (hu : u.val ∈ entries r a) (hv : v.val ∈ entries r a) :
    Subgroup.closure {u, v} ≠ ⊤ := by
  obtain ⟨b, hb, hn⟩ := (checked r a hr ha).2.2
  exact proper (dihedral r a hr ha) u v hu hv
    ⟨b, mem_gamma.mpr (hb.1.trans hb.2.symm)⟩ hn

end OMA.Rank33
