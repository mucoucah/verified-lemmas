/-
Verified-lemmas library: Lemmas/Contest/Arxiv260705739XSucc.lean
Credit (as recorded in the harvest): solver of record (merged PR author per GitHub): @rorcores | also named in file CREDIT: @Arxiv; @rorcores
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE))
Original source: https://github.com/lefttosolve2/open-math-agents/pull/392
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/392
Original file sha256: 23a84cb4e10f955c68d8c48aca48c9412cd00846a5cc057ad9a50bdd0b888503
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import FormalConjectures.Arxiv.«2607.05739».TanArctanSum
import Mathlib

/-
OMALib.Arxiv260705739XSucc — General reusable lemmas harvested from proofs/Arxiv.2607.05739.x_succ.lean (family Arxiv). Sample decls: A_ne_zero, A_succ, B_succ, gaussProd_succ, inv_mod_three, solution, step_mod_three.

Extracted from the merged file
proofs/Arxiv.2607.05739.x_succ.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @rorcores, proofs/Arxiv.2607.05739.x_succ.lean on https://github.com/lefttosolve2/open-math-agents/pull/392
-/

/-!
# The rational tangent recurrence

Write the Gaussian product as A_n + i B_n. Multiplication by 1 + (n+1)i
provides the two component recurrences. To divide by A_n, prove over ZMod 3
that A_n is nonzero and B_n = n(2-n)A_n. A finite-field step and induction
establish this for every n, without a bound on the index.

This simplifies the modular argument in the original proof by @rorcores.
-/

open Arxiv.«2607.05739»

namespace OMAAux

lemma gaussProd_succ (n : ℕ) :
    gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
  unfold gaussProd
  rw [Finset.prod_Icc_succ_top (by omega)]

lemma A_succ (n : ℕ) : A (n + 1) = A n - ((n : ℤ) + 1) * B n := by
  simp only [A, B, gaussProd_succ, Zsqrtd.re_mul]
  push_cast
  ring

lemma B_succ (n : ℕ) : B (n + 1) = B n + ((n : ℤ) + 1) * A n := by
  simp only [A, B, gaussProd_succ, Zsqrtd.im_mul]
  push_cast
  ring

/-- A polynomial invariant replaces the case distinction between the three
residue classes. The finite-field implication is checked by the kernel. -/
lemma step_mod_three : ∀ a b c : ZMod 3,
    (a ≠ 0 ∧ b = c * (2 - c) * a) →
      (a - (c + 1) * b ≠ 0 ∧
        b + (c + 1) * a = (c + 1) * (2 - (c + 1)) * (a - (c + 1) * b)) := by
  decide

lemma inv_mod_three (n : ℕ) :
    (A n : ZMod 3) ≠ 0 ∧
      (B n : ZMod 3) = (n : ZMod 3) * (2 - (n : ZMod 3)) * (A n : ZMod 3) := by
  induction n with
  | zero => norm_num [A, B, gaussProd]
  | succ n ih =>
    have h := step_mod_three _ _ _ ih
    rw [A_succ, B_succ]
    push_cast
    exact h

/-- The real part of the Gaussian product never vanishes. -/
lemma A_ne_zero (n : ℕ) : A n ≠ 0 := by
  intro h
  have h3 := (inv_mod_three n).1
  rw [h] at h3
  exact h3 Int.cast_zero

end OMAAux
