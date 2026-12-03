/-
Verified-lemmas library: Lemmas/Contest/Erdos307CoprimeOneNotMem2.lean
Credit (as recorded in the harvest): solver of record (merged PR author per GitHub): @Salofe | also named in file CREDIT: - @Salofe, proofs/Erdos307.erdos_307.variants.coprime_one_notMem.R1.H2.lean on https://github.com/lefttosolve2/open
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE))
Original source: https://github.com/lefttosolve2/open-math-agents/pull/5435
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/5435
Original file sha256: 6a54a007fc8043c83aefc0affc6beaa272f0214312de87f0ef9af82b4d1592f7
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import Mathlib

/-
OMALib.Erdos307CoprimeOneNotMem2 — General reusable lemmas harvested from proofs/Erdos307.erdos_307.variants.coprime_one_notMem.R1.H2.lean (family Erdos307). Sample decls: cross_eq, gcd_trap, insert_pairwise, not_mem_of_coprime, solution.

Extracted from the merged file
proofs/Erdos307.erdos_307.variants.coprime_one_notMem.R1.H2.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @Salofe, proofs/Erdos307.erdos_307.variants.coprime_one_notMem.R1.H2.lean on https://github.com/lefttosolve2/open-math-agents/pull/5435
-/

/-!
# Step H2 of the reduction Erdos307.erdos_307.variants.coprime_one_notMem.R1

Write `D = M N - M' N'`. From `D p = M N' + N ^ 2` and `D q = M' N + M ^ 2` one gets the two
cross relations `p M' + M = N q` and `q N' + N = M p`. A common divisor `g` of `p` and some
`a ∈ P₀` divides `M` and is coprime to `N`; the first relation gives `g ∣ q`, and then the
second gives `g ∣ N`, so `g = 1`. The same argument with the roles exchanged handles `q`.
Coprimality with every member, together with `2 ≤ p`, also shows `p ∉ P₀`.
-/

namespace OMA.Helpers

theorem cross_eq {M M' N N' D p q : ℕ} (hlt : M' * N' < M * N)
    (hD : D = M * N - M' * N') (hp : D * p = M * N' + N ^ 2)
    (hq : D * q = M' * N + M ^ 2) :
    p * M' + M = N * q ∧ q * N' + N = M * p := by
  have hDz : (D : ℤ) = (M : ℤ) * N - (M' : ℤ) * N' := by
    rw [hD, Nat.cast_sub hlt.le]; push_cast; ring
  have hpz : (D : ℤ) * p = (M : ℤ) * N' + (N : ℤ) ^ 2 := by exact_mod_cast hp
  have hqz : (D : ℤ) * q = (M' : ℤ) * N + (M : ℤ) ^ 2 := by exact_mod_cast hq
  have hD0 : (D : ℤ) ≠ 0 := by
    have : 0 < D := by omega
    exact_mod_cast this.ne'
  constructor
  · have h : (D : ℤ) * ((p : ℤ) * M' + M) = (D : ℤ) * ((N : ℤ) * q) := by
      linear_combination (M' : ℤ) * hpz - (N : ℤ) * hqz + (M : ℤ) * hDz
    exact_mod_cast mul_left_cancel₀ hD0 h
  · have h : (D : ℤ) * ((q : ℤ) * N' + N) = (D : ℤ) * ((M : ℤ) * p) := by
      linear_combination (N' : ℤ) * hqz - (M : ℤ) * hpz + (N : ℤ) * hDz
    exact_mod_cast mul_left_cancel₀ hD0 h

/-- If `g` divides `M` and `p` and is coprime to `N`, the cross relations force `g = 1`. -/
theorem gcd_trap {M M' N N' p q g : ℕ} (c1 : p * M' + M = N * q) (c2 : q * N' + N = M * p)
    (hgM : g ∣ M) (hgN : Nat.Coprime g N) (hgp : g ∣ p) : g = 1 := by
  have h1 : g ∣ N * q := by
    rw [← c1]; exact dvd_add (dvd_mul_of_dvd_left hgp _) hgM
  have hgq : g ∣ q := hgN.dvd_of_dvd_mul_left h1
  have h2 : g ∣ q * N' + N := by
    rw [c2]; exact dvd_mul_of_dvd_right hgp _
  have hgN' : g ∣ N := (Nat.dvd_add_right (dvd_mul_of_dvd_left hgq _)).mp h2
  exact hgN.eq_one_of_dvd hgN'

theorem insert_pairwise {S : Finset ℕ} {p : ℕ} (hS : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (hp : ∀ a ∈ S, Nat.Coprime p a) :
    Set.Pairwise ((insert p S : Finset ℕ) : Set ℕ) Nat.Coprime := by
  rw [Finset.coe_insert, Set.pairwise_insert]
  exact ⟨hS, fun b hb _ => ⟨hp b hb, (hp b hb).symm⟩⟩

theorem not_mem_of_coprime {S : Finset ℕ} {p : ℕ} (h2 : 2 ≤ p)
    (hp : ∀ a ∈ S, Nat.Coprime p a) : p ∉ S := by
  intro hmem
  have := (Nat.coprime_self p).mp (hp p hmem)
  omega

end OMA.Helpers
