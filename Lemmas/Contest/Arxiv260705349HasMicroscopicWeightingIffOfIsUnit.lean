/-
Verified-lemmas library: Lemmas/Contest/Arxiv260705349HasMicroscopicWeightingIffOfIsUnit.lean
Credit (as recorded in the harvest): solver of record (merged PR author per GitHub): @TheWaler | also named in file CREDIT: @Arxiv; @TheWaler; @luciusacarr
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE))
Original source: https://github.com/lefttosolve2/open-math-agents/pull/367
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/367
Original file sha256: 0bcd3f2ad03965741d305b84ccf4ca6523eaeae0ddcac37f00156192ae0b9b3f
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import FormalConjectures.Arxiv.«2607.05349».MicroscopicWeighting
import Mathlib

/-
OMALib.Arxiv260705349HasMicroscopicWeightingIffOfIsUnit — General reusable lemmas harvested from proofs/Arxiv.2607.05349.hasMicroscopicWeighting_iff_of_isUnit.lean (family Arxiv). Sample decls: eq_inv_mulVec, onesMat, onesMat_mulVec, scaledDiffMat, similarityMatrix_eq_sub, solution, tendsto_mulVec.

Extracted from the merged file
proofs/Arxiv.2607.05349.hasMicroscopicWeighting_iff_of_isUnit.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @TheWaler, proofs/Arxiv.2607.05349.hasMicroscopicWeighting_iff_of_isUnit.lean on https://github.com/lefttosolve2/open-math-agents/pull/367
- @luciusacarr, proofs/Arxiv.2607.05349.hasMicroscopicWeighting_iff_of_isUnit.lean on https://github.com/lefttosolve2/open-math-agents/pull/367
-/

/-!
# Proof of Theorem 3.8 (`hasMicroscopicWeighting_iff_of_isUnit`)

When `D = distanceMatrix X` is invertible, set `v = D⁻¹ *ᵥ 1` and `s = ∑ i, v i`.
1. `HasFiniteConcentration D ↔ s ≠ 0` (the unique candidate gauging is `s⁻¹ • v`).
2. `t ↦ det (similarityMatrix X t)` is real-analytic on `ℝ` and tends to `1` as `t → ∞`, so by
   the identity theorem `similarityMatrix X t` is invertible eventually as `t → 0⁺`.
3. Writing `similarityMatrix X t = J - t • A t` with `A t → D` as `t → 0⁺`:
   - If `s ≠ 0`, `u t = (A t)⁻¹ *ᵥ 1 → v` satisfies `Z t *ᵥ u t = (∑ u t - t) • 1`, so
     `weighting X t = (∑ u t - t)⁻¹ • u t → s⁻¹ • v`.
   - If `weighting X t → w` and `s = 0`, then `Z t *ᵥ weighting X t = 1` gives `∑ w = 1` in the
     limit, while dotting with `v` yields `v ⬝ᵥ (A t *ᵥ weighting X t) = 0`, hence
     `∑ w = v ⬝ᵥ (D *ᵥ w) = 0`, a contradiction.
-/

-- Original formalization by @TheWaler, PR #367.
-- Determinant-limit argument adapted from @luciusacarr’s forward implication,
-- PR #636. Continuity helpers simplified using Mathlib’s matrix inverse,
-- matrix-vector multiplication, dot-product continuity, and right-slope APIs.

open Arxiv.«2607.05349» Filter Matrix
open scoped Topology

def onesMat (X : Type*) : Matrix X X ℝ :=
  Matrix.of fun _ _ => 1

noncomputable def scaledDiffMat (X : Type*) [MetricSpace X] (t : ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => (1 - Real.exp (-t * dist i j)) / t

variable {X : Type*} [Fintype X]

lemma onesMat_mulVec (u : X → ℝ) : onesMat X *ᵥ u = (∑ j, u j) • (1 : X → ℝ) := by
  ext i
  simp [onesMat, Matrix.mulVec, dotProduct]

lemma similarityMatrix_eq_sub [MetricSpace X] {t : ℝ} (ht : t ≠ 0) :
    similarityMatrix X t = onesMat X - t • scaledDiffMat X t := by
  ext i j
  simp [similarityMatrix, onesMat, scaledDiffMat, mul_div_cancel₀ _ ht]

lemma eq_inv_mulVec [DecidableEq X] {M : Matrix X X ℝ} (h : IsUnit M.det) {v w : X → ℝ}
    (hw : M *ᵥ v = w) : v = M⁻¹ *ᵥ w := by
  rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]

lemma tendsto_mulVec {l : Filter ℝ} {M : ℝ → Matrix X X ℝ} {M0 : Matrix X X ℝ} {u : ℝ → X → ℝ}
    {u0 : X → ℝ} (hM : Tendsto M l (𝓝 M0)) (hu : Tendsto u l (𝓝 u0)) :
    Tendsto (fun t => M t *ᵥ u t) l (𝓝 (M0 *ᵥ u0)) :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (hM.prodMk_nhds hu)
