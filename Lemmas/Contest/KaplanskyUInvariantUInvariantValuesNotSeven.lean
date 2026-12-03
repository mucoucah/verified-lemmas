/-
Verified-lemmas library: Lemmas/Contest/KaplanskyUInvariantUInvariantValuesNotSeven.lean
Credit (as recorded in the harvest): solver of record (merged PR author per GitHub): @Dugongue | also named in file CREDIT: - @Dugongue, proofs/KaplanskyUInvariant.u_invariant_values.variants.not_seven.lean on https://github.com/lefttoso
Original math authors: per the problem source / paper named by the original file; not individually determined by this library.
Licence: Apache-2.0 (Apache-2.0 (lefttosolve2/open-math-agents LICENSE))
Original source: https://github.com/lefttosolve2/open-math-agents/pull/1833
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lefttosolve2/open-math-agents/pull/1833
Original file sha256: ce2bacb9689f1bbf6b0a0585e3c0056d030ee8fceccef60532c8ac9e9fd14ec4
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
import FormalConjectures.Paper.KaplanskyUInvariant
import Mathlib

/-
OMALib.KaplanskyUInvariantUInvariantValuesNotSeven — General reusable lemmas harvested from proofs/KaplanskyUInvariant.u_invariant_values.variants.not_seven.lean (family KaplanskyUInvariant). Sample decls: pf4, pf4_qconj, pf4_qmul, pf4_smul, pf4_universal, qconj, qmul, qmulEquiv.

Extracted from the merged file
proofs/KaplanskyUInvariant.u_invariant_values.variants.not_seven.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @Dugongue, proofs/KaplanskyUInvariant.u_invariant_values.variants.not_seven.lean on https://github.com/lefttosolve2/open-math-agents/pull/1833
-/

/-!
# Proof that the u-invariant of a field is never 7

We prove `¬ KaplanskyUInvariant.IsUInvariant 7` (Elman–Lam 1973; Lam 2005, Prop. XI.6.8)
by an elementary algebraic argument over any field `F` of characteristic not `2`:

1. Assume `u(F) = 7`, so there is an anisotropic 7-dimensional diagonal form `w` and every
   8-dimensional diagonal form is isotropic.
2. Since `w ⊥ ⟨det w⟩` has dimension 8, it is isotropic, so `w` represents `-det w`.
   Splitting off its orthogonal complement and rescaling yields an anisotropic 7-dimensional
   form `⟨1, b₀, b₁, b₂, b₃, b₄, b₅⟩` with `b₀ b₁ b₂ b₃ b₄ b₅ = -t²` (`t ≠ 0`).
3. Using Euler's four-square identity and the isotropy of 8-dimensional 3-fold Pfister forms,
   every 2-fold Pfister form `pf4 u v = ⟨1, u, v, u v⟩` (with `u, v ≠ 0`) is universal, and
   hence invariant under nonzero scaling (`s • pf4 u v ≅ pf4 u v`).
4. Setting `s = b₀ b₁ b₂`, the 8-dimensional sum `⟨s, -s⟩ ⊥ γ` (where `γ = ⟨b₀, ..., b₅⟩`)
   decomposes into two scaled 2-fold Pfister forms, hence is isometric to
   `⟨1, -1⟩ ⊥ ⟨u₁, v₁, u₁ v₁, -u₂, -v₂, -u₂ v₂⟩`.
5. Applying 1-dimensional Witt cancellation (via a Householder reflection) twice cancels
   `⟨1, -1⟩ ≅ ⟨s, -s⟩`, giving `γ ≅ ⟨u₁, v₁, u₁ v₁, -u₂, -v₂, -u₂ v₂⟩`.
6. Finally, universality of `pf4 u₁ v₁` yields a representation of `u₂`, producing a nonzero
   isotropic vector of `⟨1⟩ ⊥ γ`, contradicting anisotropy.
-/

namespace OMA_KaplanskyNotSeven

open QuadraticMap QuadraticForm

section Pfister

variable {F : Type} [Field F]

/-- The 2-fold Pfister form `⟨1, u, v, u * v⟩` on `Fin 4 → F`. -/
private def pf4 (u v : F) (x : Fin 4 → F) : F :=
  x 0 ^ 2 + u * x 1 ^ 2 + v * x 2 ^ 2 + u * v * x 3 ^ 2

/-- Multiplication in the quaternion algebra `(-u, -v / F)`. -/
private def qmul (u v : F) (a b : Fin 4 → F) : Fin 4 → F :=
  ![a 0 * b 0 - u * a 1 * b 1 - v * a 2 * b 2 - u * v * a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + v * a 2 * b 3 - v * a 3 * b 2,
    a 0 * b 2 - u * a 1 * b 3 + a 2 * b 0 + u * a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]

/-- Conjugation in the quaternion algebra `(-u, -v / F)`. -/
private def qconj (a : Fin 4 → F) : Fin 4 → F :=
  ![a 0, -a 1, -a 2, -a 3]

private lemma pf4_qconj (u v : F) (a : Fin 4 → F) : pf4 u v (qconj a) = pf4 u v a := by
  simp only [pf4, qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma pf4_qmul (u v : F) (a b : Fin 4 → F) :
    pf4 u v (qmul u v a b) = pf4 u v a * pf4 u v b := by
  simp only [pf4, qmul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma pf4_smul (u v c : F) (a : Fin 4 → F) :
    pf4 u v (c • a) = c ^ 2 * pf4 u v a := by
  simp only [pf4, Pi.smul_apply, smul_eq_mul]
  ring

private lemma qmul_conj_left (u v : F) (p x : Fin 4 → F) :
    qmul u v (qconj p) (qmul u v p x) = (pf4 u v p) • x := by
  funext i
  fin_cases i <;> simp [qmul, qconj, pf4] <;> ring

private lemma qmul_conj_right (u v : F) (p x : Fin 4 → F) :
    qmul u v p (qmul u v (qconj p) x) = (pf4 u v p) • x := by
  funext i
  fin_cases i <;> simp [qmul, qconj, pf4] <;> ring

/-- Left multiplication by `p` as a linear equivalence when `pf4 u v p = s ≠ 0`. -/
private def qmulEquiv (u v s : F) (hs : s ≠ 0) (p : Fin 4 → F) (hp : pf4 u v p = s) :
    (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) where
  toFun := qmul u v p
  map_add' x y := by
    funext i
    fin_cases i <;> simp [qmul] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [qmul] <;> ring
  invFun y := s⁻¹ • qmul u v (qconj p) y
  left_inv x := by
    dsimp only
    have h := qmul_conj_left u v p x
    rw [hp] at h
    rw [h, smul_smul, inv_mul_cancel₀ hs, one_smul]
  right_inv y := by
    dsimp only
    have hsmul : qmul u v p (s⁻¹ • qmul u v (qconj p) y) =
        s⁻¹ • qmul u v p (qmul u v (qconj p) y) := by
      funext i
      fin_cases i <;> simp [qmul] <;> ring
    rw [hsmul, qmul_conj_right, hp, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- If every 8-dimensional diagonal form over `F` is isotropic, then every 2-fold Pfister form
`pf4 u v` with `u, v ≠ 0` is universal. -/
private lemma pf4_universal [NeZero (2 : F)]
    (h8 : ∀ w : Fin 8 → F, ∃ z : Fin 8 → F, z ≠ 0 ∧ weightedSumSquares F w z = 0)
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (c : F) :
    ∃ x : Fin 4 → F, pf4 u v x = c := by
  by_cases hiso : ∃ a : Fin 4 → F, a ≠ 0 ∧ pf4 u v a = 0
  · obtain ⟨a, ha_ne, ha_eq⟩ := hiso
    have hex : ∃ k : Fin 4, a k ≠ 0 := by
      by_contra h
      push Not at h
      exact ha_ne (funext h)
    obtain ⟨k, hk⟩ := hex
    let w4 : Fin 4 → F := ![1, u, v, u * v]
    have hw4 : w4 k ≠ 0 := by
      fin_cases k
      · exact one_ne_zero
      · exact hu
      · exact hv
      · exact mul_ne_zero hu hv
    have hpf4_eq : ∀ x : Fin 4 → F, pf4 u v x = ∑ i : Fin 4, w4 i * x i ^ 2 := by
      intro x
      simp only [pf4, w4, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    let e : Fin 4 → F := Pi.single k (1 : F)
    let t : F := (c - pf4 u v e) / (2 * w4 k * a k)
    refine ⟨t • a + e, ?_⟩
    have hden : 2 * w4 k * a k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (NeZero.ne (2 : F)) hw4) hk
    have hexp : pf4 u v (t • a + e) =
        t ^ 2 * pf4 u v a + 2 * t * (∑ i : Fin 4, w4 i * a i * e i) + pf4 u v e := by
      simp only [hpf4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hcross : ∑ i : Fin 4, w4 i * a i * e i = w4 k * a k := by
      rw [Finset.sum_eq_single k]
      · simp [e]
      · intro i _ hi; simp [e, hi]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    rw [hexp, ha_eq, mul_zero, zero_add, hcross]
    simp only [t]
    field_simp [hden]
    ring
  · push Not at hiso
    let w8 : Fin 8 → F := ![1, u, v, u * v, -c, -c * u, -c * v, -c * u * v]
    obtain ⟨z, hz_ne, hz_eq⟩ := h8 w8
    let a : Fin 4 → F := ![z 0, z 1, z 2, z 3]
    let b : Fin 4 → F := ![z 4, z 5, z 6, z 7]
    have hrel : pf4 u v a - c * pf4 u v b = 0 := by
      have hw8_5 : w8 5 = -c * u := rfl
      have hw8_6 : w8 6 = -c * v := rfl
      have hw8_7 : w8 7 = -c * u * v := rfl
      rw [weightedSumSquares_apply, Fin.sum_univ_eight] at hz_eq
      simp only [smul_eq_mul] at hz_eq
      rw [hw8_5, hw8_6, hw8_7] at hz_eq
      simp only [w8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hz_eq
      simp only [pf4, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination hz_eq
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hpb0 : pf4 u v b = 0 := by simp [pf4, hb0]
      have hpa0 : pf4 u v a = 0 := by rw [hpb0, mul_zero, sub_zero] at hrel; exact hrel
      have ha0 : a = 0 := by_contra fun ha_ne => hiso a ha_ne hpa0
      apply hz_ne
      funext i
      fin_cases i
      · exact congr_fun ha0 0
      · exact congr_fun ha0 1
      · exact congr_fun ha0 2
      · exact congr_fun ha0 3
      · exact congr_fun hb0 0
      · exact congr_fun hb0 1
      · exact congr_fun hb0 2
      · exact congr_fun hb0 3
    have hpb_ne : pf4 u v b ≠ 0 := hiso b hb_ne
    refine ⟨(pf4 u v b)⁻¹ • qmul u v a (qconj b), ?_⟩
    rw [pf4_smul, pf4_qmul, pf4_qconj]
    have hpa : pf4 u v a = c * pf4 u v b := sub_eq_zero.mp hrel
    rw [hpa]
    field_simp [hpb_ne]

end Pfister

section WittCancel

variable {F : Type} [Field F] [NeZero (2 : F)]

/-- 1-dimensional Witt cancellation via a Householder reflection:
if `a * t² + Q₁ x ≅ a * t² + Q₂ y` with `a ≠ 0`, then `Q₁ ≅ Q₂`. -/
private lemma witt_cancel_one {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    (Q₁ : QuadraticForm F V₁) (Q₂ : QuadraticForm F V₂)
    (a : F) (ha : a ≠ 0)
    (E : (F × V₁) ≃ₗ[F] (F × V₂))
    (hE : ∀ p : F × V₁, a * (E p).1 ^ 2 + Q₂ (E p).2 = a * p.1 ^ 2 + Q₁ p.2) :
    ∃ E' : V₁ ≃ₗ[F] V₂, ∀ x : V₁, Q₂ (E' x) = Q₁ x := by
  let Q1t : QuadraticForm F (F × V₁) :=
    (a • (QuadraticMap.sq (R := F))).prod Q₁
  let Q2t : QuadraticForm F (F × V₂) :=
    (a • (QuadraticMap.sq (R := F))).prod Q₂
  have hQ1t : ∀ p : F × V₁, Q1t p = a * p.1 ^ 2 + Q₁ p.2 := by
    intro p; simp [Q1t, _root_.sq]
  have hQ2t : ∀ q : F × V₂, Q2t q = a * q.1 ^ 2 + Q₂ q.2 := by
    intro q; simp [Q2t, _root_.sq]
  have hEt : ∀ p : F × V₁, Q2t (E p) = Q1t p := fun p => by rw [hQ2t, hQ1t, hE]
  let B2 := QuadraticMap.polarBilin Q2t
  have hB2_add : ∀ x y : F × V₂, Q2t (x + y) = Q2t x + Q2t y + B2 x y := fun x y => by
    simp only [B2, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    ring
  have hB2_diag : ∀ z : F × V₂, B2 z z = 2 * Q2t z := fun z => by
    simp only [B2, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    have h2z : z + z = (2 : F) • z := by rw [two_smul]
    rw [h2z, QuadraticMap.map_smul Q2t, smul_eq_mul]
    ring
  have hB2_symm : ∀ x y : F × V₂, B2 x y = B2 y x := fun x y => by
    simp only [B2, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, add_comm]
    ring
  let e1 : F × V₁ := (1, 0)
  let e2 : F × V₂ := (1, 0)
  let w : F × V₂ := E e1
  have hQe2 : Q2t e2 = a := by simp [hQ2t, e2]
  have hQw : Q2t w = a := by rw [show w = E e1 from rfl, hEt, hQ1t]; simp [e1]
  have hpar : Q2t (e2 + w) + Q2t (e2 - w) = 4 * a := by
    have h1 := hB2_add e2 w
    have h2 := hB2_add e2 (-w)
    rw [QuadraticMap.map_neg Q2t, map_neg] at h2
    rw [sub_eq_add_neg]
    linear_combination h1 + h2 + 2 * hQe2 + 2 * hQw
  have h4a : (4 : F) * a ≠ 0 := by
    have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
    have h4 : (4 : F) = 2 * 2 := by ring
    rw [h4]
    exact mul_ne_zero (mul_ne_zero h2 h2) ha
  have hsign : ∃ ε : F, ε ^ 2 = 1 ∧ Q2t (e2 - ε • w) ≠ 0 := by
    by_cases hp : Q2t (e2 + w) ≠ 0
    · refine ⟨-1, by ring, ?_⟩
      simpa [sub_eq_add_neg] using hp
    · push Not at hp
      refine ⟨1, by ring, ?_⟩
      rw [one_smul]
      intro hm
      rw [hp, hm, add_zero] at hpar
      exact h4a hpar.symm
  obtain ⟨ε, hε2, hu_ne⟩ := hsign
  have hε_mul : ε * ε = 1 := by simpa [_root_.sq] using hε2
  let u : F × V₂ := e2 - ε • w
  have hu_ne' : Q2t u ≠ 0 := hu_ne
  let R : (F × V₂) →ₗ[F] (F × V₂) :=
    LinearMap.id - ((Q2t u)⁻¹ • (B2 u)).smulRight u
  have hR_apply : ∀ z : F × V₂, R z = z - (B2 u z / Q2t u) • u := by
    intro z
    simp only [R, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hR_inv : ∀ z : F × V₂, R (R z) = z := by
    intro z
    rw [hR_apply, hR_apply, map_sub (B2 u), map_smul (B2 u), smul_eq_mul, hB2_diag]
    have hcoeff : (B2 u z - B2 u z / Q2t u * (2 * Q2t u)) / Q2t u = -(B2 u z / Q2t u) := by
      field_simp [hu_ne']; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hR_iso : ∀ z : F × V₂, Q2t (R z) = Q2t z := by
    intro z
    rw [hR_apply, sub_eq_add_neg, hB2_add, QuadraticMap.map_neg Q2t, QuadraticMap.map_smul Q2t,
      smul_eq_mul, map_neg (B2 z), map_smul (B2 z), smul_eq_mul, hB2_symm z u]
    field_simp [hu_ne']
    ring
  have hRw : R w = ε • e2 := by
    have hQu : Q2t u = 2 * a - ε * B2 e2 w := by
      have : u = e2 + (-(ε • w)) := by simp [u, sub_eq_add_neg]
      rw [this, hB2_add, QuadraticMap.map_neg Q2t, QuadraticMap.map_smul Q2t, smul_eq_mul,
        hε_mul, one_mul, hQe2, hQw, map_neg (B2 e2), map_smul (B2 e2), smul_eq_mul]
      ring
    have hBuw : B2 u w = B2 e2 w - 2 * ε * a := by
      have h1 : B2 (e2 - ε • w) w = B2 e2 w - ε * B2 w w := by
        simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [show u = e2 - ε • w from rfl, h1, hB2_diag, hQw]
      ring
    have hratio : B2 u w / Q2t u = -ε := by
      rw [div_eq_iff hu_ne', hQu, hBuw]
      linear_combination (-B2 e2 w) * hε2
    rw [hR_apply, hratio, neg_smul, sub_neg_eq_add]
    simp only [u, smul_sub, smul_smul, hε_mul, one_smul]
    abel
  let R_equiv : (F × V₂) ≃ₗ[F] (F × V₂) :=
    LinearEquiv.ofLinearMap R R (LinearMap.ext hR_inv) (LinearMap.ext hR_inv)
  let S_equiv : (F × V₂) ≃ₗ[F] (F × V₂) :=
    { toFun := fun z => ε • R_equiv z
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by rw [map_smul, smul_comm]; rfl
      invFun := fun z => ε • R_equiv.symm z
      left_inv := fun z => by
        change ε • R (ε • R z) = z
        rw [map_smul, smul_smul, hε_mul, one_smul, hR_inv]
      right_inv := fun z => by
        change ε • R (ε • R z) = z
        rw [map_smul, smul_smul, hε_mul, one_smul, hR_inv] }
  let E1 : (F × V₁) ≃ₗ[F] (F × V₂) := E.trans S_equiv
  have hE1_iso : ∀ p : F × V₁, Q2t (E1 p) = Q1t p := by
    intro p
    show Q2t (ε • R (E p)) = Q1t p
    rw [QuadraticMap.map_smul Q2t, smul_eq_mul, hε_mul, one_mul, hR_iso, hEt]
  have hE1_e1 : E1 e1 = e2 := by
    show ε • R w = e2
    rw [hRw, smul_smul, hε_mul, one_smul]
  have hE1_fst : ∀ x : V₁, (E1 (0, x)).1 = 0 := by
    intro x
    have h1 := hE1_iso (e1 + (0, x))
    rw [map_add, hE1_e1] at h1
    have hL : Q2t (e2 + E1 (0, x)) = a * (1 + (E1 (0, x)).1) ^ 2 + Q₂ (E1 (0, x)).2 := by
      rw [hQ2t]; simp [e2]
    have hR : Q1t (e1 + (0, x)) = a + Q₁ x := by
      rw [hQ1t]; simp [e1]
    have h0 := hE1_iso (0, x)
    rw [hQ2t, hQ1t] at h0
    have h0' : a * (E1 (0, x)).1 ^ 2 + Q₂ (E1 (0, x)).2 = Q₁ x := by
      linear_combination h0
    rw [hL, hR] at h1
    have h2a : 2 * a * (E1 (0, x)).1 = 0 := by linear_combination h1 - h0'
    exact (mul_eq_zero.mp h2a).resolve_left (mul_ne_zero (NeZero.ne (2 : F)) ha)
  have hE1_symm_fst : ∀ y : V₂, (E1.symm (0, y)).1 = 0 := by
    intro y
    have h1 := hE1_iso (e1 + E1.symm (0, y))
    rw [map_add, hE1_e1, E1.apply_symm_apply] at h1
    have hL : Q2t (e2 + (0, y)) = a + Q₂ y := by rw [hQ2t]; simp [e2]
    have hR : Q1t (e1 + E1.symm (0, y)) =
        a * (1 + (E1.symm (0, y)).1) ^ 2 + Q₁ (E1.symm (0, y)).2 := by
      rw [hQ1t]; simp [e1]
    have h0 := hE1_iso (E1.symm (0, y))
    rw [E1.apply_symm_apply, hQ2t, hQ1t] at h0
    have h0' : Q₂ y = a * (E1.symm (0, y)).1 ^ 2 + Q₁ (E1.symm (0, y)).2 := by
      linear_combination h0
    rw [hL, hR] at h1
    have h2a : 2 * a * (E1.symm (0, y)).1 = 0 := by linear_combination h0' - h1
    exact (mul_eq_zero.mp h2a).resolve_left (mul_ne_zero (NeZero.ne (2 : F)) ha)
  refine ⟨{
    toFun := fun x => (E1 (0, x)).2
    map_add' := fun x y => by
      have : ((0 : F), x + y) = (0, x) + (0, y) := by ext <;> simp
      rw [this, map_add]; rfl
    map_smul' := fun c x => by
      have : ((0 : F), c • x) = c • (0, x) := by ext <;> simp
      rw [this, map_smul]; rfl
    invFun := fun y => (E1.symm (0, y)).2
    left_inv := fun x => by
      dsimp only
      have h : ((0 : F), (E1 (0, x)).2) = E1 (0, x) := Prod.ext (hE1_fst x).symm rfl
      rw [h, E1.symm_apply_apply]
    right_inv := fun y => by
      dsimp only
      have h : ((0 : F), (E1.symm (0, y)).2) = E1.symm (0, y) :=
        Prod.ext (hE1_symm_fst y).symm rfl
      rw [h, E1.apply_symm_apply] }, ?_⟩
  intro x
  have h := hE1_iso (0, x)
  rw [hQ2t, hQ1t, hE1_fst x] at h
  simpa using h

end WittCancel

end OMA_KaplanskyNotSeven
