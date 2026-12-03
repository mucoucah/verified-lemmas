/-
Verified-lemmas library: Lemmas/Ours/Ku.lean
Original math authors: Statement: Kuo-Han Ku (arXiv:2606.12880, Conjecture 5.1 / catalogue 2606.12880-03). The square-sum argument was already known informally: Pettersen 2002 (rec.puzzles modular queens page), raised in Javiops/open-lemma issue #6.
Lean formalization: Thiago Campos (ORCID 0009-0002-7393-953X); AI-assisted drafting. A formalization of a known informal proof, not a new result.
Licence: Apache-2.0 (Apache-2.0)
Original source: https://arxiv.org/abs/2606.12880 https://www.rec-puzzles.org/competition/games/chess/modular.queens.html https://github.com/Javiops/open-lemma/issues/6
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: ledger row id cm:2606.12880-03 (local ledger; not yet public)
Original file sha256: b2e9f12e7e5070a048f91d897f918371091376659c8896dc353f5dbd5a91c9e1
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
/-
Closed Math problem 2606.12880-03 (source: Closed Math / Javiops/open-lemma @bd05c6f, Apache-2.0).
Problem due to Kuo-Han Ku, "Monochromatic k in a row", arXiv:2606.12880, Section 5,
"Conjecture (Restatement of Conjecture 5.1)":
  "For every k ∈ 3ℕ, there is no subset A ⊆ (ℤ/kℤ)² satisfying |L ∩ A| = 2 for every
   axis-parallel or diagonal line L."
Lines are the k-lines of the toric k-board of shape (k,k) (paper, Section 2):
  L' = { p + [0,k-1]·d : p ∈ (ℤ/kℤ)², d ∈ {-1,0,1}² \ {0} }.
Statement written by us (Grok Bot executor); solver credit undecided (Thiago's decision).
-/
import Mathlib

open Finset

namespace ClosedMath.Ku

variable {k : ℕ}

/-- The k-line `p + [0,k-1]·d` of the toric k-board (ℤ/kℤ)². -/
def kLine (k : ℕ) (p d : ZMod k × ZMod k) : Finset (ZMod k × ZMod k) :=
  (Finset.range k).image fun t : ℕ => p + (t : ZMod k) • d

/-- `d` is a direction in `{-1,0,1}² \ {0}` (viewed in (ℤ/kℤ)²). -/
def IsDir (k : ℕ) (d : ZMod k × ZMod k) : Prop :=
  ∃ a b : ℤ, a ∈ ({-1, 0, 1} : Set ℤ) ∧ b ∈ ({-1, 0, 1} : Set ℤ) ∧ (a, b) ≠ (0, 0) ∧
    d = ((a : ZMod k), (b : ZMod k))

/-- `L` is a k-line (axis-parallel or diagonal line) of the toric board. -/
def IsLine (k : ℕ) (L : Finset (ZMod k × ZMod k)) : Prop :=
  ∃ p d, IsDir k d ∧ L = kLine k p d

/-- The (restated) conjecture of Ku, arXiv:2606.12880 (Closed Math 2606.12880-03). -/
def Statement : Prop :=
  ∀ k : ℕ, 3 ∣ k → 0 < k →
    ¬ ∃ A : Finset (ZMod k × ZMod k), ∀ L, IsLine k L → (A ∩ L).card = 2

/-! ### Proof -/

lemma mem_kLine_iff_exists [NeZero k] (p d q : ZMod k × ZMod k) :
    q ∈ kLine k p d ↔ ∃ t : ZMod k, q = p + t • d := by
  constructor
  · intro h
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    refine Finset.mem_image.mpr ⟨t.val, Finset.mem_range.mpr (ZMod.val_lt t), ?_⟩
    simp

/-- Fibre lemma: if every fibre of `g` meets `A` in exactly 2 points, the sum of `g²`
over `A` is twice the sum of all squares. -/
lemma sum_sq_of_fibres [NeZero k] (A : Finset (ZMod k × ZMod k))
    (g : ZMod k × ZMod k → ZMod k)
    (hg : ∀ c : ZMod k, (A.filter fun q => g q = c).card = 2) :
    ∑ q ∈ A, (g q) ^ 2 = 2 * ∑ c : ZMod k, c ^ 2 := by
  rw [← Finset.sum_fiberwise A g (fun q => (g q) ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => c ^ 2) (fun q hq => by
    rw [(Finset.mem_filter.mp hq).2])]
  simp [hg c]

lemma filter_eq_inter [NeZero k] (A : Finset (ZMod k × ZMod k))
    (g : ZMod k × ZMod k → ZMod k) (c : ZMod k) (p d : ZMod k × ZMod k)
    (h : ∀ q, g q = c ↔ ∃ t : ZMod k, q = p + t • d) :
    A.filter (fun q => g q = c) = A ∩ kLine k p d := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_inter, mem_kLine_iff_exists, h]

lemma sum_range_sq (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma sum_zmod_sq [NeZero k] :
    ∑ c : ZMod k, c ^ 2 = ((∑ i ∈ Finset.range k, i ^ 2 : ℕ) : ZMod k) := by
  push_cast
  symm
  refine Finset.sum_nbij (fun i : ℕ => (i : ZMod k)) (by simp) ?_ ?_ (by simp)
  · intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have := congrArg ZMod.val hab
    simpa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] using this
  · intro c _
    exact ⟨c.val, by simp [ZMod.val_lt], by simp⟩

theorem statement_true : Statement := by
  intro k h3 hk
  have : NeZero k := ⟨hk.ne'⟩
  rintro ⟨A, hA⟩
  have hline : ∀ (p d : ZMod k × ZMod k), IsDir k d → (A ∩ kLine k p d).card = 2 :=
    fun p d hd => hA _ ⟨p, d, hd, rfl⟩
  -- the four fibrations
  have h1 : ∀ c : ZMod k, (A.filter fun q => q.1 = c).card = 2 := by
    intro c
    rw [filter_eq_inter A _ c (c, 0) (0, 1)]
    · exact hline _ _ ⟨0, 1, by simp, by simp, by simp, by simp⟩
    · intro q
      constructor
      · intro hq; exact ⟨q.2, by ext <;> simp [hq]⟩
      · rintro ⟨t, rfl⟩; simp
  have h2 : ∀ c : ZMod k, (A.filter fun q => q.2 = c).card = 2 := by
    intro c
    rw [filter_eq_inter A _ c (0, c) (1, 0)]
    · exact hline _ _ ⟨1, 0, by simp, by simp, by simp, by simp⟩
    · intro q
      constructor
      · intro hq; exact ⟨q.1, by ext <;> simp [hq]⟩
      · rintro ⟨t, rfl⟩; simp
  have h3' : ∀ c : ZMod k, (A.filter fun q => q.1 + q.2 = c).card = 2 := by
    intro c
    rw [filter_eq_inter A _ c (c, 0) (1, -1)]
    · exact hline _ _ ⟨1, -1, by simp, by simp, by simp, by simp⟩
    · intro q
      constructor
      · intro hq; exact ⟨q.1 - c, by ext <;> simp <;> first | linear_combination hq | linear_combination -hq⟩
      · rintro ⟨t, rfl⟩; simp
  have h4 : ∀ c : ZMod k, (A.filter fun q => q.1 - q.2 = c).card = 2 := by
    intro c
    rw [filter_eq_inter A _ c (c, 0) (1, 1)]
    · exact hline _ _ ⟨1, 1, by simp, by simp, by simp, by simp⟩
    · intro q
      constructor
      · intro hq; exact ⟨q.2, by ext <;> simp <;> first | linear_combination hq | linear_combination -hq⟩
      · rintro ⟨t, rfl⟩; simp
  set T := ∑ c : ZMod k, c ^ 2 with hT
  have s1 := sum_sq_of_fibres A _ h1
  have s2 := sum_sq_of_fibres A _ h2
  have s3 := sum_sq_of_fibres A _ h3'
  have s4 := sum_sq_of_fibres A _ h4
  have key : ∑ q ∈ A, (q.1 + q.2) ^ 2 + ∑ q ∈ A, (q.1 - q.2) ^ 2
      = 2 * ∑ q ∈ A, q.1 ^ 2 + 2 * ∑ q ∈ A, q.2 ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [s1, s2, s3, s4] at key
  have hS : ∑ x ∈ Finset.range k, ((x : ℕ) : ZMod k) ^ 2 = ∑ c : ZMod k, c ^ 2 := by
    simp [sum_zmod_sq]
  have h4T : ((4 * ∑ i ∈ Finset.range k, i ^ 2 : ℕ) : ZMod k) = 0 := by
    push_cast
    rw [hS]
    linear_combination -key
  rw [ZMod.natCast_eq_zero_iff] at h4T
  -- arithmetic contradiction: k = 3(j+1)
  obtain ⟨m, rfl⟩ := h3
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hs := sum_range_sq (3 * j + 2)
  rw [show 3 * j + 2 + 1 = 3 * (j + 1) by ring] at hs
  obtain ⟨c, hc⟩ := h4T
  have e : 6 * (3 * (j + 1)) * c = 4 * ((3 * j + 2) * (3 * (j + 1)) * (2 * (3 * j + 2) + 1)) := by
    rw [← hs]; first | linarith | nlinarith [hc]
  have e2 : 3 * c = 36 * (j * j) + 54 * j + 20 := by
    have hpos : 0 < 3 * (j + 1) := by omega
    have : (3 * (j + 1)) * (6 * c) = (3 * (j + 1)) * (4 * ((3 * j + 2) * (2 * (3 * j + 2) + 1))) := by
      linarith [e]
    have := Nat.eq_of_mul_eq_mul_left hpos this
    nlinarith [this]
  omega

/-! ### Sanity checks -/

/-- k = 3 instance. -/
example : ¬ ∃ A : Finset (ZMod 3 × ZMod 3), ∀ L, IsLine 3 L → (A ∩ L).card = 2 :=
  statement_true 3 (dvd_refl 3) (by norm_num)

/-- The column through `(c,0)` in direction `(0,1)` is a line, and it is the full column. -/
example (c : ZMod 5) : IsLine 5 (kLine 5 (c, 0) (0, 1)) ∧
    kLine 5 (c, 0) (0, 1) = Finset.univ.filter (fun q : ZMod 5 × ZMod 5 => q.1 = c) := by
  refine ⟨⟨_, _, ⟨0, 1, by simp, by simp, by simp, by simp⟩, rfl⟩, ?_⟩
  ext q
  rw [mem_kLine_iff_exists]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩; simp
  · intro hq; exact ⟨q.2, by ext <;> simp [hq]⟩

/-- Non-vacuity: for k = 5 (not divisible by 3) such a set exists, namely
`A = {(x, 2x)} ∪ {(x, 2x+1)}`; so the definitions are not trivially unsatisfiable and the
hypothesis `3 ∣ k` matters (paper: D(k,(ℤ/kℤ)²) = 1 - 2/k when 3 ∤ k). -/
theorem k5_exists : ∃ A : Finset (ZMod 5 × ZMod 5), ∀ L, IsLine 5 L → (A ∩ L).card = 2 := by
  refine ⟨Finset.univ.filter (fun q : ZMod 5 × ZMod 5 => q.2 = 2 * q.1 ∨ q.2 = 2 * q.1 + 1), ?_⟩
  rintro L ⟨p, d, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
  have key : ∀ p : ZMod 5 × ZMod 5, ∀ d ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1),
      (-1, 1), (-1, -1)} : Finset (ZMod 5 × ZMod 5)),
      (Finset.univ.filter (fun q : ZMod 5 × ZMod 5 => q.2 = 2 * q.1 ∨ q.2 = 2 * q.1 + 1) ∩
        kLine 5 p d).card = 2 := by decide
  apply key
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | simp

end ClosedMath.Ku

#print axioms ClosedMath.Ku.statement_true
#print axioms ClosedMath.Ku.k5_exists
