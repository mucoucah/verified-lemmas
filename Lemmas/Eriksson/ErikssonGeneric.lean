/-
Verified-lemmas library: Lemmas/Eriksson/ErikssonGeneric.lean
Credit (as recorded in the harvest): Lluis Eriksson
Licence: MIT (MIT (code) / CC-BY-4.0 (paper))
Original source: https://github.com/lluiseriksson/abundant-factoring-sharp-exponents-and-endpoint
Problem page: MISSING (not derivable from local metadata)
Problem-status ledger row: MISSING (no public ledger row yet)
Links found in the original file header: https://github.com/lluiseriksson/abundant-factoring-sharp-exponents-and-endpoint
Original file sha256: 03f4ab64a3a20407b556380db3d8b99a641f32c7d5c3ca6bd72de6d37a99d4a4
Checked with leanprover/lean4:v4.33.1, Mathlib 0df444a360ea, formal-conjectures 9097e2f90e66; standard axioms only (see INDEX.tsv).
Not a Mathlib PR. The original file content follows unchanged.
-/
-- Extracted from https://github.com/lluiseriksson/abundant-factoring-sharp-exponents-and-endpoint (commit 688c2d6, MIT).
-- Author: Lluis Eriksson. Theorem blocks copied unmodified (no imports); checked on Lean v4.33.1 + Mathlib (our toolchain).
-- Content is elementary Nat arithmetic; the repo as a whole is UNVERIFIED as a source of research claims.

namespace AbundantFactoring

/--
Theorem 1: Core odd-prime tail inequality for ALL `J >= 2`:
`3^{-(J+1)} + (1/6) * 5^{-(J-1)} < 2^{-(J+1)}`, cleared of denominators as
`2^(J+1) * (6 * 5^(J-1) + 3^(J+1)) < 6 * 3^(J+1) * 5^(J-1)`.
Proved constructively by induction on `J >= 2`.
-/
theorem odd_prime_tail_strict_bound (J : Nat) (hJ : 2 ≤ J) :
    2 ^ (J + 1) * (6 * 5 ^ (J - 1) + 3 ^ (J + 1)) < 6 * 3 ^ (J + 1) * 5 ^ (J - 1) := by
  induction J with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · have hm1 : m = 1 := by omega
      subst hm1
      decide
    · have hm2 : 2 ≤ m := by omega
      have hih := ih hm2
      have hm1 : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hm1]
      have hL : 2 ^ (m + 2) * (6 * 5 ^ (m - 1 + 1) + 3 ^ (m + 2))
          ≤ 10 * (2 ^ (m + 1) * (6 * 5 ^ (m - 1) + 3 ^ (m + 1))) := by
        rw [Nat.pow_succ 2 (m + 1), Nat.pow_succ 5 (m - 1), Nat.pow_succ 3 (m + 1)]
        have h1 : 2 ^ (m + 1) * 2 * (6 * (5 ^ (m - 1) * 5) + 3 ^ (m + 1) * 3)
            ≤ 2 ^ (m + 1) * 2 * (5 * (6 * 5 ^ (m - 1) + 3 ^ (m + 1))) := by
          apply Nat.mul_le_mul_left
          rw [Nat.mul_add]
          have ha : 6 * (5 ^ (m - 1) * 5) = 5 * (6 * 5 ^ (m - 1)) := by ac_rfl
          have hb : 3 ^ (m + 1) * 3 ≤ 5 * 3 ^ (m + 1) := by
            rw [Nat.mul_comm (3 ^ (m + 1)) 3]
            exact Nat.mul_le_mul_right (3 ^ (m + 1)) (by decide)
          omega
        have h2 : 2 ^ (m + 1) * 2 * (5 * (6 * 5 ^ (m - 1) + 3 ^ (m + 1)))
            = 10 * (2 ^ (m + 1) * (6 * 5 ^ (m - 1) + 3 ^ (m + 1))) := by
          have h25 : 2 * 5 = 10 := rfl
          calc 2 ^ (m + 1) * 2 * (5 * (6 * 5 ^ (m - 1) + 3 ^ (m + 1)))
              = (2 * 5) * (2 ^ (m + 1) * (6 * 5 ^ (m - 1) + 3 ^ (m + 1))) := by ac_rfl
            _ = 10 * (2 ^ (m + 1) * (6 * 5 ^ (m - 1) + 3 ^ (m + 1))) := by rw [h25]
        omega
      have hR : 10 * (6 * 3 ^ (m + 1) * 5 ^ (m - 1))
          ≤ 6 * 3 ^ (m + 2) * 5 ^ (m - 1 + 1) := by
        rw [Nat.pow_succ 3 (m + 1), Nat.pow_succ 5 (m - 1)]
        have heq : 6 * (3 ^ (m + 1) * 3) * (5 ^ (m - 1) * 5)
            = 15 * (6 * 3 ^ (m + 1) * 5 ^ (m - 1)) := by
          have h35 : 3 * 5 = 15 := rfl
          calc 6 * (3 ^ (m + 1) * 3) * (5 ^ (m - 1) * 5)
              = (3 * 5) * (6 * 3 ^ (m + 1) * 5 ^ (m - 1)) := by ac_rfl
            _ = 15 * (6 * 3 ^ (m + 1) * 5 ^ (m - 1)) := by rw [h35]
        rw [heq]
        exact Nat.mul_le_mul_right _ (by decide)
      have hlt : 10 * (2 ^ (m + 1) * (6 * 5 ^ (m - 1) + 3 ^ (m + 1)))
          < 10 * (6 * 3 ^ (m + 1) * 5 ^ (m - 1)) :=
        Nat.mul_lt_mul_of_pos_left hih (by decide)
      exact Nat.lt_of_le_of_lt hL (Nat.lt_of_lt_of_le hlt hR)


/--
Theorem 2: Termwise domination of odd prime powers `m >= 5` by the telescoping odd-square series:
for every `m >= 5` and `J >= 2`, `5^(J-1) * ((m - 2) * m) <= m^(J+1)`.
-/
theorem odd_power_dominates_telescope_term (m J : Nat) (hm : 5 ≤ m) (hJ : 2 ≤ J) :
    5 ^ (J - 1) * ((m - 2) * m) ≤ m ^ (J + 1) := by
  have h1 : 5 ^ (J - 1) ≤ m ^ (J - 1) := Nat.pow_le_pow_left hm (J - 1)
  have h2 : (m - 2) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
  have h3 : m ^ (J - 1) * (m * m) = m ^ (J + 1) := by
    have he : J + 1 = (J - 1) + 2 := by omega
    rw [he, Nat.pow_add, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  calc 5 ^ (J - 1) * ((m - 2) * m)
      ≤ m ^ (J - 1) * (m * m) := Nat.mul_le_mul h1 h2
    _ = m ^ (J + 1) := h3


/--
Theorem 4: Exact floor-recovery criterion for Shunia Lemma 3.2:
if `phi * sig <= wPow` and `wPow < (phi + 1) * sig` (`0 < sig`), then `wPow / sig = phi`.
-/
theorem floor_recovery_from_bracket (wPow sig phi : Nat) (hsig : 0 < sig)
    (hlo : phi * sig ≤ wPow) (hhi : wPow < (phi + 1) * sig) :
    wPow / sig = phi := by
  have h1 : phi ≤ wPow / sig := (Nat.le_div_iff_mul_le hsig).mpr hlo
  have h2 : wPow / sig < phi + 1 := (Nat.div_lt_iff_lt_mul hsig).mpr hhi
  omega


/--
Theorem 17: Constructive global AM-GM optimality of the prime-power cutoff `α = sqrt(2)`:
for every positive rational `α = a / b`, `(α/2 + 1/α)^2 ≥ 2` (equivalently
`8 * (a * b)^2 ≤ (a^2 + 2 * b^2)^2`), proving the smooth-PNT deficit functional
`F(α) = 1 - α/2 - 1/α` attains its unique global maximum `1 - sqrt(2)` at `α = sqrt(2)`.
-/
private theorem four_mul_le_sq_sum_le (u d : Nat) :
    4 * u * (u + d) ≤ (u + (u + d)) * (u + (u + d)) := by
  have h1 : u + (u + d) = 2 * u + d := by omega
  rw [h1, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have a1 : 2 * u * (2 * u) = 4 * u * u := by
    calc 2 * u * (2 * u) = (2 * 2) * (u * u) := by ac_rfl
      _ = 4 * u * u := by ac_rfl
  have a2 : d * (2 * u) = 2 * u * d := Nat.mul_comm d (2 * u)
  have a3 : 2 * u * d + 2 * u * d = 4 * u * d := by
    calc 2 * u * d + 2 * u * d = 2 * (u * d) + 2 * (u * d) := by rw [Nat.mul_assoc]
      _ = (2 + 2) * (u * d) := by rw [← Nat.add_mul]
      _ = 4 * u * d := by ac_rfl
  omega


private theorem four_mul_le_sq_sum (u v : Nat) :
    4 * u * v ≤ (u + v) * (u + v) := by
  cases Nat.le_total u v with
  | inl h =>
    have hv : v = u + (v - u) := by omega
    rw [hv]
    exact four_mul_le_sq_sum_le u (v - u)
  | inr h =>
    have hu : u = v + (u - v) := by omega
    have hcomm1 : 4 * u * v = 4 * v * u := by ac_rfl
    have hcomm2 : u + v = v + u := Nat.add_comm u v
    rw [hcomm1, hcomm2, hu]
    exact four_mul_le_sq_sum_le v (u - v)


theorem optimal_prime_power_cutoff_sqrt2 (a b : Nat) :
    8 * (a * b) * (a * b) ≤ (a * a + 2 * (b * b)) * (a * a + 2 * (b * b)) := by
  have h := four_mul_le_sq_sum (a * a) (2 * (b * b))
  have hlhs : 4 * (a * a) * (2 * (b * b)) = 8 * (a * b) * (a * b) := by
    calc 4 * (a * a) * (2 * (b * b)) = (4 * 2) * ((a * b) * (a * b)) := by ac_rfl
      _ = 8 * (a * b) * (a * b) := by ac_rfl
  rw [hlhs] at h
  exact h


/--
Theorem 20: Exact invertibility-from-rounding implication `l <= 2 * B^l` for all `l >= 0, B >= 2`.
-/
theorem rounding_implies_invertibility (l B : Nat) (hB : 2 ≤ B) :
    l ≤ 2 * B ^ l := by
  induction l with
  | zero => omega
  | succ m ih =>
    have hpow : B ^ (m + 1) = B ^ m * B := Nat.pow_succ B m
    have h2 : 2 * B ^ m ≤ B ^ m * B := by
      rw [Nat.mul_comm 2 (B ^ m)]
      exact Nat.mul_le_mul_left (B ^ m) hB
    have hpos : 1 ≤ B ^ m := Nat.one_le_pow m B (by omega)
    rw [hpow]
    omega


/--
Theorem 5: Exact sharpness failure criterion for Shunia Lemma 3.2 on `w = 2 * p`:
whenever `2^(J+1) <= phi`, `(phi + 1) * (2^(J+1) - 1) < phi * 2^(J+1)`.
-/
theorem lemma32_sharpness_failure_criterion (phi J : Nat) (h : 2 ^ (J + 1) ≤ phi) :
    (phi + 1) * (2 ^ (J + 1) - 1) < phi * 2 ^ (J + 1) := by
  have hpos : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
  have h1 : (phi + 1) * (2 ^ (J + 1) - 1) + (phi + 1) = (phi + 1) * 2 ^ (J + 1) := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
  have h2 : (phi + 1) * 2 ^ (J + 1) = phi * 2 ^ (J + 1) + 2 ^ (J + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega


end AbundantFactoring
