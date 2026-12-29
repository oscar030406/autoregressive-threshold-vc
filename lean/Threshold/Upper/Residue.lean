module

public import Threshold.Upper.Counting
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-! Finite residues of rounded coefficients separate bounded normalized scores. -/

@[expose] public section

namespace Threshold

open Finset

/-- Coordinate precision in units of the chosen gap scale. -/
def precision (D C : ℕ) : ℕ := 8 * D * (C + 1)

/-- The alphabet for a single coordinate at a single scale. -/
def alphabet (D C : ℕ) : ℕ := precision D C * (8 * (C + 1))

/-- The floor residue of a normalized coordinate. -/
noncomputable def digit (D C : ℕ) (hD : 0 < D) (x : ℝ) : Fin (alphabet D C) :=
  let z := ⌊(precision D C : ℝ) * x⌋
  have h : 0 < (alphabet D C : ℤ) := by unfold alphabet precision; positivity
  ⟨(z % (alphabet D C : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ h.ne')).mpr (Int.emod_lt_of_pos _ h)⟩

private lemma digit_approx (D C : ℕ) (hD : 0 < D) (x y : ℝ)
    (he : digit D C hD x = digit D C hD y) :
    ∃ k : ℤ, |(precision D C : ℝ) * (x - y) - alphabet D C * (k : ℝ)| ≤ 1 := by
  let Q := (precision D C : ℝ)
  let N := (alphabet D C : ℤ)
  have hp : 0 < N := by unfold N alphabet precision; positivity
  have rem : (⌊Q * x⌋ % N).toNat = (⌊Q * y⌋ % N).toNat := congrArg Fin.val he
  have rem' := congrArg Int.ofNat rem
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')] at rem'
  let k := ⌊Q * x⌋ / N - ⌊Q * y⌋ / N
  have heq : N * k = ⌊Q * x⌋ - ⌊Q * y⌋ := by
    rw [show k = _ from rfl, mul_sub]
    linarith [Int.emod_add_mul_ediv ⌊Q * x⌋ N, Int.emod_add_mul_ediv ⌊Q * y⌋ N]
  have heq' : (alphabet D C : ℝ) * (k : ℝ) = (⌊Q * x⌋ : ℝ) - (⌊Q * y⌋ : ℝ) := by
    unfold N at heq
    exact_mod_cast heq
  refine ⟨k, ?_⟩
  rw [heq', abs_le]
  change -1 ≤ Q * (x - y) - _ ∧ Q * (x - y) - _ ≤ 1
  constructor <;> linarith [Int.floor_le (Q*x), Int.floor_le (Q*y),
    Int.lt_floor_add_one (Q*x), Int.lt_floor_add_one (Q*y)]

/-- Equal coordinate records preclude a normalized difference in the interval
from 1/(C+1) through 4C for any integer test of height at most four. -/
theorem residue_separates {J : Type} [Fintype J] (D C : ℕ)
    (hD : 0 < D) (hd : Fintype.card J = D) (u v : J → ℝ) (b : J → ℤ)
    (hb : ∀ i, |(b i : ℝ)| ≤ 4)
    (he : ∀ i, digit D C hD (u i) = digit D C hD (v i))
    (z : ℝ) (hz : z = ∑ i, (b i : ℝ) * (u i - v i))
    (lo : 1 ≤ ((C : ℝ) + 1) * z) (hi : z ≤ 4 * C) : False := by
  choose k hk using fun i => digit_approx D C hD (u i) (v i) (he i)
  let Q := (precision D C : ℝ)
  let N := (alphabet D C : ℝ)
  let a : ℤ := ∑ i, b i * k i
  have close : |Q * z - N * (a : ℝ)| ≤ 4 * (D : ℝ) := by
    rw [hz]
    unfold a
    rw [Int.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (g := fun _ => (4 : ℝ)) ?_).trans_eq ?_
    · intro i _
      rw [Int.cast_mul, show Q * ((b i : ℝ) * (u i - v i)) - N * ((b i : ℝ) * k i) =
        b i * (Q * (u i - v i) - N * k i) by ring, abs_mul]
      exact (mul_le_mul (hb i) (hk i) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    · simp [hd, mul_comm]
  have dp : 0 < (D : ℝ) := by positivity
  have qeq : Q = 8 * D * ((C : ℝ) + 1) := by unfold Q precision; push_cast; rfl
  have neq : N = Q * (8 * ((C : ℝ) + 1)) := by unfold N Q alphabet; push_cast; rfl
  have qp : 0 < Q := by rw [qeq]; positivity
  have np : 0 < N := by rw [neq]; positivity
  have lower : 8 * (D : ℝ) ≤ Q * z := by
    rw [qeq, mul_assoc]
    simpa using mul_le_mul_of_nonneg_left lo (show 0 ≤ 8 * (D : ℝ) by positivity)
  have upper : Q * z + 8 * (D : ℝ) ≤ N := by
    rw [neq]
    have h1 : 8 * (D : ℝ) ≤ Q := by rw [qeq]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hi qp.le, show 0 ≤ Q * (C : ℝ) by positivity]
  rw [abs_le] at close
  by_cases h : a ≤ 0
  · have hh : (a : ℝ) ≤ 0 := by exact_mod_cast h
    linarith [mul_nonpos_of_nonneg_of_nonpos np.le hh]
  · have hh : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    linarith [mul_le_mul_of_nonneg_left hh np.le]

end Threshold
