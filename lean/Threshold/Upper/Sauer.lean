module

public import Threshold.Upper.Counting
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Threshold

open Finset Module

private lemma bernoulli_inverse {u : ℚ} (hu : 0 ≤ u) (n : ℕ) :
    (1+u)^n * (1-n*u) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : (1+u)*(1-((n:ℚ)+1)*u) ≤ 1-n*u := by
      nlinarith only [show 0 ≤ ((n:ℚ)+1)*u^2 by positivity]
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hl (by positivity)) ih

private lemma count_at {A : ℕ} (ha : 0 < A) :
    (1+(2*(A:ℚ))⁻¹)^A ≤ 2 := by
  have pa : (0:ℚ) < A := by exact_mod_cast ha
  have hh := bernoulli_inverse (u := (2*(A:ℚ))⁻¹) (by positivity) A
  have eq : 1-(A:ℚ)*(2*(A:ℚ))⁻¹ = 1/2 := by field_simp; ring
  rw [eq] at hh
  linarith

private lemma normalized_count {n p A : ℕ} (ha : 0 < A) (hn : n ≤ A*p) :
    ∑ i ∈ Iic p, n.choose i ≤ (4*A)^p := by
  let x := (2*(A:ℚ))⁻¹
  have pa : (0:ℚ) < A := by exact_mod_cast ha
  have px : 0 < x := by unfold x; positivity
  have ux : x ≤ 1 := inv_le_one_of_one_le₀ (by
    have : 1 ≤ (A:ℚ) := by exact_mod_cast ha
    linarith)
  let f (i : ℕ) := x^i*(n.choose i : ℚ)
  have bound : (∑ i ∈ Iic p, f i) ≤ (1+x)^n := by
    rw [add_comm,add_pow,← Nat.range_succ_eq_Iic]
    simp only [one_pow,mul_one]
    by_cases h : p ≤ n
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by
        intro i _ _; unfold f; positivity)
    · have e : (∑ i ∈ range (n+1), f i) = ∑ i ∈ range (p+1), f i := by
        apply sum_subset (range_mono (by omega))
        intro i _ hi
        simp only [mem_range] at hi
        simp [f, Nat.choose_eq_zero_of_lt (by omega : n < i)]
      exact e.ge
  have low : x^p * ↑(∑ i ∈ Iic p, n.choose i) ≤ ∑ i ∈ Iic p, f i := by
    rw [Nat.cast_sum,mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one px.le ux (mem_Iic.mp hi)) (by positivity)
  have up : (1+x)^n ≤ (2:ℚ)^p := by
    refine le_trans (pow_le_pow_right₀ (by linarith : (1:ℚ) ≤ 1+x) hn) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (count_at ha) _
  have cast : (↑(∑ i ∈ Iic p, n.choose i) : ℚ) ≤ (4*(A:ℚ))^p := by
    apply le_of_mul_le_mul_left _ (pow_pos px p)
    rw [← mul_pow, show x*(4*(A:ℚ))=2 by unfold x; field_simp; ring]
    exact low.trans (bound.trans up)
  exact_mod_cast cast

/-- The normalized sign count. A is an upper bound on the number of
queries per parameter. Boundary points use nonnegative signs. -/
theorem normalized_signs {I J E : Type} [Fintype J] [DecidableEq J]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (q : J → Module.Dual ℝ E) (w : I → E) (s : Finset I)
    {A : ℕ} (ha : 0 < A) (hn : Fintype.card J ≤ A * finrank ℝ E) :
    (s.image fun i => signs q (w i)).card ≤ (4*A)^finrank ℝ E := by
  let B := s.image fun i => signs q (w i)
  have hv : B.vcDim ≤ finrank ℝ E := by
    refine Finset.sup_le ?_
    intro u hu
    simpa using (cut_independent q w s u (mem_shatterer.mp hu)).fintype_card_le_finrank
  refine (card_le_card_shatterer B).trans (card_shatterer_le_sum_vcDim.trans ?_)
  exact le_trans (sum_le_sum_of_subset (Iic_subset_Iic.mpr hv)) (normalized_count ha hn)

end Threshold
