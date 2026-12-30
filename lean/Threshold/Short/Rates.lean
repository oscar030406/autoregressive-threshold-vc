module

public import Threshold.Lower.Data
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numbers that grow at slightly different rates. Integer combinations of consecutive values of
their sum isolate each of them. -/

@[expose] public section

namespace Threshold.Short

open Finset Lower

/-- The growth rates. All of them are very close to 2. -/
def rate (D i : ℕ) : ℚ := 2 + i / D

lemma rate_ge (D i : ℕ) : 2 ≤ rate D i := by unfold rate; linarith [show (0:ℚ) ≤ i / D by positivity]

section filters

open Polynomial

/-- The polynomial that is zero at the other rates. -/
private noncomputable def filterPoly (D : ℕ) (s : Finset ℕ) : ℤ[X] :=
  ∏ r ∈ s, (C (D:ℤ) * X - C (2*D + r : ℤ))

private lemma step_bound {D r x y B : ℤ} (hD : 0 ≤ D) (h0 : 0 ≤ r) (hr : r ≤ D) (hx : |x| ≤ B)
    (hy : |y| ≤ B) : |D * x - (2*D + r) * y| ≤ B * (4*D) := by
  calc _ ≤ |D * x| + |(2*D + r) * y| := abs_sub _ _
    _ = D * |x| + (2*D + r) * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hD, abs_of_nonneg (by positivity : 0 ≤ 2*D + r)]
    _ ≤ D * B + (2*D + r) * B := by gcongr
    _ ≤ D * B + (3*D) * B := by
        have : 0 ≤ B := (abs_nonneg x).trans hx
        gcongr
        linarith
    _ = _ := by ring

private lemma filter_coeff {k D : ℕ} (hD : k ≤ D) {s : Finset ℕ} (hs : ∀ r ∈ s, r < k) (u : ℕ) :
    |(filterPoly D s).coeff u| ≤ (4*D:ℤ)^#s := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    rw [filterPoly, prod_empty, coeff_one, card_empty, pow_zero]
    split <;> simp
  | insert r s no ih =>
    have hr := hs r (mem_insert_self r s)
    have ih := ih fun x hx => hs x (mem_insert_of_mem hx)
    rw [filterPoly, prod_insert no, ← filterPoly, card_insert_of_notMem no, sub_mul, coeff_sub,
      mul_assoc, coeff_C_mul, coeff_C_mul]
    have h1 : |(X * filterPoly D s).coeff u| ≤ (4*D:ℤ)^#s := by
      rcases u with _ | u
      · rw [mul_coeff_zero, coeff_X_zero, zero_mul, abs_zero]; positivity
      · rw [coeff_X_mul]; exact ih u
    rw [pow_succ]
    exact step_bound (Int.natCast_nonneg D) (Int.natCast_nonneg r) (by omega) h1 (ih u)

private lemma filter_degree (D : ℕ) (s : Finset ℕ) : (filterPoly D s).natDegree ≤ #s := by
  refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun r _ => ?_).trans_eq (by simp))
  rw [natDegree_sub_C]
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

private lemma filter_eval {D : ℕ} (hD : 0 < D) (s : Finset ℕ) (i : ℕ) :
    aeval (rate D i) (filterPoly D s) = ∏ r ∈ s, ((i:ℚ) - r) := by
  have D0 : (D:ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [filterPoly, map_prod]
  refine prod_congr rfl fun r _ => ?_
  rw [map_sub, map_mul, aeval_C, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast, rate]
  push_cast
  field_simp
  ring

/-- There are integer coefficients that keep the numbers with one rate and remove the others. -/
theorem exists_filter {k D : ℕ} (hD : k ≤ D) (D0 : 0 < D) :
    ∃ c : Fin k → Fin k → ℤ, (∀ i u, |c i u| ≤ (4*D:ℤ)^(k-1)) ∧
      ∃ g : Fin k → ℚ, (∀ i, g i ≠ 0) ∧ ∀ (i r : Fin k) (s : ℤ),
        ∑ u, (c i u : ℚ) * rate D r ^ (s + u.val) = if r = i then g i * rate D i ^ s else 0 := by
  let S (i : Fin k) : Finset ℕ := (range k).erase i
  have card (i : Fin k) : #(S i) = k - 1 := by
    rw [card_erase_of_mem (mem_range.mpr i.isLt), card_range]
  refine ⟨fun i u => (filterPoly D (S i)).coeff u, fun i u => ?_,
    fun i => ∏ r ∈ S i, ((i:ℚ) - r), fun i => ?_, fun i r s => ?_⟩
  · rw [← card i]
    exact filter_coeff hD (fun r hr => mem_range.mp (mem_of_mem_erase hr)) _
  · exact prod_ne_zero_iff.mpr fun r hr => sub_ne_zero.mpr fun e =>
      (ne_of_mem_erase hr) (by exact_mod_cast e.symm)
  · have pos : rate D r ≠ 0 := (zero_lt_two.trans_le (rate_ge D r)).ne'
    have value : ∑ u : Fin k, ((filterPoly D (S i)).coeff u : ℚ) * rate D r ^ u.val =
        ∏ x ∈ S i, ((r:ℚ) - x) := by
      have deg : (filterPoly D (S i)).natDegree < k :=
        (filter_degree D _).trans_lt (by rw [card]; have := i.isLt; omega)
      rw [← filter_eval D0, aeval_eq_sum_range' deg,
        Fin.sum_univ_eq_sum_range fun u => ((filterPoly D (S i)).coeff u : ℚ) * rate D r ^ u]
      exact sum_congr rfl fun u _ => by rw [zsmul_eq_mul]
    calc _ = rate D r ^ s * ∑ u : Fin k, ((filterPoly D (S i)).coeff u : ℚ) * rate D r ^ u.val := by
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [zpow_add₀ pos, zpow_natCast]
          ring
      _ = _ := by
          rw [value]
          split
          next h => rw [h, mul_comm]
          next h =>
            rw [prod_eq_zero (i := r.val) (mem_erase.mpr ⟨fun e => h (Fin.ext e),
              mem_range.mpr r.isLt⟩) (sub_self _), mul_zero]

end filters

/-- The number with the binary digits `a`. -/
def binary {k : ℕ} (a : Fin k → ℕ) : ℚ := (∑ h, (a h:ℤ) * power k 2 h : ℤ) / 2^k

variable {k : ℕ} {a : Fin k → ℕ}

lemma binary_range (ha : ∀ h, a h < 2) : 0 ≤ binary a ∧ binary a < 1 := by
  obtain ⟨h0, h1⟩ := power_sum ha
  have p : (0:ℚ) < 2^k := by positivity
  refine ⟨div_nonneg (by exact_mod_cast h0) p.le, (div_lt_one p).mpr ?_⟩
  exact_mod_cast h1

private lemma rate_error {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s : ℕ) :
    2^s ≤ (2+ε)^s ∧ (2+ε)^s ≤ 2^s + s * 3^s * ε := by
  refine ⟨pow_le_pow_left₀ (by norm_num) (by linarith) s, ?_⟩
  induction s with
  | zero => simp
  | succ s ih =>
    have h3 : (0:ℚ) ≤ s * 3^s * ε := by positivity
    have h4 : (2:ℚ)^s ≤ 3^s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
    calc (2+ε)^(s+1) = (2+ε)^s * (2+ε) := pow_succ _ _
      _ ≤ (2^s + s * 3^s * ε) * (2+ε) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 2^(s+1) + 2 * (s * 3^s * ε) + 2^s * ε + (s * 3^s * ε) * ε := by ring
      _ ≤ 2^(s+1) + 2 * (s * 3^s * ε) + 3 * 3^s * ε + (s * 3^s * ε) * 1 := by
          gcongr
          linarith [show (0:ℚ) ≤ 3^s by positivity]
      _ = _ := by push_cast; ring

private lemma rate_close (i j : Fin k) :
    ∃ δ : ℚ, 0 ≤ δ ∧ δ < 1 / 2^k ∧ rate (2^(6*k)) i ^ (j.val+1) = 2^(j.val+1) + δ := by
  have k0 : 0 < k := (Nat.zero_le _).trans_lt i.isLt
  have k2 : (k:ℚ) ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self.le
  have hi : (i:ℚ) ≤ 2^k := (by exact_mod_cast i.isLt.le : (i:ℚ) ≤ k).trans k2
  have hj : ((j.val+1 : ℕ):ℚ) ≤ 2^k := (by exact_mod_cast j.isLt : ((j.val+1 : ℕ):ℚ) ≤ k).trans k2
  have h3 : (3:ℚ)^(j.val+1) ≤ 4^k :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
      (pow_le_pow_right₀ (by norm_num) j.isLt)
  have small : ((j.val+1 : ℕ):ℚ) * 3^(j.val+1) * (i / 2^(6*k)) ≤ 1 / 4^k := by
    calc _ ≤ (2:ℚ)^k * 4^k * (2^k / 2^(6*k)) := by gcongr
      _ = 1 / 4^k := by
        rw [show 6*k = k + k + 2*k + 2*k by ring, pow_add, pow_add, pow_add, pow_mul 2 2 k]
        norm_num
        field_simp
  have one : (1:ℚ) / 4^k ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have ε1 : (i:ℚ) / 2^(6*k) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hi.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨h1, h2⟩ := rate_error (by positivity : (0:ℚ) ≤ i / 2^(6*k)) ε1 (j.val+1)
  refine ⟨rate (2^(6*k)) i ^ (j.val+1) - 2^(j.val+1), ?_, ?_, by ring⟩
  · rw [rate]; push_cast; linarith
  · have : (1:ℚ) / 4^k < 1 / 2^k :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ (by norm_num) (by norm_num) k0.ne')
    rw [rate]; push_cast at small h2 ⊢; linarith

/-- The digits appear one after the other although the rate is not exactly 2. -/
theorem next_digit (ha : ∀ h, a h < 2) (i j : Fin k) :
    1 ≤ rate (2^(6*k)) i ^ (j.val+1) * binary a - ∑ h with h < j, (a h:ℚ) * 2^(j.val - h.val) ↔
      a j = 1 := by
  obtain ⟨b0, b1⟩ := binary_range ha
  obtain ⟨δ, δ0, δ1, eq⟩ := rate_close i j
  have P : (0:ℚ) < 2^k := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ∑ h, (a h:ℤ) * power k 2 h -
    ∑ h with h < j, (a h:ℤ) * power k 2 h - power k 2 j := ⟨_, rfl⟩
  have rule := power_rule ha j 1
  rw [Nat.cast_one, one_mul, ← hN] at rule
  have pw (h : Fin k) (hj : h ≤ j) :
      (2:ℚ)^(j.val+1) * (power k 2 h : ℤ) = 2^k * 2^(j.val - h.val) := by
    rw [power]
    push_cast
    rw [← pow_add, ← pow_add]
    congr 1
    have := j.isLt
    have : h.val ≤ j.val := hj
    omega
  have scaled : (2:ℚ)^(j.val+1) * binary a - ∑ h with h < j, (a h:ℚ) * 2^(j.val - h.val) - 1 =
      2^(j.val+1) * N / 2^k := by
    have e : (2:ℚ)^(j.val+1) * N = 2^(j.val+1) * (∑ h, (a h:ℤ) * power k 2 h : ℤ) -
        2^k * ∑ h with h < j, (a h:ℚ) * 2^(j.val - h.val) - 2^k := by
      rw [hN, Int.cast_sub, Int.cast_sub, mul_sub, mul_sub, pw j le_rfl, Nat.sub_self, pow_zero,
        mul_one, Int.cast_sum (s := {h | h < j}), mul_sum, mul_sum]
      congr 2
      refine sum_congr rfl fun h hh => ?_
      rw [Int.cast_mul, Int.cast_natCast, mul_left_comm, pw h (mem_filter.mp hh).2.le, mul_left_comm]
    rw [e, binary]
    field_simp
  have two : a j = 1 ↔ 1 ≤ a j := by have := ha j; omega
  rw [two, ← rule, eq]
  have small : δ * binary a < 1 / 2^k :=
    (mul_le_of_le_one_right δ0 b1.le).trans_lt δ1
  have nonneg : 0 ≤ δ * binary a := mul_nonneg δ0 b0
  constructor
  · intro h
    by_contra no
    have neg : (N:ℚ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
    have h1 : (1:ℚ) ≤ 2^(j.val+1) := one_le_pow₀ (by norm_num)
    have h2 : 2^(j.val+1) * (N:ℚ) / 2^k ≤ -(1 / 2^k) := by
      rw [← neg_div]
      gcongr
      nlinarith
    linarith
  · intro h
    have : 0 ≤ 2^(j.val+1) * (N:ℚ) / 2^k :=
      div_nonneg (mul_nonneg (by positivity) (by exact_mod_cast h)) P.le
    linarith

end Threshold.Short
