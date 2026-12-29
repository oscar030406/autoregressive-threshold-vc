module

public import Threshold.Upper.BitCount
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace Threshold

private lemma balanced_blocks {k r l T : ℕ} (hk : 0 < k)
    (hkt : k ≤ T) (hi : T*l < (k+1)*(k+1)*r) :
    ∃ b, T ≤ b*k ∧ b*l ≤ 8*k*r := by
  let b := T/k+1
  have a := Nat.div_add_mod T k
  have f := Nat.mod_lt T hk
  have u : T ≤ b*k := by unfold b; rw [Nat.succ_mul, mul_comm (T/k)]; omega
  have v : b*k ≤ 2*T := by unfold b; rw [Nat.succ_mul, mul_comm (T/k)]; omega
  have j : (k+1)*(k+1) ≤ 4*k*k := by
    have t : k+1 ≤ 2*k := by omega
    exact (Nat.mul_le_mul t t).trans_eq (by ring)
  refine ⟨b,u,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    _ = b*k*l := by ring
    _ ≤ 2*T*l := Nat.mul_le_mul_right _ v
    _ = 2*(T*l) := by ring
    _ ≤ 2*(4*k*k*r) := Nat.mul_le_mul_left 2 (hi.le.trans (Nat.mul_le_mul_right _ j))
    _ = _ := by ring

/-- Product of the two logarithms, for arbitrary real lag coefficients. -/
theorem real_product {d m T : ℕ} (hd : 0 < d) (ht : 0 < T)
    (x : Fin m → Fin d → Bool) (hx : Shatters hd T x) :
    m^2 ≤ (1024*d)^2 * T * (Nat.log 2 d+1) * (Nat.log 2 T+1) := by
  let l := Nat.log 2 T+1
  let r := Nat.log 2 d+1
  let k := Nat.sqrt (T*l/r)
  have hr : 0 < r := by unfold r; omega
  have hl : 0 < l := by unfold l; omega
  have lo : k*k*r ≤ T*l := (Nat.le_div_iff_mul_le hr).mp (Nat.le_sqrt.mp le_rfl)
  have hi : T*l < (k+1)*(k+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_sqrt _)
  obtain ⟨full,short⟩ := elementary_bounds hd ht x hx
  change m^2 ≤ (1024*d)^2 * T * r * l
  by_cases hk : 0 < k
  · have hkt : k ≤ T := by
      have u : l ≤ T := Nat.log_lt_self 2 ht.ne'
      have v := (le_mul_of_one_le_right (Nat.zero_le (k*k)) hr).trans lo
      nlinarith only [v.trans (Nat.mul_le_mul_left T u)]
    have bound : m ≤ 1024*d*k*r := by
      by_cases kd : k ≤ d
      · obtain ⟨b,fit,cost⟩ := balanced_blocks hk hkt hi
        have w : m ≤ 512*d*k*r+64*d*b*l := paired_bound hd ht hk kd hkt fit x hx
        linarith only [w,Nat.mul_le_mul_left (64*d) cost]
      · have f := Nat.mul_le_mul (show d+1 ≤ 1024*d by omega) (show d+1 ≤ k by omega)
        exact (full.trans f).trans (le_mul_of_one_le_right (by omega) hr)
    refine (Nat.pow_le_pow_left bound 2).trans ?_
    calc
      _ = ((1024*d)^2*r)*(k*k*r) := by ring
      _ ≤ ((1024*d)^2*r)*(T*l) := Nat.mul_le_mul_left _ lo
      _ = _ := by ring
  · have z : k = 0 := by omega
    simp only [z,zero_add,one_mul] at hi
    have u : T ≤ r*l := by
      have a := le_mul_of_one_le_right (Nat.zero_le T) hl
      have b := le_mul_of_one_le_right (Nat.zero_le r) hl
      omega
    have f : m ≤ 1024*d*T := short.trans (Nat.mul_le_mul_right T (by omega))
    refine (Nat.pow_le_pow_left f 2).trans ?_
    calc
      _ = (1024*d)^2*T*T := by ring
      _ ≤ (1024*d)^2*T*(r*l) := Nat.mul_le_mul_left _ u
      _ = _ := by ring

end Threshold
