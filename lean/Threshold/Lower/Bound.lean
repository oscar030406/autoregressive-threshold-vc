module

public import Threshold.Lower.Choice
public import Threshold.Lower.Direct

/-! The lower bound for all sizes. -/

@[expose] public section

namespace Threshold

/-- The growth of the dimension per weight: `√τ (log₂ min(τ, d²/τ) + 1)` for `τ = min(T, d²)`. -/
def growth (d T : ℕ) : ℕ :=
  (min T (d^2)).sqrt * (Nat.log 2 (min (min T (d^2)) (d^2 / min T (d^2))) + 1)

namespace Lower

private lemma growth_small {d T k : ℕ} (h : min T (d^2) < 2^(2*k)) (k0 : 0 < k) :
    growth d T ≤ 2^k * (2*k) := by
  refine Nat.mul_le_mul (Nat.sqrt_lt'.mpr (by rwa [← pow_mul, mul_comm])).le ?_
  exact (Nat.succ_le_succ (Nat.log_mono_right (min_le_left _ _))).trans
    (Nat.log_lt_of_lt_pow' (by omega) h)

/-- Runs that are not much longer than the memory need one pass only. -/
private lemma growth_one {d T : ℕ} (hd : 0 < d) (hT : T ≤ 2^18 * d) :
    growth d T ≤ 2^10 * ((min d T).sqrt * (Nat.log 2 (min d T) + 1)) := by
  have dd : d ≤ d^2 := Nat.le_self_pow (by norm_num) d
  by_cases h : T ≤ d
  · rw [growth, min_eq_left (h.trans dd), min_eq_right h]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right
      (min_le_left _ _)))) (Nat.le_mul_of_pos_left _ (by norm_num))
  · have h := not_le.mp h
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = min T (d^2) := ⟨_, rfl⟩
    have τd : d ≤ τ := hτ ▸ le_min h.le dd
    have τT : τ ≤ T := hτ ▸ min_le_left _ _
    rw [growth, ← hτ, min_eq_left h.le, ← mul_assoc]
    refine Nat.mul_le_mul ?_ (Nat.succ_le_succ (Nat.log_mono_right ((min_le_right _ _).trans ?_)))
    · have h1 : d < (d.sqrt + 1)^2 := Nat.lt_succ_sqrt' d
      have h2 : 1 ≤ d.sqrt := Nat.sqrt_pos.mpr hd
      refine Nat.le_of_lt (Nat.sqrt_lt'.mpr ?_)
      calc τ ≤ 2^18 * d := τT.trans hT
        _ < 2^18 * (d.sqrt + 1)^2 := Nat.mul_lt_mul_of_pos_left h1 (by norm_num)
        _ ≤ 2^18 * (2 * d.sqrt)^2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = _ := by ring
    · refine Nat.div_le_of_le_mul ?_
      rw [pow_two]
      exact Nat.mul_le_mul_right d τd

/-- About `d min(growth, b)` prompts with weights on the grid of mesh `2^-b`. -/
theorem family {d T b : ℕ} (hd : 0 < d) (h2 : 2 ≤ d) (hT : 0 < T) (hb : 2 ≤ b) :
    ∃ m, StableRead hd T b m ∧ d * min (growth d T) (b+1) ≤ 2^190 * m := by
  by_cases big : 2^102 ≤ d ∧ 2^101 ≤ T ∧ 328 ≤ b
  · obtain ⟨d1, T1, b1⟩ := big
    by_cases far : 2^18 * d ≤ T ∧ d.sqrt * (Nat.log 2 d + 1) ≤ b
    · obtain ⟨m, hm, le⟩ := passes hd d1 far.1 far.2
      refine ⟨m, hm, le_trans (Nat.mul_le_mul_left _ (min_le_min_right _ ?_)) le⟩
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right (min_le_right _ _)))
    · obtain ⟨m, hm, le⟩ := one_pass hd ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans d1)
        T1 b1
      refine ⟨m, hm, ?_⟩
      have key : min (growth d T) (b+1) ≤
          2^10 * min ((min d T).sqrt * (Nat.log 2 (min d T) + 1)) (b+1) := by
        by_cases near : T ≤ 2^18 * d
        · rw [← Nat.mul_min_mul_left]
          exact min_le_min (growth_one hd near) (Nat.le_mul_of_pos_left _ (by norm_num))
        · have near := (not_le.mp near).le
          have dT : d ≤ T := (Nat.le_mul_of_pos_left d (by norm_num)).trans near
          have lt : b < d.sqrt * (Nat.log 2 d + 1) := not_le.mp fun h => far ⟨near, h⟩
          rw [min_eq_left dT, min_eq_right (Nat.succ_le_of_lt lt)]
          exact (min_le_right _ _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
      calc _ ≤ d * (2^10 * _) := Nat.mul_le_mul_left _ key
        _ = 2^10 * (d * _) := by ring
        _ ≤ 2^10 * (2^147 * m) := Nat.mul_le_mul_left _ le
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
  · have few : ∃ m, StableRead hd T b m ∧ d ≤ 7 * m := by
      by_cases h : 6 ≤ d
      · exact ⟨(d-4)/2, direct hd (by omega) hT hb, by omega⟩
      · exact ⟨1, single h2 hT hb, by omega⟩
    obtain ⟨m, hm, dm⟩ := few
    refine ⟨m, hm, ?_⟩
    have key : min (growth d T) (b+1) ≤ 2^120 := by
      by_cases h : 328 ≤ b
      · have small : min T (d^2) < 2^(2*102) := by
          by_cases h1 : 2^102 ≤ d
          · have : T < 2^101 := by omega
            exact (min_le_left _ _).trans_lt (this.trans (by norm_num))
          · refine (min_le_right _ _).trans_lt ?_
            rw [mul_comm, pow_mul]
            exact Nat.pow_lt_pow_left (not_le.mp h1) (by norm_num)
        exact (min_le_left _ _).trans ((growth_small small (by norm_num)).trans (by norm_num))
      · exact (min_le_right _ _).trans (by omega)
    calc _ ≤ 7 * m * 2^120 := Nat.mul_le_mul dm key
      _ = 7 * 2^120 * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

end Lower

end Threshold
