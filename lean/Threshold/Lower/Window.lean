module

public import Threshold.Grid

/-! A binary signal on the integers that follows the rule is a run of the model. -/

@[expose] public section

namespace Threshold

open Finset

namespace Circuit

/-- A binary signal on the integer time line. -/
def Binary (z : ℤ → ℤ) : Prop := ∀ n, z n = 0 ∨ z n = 1

/-- The `d` bits before time `a`, the most recent one first. -/
def window (d : ℕ) (z : ℤ → ℤ) (a : ℤ) (j : Fin d) : Bool :=
  decide (z (a - 1 - j.val) = 1)

end Circuit

open Circuit

/-- Strict integer comparisons suffice for a full-trajectory grid margin. -/
theorem stable_playback {d : ℕ} (hd : 0 < d) (b : ℕ) (a : Fin d → ℤ)
    (z : ℤ → ℤ) (hz : Binary z)
    (hr : ∀ n : ℤ, 0 ≤ n → (z n = 1 ↔ 2^b < totalScore a (window d z n)) ∧
      totalScore a (window d z n) ≠ 2^b)
    (u : ℤ) (hu : 0 ≤ u) (T : ℕ) :
    state (gridWeight b a) (window d z u) T = window d z (u+T) ∧
      Stable b T a (window d z u) := by
  have score_eq (x : Fin d → Bool) :
      score (gridWeight b a) x = (totalScore a x : ℝ)/2^b := by
    unfold score gridWeight totalScore
    rw [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro i _; split <;> simp [div_eq_mul_inv]
  have bp : 0 < (2:ℝ)^b := by positivity
  have step (n : ℤ) (hn : 0 ≤ n) :
      advance (gridWeight b a) (window d z n) = window d z (n+1) := by
    have h := hr n hn
    funext i
    rw [advance]
    split
    next hi =>
      rw [show i = ⟨0,hd⟩ from Fin.ext hi, score_eq, Bool.eq_iff_iff]
      simp only [window,Nat.cast_zero,add_sub_cancel_right,sub_zero,decide_eq_true_eq,
        le_div_iff₀ bp,one_mul]
      have cmp : (2:ℝ)^b ≤ (totalScore a (window d z n) : ℝ) ↔ z n = 1 := by
        rw [h.1]
        have eq : (2:ℤ)^b ≤ totalScore a (window d z n) ↔ 2^b < totalScore a (window d z n) :=
          ⟨fun l => lt_of_le_of_ne l (Ne.symm h.2),fun u => u.le⟩
        exact_mod_cast eq
      rcases hz n with h0|h0 <;> rw [h0] at cmp ⊢ <;> exact cmp
    next hi =>
      unfold window
      rw [show n-1-(((i.val-1:ℕ):ℤ))=n+1-1-(i.val:ℤ) by omega]
  have allT (t : ℕ) :
      state (gridWeight b a) (window d z u) t = window d z (u+t) := by
    induction t with
    | zero => simp [state]
    | succ t ih =>
      rw [state, Function.iterate_succ_apply']
      rw [state] at ih
      rw [ih,step _ (by omega),Nat.cast_succ,← add_assoc]
  refine ⟨allT T,?_⟩
  intro t _
  rw [allT, score_eq, div_sub_one (by positivity : (2:ℝ)^b ≠ 0), abs_div,
    abs_of_pos bp, div_le_div_iff_of_pos_right bp]
  have e := (hr (u+t) (by omega)).2
  have h : (1:ℤ) ≤ |totalScore a (window d z (u+t)) - 2^b|  :=
    abs_pos.mpr (sub_ne_zero.mpr e)
  exact_mod_cast h

end Threshold
