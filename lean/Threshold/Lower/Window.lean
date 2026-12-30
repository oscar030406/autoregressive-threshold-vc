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

/-- A signal that follows the rule is a run of the model. -/
theorem playback {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} {z : ℤ → ℤ} {u : ℤ} {T : ℕ}
    (hr : ∀ t : ℕ, t < T → (z (u+t) = 1 ↔ 1 ≤ score w (window d z (u+t)))) {t : ℕ} (ht : t ≤ T) :
    state w (window d z u) t = window d z (u+t) := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    have ih := ih (by omega)
    rw [state, Function.iterate_succ_apply']
    rw [state] at ih
    rw [ih]
    funext i
    rw [advance]
    split
    next hi =>
      rw [show i = ⟨0,hd⟩ from Fin.ext hi, Bool.eq_iff_iff, decide_eq_true_eq, ← hr t (by omega)]
      simp only [window, Nat.cast_zero, sub_zero, decide_eq_true_eq]
      rw [Nat.cast_succ, ← add_assoc, add_sub_cancel_right]
    next hi =>
      unfold window
      rw [show u+t-1-((i.val-1:ℕ):ℤ) = u+((t+1:ℕ):ℤ)-1-(i.val:ℤ) by omega]

/-- Strict integer comparisons suffice for a full-trajectory grid margin. -/
theorem stable_playback {d : ℕ} (hd : 0 < d) (b : ℕ) (a : Fin d → ℤ)
    (z : ℤ → ℤ)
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
  have run {t : ℕ} (ht : t ≤ T) :
      state (gridWeight b a) (window d z u) t = window d z (u+t) := by
    refine playback hd (fun t _ => ?_) ht
    have h := hr (u+t) (by omega)
    rw [h.1, score_eq, le_div_iff₀ bp, one_mul]
    have eq : 2^b < totalScore a (window d z (u+t)) ↔ (2:ℤ)^b ≤ totalScore a (window d z (u+t)) :=
      ⟨fun u => u.le, fun l => lt_of_le_of_ne l (Ne.symm h.2)⟩
    rw [eq]
    exact_mod_cast Iff.rfl
  refine ⟨run le_rfl, fun t ht => ?_⟩
  rw [run ht.le, score_eq, div_sub_one (by positivity : (2:ℝ)^b ≠ 0), abs_div,
    abs_of_pos bp, div_le_div_iff_of_pos_right bp]
  have e := (hr (u+t) (by omega)).2
  have h : (1:ℤ) ≤ |totalScore a (window d z (u+t)) - 2^b|  :=
    abs_pos.mpr (sub_ne_zero.mpr e)
  exact_mod_cast h

end Threshold
