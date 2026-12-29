module

public import Threshold.Grid
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An elementary family of about `d/2` prompts for every number of steps. -/

@[expose] public section

namespace Threshold.Lower

open Finset

variable {d b : ℕ}

private lemma grid_score (a : Fin d → ℤ) (x : Fin d → Bool) :
    score (gridWeight b a) x = (totalScore a x : ℝ) / 2^b := by
  unfold score gridWeight totalScore
  rw [Int.cast_sum, sum_div]
  exact sum_congr rfl fun i _ => by split <;> simp

private lemma margin {a : Fin d → ℤ} {x : Fin d → Bool} (h : totalScore a x ≠ 2^b) :
    (1:ℝ)/2^b ≤ |score (gridWeight b a) x - 1| := by
  have bp : 0 < (2:ℝ)^b := by positivity
  rw [grid_score, div_sub_one bp.ne', abs_div, abs_of_pos bp, div_le_div_iff_of_pos_right bp]
  have : (1:ℤ) ≤ |totalScore a x - 2^b| := abs_pos.mpr (sub_ne_zero.mpr h)
  exact_mod_cast this

private lemma new_bit (a : Fin d → ℤ) (x : Fin d → Bool) {j : Fin d} (hj : j.val = 0) :
    advance (gridWeight b a) x j = decide (2^b ≤ totalScore a x) := by
  rw [advance, ite_eq_left hj, grid_score]
  refine decide_eq_decide.mpr ?_
  rw [le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast Iff.rfl

/-- If the invariant fixes the comparison at every step, it fixes the output and the margin. -/
private lemma follow (hd : 0 < d) {a : Fin d → ℤ} {x : Fin d → Bool} {v : Bool} {T : ℕ}
    (s : ℕ → Fin d → Bool) (h0 : x = s 0) (first : ∀ t (j : Fin d), j.val = 0 → s (t+1) j = v)
    (move : ∀ t (j : Fin d), j.val ≠ 0 → s (t+1) j = s t ⟨j.val - 1, by omega⟩)
    (hT : 0 < T) (sum : ∀ t, if v then 2^b < totalScore a (s t) else totalScore a (s t) < 2^b) :
    state (gridWeight b a) x T ⟨0,hd⟩ = v ∧ Stable b T a x := by
  have run (t : ℕ) : state (gridWeight b a) x t = s t := by
    induction t with
    | zero => exact h0
    | succ t ih =>
      rw [state, Function.iterate_succ_apply']
      rw [state] at ih
      rw [ih]
      funext j
      by_cases hj : j.val = 0
      · rw [new_bit a _ hj, first t j hj]
        have := sum t
        cases v
        · exact decide_eq_false (not_le.mpr this)
        · exact decide_eq_true (le_of_lt this)
      · rw [advance, ite_eq_right hj, move t j hj]
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T-1, by omega⟩
  refine ⟨by rw [run, first t _ rfl], fun t _ => margin ?_⟩
  rw [run]
  have := sum t
  cases v
  · exact ne_of_lt this
  · exact ne_of_gt this

/-- The state after `t` steps: `t` equal new bits, then the prompt. -/
private def after (v : Bool) (x : ℕ → Bool) (t : ℕ) (j : Fin d) : Bool :=
  if j.val < t then v else x (j.val - t)

private lemma after_move (v : Bool) (x : ℕ → Bool) (t : ℕ) (j : Fin d) (hj : j.val ≠ 0) :
    after v x (t+1) j = after v x t (⟨j.val - 1, by omega⟩ : Fin d) := by
  simp only [after]
  by_cases h : j.val < t + 1
  · rw [ite_eq_left h, ite_eq_left (show j.val - 1 < t by omega)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ j.val - 1 < t by omega)]
    have e : j.val - (t+1) = j.val - 1 - t := by omega
    rw [e]

/-- One prompt for every memory of at least two bits. -/
theorem single {T : ℕ} (h2 : 2 ≤ d) (hT : 0 < T) (hb : 2 ≤ b) :
    StableRead (by omega : 0 < d) T b 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b-2, by omega⟩
  have cz : (0:ℤ) < 2^c := by positivity
  have four : (2:ℤ)^(c+2) = 4 * 2^c := by ring
  refine ⟨fun _ _ => true, fun y => ?_⟩
  let a (j : Fin d) : ℤ := if y 0 = true ∧ j.val < 2 then 3 * 2^c else 0
  refine ⟨a, fun j => ?_, fun i => ?_⟩
  · simp only [a]
    split
    · rw [four, abs_of_nonneg (by positivity)]; linarith
    · rw [abs_zero]; positivity
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine follow _ (after (y 0) fun _ => true) (by funext j; simp [after])
      (fun t j hj => by simp [after, hj]) (after_move _ _) hT fun t => ?_
    cases h : y 0
    · have : totalScore a (after false (fun _ => true) t) = 0 :=
        sum_eq_zero fun j _ => by simp [a, h]
      simp [this]
    · have on (j : Fin d) (hj : j.val < 2) :
          (if after true (fun _ => true) t j then a j else 0) = 3 * 2^c := by
        simp [after, a, h, hj]
      have le := add_le_sum (s := univ) (i := (⟨0, by omega⟩ : Fin d)) (j := ⟨1, by omega⟩)
        (f := fun j => if after true (fun _ => true) t j then a j else 0)
        (fun j _ => by
          simp only [a]
          split
          · split
            · positivity
            · exact le_rfl
          · exact le_rfl) (mem_univ _) (mem_univ _) (by simp)
      rw [on _ (by simp), on _ (by simp)] at le
      simp only [ite_true]
      rw [four]
      exact lt_of_lt_of_le (by linarith) le

private lemma only_lag {d m i t j : ℕ} (hi : i < m) (fit : 2*m + 4 ≤ d) (hj : j < d) (l : t ≤ j)
    (h : j - t = 2*i+2 ∨ j - t + 2 = d ∨ j - t + 1 = d)
    (on : j < 2 ∨ j + 1 = d ∨ ∃ r : ℕ, r < m ∧ r ≠ i ∧ j = 2*r+2) :
    j = if t < 2 then d - 1 else 2*i + 2 + t := by
  split
  · rcases on with o | o | ⟨r, _, _, _⟩ <;> omega
  · clear on
    omega

/-- A prompt has a one at its own lag and at the two oldest lags. Its own lag has a positive weight
if its label is one. The two youngest lags keep the first new bit. -/
theorem direct {T m : ℕ} (hd : 0 < d) (fit : 2*m + 4 ≤ d) (hT : 0 < T) (hb : 2 ≤ b) :
    StableRead hd T b m := by
  classical
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b-2, by omega⟩
  have cz : (0:ℤ) < 2^c := by positivity
  have four : (2:ℤ)^(c+2) = 4 * 2^c := by ring
  let x (i : Fin m) (j : ℕ) : Bool := decide (j = 2*i.val+2 ∨ j + 2 = d ∨ j + 1 = d)
  refine ⟨fun i j => x i j, fun y => ?_⟩
  let On (j : ℕ) : Prop := j < 2 ∨ j + 1 = d ∨ ∃ i : Fin m, j = 2*i.val+2 ∧ y i = true
  let a (j : Fin d) : ℤ := if On j then 3 * 2^c else 0
  have pos (j : Fin d) : 0 ≤ a j := by
    simp only [a]
    split
    · positivity
    · exact le_rfl
  refine ⟨a, fun j => ?_, fun i => ?_⟩
  · rw [abs_of_nonneg (pos j), four]
    simp only [a]
    split <;> linarith
  · refine follow _ (after (y i) (x i)) (by funext j; simp [after])
      (fun t j hj => by simp [after, hj]) (after_move _ _) hT fun t => ?_
    have hi := i.isLt
    let f (j : Fin d) : ℤ := if after (y i) (x i) t j then a j else 0
    change if y i = true then (2:ℤ)^(c+2) < ∑ j, f j else ∑ j, f j < (2:ℤ)^(c+2)
    have val (j : Fin d) (h : after (y i) (x i) t j = true) (o : On j) : f j = 3 * 2^c := by
      simp only [f, a]
      rw [ite_eq_left h, ite_eq_left o]
    have nonneg (j : Fin d) : 0 ≤ f j := by
      simp only [f]
      split
      · exact pos j
      · exact le_rfl
    cases h : y i
    · -- at most one lag contributes
      have only (j : Fin d) (hj : f j ≠ 0) : j.val = if t < 2 then d - 1 else 2*i.val + 2 + t := by
        have h1 : after (y i) (x i) t j = true := by_contra fun n => hj (ite_eq_right n)
        have h2 : On j := by_contra fun n => hj (by
          simp only [f, a]
          rw [ite_eq_right n, ite_self])
        rw [h, after] at h1
        have l : ¬ j.val < t := fun l => by rw [ite_eq_left l] at h1; exact absurd h1 (by simp)
        rw [ite_eq_right l] at h1
        have h3 := of_decide_eq_true h1
        have hj := j.isLt
        have h4 : j.val < 2 ∨ j.val + 1 = d ∨ ∃ r : ℕ, r < m ∧ r ≠ i.val ∧ j.val = 2*r+2 := by
          rcases h2 with o | o | ⟨r, o, z⟩
          · exact Or.inl o
          · exact Or.inr (Or.inl o)
          · refine Or.inr (Or.inr ⟨r, r.isLt, fun e => ?_, o⟩)
            rw [Fin.ext e, h] at z
            exact absurd z (by simp)
        exact only_lag hi fit hj (not_lt.mp l) h3 h4
      simp only [Bool.false_eq_true, ite_false]
      have le : ∑ j, f j ≤ 3 * 2^c := by
        by_cases e : ∃ j, f j ≠ 0
        · obtain ⟨j, hj⟩ := e
          rw [sum_eq_single j (fun k _ hk => by_contra fun n =>
            hk (Fin.ext ((only k n).trans (only j hj).symm))) (fun n => absurd (mem_univ j) n)]
          simp only [f, a]
          split
          · split
            · exact le_rfl
            · positivity
          · positivity
        · push Not at e
          rw [sum_eq_zero fun j _ => e j]
          positivity
      rw [four]
      linarith
    · -- at least two lags contribute
      have two : ∃ j k : Fin d, j ≠ k ∧ f j = 3 * 2^c ∧ f k = 3 * 2^c := by
        rw [h] at val
        have old (j : Fin d) (l : t ≤ j.val) (e : j.val - t = 2*i.val+2 ∨ j.val - t + 2 = d ∨
            j.val - t + 1 = d) : after true (x i) t j = true := by
          rw [after, ite_eq_right (by omega)]
          exact decide_eq_true e
        have new (j : Fin d) (l : j.val < t) : after true (x i) t j = true := by
          rw [after, ite_eq_left l]
        have last : On (d-1) := Or.inr (Or.inl (by omega))
        rcases t with _ | _ | t
        · exact ⟨⟨2*i.val+2, by omega⟩, ⟨d-1, by omega⟩, fun e => by
            have := congrArg Fin.val e
            simp only at this
            omega, val _ (old _ (Nat.zero_le _) (Or.inl rfl)) (Or.inr (Or.inr ⟨i, rfl, h⟩)),
            val _ (old _ (Nat.zero_le _) (Or.inr (Or.inr (by simp only; omega)))) last⟩
        · exact ⟨⟨0, hd⟩, ⟨d-1, by omega⟩, fun e => by
            have := congrArg Fin.val e
            simp only at this
            omega, val _ (new _ (by simp)) (Or.inl (by simp)),
            val _ (old _ (by simp only; omega) (Or.inr (Or.inl (by simp only; omega)))) last⟩
        · exact ⟨⟨0, hd⟩, ⟨1, by omega⟩, fun e => by simp at e,
            val _ (new _ (by simp)) (Or.inl (by simp)), val _ (new _ (by simp)) (Or.inl (by simp))⟩
      obtain ⟨j, k, jk, hj, hk⟩ := two
      have le := add_le_sum (s := univ) (f := f) (fun j _ => nonneg j) (mem_univ j) (mem_univ k) jk
      rw [hj, hk] at le
      simp only [ite_true]
      rw [four]
      linarith

end Threshold.Lower
