module

public import Threshold.Short.Frames
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! What a comparison receives from the marks and the replays. Together they remove all earlier
digits of the row. -/

@[expose] public section

namespace Threshold.Short

open Finset Circuit Lower Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {e J n M q : ℕ} (L : Plan p K M q) (W : Waves p e J n)

open Classical in
/-- The weight of a mark as a function of the difference of the frames. -/
noncomputable def markWeight (v : Frame) : ℚ :=
  if v.c = 0 ∧ v.k = 0 then
    -((q:ℚ)^W.step v.l / (p:ℚ)^2 * (∑ z : Cell K, if v.s = -num (K := K) (.inl z) then
      ∑ k, lead M n q k * (cellWeight (L.line k) z * plane (L.β (L.c k)) (res p v.u)) else 0 : ℤ))
  else 0

open Classical in
/-- The weight of a replay as a function of the difference of the frames. -/
noncomputable def replayWeight (v : Frame) : ℚ :=
  if v.k = 0 then
    -((q:ℚ)^W.step v.l / (p:ℚ)^3 * (∑ k, if v.s = -num (K := K) (.inr (L.line k)) then
      lead M n q k * (1 - (Fintype.card K : ℤ) *
        if L.co.symm (res p v.y) = L.c k * L.co.symm (res p v.x) then 1 else 0) else 0 : ℤ))
  else 0

variable {L W} {V : Fin n → L.Offsets}

private lemma power (hq : 0 < q) (h : Fin M × Fin n) (i : Fin n) (P : ℚ) (P0 : P ≠ 0) :
    (q:ℚ)^((i:ℤ) - h.2) / P * (P * (lead M n q h.1 : ℤ)) = (q:ℚ)^i.val * worth M n q h := by
  have q0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [lead_eq h, Int.cast_mul, Int.cast_pow, Int.cast_natCast, zpow_sub₀ q0, zpow_natCast,
    zpow_natCast]
  field_simp

private lemma mark_value (t : (Fin M × Fin n) × Fin q) (h : Fin M × Fin n) (i : Fin q) (z : Cell K)
    (u : Fin 3 → ZMod p) (c : L.c h.1 = L.c t.1.1) :
    markWeight L W (testAt L W V t - markAt L W (((h, i), z), u)) =
      -((q:ℚ)^((t.1.2:ℤ) - h.2) / (p:ℚ)^2 * (∑ k, lead M n q k * (cellWeight (L.line k) z *
        plane (L.β (L.c k)) ((V t.1.2).U t.1.1 t.2 - u)) : ℤ)) := by
  set v := testAt L W V t - markAt L W (((h, i), z), u)
  have hc : v.c = 0 := dig_sub_zero.mpr (by rw [c])
  have hu : res p v.u = (V t.1.2).U t.1.1 t.2 - u := res_sub _ _
  have hs : v.s = -num (K := K) (.inl z) := zero_sub _
  have hl : W.step v.l = (t.1.2:ℤ) - h.2 := W.step_sub _ _
  rw [markWeight, ite_eq_left ⟨hc, sub_self _⟩, hl, sum_eq_single_of_mem z (mem_univ _),
    ite_eq_left hs, hu]
  intro z' _ ne
  refine ite_eq_right fun eq => ne ?_
  rw [hs, neg_inj] at eq
  exact (Sum.inl_injective (num_inj eq)).symm

open Classical in
/-- The marks remove the earlier digits of the same epoch. -/
theorem mark_sum (hq : 0 < q) {a : Fin M × Fin n → ℕ} (ha : ∀ h, a h < q)
    (t : (Fin M × Fin n) × Fin q) :
    ∑ f with MarkOn L a f ∧ (markAt L W f).time p J < (testAt L W V t).time p J,
      markWeight L W (testAt L W V t - markAt L W f) =
    -∑ h with Earlier h t.1 ∧ L.c h.1 = L.c t.1.1, (a h:ℚ) * ((q:ℚ)^t.1.2.val * worth M n q h) := by
  have P0 : (p:ℚ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_filter,
    ← sum_neg_distrib]
  refine sum_congr rfl fun h _ => ?_
  by_cases c : Earlier h t.1 ∧ L.c h.1 = L.c t.1.1
  · rw [ite_eq_left c, ← mul_neg, ← count_yes (ha h)]
    refine sum_congr rfl fun i _ => ?_
    by_cases y : 1 ≤ i.val ∧ i.val ≤ a h
    · have zero : L.β (L.c h.1) ⬝ᵥ (V t.1.2).U t.1.1 t.2 = 0 := by rw [c.2]; exact (V t.1.2).zero _ _
      have total := congrArg (Int.cast : ℤ → ℚ) (L.mark_total (fun k => lead M n q k) h.1 i zero)
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at total
      rw [ite_eq_left y, ← power hq h t.1.2 _ P0, ← total, Int.cast_sum, mul_sum, ← sum_neg_distrib,
        sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases s : InStar (L.line h.1) (L.ξ i) z
      · rw [ite_eq_left s, Int.cast_sum, mul_sum, ← sum_neg_distrib, sum_filter]
        refine sum_congr rfl fun u _ => ?_
        by_cases b : L.β (L.c h.1) ⬝ᵥ u = -1
        · rw [ite_eq_left ⟨⟨y, s, b⟩, (mark_before _ t).mpr c.1⟩, ite_eq_left b, mark_value t h i z u c.2]
        · rw [ite_eq_right fun k => b k.1.2.2, ite_eq_right b]
      · rw [ite_eq_right s]
        exact sum_eq_zero fun u _ => ite_eq_right fun k => s k.1.2.1
    · rw [ite_eq_right y]
      exact sum_eq_zero fun z _ => sum_eq_zero fun u _ => ite_eq_right fun k => y k.1.1
  · rw [ite_eq_right c, neg_zero]
    refine sum_eq_zero fun i _ => sum_eq_zero fun z _ => sum_eq_zero fun u _ => ?_
    split
    next k =>
      have early : Earlier h t.1 := (mark_before _ t).mp k.2
      refine ite_eq_right fun g => c ⟨early, ?_⟩
      exact (L.co.injective (dig_sub_zero.mp g.1)).symm
    next => rfl

private lemma replay_total (hq : 0 < q) (t : (Fin M × Fin n) × Fin q) (h : Fin M × Fin n) (i : Fin q) :
    ∑ s : K, replayWeight L W (testAt L W V t - replayAt L W V ((h, i), s)) =
      -((q:ℚ)^t.1.2.val * worth M n q h) := by
  classical
  have card : (Fintype.card K : ℤ) = (p:ℤ)^3 := by rw [card_field L.co]; push_cast; rfl
  have P0 : (p:ℚ)^3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have value (s : K) : replayWeight L W (testAt L W V t - replayAt L W V ((h, i), s)) =
      -((q:ℚ)^((t.1.2:ℤ) - h.2) / (p:ℚ)^3 * (∑ k, if L.line k = L.line h.1 then lead M n q k *
        (1 - (Fintype.card K : ℤ) *
          if L.y t.1.1 - L.c h.1 * s = L.c k * (L.x t.1.1 - s) then 1 else 0) else 0 : ℤ)) := by
    set v := testAt L W V t - replayAt L W V ((h, i), s)
    have hs : v.s = -num (K := K) (.inr (L.line h.1)) := zero_sub _
    have hl : W.step v.l = (t.1.2:ℤ) - h.2 := W.step_sub _ _
    have hx : L.co.symm (res p v.x) = L.x t.1.1 - s := by
      rw [show res p v.x = L.co (L.x t.1.1) - L.co s from res_sub _ _, ← map_sub,
        AddEquiv.symm_apply_apply]
    have hy : L.co.symm (res p v.y) = L.y t.1.1 - L.c h.1 * s := by
      rw [show res p v.y = L.co (L.y t.1.1) - L.co (L.c h.1 * s) from res_sub _ _, ← map_sub,
        AddEquiv.symm_apply_apply]
    have hk : v.k = 0 := sub_self _
    rw [replayWeight, ite_eq_left hk, hl, hs, hx, hy]
    congr 3
    refine sum_congr rfl fun k _ => ?_
    by_cases e : L.line k = L.line h.1
    · rw [ite_eq_left e, ite_eq_left (by rw [e])]
    · rw [ite_eq_right e, ite_eq_right fun eq => e ?_]
      exact (Sum.inr_injective (num_inj (neg_inj.mp eq))).symm
  have total : ∑ s : K, ∑ k, (if L.line k = L.line h.1 then lead M n q k *
      (1 - (Fintype.card K : ℤ) *
        if L.y t.1.1 - L.c h.1 * s = L.c k * (L.x t.1.1 - s) then 1 else 0) else 0) =
      (p:ℤ)^3 * lead M n q h.1 := by
    rw [sum_comm, sum_eq_single_of_mem h.1 (mem_univ _)]
    · simp only [ite_true, ← mul_sum]
      rw [replay_sum (L.missed t.1.1 h.1), ite_eq_left rfl, card, mul_comm]
    · intro k _ ne
      by_cases e : L.line k = L.line h.1
      · simp only [e, ite_true, ← mul_sum]
        rw [replay_sum (L.missed t.1.1 h.1), ite_eq_right fun g => ne
          (L.slot_inj (congrArg Prod.fst e) (congrArg Prod.snd e) g), mul_zero]
      · exact sum_eq_zero fun s _ => ite_eq_right e
  have total := congrArg (Int.cast : ℤ → ℚ) total
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at total
  rw [sum_congr rfl fun s _ => value s, sum_neg_distrib, ← mul_sum, ← Int.cast_sum, total,
    power hq h t.1.2 _ P0]

open Classical in
/-- The replays remove the digits of the earlier epochs. -/
theorem replays_sum (hq : 0 < q) {a : Fin M × Fin n → ℕ} (ha : ∀ h, a h < q)
    (t : (Fin M × Fin n) × Fin q) :
    ∑ f with Plan.Yes a f.1 ∧ (replayAt L W V f).time p J < (testAt L W V t).time p J,
      replayWeight L W (testAt L W V t - replayAt L W V f) =
    -∑ h with Earlier h t.1 ∧ ¬ L.c h.1 = L.c t.1.1, (a h:ℚ) * ((q:ℚ)^t.1.2.val * worth M n q h) := by
  rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_filter, ← sum_neg_distrib]
  refine sum_congr rfl fun h _ => ?_
  by_cases c : Earlier h t.1 ∧ ¬ L.c h.1 = L.c t.1.1
  · rw [ite_eq_left c, ← mul_neg, ← count_yes (ha h)]
    refine sum_congr rfl fun i _ => ?_
    by_cases y : 1 ≤ i.val ∧ i.val ≤ a h
    · rw [ite_eq_left y, ← replay_total (L := L) (W := W) (V := V) hq t h i]
      exact sum_congr rfl fun s _ => ite_eq_left ⟨y, (replay_before ((h, i), s) t).mpr c⟩
    · rw [ite_eq_right y]
      exact sum_eq_zero fun s _ => ite_eq_right fun k => y k.1
  · rw [ite_eq_right c, neg_zero]
    exact sum_eq_zero fun i _ => sum_eq_zero fun s _ => ite_eq_right fun k =>
      c ((replay_before ((h, i), s) t).mp k.2)

open Classical in
/-- The marks and the replays together remove all earlier digits. -/
theorem known_sum (hq : 0 < q) {a : Fin M × Fin n → ℕ} (ha : ∀ h, a h < q)
    (t : (Fin M × Fin n) × Fin q) :
    ∑ f with MarkOn L a f ∧ (markAt L W f).time p J < (testAt L W V t).time p J,
        markWeight L W (testAt L W V t - markAt L W f) +
      ∑ f with Plan.Yes a f.1 ∧ (replayAt L W V f).time p J < (testAt L W V t).time p J,
        replayWeight L W (testAt L W V t - replayAt L W V f) =
      -((q:ℚ)^t.1.2.val * (∑ h with Earlier h t.1, (a h:ℤ) * worth M n q h : ℤ)) := by
  rw [mark_sum hq ha, replays_sum hq ha, ← neg_add, neg_inj, ← filter_filter, ← filter_filter,
    sum_filter_add_sum_filter_not, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  push_cast
  ring

end Threshold.Short
