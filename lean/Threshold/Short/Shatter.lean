module

public import Threshold.Short.Program
public import Threshold.Short.Rank
import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every plan with enough offsets gives a shattered set for short runs. -/

@[expose] public section

namespace Threshold.Short

open Finset Circuit Lower Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {e J n M g : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A plan with offsets for the normal vectors `α` gives a shattered set. It has one point for every
bit of every digit of every row, where the rows are the planes with these normal vectors and with
independent sums, together with the blocks, the banks and the lines. -/
theorem shatter {A : Type} [Fintype A] {α : A → (Fin 4 × Fin 3) ⊕ Fin e → ZMod p}
    (inj : Function.Injective α) (ne : ∀ r, α r ≠ 0) {B : ℕ} (hJ : 0 < J) (hg : 0 < g)
    (L : Plan p K M (2^B)) (W : Waves p e J n) (V : A → Fin n → L.Offsets)
    (on : ∀ r (h : Fin M × Fin n) i, α r ⬝ᵥ point W ((V r h.2).pos h.1 i, h.2) = 0)
    (hF : (2^B)^(2*n) ≤ Fintype.card F) {d T : ℕ} (hd : 0 < d)
    (fit : ((g * (2 * Fintype.card F^2) + 2) * (2^19 * J * p^18) + 1) * 4^22 ≤ d)
    (long : (2^19 * J * p^18 + 2) * 4^22 ≤ T) :
    ∃ k, Fintype.card A * (p^12 * n) ≤ p^(12+e) * k ∧
      CanRead hd T (k * (8*p^6 * (g * Fintype.card F^2 * (M * n * B)))) := by
  classical
  obtain ⟨u, k, row, _, many, solve⟩ := exists_planes inj ne (point_inj W)
  refine ⟨k, ?_, ?_⟩
  · have c1 : Fintype.card (Pos p × Fin n) = p^12 * n := by
      rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rfl
    have c2 : Fintype.card ((Fin 4 × Fin 3) ⊕ Fin e) = 12 + e := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    rwa [c1, c2] at many
  let R := Fin k × Fin (8*p^6) × (Fin g × F × F) × (Fin M × Fin n) × Fin B
  have cR : Fintype.card R = k * (8*p^6 * (g * Fintype.card F^2 * (M * n * B))) := by
    simp only [R, Fintype.card_prod, Fintype.card_fin]
    ring
  have cC : Fintype.card (Fin g × Cell F) = g * (2 * Fintype.card F^2) := by
    simp only [Cell, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have Hc : horizon p J = ((2^19 * J * p^18 : ℕ):ℤ) := by unfold horizon; push_cast; rfl
  have hN : (Fintype.card (Fin g × Cell F) + 2) * horizon p J ≤
      ((g * (2 * Fintype.card F^2) + 2) * (2^19 * J * p^18) : ℕ) := by
    rw [cC, Hc]; push_cast; exact le_rfl
  let ask (x : R) : Ask L W g F := {
    α := α (row x.1), t := 1 - α (row x.1) ⬝ᵥ u, s := x.2.1, i := x.2.2.1.1, m := x.2.2.1.2
    h := x.2.2.2.1, b := x.2.2.2.2, V := V (row x.1), on := on (row x.1)
    small := x.2.2.2.2.isLt.trans (Nat.lt_two_pow_self.trans_le (V (row x.1) x.2.2.2.1.2).small) }
  rw [← cR]
  refine read_timed (R := R) (ρ := 6) (H := 2^19 * J * p^18) hd (by norm_num) ?_ fit long
    (fun x c t => if c = 1 then data W (ask x).α (-(ask x).t) (ask x).s
      (cells W (2^B) (ask x).i (ask x).m) t else 0)
    (fun x c t => ∃ v, (ask x).Open c v ∧ v.time p J = t) ?_ (fun _ _ => rfl) ?_
  · have h1 : 1 ≤ p^18 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have h2 : 2^19 ≤ 2^19 * J * p^18 := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hJ h1)
    have h3 : 2^2 ≤ Fintype.card F^2 := Nat.pow_le_pow_left Fintype.one_lt_card 2
    have h4 : 1 * (2 * 2^2) ≤ g * (2 * Fintype.card F^2) := Nat.mul_le_mul hg (by omega)
    calc (6+1) * (2^19 * J * p^18 + 1) ≤ (8 + 2) * (2^19 * J * p^18) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · intro x c _
    split
    · exact (data_binary _).resolve_right fun h => absurd (data_early hJ h) (lt_irrefl _)
    · rfl
  intro y
  let a (j : Fin k) (s : Fin (8*p^6)) (m : Fin g × F × F) (h : Fin M × Fin n) : ℕ :=
    Nat.ofBits fun b : Fin B => y (j, s, m, h, b)
  have ha (j s m h) : a j s m h < 2^B := Nat.ofBits_lt_two_pow _
  choose f hf using fun (s : Fin (8*p^6)) (i : Fin g) (m : F × F) => solve fun j =>
    ((∑ h, (a j s (i, m) h:ℤ) * worth M n (2^B) h : ℤ):ℚ)
  refine ⟨wires L W f, fun c => table p J (level L W c),
    fun x => (ask x).signal (a x.1 x.2.1 x.2.2.1), ?_, ?_, ?_, ?_⟩
  · exact fun x c _ => (ask x).signal_binary c
  · intro x c _ t ht
    split
    next h => rw [h]; rfl
    next h => exact (ask x).signal_prompt h ht
  · intro x c hc t ht
    rw [(ask x).rule (ha _ _ _) hF hJ hN (f := f) ?_ hc ht, Hc]
    rw [← hf x.2.1 x.2.2.1.1 x.2.2.1.2 x.1]
    refine sum_congr (filter_congr fun b _ => ?_) fun _ _ => rfl
    rw [dotProduct_add, eq_sub_iff_add_eq]
  · intro x
    have shown : (a x.1 x.2.1 x.2.2.1 x.2.2.2.1).testBit x.2.2.2.2 = y x :=
      Nat.testBit_ofBits_lt _ _ x.2.2.2.2.isLt
    constructor
    · rintro ⟨t, _, h⟩
      obtain ⟨_, h, _⟩ := bits_one.mp h
      exact shown ▸ h
    · intro h
      exact ⟨_, ((ask x).answer_range).1, bits_one.mpr ⟨(), shown.trans h, rfl⟩⟩

end Threshold.Short
