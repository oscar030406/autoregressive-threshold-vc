module

public import Threshold.Lower.Sizes
import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every plan with enough offsets gives a shattered set. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]

namespace Plan

variable {J M q g : ℕ}

/-- The answer comes in the first bank of its pass. -/
private lemma answer_time (L : Plan p K M q) (h : Fin J × Fin M) {b : ℕ} (hb : b < p) :
    (L.answerAt g h b).time p J < ((J-1 : ℕ) * g + 1) * horizon p J := by
  have H := horizon_pos (p := p) ((Nat.zero_le _).trans_lt h.1.isLt)
  have shape : L.answerAt g h b = (L.answerAt 0 h b).shift 0 (g * h.1) := by
    simp [answerAt, at_, spot, Frame.shift]
  have k0 : (L.answerAt 0 h b).k = 0 := by simp [answerAt, at_, spot]
  have := ((answer_proper (L := L) (g := 0) h hb).time_range k0).2
  have le : (h.1:ℤ) ≤ (J-1 : ℕ) := by have := h.1.isLt; omega
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (Int.natCast_nonneg g)) H.le
  rw [shape, time_shift]
  linarith

/-- A plan with offsets for all rows gives a shattered set with one point for every bit of every
digit of every row. -/
theorem shatter {A : Type} [Fintype A] {α : A → Pos p} (inj : Function.Injective α)
    (ne : ∀ r, α r ≠ 0) {B : ℕ} (hB : 1 ≤ B) (J0 : 0 < J) (g0 : 0 < g) (L : Plan p K M (2^B))
    (V : A → L.Offsets) (hV : ∀ r j i, α r ⬝ᵥ (V r).pos j i = 0) {d T b : ℕ} (hd : 0 < d)
    (fit : ((g+1) * (2^19 * J * p^18) + 1) * 4^22 ≤ d)
    (long : (((J-1) * g + 1) * (2^19 * J * p^18) + 1) * 4^22 ≤ T)
    (size : 2^42 * J^2 * p^59 * 2^(B*(J*M)) ≤ 2^b) :
    StableRead hd T (b+3) (Fintype.card (A × Shift p J g × (Fin J × Fin M) × Fin B)) := by
  classical
  have P : (1:ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have J1 : (1:ℤ) ≤ J := by exact_mod_cast J0
  have Hc : horizon p J = ((2^19 * J * p^18 : ℕ):ℤ) := by unfold horizon; push_cast; rfl
  have H := horizon_pos (p := p) J0
  have Wq : (((2^B : ℕ):ℤ))^(J*M) = 2^(B*(J*M)) := by rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  obtain ⟨W, hWdef⟩ : ∃ W : ℤ, W = 2^(B*(J*M)) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = (p:ℤ)^12 * W := ⟨_, rfl⟩
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℤ, Γ = 2^21 * (J:ℤ) * (p:ℤ)^41 * W := ⟨_, rfl⟩
  have W1 : 1 ≤ W := hWdef ▸ one_le_pow₀ (by norm_num)
  obtain ⟨hΓ, hΓ', full⟩ := room P J1 W1 (rfl : horizon p J = _) hDdef hΓdef
  have size' : 4 * horizon p J * Γ ≤ 2^b := full.le.trans (by rw [hWdef]; exact_mod_cast size)
  have H4 : 4 ≤ horizon p J := by
    have h1 : (1:ℤ) ≤ (p:ℤ)^18 := one_le_pow₀ P
    have h2 : (1:ℤ) ≤ J * (p:ℤ)^18 := h1.trans (le_mul_of_one_le_left (by positivity) J1)
    unfold horizon
    linarith
  have Γ1 : 4 * Γ + 1 ≤ 2^b := by nlinarith
  have hW : ∑ k, worth J M (2^B) k ≤ W := by
    have := (worth_sum (J := J) (M := M) (q := 2^B) (a := fun _ => 1)
      fun _ => Nat.one_lt_two_pow (by omega)).2
    rw [Wq, ← hWdef] at this
    simpa using this
  have hD : Fintype.card A * W ≤ D := by
    have c := Fintype.card_le_of_injective α inj
    have e : Fintype.card (Pos p) = p^12 := by
      rw [Fintype.card_fun, ZMod.card]; rfl
    rw [e] at c
    rw [hDdef]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by omega)
  have bit {b : ℕ} (hb : b < B) (r : A) : b < p :=
    hb.trans (Nat.lt_two_pow_self.trans_le (V r).small)
  refine read_of_system (R := A × Shift p J g × (Fin J × Fin M) × Fin B) (ρ := 9)
    (N := (g+1) * (2^19 * J * p^18)) (o := 8) hd ?_ fit (by norm_num)
    (fun x c t => if c < 3 then
      signal (V x.1) (α x.1) x.2.1 (fun _ => 0) x.2.2.1 x.2.2.2 c t else 0) ?_
  · have : 0 < p^18 := pow_pos (Fact.out : p.Prime).pos _
    have : 0 < (g+1) * (2^19 * J * p^18) := by positivity
    omega
  intro y
  let a (r : A) (s : Shift p J g) (h : Fin J × Fin M) : ℕ :=
    Nat.ofBits fun b : Fin B => y (r, s, h, b)
  have ha (r s h) : a r s h < 2^B := Nat.ofBits_lt_two_pow _
  let θ (r : A) (s : Shift p J g) : ℤ := ∑ h, (a r s h:ℤ) * worth J M (2^B) h
  have hθ (r s) : 0 ≤ θ r s ∧ θ r s ≤ W := by
    have := worth_sum (ha r s)
    rwa [Wq, ← hWdef] at this
  have hN : ((g:ℤ)+1) * horizon p J ≤ ((g+1) * (2^19 * J * p^18) : ℕ) := by
    rw [Hc]; push_cast; exact le_rfl
  have mild := wires_mild J0 L α hW (by omega) hθ hD hΓ hΓ'
  refine ⟨fun c j l => L.wires α θ Γ D c j l, level Γ,
    fun x => signal (V x.1) (α x.1) x.2.1 (a x.1 x.2.1) x.2.2.1 x.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    have Γ0 : 0 ≤ Γ := by omega
    unfold level
    split
    · rw [abs_of_nonneg (by norm_num)]; omega
    · rw [abs_one]; omega
    · rw [abs_one]; omega
    · rw [abs_one]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  · intro c j l
    exact ((mild c j).1 l).trans (by omega)
  · intro c j
    have := (mild c j).mass ((g+1) * (2^19 * J * p^18))
    have : (0:ℤ) < 2^b := by positivity
    linarith
  · exact fun x c _ => signal_binary _ _ _ _ _ _ _
  · exact fun x c hc t ht => signal_rule (V x.1) g0 inj ne hW hθ hD hΓ hΓ' hN (ha _ _) x.1
      (hV x.1) x.2.1 rfl _ (bit x.2.2.2.isLt x.1) ht hc
  · intro x c _ t ht
    dsimp only
    split
    next h => interval_cases c <;> rfl
    next h => exact signal_prompt _ _ _ _ _ _ (by omega) ht
  · intro x n hn
    have pa := answer_time (g := g) L x.2.2.1 (bit x.2.2.2.isLt x.1)
    have late : ((J-1 : ℕ) * g + 1) * horizon p J ≤ n := by
      have : (((((J-1) * g + 1) * (2^19 * J * p^18) + 1) * 4^22 : ℕ):ℤ) ≤ (n+1) * 4^22 :=
        le_trans (by exact_mod_cast long) hn
      push_cast at this
      unfold horizon
      linarith
    have bits : (a x.1 x.2.1 x.2.2.1).testBit x.2.2.2 = y x :=
      Nat.testBit_ofBits_lt _ _ x.2.2.2.isLt
    refine (lasting_one (z := fun t => signal (V x.1) (α x.1) x.2.1 (a x.1 x.2.1) x.2.2.1 x.2.2.2 7
      (t-1)) (G := 1)).trans ?_
    constructor
    · rintro ⟨m, h⟩
      obtain ⟨_, h, _⟩ := bits_one.mp h
      exact bits ▸ h
    · intro h
      refine ⟨(n - 1 - (L.answerAt g x.2.2.1 x.2.2.2).time p J).toNat,
        bits_one.mpr ⟨(), bits.trans h, ?_⟩⟩
      omega

end Plan

end Threshold.Lower
