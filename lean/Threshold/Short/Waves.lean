module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The layers of the digits of a slot. The difference of two layers shows how many digits lie
between them, and it shows the difference of their points in `F^e`. -/

@[expose] public section

namespace Threshold.Short

/-- The layer of digit `i`. The digits of `i` in base `p` are read in base `2 p`. -/
def layerOf (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | e+1, i => i % p + 2*p * layerOf p e (i / p)

variable {p : ℕ}

private lemma layerOf_le (e i : ℕ) : layerOf p e i ≤ 2^e * i := by
  induction e generalizing i with
  | zero => exact Nat.zero_le _
  | succ e ih =>
    have h := Nat.mul_le_mul_left (2*p) (ih (i/p))
    have d := Nat.mod_add_div i p
    calc _ ≤ i % p + 2*p * (2^e * (i/p)) := Nat.add_le_add_left h _
      _ ≤ 2^(e+1) * (i % p) + 2*p * (2^e * (i/p)) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
      _ = 2^(e+1) * (i % p + p * (i/p)) := by ring
      _ = _ := by rw [d]

private lemma layerOf_lt (hp : 0 < p) {e i j : ℕ} (hj : j < p^e) (h : i < j) :
    layerOf p e i < layerOf p e j := by
  induction e generalizing i j with
  | zero => simp at hj; omega
  | succ e ih =>
    have hj' : j / p < p^e := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← pow_succ])
    have di := Nat.mod_add_div i p
    have dj := Nat.mod_add_div j p
    have mi := Nat.mod_lt i hp
    unfold layerOf
    rcases (Nat.div_le_div_right (c := p) h.le).lt_or_eq with l | l
    · have := Nat.mul_le_mul_left (2*p) (ih hj' l)
      rw [Nat.mul_succ] at this
      omega
    · rw [l] at di ⊢
      omega

/-- The digits of `i` in base `p` as a point of `F^e`. -/
def digitsOf (p e i : ℕ) (m : Fin e) : ZMod p := (i / p^m.val : ℕ)

private lemma split_sub {a b P : ℤ} {A B : ℤ} (h : |a - b| < 2*P)
    (e : a + 2*P * A = b + 2*P * B) : a = b ∧ A = B := by
  have d : 2*P ∣ a - b := ⟨B - A, by linarith⟩
  have z := Int.eq_zero_of_abs_lt_dvd d h
  have P0 : 0 < 2*P := (abs_nonneg _).trans_lt h
  refine ⟨by linarith, mul_left_cancel₀ P0.ne' (by linarith)⟩

private lemma layerOf_sub (hp : 0 < p) {e i j k l : ℕ} (hi : i < p^e) (hj : j < p^e)
    (hk : k < p^e) (hl : l < p^e)
    (h : (layerOf p e i : ℤ) - layerOf p e j = layerOf p e k - layerOf p e l) :
    (i:ℤ) - j = k - l ∧ digitsOf p e i - digitsOf p e j = digitsOf p e k - digitsOf p e l := by
  induction e generalizing i j k l with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hi hj hk hl
    subst hi hj hk hl
    exact ⟨rfl, rfl⟩
  | succ e ih =>
    have down {i : ℕ} (h : i < p^(e+1)) : i / p < p^e :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← pow_succ])
    have m (i : ℕ) : (0:ℤ) ≤ (i % p : ℕ) ∧ ((i % p : ℕ):ℤ) < p :=
      ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt i hp⟩
    have d (i : ℕ) : (i:ℤ) = (i % p : ℕ) + p * (i / p : ℕ) := by
      exact_mod_cast (Nat.mod_add_div i p).symm
    simp only [layerOf, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    have := m i; have := m j; have := m k; have := m l
    obtain ⟨h0, h1⟩ := split_sub (P := p) (a := (i % p : ℕ) - (j % p : ℕ))
      (b := (k % p : ℕ) - (l % p : ℕ)) (A := (layerOf p e (i/p) : ℤ) - layerOf p e (j/p))
      (B := (layerOf p e (k/p) : ℤ) - layerOf p e (l/p))
      (abs_lt.mpr ⟨by omega, by omega⟩) (by linarith)
    obtain ⟨h2, h3⟩ := ih (down hi) (down hj) (down hk) (down hl) h1
    refine ⟨by rw [d i, d j, d k, d l]; linear_combination h0 + p * h2, ?_⟩
    funext n
    refine Fin.cases ?_ (fun n => ?_) n
    · have r (i : ℕ) : digitsOf p (e+1) i 0 = ((i % p : ℕ) : ZMod p) := by simp [digitsOf]
      rw [Pi.sub_apply, Pi.sub_apply, r, r, r, r]
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) h0
    · have r (i : ℕ) : digitsOf p (e+1) i n.succ = digitsOf p e (i/p) n := by
        simp only [digitsOf, Fin.val_succ]
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [Pi.sub_apply, Pi.sub_apply, r, r, r, r]
      exact congrFun h3 n

private lemma digitsOf_inj (hp : 0 < p) {e i j : ℕ} (hi : i < p^e) (hj : j < p^e)
    (h : digitsOf p e i = digitsOf p e j) : i = j := by
  induction e generalizing i j with
  | zero => simp at hi hj; omega
  | succ e ih =>
    have down {i : ℕ} (h : i < p^(e+1)) : i / p < p^e :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← pow_succ])
    have h0 := congrFun h 0
    simp only [digitsOf, Fin.val_zero, pow_zero, Nat.div_one] at h0
    rw [ZMod.natCast_eq_natCast_iff'] at h0
    have h1 : digitsOf p e (i/p) = digitsOf p e (j/p) := by
      funext n
      have := congrFun h n.succ
      simp only [digitsOf, Fin.val_succ] at this ⊢
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.mod_add_div i p, ← Nat.mod_add_div j p, h0, ih (down hi) (down hj) h1]

/-- `n` digits in layers below `J`. -/
structure Waves (p e J n : ℕ) where
  /-- the layer of a digit -/
  l : Fin n → ℤ
  /-- the point of a digit -/
  ω : Fin n → Fin e → ZMod p
  /-- the number of digits between two layers -/
  step : ℤ → ℤ
  /-- the difference of the points of two layers -/
  turn : ℤ → Fin e → ZMod p
  range : ∀ i, 0 ≤ l i ∧ l i < J
  mono : StrictMono l
  inj : Function.Injective ω
  step_sub : ∀ i j, step (l i - l j) = (i:ℤ) - j
  turn_sub : ∀ i j, turn (l i - l j) = ω i - ω j

/-- There is room for `p^e` digits. -/
theorem exists_waves (hp : 0 < p) {e n : ℕ} (hn : n ≤ p^e) : Nonempty (Waves p e (2^e * n) n) := by
  classical
  have lt (i : Fin n) : i.val < p^e := i.isLt.trans_le hn
  let l (i : Fin n) : ℤ := layerOf p e i
  let ω (i : Fin n) := digitsOf p e i
  have sub {i j k m : Fin n} (h : l i - l j = l k - l m) :
      (i:ℤ) - j = k - m ∧ ω i - ω j = ω k - ω m :=
    layerOf_sub hp (lt i) (lt j) (lt k) (lt m) h
  let ex (d : ℤ) := ∃ i j, l i - l j = d
  refine ⟨⟨l, ω, fun d => if h : ex d then (h.choose : ℤ) - h.choose_spec.choose else 0,
    fun d => if h : ex d then ω h.choose - ω h.choose_spec.choose else 0,
    fun i => ⟨Int.natCast_nonneg _, ?_⟩, fun i j h => ?_, fun i j h => ?_, fun i j => ?_,
    fun i j => ?_⟩⟩
  · have h1 := layerOf_le (p := p) e i
    have h2 := Nat.mul_lt_mul_of_pos_left i.isLt (Nat.two_pow_pos e)
    exact Int.ofNat_lt.mpr (h1.trans_lt h2)
  · exact Int.ofNat_lt.mpr (layerOf_lt hp (lt j) h)
  · exact Fin.ext (digitsOf_inj hp (lt i) (lt j) h)
  · have h : ex (l i - l j) := ⟨i, j, rfl⟩
    rw [dite_eq_left h]
    exact (sub h.choose_spec.choose_spec).1
  · have h : ex (l i - l j) := ⟨i, j, rfl⟩
    rw [dite_eq_left h]
    exact (sub h.choose_spec.choose_spec).2

end Threshold.Short
