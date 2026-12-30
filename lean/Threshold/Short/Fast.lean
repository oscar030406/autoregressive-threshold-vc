module

public import Threshold.Lower.Read
public import Threshold.Lower.Window
public import Threshold.Short.Rates
public import Threshold.Short.Stars
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Very short runs. After some zeros, a program without channels finds a new binary digit in every
step. -/

@[expose] public section

namespace Threshold.Short

open Finset Circuit Lower

private lemma score_window {d : ℕ} (W : ℤ → ℚ) {z : ℤ → ℤ} (hz : Binary z) (t : ℤ) :
    score (fun j : Fin d => (W (j.val+1) : ℝ)) (window d z t) =
      ((∑ l ∈ lags d, W l * (z (t - l) : ℤ) : ℚ) : ℝ) := by
  rw [score, Rat.cast_sum]
  refine sum_bij (fun j _ => j.val + 1) (fun j _ => mem_Icc.mpr ⟨by omega, j.isLt⟩)
    (fun i _ j _ h => Fin.ext (Nat.succ_injective h))
    (fun l hl => ⟨⟨l-1, by have := mem_Icc.mp hl; omega⟩, mem_univ _, by
      have := mem_Icc.mp hl; simp only; omega⟩) fun j _ => ?_
  rw [window, show t - 1 - (j.val:ℤ) = t - ((j.val+1 : ℕ):ℤ) by push_cast; ring]
  rcases hz (t - ((j.val+1 : ℕ):ℤ)) with e | e <;> rw [e] <;> simp

variable (T : ℕ) {G k : ℕ} {E : Type} [Field E] [Fintype E] [DecidableEq E]

/-- The places of the weights: a bank, a sign and a cell. -/
abbrev Place (G : ℕ) (E : Type) := Fin G × Bool × Cell E

/-- The first lag of a place. -/
noncomputable def origin (s : Place G E) : ℤ := T + 3*T * (Fintype.equivFin (Place G E) s).val

/-- Every place has `3 T` lags. -/
noncomputable def lagOf (e : Place G E × Fin (3*T)) : ℤ := origin T e.1 + e.2.val

/-- The weights at the lags of a place. The function `U` holds the numbers of a bank and a line. -/
noncomputable def cellValue (U : Fin G → E × E → ℤ → ℚ) (e : Place G E × Fin (3*T)) : ℚ :=
  (if e.1.2.1 then 1 else -1) * ∑ m, U e.1.1 m (e.2.val - T) * cellWeight m e.1.2.2

/-- All weights. The first lags subtract the digits that are already known. -/
noncomputable def weight (k : ℕ) (U : Fin G → E × E → ℤ → ℚ) (l : ℤ) : ℚ :=
  (if l < k then -(2:ℚ)^l.toNat else 0) + spread (lagOf T) (cellValue T U) l

/-- The ones of a prompt: the cells whose weights add up to a multiple of a line. -/
def Ones (c : Fin k → ℤ) (f : Fin G) (m : E × E) (e : Fin k × Place G E) : Prop :=
  e.2.1 = f ∧ InStars m (if e.2.2.1 then c e.1 else -c e.1).toNat e.2.2.2

/-- Their times. The prompt for digit `j` is shifted by `j`. -/
noncomputable def asked (j : Fin k) (e : Fin k × Place G E) : ℤ :=
  -(origin T e.2 + e.1.val + (j.val + 1))

/-- The prompt and the digits up to `j`. The last digit comes at time `T`. -/
noncomputable def answers (c : Fin k → ℤ) (f : Fin G) (m : E × E) (j : Fin k) (a : Fin k → ℕ) :
    ℤ → ℤ :=
  bits (Sum.elim (fun h => h ≤ j ∧ a h = 1) (Ones c f m))
    (Sum.elim (fun h => (T:ℤ) - j.val + h.val) (asked T j))

variable {T} {U : Fin G → E × E → ℤ → ℚ}

lemma origin_ge (s : Place G E) : (T:ℤ) ≤ origin T s :=
  le_add_of_nonneg_right (by positivity)

lemma lagOf_inj : Function.Injective (lagOf (G := G) (E := E) T) := by
  rintro ⟨s, y⟩ ⟨s', y'⟩ h
  unfold lagOf origin at h
  have h : T + 3*T * (Fintype.equivFin (Place G E) s).val + y.val =
      T + 3*T * (Fintype.equivFin (Place G E) s').val + y'.val := by exact_mod_cast h
  have e : finProdFinEquiv (Fintype.equivFin (Place G E) s, y) =
      finProdFinEquiv (Fintype.equivFin (Place G E) s', y') := Fin.ext (by
    change y.val + 3*T * (Fintype.equivFin (Place G E) s).val =
      y'.val + 3*T * (Fintype.equivFin (Place G E) s').val
    omega)
  obtain ⟨e1, e2⟩ := Prod.mk.inj (finProdFinEquiv.injective e)
  rw [(Fintype.equivFin _).injective e1, e2]

lemma lagOf_lt (e : Place G E × Fin (3*T)) :
    lagOf T e < T + 3*T * (G * (4 * Fintype.card E^2) : ℕ) := by
  have card : Fintype.card (Place G E) = G * (4 * Fintype.card E^2) := by
    simp only [Place, Cell, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool]
    ring
  have h : e.2.val + 3*T * (Fintype.equivFin (Place G E) e.1).val <
      3*T * (G * (4 * Fintype.card E^2)) :=
    (finProdFinEquiv (Fintype.equivFin (Place G E) e.1, e.2)).isLt.trans_eq
      (by rw [card, mul_comm])
  unfold lagOf origin
  exact_mod_cast (show T + 3*T * (Fintype.equivFin (Place G E) e.1).val + e.2.val < _ by omega)

lemma weight_young (hk : k ≤ T) {l : ℤ} (hl : l < k) : weight T k U l = -(2:ℚ)^l.toNat := by
  rw [weight, ite_eq_left hl, spread, Function.extend_apply', Pi.zero_apply, add_zero]
  rintro ⟨e, rfl⟩
  have := origin_ge (T := T) e.1
  unfold lagOf at hl
  omega

lemma weight_old (hk : k ≤ T) (e : Place G E × Fin (3*T)) :
    weight T k U (lagOf T e) = cellValue T U e := by
  have := origin_ge (T := T) e.1
  rw [weight, ite_eq_right (by unfold lagOf; omega), zero_add, spread, lagOf_inj.extend_apply]

lemma asked_lt (j : Fin k) (e : Fin k × Place G E) : asked T j e < 1 := by
  have := origin_ge (T := T) e.2
  unfold asked
  omega

lemma asked_inj (hk : k ≤ T) (j : Fin k) : Function.Injective (asked (G := G) (E := E) T j) := by
  rintro ⟨u, s⟩ ⟨u', s'⟩ h
  have h := lagOf_inj (T := T) (a₁ := (s, ⟨u.val, by omega⟩)) (a₂ := (s', ⟨u'.val, by omega⟩)) (by
    unfold asked at h
    simp only [lagOf] at h ⊢
    linarith)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [h1, Fin.ext (Fin.mk.inj h2)]

open Classical in
/-- What a prompt reads. The numbers `c` are multiplicities with signs. -/
lemma prompt_sum {c : Fin k → ℤ} (hc : ∀ u, |c u| ≤ Fintype.card E) (f : Fin G) (m : E × E)
    {x : ℤ} {y : Fin k → Fin (3*T)} (hy : ∀ u, ((y u).val:ℤ) - T = x + u.val) :
    ∑ e with Ones c f m e, cellValue T U (e.2, y e.1) = ∑ u, (c u:ℚ) * U f m (x + u.val) := by
  have stars {n : ℕ} (hn : n ≤ Fintype.card E) (v : E × E → ℚ) :
      ∑ z, (if InStars m n z then ∑ m', v m' * cellWeight m' z else 0) = n * v m := by
    rw [← sum_filter, sum_comm, sum_eq_single_of_mem m (mem_univ _)]
    · have := congrArg (Int.cast : ℤ → ℚ) (stars_sum m m hn)
      rw [Int.cast_sum, ite_eq_left rfl, Int.cast_natCast] at this
      rw [← mul_sum, this, mul_comm]
    · intro m' _ ne
      have := congrArg (Int.cast : ℤ → ℚ) (stars_sum m m' hn)
      rw [Int.cast_sum, ite_eq_right ne, Int.cast_zero] at this
      rw [← mul_sum, this, mul_zero]
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  have small := abs_le.mp (hc u)
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem f (mem_univ _) fun f' _ ne =>
    sum_eq_zero fun s _ => ite_eq_right fun h => ne h.1, Fintype.sum_prod_type, Fintype.sum_bool]
  have s1 := stars (n := (c u).toNat) (by omega) fun m' => U f m' (x + u.val)
  have s2 := stars (n := (-c u).toNat) (by omega) fun m' => U f m' (x + u.val)
  have e : (c u : ℚ) = ((c u).toNat : ℚ) - ((-c u).toNat : ℚ) := by
    exact_mod_cast (Int.toNat_sub_toNat_neg (c u)).symm
  simp only [Ones, cellValue, hy, true_and, ite_true, one_mul, Bool.false_eq_true, ite_false,
    neg_one_mul]
  rw [s1, e, sub_mul, ← s2, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun z _ => by split <;> simp

/-- After time 0 the ones are digits. -/
private lemma answers_one {c : Fin k → ℤ} {f : Fin G} {m : E × E} {j : Fin k} {a : Fin k → ℕ}
    {n : ℤ} (hn : 1 ≤ n) :
    answers T c f m j a n = 1 ↔ ∃ h ≤ j, a h = 1 ∧ (T:ℤ) - j.val + h.val = n := by
  rw [answers, bits_one, Sum.exists]
  refine (or_iff_left ?_).trans (exists_congr fun h => and_assoc)
  rintro ⟨e, _, eq⟩
  have := asked_lt (T := T) j e
  simp only [Sum.elim_inr] at eq
  omega

/-- The prompt does not depend on the digits. -/
private lemma answers_early (hk : k ≤ T) {c : Fin k → ℤ} {f : Fin G} {m : E × E} {j : Fin k}
    {a : Fin k → ℕ} {n : ℤ} (hn : n < 1) :
    answers T c f m j a n = 1 ↔ ∃ e, Ones c f m e ∧ asked T j e = n := by
  rw [answers, bits_one, Sum.exists]
  refine or_iff_right ?_
  rintro ⟨h, _, eq⟩
  have := j.isLt
  simp only [Sum.elim_inl] at eq
  omega

variable {d : ℕ}

/-- The score of the signal: the number of the prompt without the known digits. -/
private lemma answers_score (hk : k ≤ T) (long : T + 3*T * (G * (4 * Fintype.card E^2)) ≤ d)
    {c : Fin k → ℤ} (hc : ∀ u, |c u| ≤ Fintype.card E) (f : Fin G) (m : E × E) (j : Fin k)
    {a : Fin k → ℕ} (ha : ∀ h, a h < 2) {n : ℤ} (h1 : 1 ≤ n) (hn : n ≤ T) :
    ∑ l ∈ lags d, weight T k U l * (answers T c f m j a (n - l) : ℤ) =
      ∑ u, (c u:ℚ) * U f m (n - T + j.val + 1 + u.val) -
        ∑ h with (T:ℤ) - j.val + h.val < n, (a h:ℚ) * 2^(n - (T - j.val + h.val)).toNat := by
  classical
  have hj := j.isLt
  have dT : T ≤ d := by omega
  let y (u : Fin k) : Fin (3*T) := ⟨(n + j.val + 1 + u.val).toNat, by have := u.isLt; omega⟩
  have hy (u : Fin k) : ((y u).val:ℤ) = n + j.val + 1 + u.val := by
    have := u.isLt
    simp only [y]
    omega
  have lag (e : Fin k × Place G E) : n - asked T j e = lagOf T (e.2, y e.1) := by
    rw [lagOf, hy, asked]
    ring
  rw [answers, sum_events, sum_filter, Fintype.sum_sum_type]
  · refine ((add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)).trans (sub_eq_add_neg _ _).symm
    · rw [← prompt_sum hc f m (y := y) fun u => by rw [hy]; ring, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      have low := origin_ge (T := T) e.2
      have high := lagOf_lt (e.2, y e.1)
      have : ((T + 3*T * (G * (4 * Fintype.card E^2)) : ℕ):ℤ) ≤ d := by exact_mod_cast long
      push_cast at this high
      have in_reach : 1 ≤ n - asked T j e ∧ n - asked T j e ≤ d := by
        rw [lag]
        constructor
        · change 1 ≤ origin T e.2 + ((y e.1).val:ℤ); omega
        · linarith
      simp only [Sum.elim_inr, and_iff_left in_reach]
      rw [lag, weight_old hk]
    · rw [← sum_neg_distrib, sum_filter]
      refine sum_congr rfl fun h _ => ?_
      by_cases before : (T:ℤ) - j.val + h.val < n
      · rw [ite_eq_left before]
        have bit : a h = 0 ∨ a h = 1 := by have := ha h; omega
        rcases bit with b | b
        · rw [b, Nat.cast_zero, zero_mul, neg_zero]
          exact ite_eq_right fun e => absurd (b.symm.trans e.1.2) zero_ne_one
        · rw [b, Nat.cast_one, one_mul]
          refine (ite_eq_left ⟨⟨Fin.le_def.mpr (by omega), b⟩, ?_, ?_⟩).trans
            (weight_young hk ?_) <;> simp only [Sum.elim_inl] <;> omega
      · rw [ite_eq_right before]
        exact ite_eq_right fun e => before (by have := e.2.1; simp only [Sum.elim_inl] at this; omega)
  · rintro (h | e) (h' | e') _ _ eq <;> simp only [Sum.elim_inl, Sum.elim_inr] at eq
    · exact congrArg _ (Fin.ext (by omega))
    · have := asked_lt (T := T) j e'; omega
    · have := asked_lt (T := T) j e; omega
    · exact congrArg _ (asked_inj hk j eq)

/-- The digits and the prompt follow the rule. -/
private lemma answers_rule (hk : k ≤ T) (long : T + 3*T * (G * (4 * Fintype.card E^2)) ≤ d)
    {c : Fin k → ℤ} (hc : ∀ u, |c u| ≤ Fintype.card E) (f : Fin G) (m : E × E) (i j : Fin k)
    {a : Fin k → ℕ} (ha : ∀ h, a h < 2)
    (value : ∀ x : ℤ, ∑ u, (c u:ℚ) * U f m (x + u.val) = rate (2^(6*k)) i ^ x * binary a)
    {n : ℤ} (h1 : 1 ≤ n) (hn : n ≤ T) :
    answers T c f m j a n = 1 ↔
      1 ≤ ∑ l ∈ lags d, weight T k U l * (answers T c f m j a (n - l) : ℤ) := by
  have hj := j.isLt
  rw [answers_score hk long hc f m j ha h1 hn, value]
  by_cases early : n < T - j.val
  · rw [filter_false_of_mem fun h _ => by omega, sum_empty, sub_zero]
    refine iff_of_false ?_ (not_le.mpr ?_)
    · rw [answers_one h1]
      rintro ⟨h, _, _, eq⟩
      omega
    · obtain ⟨b0, b1⟩ := binary_range ha
      have r := rate_ge (2^(6*k)) i
      have : rate (2^(6*k)) i ^ (n - T + j.val + 1) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by linarith) (by omega)
      exact (mul_le_of_le_one_left b0 this).trans_lt b1
  · obtain ⟨s, hs⟩ : ∃ s : Fin k, n = T - j.val + s.val :=
      ⟨⟨(n - T + j.val).toNat, by omega⟩, by simp only; omega⟩
    subst hs
    rw [show (T:ℤ) - j.val + s.val - T + j.val + 1 = ((s.val+1 : ℕ):ℤ) by push_cast; ring,
      zpow_natCast]
    have same : ∑ h with (T:ℤ) - j.val + h.val < T - j.val + s.val,
        (a h:ℚ) * 2^((T:ℤ) - j.val + s.val - (T - j.val + h.val)).toNat =
        ∑ h with h < s, (a h:ℚ) * 2^(s.val - h.val) := by
      refine sum_congr (filter_congr fun h _ => by rw [Fin.lt_def]; omega) fun h _ => ?_
      rw [show ((T:ℤ) - j.val + s.val - (T - j.val + h.val)).toNat = s.val - h.val by omega]
    rw [same, next_digit ha i s, answers_one h1]
    constructor
    · rintro ⟨h, _, one, eq⟩
      rwa [← show h = s from Fin.ext (by omega)]
    · exact fun h => ⟨s, Fin.le_def.mpr (by omega), h, rfl⟩

/-- One prompt for every bank, line, number and digit. -/
theorem fast_shatter (hd : 0 < d) (G : ℕ) (E : Type) [Field E] [Fintype E] (hk : k ≤ T)
    (long : T + 3*T * (G * (4 * Fintype.card E^2)) ≤ d)
    (big : (4 * 2^(6*k))^(k-1) ≤ Fintype.card E) : CanRead hd T (G * Fintype.card E^2 * k^2) := by
  classical
  obtain ⟨c, small, g, g0, sep⟩ := exists_filter (k := k) (D := 2^(6*k))
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))) (by positivity)
  have hc (i u : Fin k) : |c i u| ≤ Fintype.card E := (small i u).trans (by exact_mod_cast big)
  have card : Fintype.card ((Fin G × (E × E)) × Fin k × Fin k) = G * Fintype.card E^2 * k^2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  let e := Fintype.equivFinOfCardEq card
  let z (a : Fin G × (E × E) → Fin k → Fin k → ℕ) (i : (Fin G × (E × E)) × Fin k × Fin k) :=
    answers T (c i.2.1) i.1.1 i.1.2 i.2.2 (a i.1 i.2.1)
  refine ⟨fun i => window d (z 0 (e.symm i)) 1, fun y => ?_⟩
  let a (f : Fin G × (E × E)) (i j : Fin k) : ℕ := if y (e (f, i, j)) then 1 else 0
  have ha (f) (i j) : a f i j < 2 := by simp only [a]; split <;> norm_num
  let U (f : Fin G) (m : E × E) (x : ℤ) : ℚ :=
    ∑ i, binary (a (f, m) i) / g i * rate (2^(6*k)) i ^ x
  have value (f : Fin G) (m : E × E) (i : Fin k) (x : ℤ) :
      ∑ u, (c i u:ℚ) * U f m (x + u.val) = rate (2^(6*k)) i ^ x * binary (a (f, m) i) := by
    calc _ = ∑ r, binary (a (f, m) r) / g r *
          ∑ u, (c i u:ℚ) * rate (2^(6*k)) r ^ (x + u.val) := by
          simp only [U, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun r _ => sum_congr rfl fun u _ => mul_left_comm _ _ _
      _ = binary (a (f, m) i) / g i * (g i * rate (2^(6*k)) i ^ x) := by
          simp only [sep, mul_ite, mul_zero]
          rw [sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
      _ = _ := by
          have := g0 i
          field_simp
  refine ⟨fun j => weight T k U (j.val+1), fun i => ?_⟩
  obtain ⟨⟨⟨f, m⟩, r, j⟩, rfl⟩ := e.surjective i
  have T0 : 1 ≤ T := by have := j.isLt; omega
  have start : window d (z 0 (e.symm (e ((f, m), r, j)))) 1 = window d (z a ((f, m), r, j)) 1 := by
    rw [e.symm_apply_apply]
    funext l
    simp only [window, z]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, answers_early hk (by omega),
      answers_early hk (by omega)]
  have bin : Binary (z a ((f, m), r, j)) := bits_binary _ _
  have rule (t : ℕ) (ht : t < T) : z a ((f, m), r, j) (1+t) = 1 ↔
      1 ≤ score (fun l : Fin d => (weight T k U (l.val+1) : ℝ))
        (window d (z a ((f, m), r, j)) (1+t)) := by
    rw [score_window (weight T k U) bin, answers_rule hk long (hc r) f m r j (ha _ _)
      (value f m r) (by omega) (by omega)]
    exact_mod_cast Iff.rfl
  change state _ (window d (z 0 (e.symm (e ((f, m), r, j)))) 1) T ⟨0,hd⟩ = _
  rw [start, playback hd rule le_rfl, window, Bool.eq_iff_iff, decide_eq_true_eq,
    answers_one (by push_cast; omega)]
  have last : a (f, m) r j = 1 ↔ y (e ((f, m), r, j)) = true := by
    simp only [a]
    split <;> simp_all
  rw [← last]
  constructor
  · rintro ⟨h, _, one, eq⟩
    rwa [← show h = j from Fin.ext (by push_cast at eq; omega)]
  · exact fun h => ⟨j, le_rfl, h, by push_cast; ring⟩

/-- Runs with `T^2 ≤ log d` read a constant fraction of `d T` bits. -/
theorem fast_runs {d T : ℕ} (hd : 0 < d) (hT : 8 ≤ T) (small : T^2 ≤ Nat.log 2 d) :
    ∃ m, CanRead hd T m ∧ d * T ≤ 1728 * m := by
  obtain ⟨k, hk⟩ : ∃ k, k = T/4 := ⟨_, rfl⟩
  have k6 : T ≤ 6*k := by omega
  have k4 : (4*k)^2 ≤ T^2 := Nat.pow_le_pow_left (by omega) 2
  let E := GaloisField 2 (6*k^2)
  let _ : Fintype E := Fintype.ofFinite E
  have cE : Fintype.card E = 2^(6*k^2) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by have : 0 < k := by omega
                                   positivity)
  obtain ⟨P, hP⟩ : ∃ P, P = Fintype.card E^2 := ⟨_, rfl⟩
  have room : 24 * T * P ≤ d := by
    have k2 : 2 ≤ k := by omega
    calc _ ≤ 2^(8+k) * P := by
          have : k < 2^k := Nat.lt_two_pow_self
          rw [pow_add]
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2^(4*k^2) * P := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by nlinarith))
      _ = 2^((4*k)^2) := by rw [hP, cE, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2^(Nat.log 2 d) := Nat.pow_le_pow_right two_pos (k4.trans small)
      _ ≤ d := Nat.pow_log_le_self 2 hd.ne'
  have P0 : 0 < 24 * T * P := by
    have : 0 < P := by rw [hP, cE]; positivity
    positivity
  obtain ⟨G, hG⟩ : ∃ G, G = d / (24*T*P) := ⟨_, rfl⟩
  have G1 : 1 ≤ G := hG ▸ Nat.div_pos room P0
  have G2 : 24*T*P*G ≤ d := hG ▸ Nat.mul_div_le d _
  have G3 : d < 24*T*P*(G+1) := hG ▸ Nat.lt_mul_div_succ d P0
  refine ⟨_, fast_shatter (k := k) hd G E (by omega) ?_ ?_, ?_⟩
  · rw [← hP]
    have : T * 1 ≤ T * (12 * (P * G)) := Nat.mul_le_mul_left _ (by
      have : 0 < P := Nat.pos_of_ne_zero fun e => by simp [e] at P0
      nlinarith [Nat.mul_pos this G1])
    linarith
  · rw [cE, show (4:ℕ) = 2^2 from rfl, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by
      obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
      rw [Nat.add_sub_cancel]
      nlinarith)
  · rw [← hP]
    have h1 : d ≤ 48*T*P*G := by nlinarith [Nat.mul_le_mul_left (24*T*P) G1]
    calc d * T ≤ 48*T*P*G * T := Nat.mul_le_mul_right _ h1
      _ = 48 * (G*P) * T^2 := by ring
      _ ≤ 48 * (G*P) * (6*k)^2 := by gcongr
      _ = _ := by ring

end Threshold.Short
