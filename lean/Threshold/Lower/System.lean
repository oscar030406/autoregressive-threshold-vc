module

public import Threshold.Lower.Scalar
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Threshold systems. Every channel becomes two equal channels, so that no channel reads itself.
Four channels that are always one supply the constants. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit

/-- The sum that channel `a` receives in frame `t` from all channels, itself included. -/
def total (ρ N : ℕ) (w : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ → ℤ) (a : ℕ) (t : ℤ) : ℤ :=
  ∑ j ∈ range ρ, ∑ l ∈ lags N, w a j l * X j (t - l)

/-- The weights for two copies `2 a` and `2 a + 1` of every channel `a`. A copy reads its twin and
the even copies of the other channels. -/
def twin (w : ℕ → ℕ → ℕ → ℤ) (a j l : ℕ) : ℤ :=
  if a / 2 = j / 2 ∨ j % 2 = 0 then w (a/2) (j/2) l else 0

lemma received_twin {ρ N : ℕ} (w : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ → ℤ) {a : ℕ} (ha : a < 2*ρ)
    (t : ℤ) : received (2*ρ) N (twin w) (fun j => X (j/2)) a t = total ρ N w X (a/2) t := by
  have term (j : ℕ) : ∑ l ∈ lags N, twin w a j l * X (j/2) (t - l) =
      if a / 2 = j / 2 ∨ j % 2 = 0 then ∑ l ∈ lags N, w (a/2) (j/2) l * X (j/2) (t - l) else 0 := by
    unfold twin
    split <;> simp
  rw [received, sum_congr rfl fun j _ => term j, ← sum_filter, filter_filter, total]
  refine sum_nbij' (fun j => j/2) (fun k => if k = a/2 then 2*(a/2) + 1 - a%2 else 2*k)
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    split <;> omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    split <;> omega
  · intro k hk
    simp only [mem_range] at hk ⊢
    split <;> omega

/-- The two copies of all channels after four channels that are always one. -/
def withMarkers (X : ℕ → ℤ → ℤ) (i : ℕ) (t : ℤ) : ℤ := if i < 4 then 1 else X ((i-4)/2) t

/-- The weights of the copies and the markers for the weights `w` and the thresholds `h`. -/
def markedWeights (B : ℤ) (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ) (i j l : ℕ) : ℤ :=
  if i < 4 then (if j < 4 ∧ l = 1 then 3 * B else 0)
  else if j < 4 then (if l = 1 then 2 * B - (if j = 0 then 2 * h ((i-4)/2) - 1 else 0) else 0)
  else 2 * twin w (i-4) (j-4) l

private lemma at_one {N : ℕ} (hN : 1 ≤ N) (c : ℤ) (f : ℕ → ℤ) :
    ∑ l ∈ lags N, (if l = 1 then c else 0) * f l = c * f 1 := by
  rw [sum_eq_single_of_mem 1 (by simp [hN])]
  · simp
  · intro l _ hl; simp [hl]

private lemma split_range (ρ : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℤ) :
    ∑ j ∈ range (ρ+4) with P j, f j =
      ((((if P 0 then f 0 else 0) + if P 1 then f 1 else 0) + if P 2 then f 2 else 0) +
        if P 3 then f 3 else 0) + ∑ j ∈ range ρ with P (j+4), f (j+4) := by
  rw [sum_filter, add_comm ρ 4, sum_range_add, sum_filter]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  congr 1
  exact sum_congr rfl fun j _ => by rw [add_comm 4 j]

private lemma receive_marker {ρ N : ℕ} (hN : 1 ≤ N) (B : ℤ) (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ)
    (X : ℕ → ℤ → ℤ) {i : ℕ} (hi : i < 4) (t : ℤ) :
    received (ρ+4) N (markedWeights B w h) (withMarkers X) i t = 9 * B := by
  have one (j : ℕ) (hj : j < 4) : ∑ l ∈ lags N,
      markedWeights B w h i j l * withMarkers X j (t-l) = 3 * B := by
    have := at_one hN (3*B) (fun _ => 1)
    simpa [markedWeights, withMarkers, hi, hj] using this
  rw [received, split_range]
  rw [one 0 (by omega), one 1 (by omega), one 2 (by omega), one 3 (by omega)]
  rw [sum_eq_zero (s := (range ρ).filter _) fun j _ => ?_]
  · interval_cases i <;> simp <;> ring
  · exact sum_eq_zero fun l _ => by simp [markedWeights, hi]

private lemma receive_channel {ρ N : ℕ} (hN : 1 ≤ N) (B : ℤ) (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ)
    (X : ℕ → ℤ → ℤ) {a : ℕ} (ha : a < 2*ρ) (t : ℤ) :
    received (2*ρ+4) N (markedWeights B w h) (withMarkers X) (a+4) t =
      8 * B + 1 + 2 * (total ρ N w X (a/2) t - h (a/2)) := by
  have na : ¬ a + 4 < 4 := by omega
  have one (j : ℕ) (hj : j < 4) : ∑ l ∈ lags N,
      markedWeights B w h (a+4) j l * withMarkers X j (t-l) =
        2 * B - (if j = 0 then 2 * h (a/2) - 1 else 0) := by
    have := at_one hN (2 * B - (if j = 0 then 2 * h (a/2) - 1 else 0)) (fun _ => 1)
    simpa [markedWeights, withMarkers, hj] using this
  rw [received, split_range]
  rw [one 0 (by omega), one 1 (by omega), one 2 (by omega), one 3 (by omega)]
  have rest : ∑ j ∈ range (2*ρ) with j+4 ≠ a+4, ∑ l ∈ lags N,
      markedWeights B w h (a+4) (j+4) l * withMarkers X (j+4) (t-l) =
        2 * total ρ N w X (a/2) t := by
    rw [← received_twin w X ha, received, mul_sum]
    refine sum_congr (by ext j; simp) fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by simp [markedWeights, withMarkers]; ring
  rw [rest]
  simp
  ring

private lemma twin_le {B : ℤ} (hB : 0 ≤ B) {w : ℕ → ℕ → ℕ → ℤ} (small : ∀ a j l, |w a j l| ≤ B)
    (a j l : ℕ) : |twin w a j l| ≤ B := by
  unfold twin
  split
  · exact small _ _ _
  · rwa [abs_zero]

private lemma marked_le {b : ℕ} {w : ℕ → ℕ → ℕ → ℤ} {h : ℕ → ℤ}
    (hh : ∀ a, 2 * |h a| + 1 ≤ 2^b) (small : ∀ a j l, |w a j l| ≤ 4 * 2^b) (i j l : ℕ) :
    |markedWeights (2^b) w h i j l| ≤ 2^(b+3) := by
  have B1 : (1:ℤ) ≤ 2^b := one_le_pow₀ (by norm_num)
  rw [show (2:ℤ)^(b+3) = 8 * 2^b by ring, abs_le]
  have w1 := abs_le.mp (twin_le (by omega) small (i-4) (j-4) l)
  have h1 := hh ((i-4)/2)
  have h2 := abs_le.mp (le_refl |h ((i-4)/2)|)
  unfold markedWeights
  split_ifs <;> constructor <;> omega

/-- A threshold system runs inside one scalar rule. -/
theorem system_rule {ρ N d b : ℕ} (hd : 0 < d) (hN : 1 ≤ N) (fit : (N+1) * 4^(2*ρ+4) ≤ d)
    (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ)
    (hh : ∀ a, 2 * |h a| + 1 ≤ 2^b) (small : ∀ a j l, |w a j l| ≤ 4 * 2^b)
    (mass : ∀ a j, 2 * ∑ l ∈ lags N, max (w a j l) 0 ≤ 3 * 2^b)
    {X : ℕ → ℤ → ℤ} (hb : ∀ a < ρ, Binary (X a))
    (rule : ∀ a < ρ, ∀ t : ℤ, 0 ≤ t → (X a t = 1 ↔ h a ≤ total ρ N w X a t))
    (u : ℤ) (hu : 0 ≤ u) (T : ℕ) :
    let a := numer (2*ρ+4) N d (markedWeights (2^b) w h)
    let z := tape (2*ρ+4) (withMarkers X)
    (∀ j, |a j| ≤ 2^(b+3)) ∧
      state (gridWeight (b+3) a) (window d z u) T = window d z (u + T) ∧
      Stable (b+3) T a (window d z u) := by
  have B1 : (1:ℤ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have e8 : (2:ℤ)^(b+3) = 8 * 2^b := by ring
  have sm := marked_le hh small
  refine ⟨numer_le (by positivity) sm, ?_⟩
  refine scalar_rule hd fit _ (M := 3 * 2^b) (by positivity) (by rw [e8]; omega) ?_ ?_ ?_ u hu T
  · intro i j _
    have single (c : ℤ) (hc : c ≤ 3 * 2^b) :
        ∑ l ∈ lags N, max (if l = 1 then c else 0) 0 ≤ 3 * 2^b := by
      rw [sum_eq_single_of_mem 1 (by simp [hN]) (fun l _ hl => by simp [hl])]
      simp only [ite_true]
      omega
    have zero : ∑ _l ∈ lags N, max (0:ℤ) 0 ≤ 3 * 2^b := by simp
    have h1 := hh ((i-4)/2)
    have h2 := abs_le.mp (le_refl |h ((i-4)/2)|)
    unfold markedWeights
    by_cases i4 : i < 4 <;> by_cases j4 : j < 4 <;>
      simp only [i4, j4, ite_true, ite_false, true_and, false_and]
    · exact single _ (by omega)
    · exact zero
    · exact single _ (by split_ifs <;> omega)
    · unfold twin
      split
      · refine le_trans (le_of_eq ?_) (mass ((i-4)/2) ((j-4)/2))
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]
      · simp
  · intro i hi t
    unfold withMarkers
    split
    · exact Or.inr rfl
    · exact hb _ (by omega) t
  · intro i hi t ht
    rw [e8]
    by_cases i4 : i < 4
    · rw [receive_marker hN _ _ _ _ i4]
      simp only [withMarkers, i4, ite_true, true_iff]
      omega
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + 4 := ⟨i-4, by omega⟩
      rw [receive_channel hN _ _ _ _ (by omega)]
      have hx : withMarkers X (a+4) t = X (a/2) t := by simp [withMarkers]
      rw [hx, rule (a/2) (by omega) t ht]
      constructor
      · constructor <;> intro <;> omega
      · omega

private lemma tape_congr {K : ℕ} {X Y : ℕ → ℤ → ℤ} {p : ℤ} (hp : p < mark K)
    (h : ∀ i < K, ∀ t ≤ (0:ℤ), X i t = Y i t) : tape K X p = tape K Y p := by
  have one : tape K X p = 1 ↔ tape K Y p = 1 := by
    simp only [tape_one]
    have low {i : ℕ} {t : ℤ} (e : p = t * mark K + mark i) : t ≤ 0 := by
      have := mark_pos i
      by_contra neg
      have : 1 * mark K ≤ t * mark K :=
        mul_le_mul_of_nonneg_right (by omega) (mark_pos K).le
      omega
    constructor <;> rintro ⟨i, hi, t, e, ht⟩ <;> refine ⟨i, hi, t, e, ?_⟩
    · rw [← h i hi t (low e)]; exact ht
    · rw [h i hi t (low e)]; exact ht
  rcases tape_binary K X p with a|a <;> rcases tape_binary K Y p with b|b <;>
    simp_all

/-- A system for the labels `y`. Its channels are the prompts `P` up to frame zero, they follow
their rules, and channel `o` shows the labels in the frame of step `T`. -/
structure Runs {R : Type} (ρ N T o b : ℕ) (P : R → ℕ → ℤ → ℤ) (y : R → Bool)
    (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ) (X : R → ℕ → ℤ → ℤ) : Prop where
  level : ∀ a, 2 * |h a| + 1 ≤ 2^b
  small : ∀ a j l, |w a j l| ≤ 4 * 2^b
  mass : ∀ a j, 2 * ∑ l ∈ lags N, max (w a j l) 0 ≤ 3 * 2^b
  binary : ∀ x, ∀ a < ρ, Binary (X x a)
  rule : ∀ x, ∀ a < ρ, ∀ t : ℤ, 0 ≤ t → (X x a t = 1 ↔ h a ≤ total ρ N w (X x) a t)
  prompt : ∀ x, ∀ a < ρ, ∀ t ≤ (0:ℤ), X x a t = P x a t
  shown : ∀ x, ∀ n : ℤ, (T:ℤ) ≤ (n+1) * 4^(2*ρ+4) → (X x o n = 1 ↔ y x = true)

/-- One family of prompts serves all systems with these channels, whatever the labels are. -/
private theorem prompts {R : Type} [Fintype R] {ρ N d T o : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (fit : (N+1) * 4^(2*ρ+4) ≤ d) (ho : o < ρ) (P : R → ℕ → ℤ → ℤ) :
    ∃ x : Fin (Fintype.card R) → Fin d → Bool, ∃ e : Fin (Fintype.card R) ≃ R,
      ∀ (y : R → Bool) (b : ℕ) (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ) (X : R → ℕ → ℤ → ℤ),
        Runs ρ N T o b P y w h X → ∃ a : Fin d → ℤ, (∀ j, |a j| ≤ 2^(b+3)) ∧
          ∀ i, state (gridWeight (b+3) a) (x i) T ⟨0,hd⟩ = y (e i) ∧ Stable (b+3) T a (x i) := by
  let e := (Fintype.equivFin R).symm
  let κ := 2*ρ + 4
  let φ := 2*o + 4
  have hφκ : φ < κ := by simp only [φ, κ]; omega
  have hA := mark_pos κ
  have hφ := mark_pos φ
  have gap := mark_gap hφκ
  let n : ℤ := (T + mark κ - 2 - mark φ) / mark κ
  let u : ℤ := n * mark κ + mark φ + 1 - T
  have n1 : n * mark κ ≤ T + mark κ - 2 - mark φ := Int.ediv_mul_le _ hA.ne'
  have n2 : T + mark κ - 2 - mark φ < n * mark κ + mark κ := by
    have := Int.lt_ediv_add_one_mul_self (T + mark κ - 2 - mark φ) hA
    linarith
  have u0 : 0 ≤ u := by simp only [u]; omega
  have u1 : u < mark κ := by simp only [u]; omega
  refine ⟨fun i => window d (tape κ (withMarkers (P (e i)))) u, e, fun y b w h X run => ?_⟩
  obtain ⟨hh, small, mass, hb, rule, start, out⟩ := run
  refine ⟨numer κ N d (markedWeights (2^b) w h), ?_, fun i => ?_⟩
  · exact numer_le (by positivity) (marked_le hh small)
  · have same : window d (tape κ (withMarkers (P (e i)))) u =
        window d (tape κ (withMarkers (X (e i)))) u := by
      funext j
      unfold window
      rw [tape_congr (by omega) fun k hk t ht => ?_]
      unfold withMarkers
      split
      · rfl
      · exact (start (e i) _ (by simp only [κ] at hk; omega) t ht).symm
    obtain ⟨_, st, stable⟩ := system_rule hd hN fit w h hh small mass
      (hb (e i)) (rule (e i)) u u0 T
    beta_reduce
    rw [same]
    refine ⟨?_, stable⟩
    rw [st]
    have bits : ∀ k < κ, Binary (withMarkers (X (e i)) k) := by
      intro k hk t
      unfold withMarkers
      split
      · exact Or.inr rfl
      · exact hb (e i) _ (by simp only [κ] at hk; omega) t
    have at_out : u + T - 1 - ((0:ℕ):ℤ) = n * mark κ + mark φ := by
      simp only [u]; push_cast; ring
    have far : (T:ℤ) ≤ (n+1) * 4^(2*ρ+4) := by
      change (T:ℤ) ≤ (n+1) * mark κ
      linarith
    have key := out (e i) n far
    simp only [window]
    rw [at_out, at_mark bits hφκ]
    have hx : withMarkers (X (e i)) φ n = X (e i) o n := by
      unfold withMarkers
      rw [ite_eq_right (show ¬ φ < 4 by simp only [φ]; omega),
        show (φ - 4)/2 = o by simp only [φ]; omega]
    rw [hx, Bool.eq_iff_iff, decide_eq_true_iff, key]

/-- A family of systems whose prompts do not depend on the labels gives a shattered set. -/
theorem read_of_system {R : Type} [Fintype R] {ρ N d b T o : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (fit : (N+1) * 4^(2*ρ+4) ≤ d) (ho : o < ρ) (P : R → ℕ → ℤ → ℤ)
    (make : ∀ y : R → Bool, ∃ w h X, Runs ρ N T o b P y w h X) :
    StableRead hd T (b+3) (Fintype.card R) := by
  obtain ⟨x, e, run⟩ := prompts (T := T) hd hN fit ho P
  refine ⟨x, fun y => ?_⟩
  obtain ⟨w, h, X, r⟩ := make fun z => y (e.symm z)
  obtain ⟨a, small, ans⟩ := run _ b w h X r
  exact ⟨a, small, fun i => by simpa using ans i⟩

/-- The same if the size of the weights may depend on the labels. -/
theorem read_exact {R : Type} [Fintype R] {ρ N d T o : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (fit : (N+1) * 4^(2*ρ+4) ≤ d) (ho : o < ρ) (P : R → ℕ → ℤ → ℤ)
    (make : ∀ y : R → Bool, ∃ b w h X, Runs ρ N T o b P y w h X) :
    CanRead hd T (Fintype.card R) := by
  obtain ⟨x, e, run⟩ := prompts (T := T) hd hN fit ho P
  refine ⟨x, fun y => ?_⟩
  obtain ⟨b, w, h, X, r⟩ := make fun z => y (e.symm z)
  obtain ⟨a, _, ans⟩ := run _ b w h X r
  obtain ⟨v, hv⟩ := grid_rational (b+3) a
  exact ⟨v, fun i => by rw [hv]; simpa using (ans i).1⟩

end Threshold.Lower
