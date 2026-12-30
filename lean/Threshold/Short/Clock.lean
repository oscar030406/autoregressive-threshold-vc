module

public import Threshold.Lower.System
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Systems with a clock. One start bit shows the time to all channels, so that every threshold can
depend on the time. The prompt can also enable the channels in single frames. -/

@[expose] public section

namespace Threshold.Short

open Finset Circuit Lower

/-- What channel `c` receives in frame `t`. -/
def gather (ρ N : ℕ) (w : ℕ → ℕ → ℕ → ℚ) (X : ℕ → ℤ → ℤ) (c : ℕ) (t : ℤ) : ℚ :=
  ∑ j ∈ range ρ, ∑ l ∈ lags N, w c j l * X j (t - l)

/-- A system for the labels `y`. Before frame zero its channels are the prompts `P`. In each of the
next `H` frames channel `c` compares what it receives with the threshold `h c t`, if the prompt
enables it. Later all channels are zero. Channel zero gives the answer. -/
structure Timed {R : Type} (ρ N H : ℕ) (P : R → ℕ → ℤ → ℤ) (On : R → ℕ → ℤ → Prop) (y : R → Bool)
    (w : ℕ → ℕ → ℕ → ℚ) (h : ℕ → ℤ → ℚ) (X : R → ℕ → ℤ → ℤ) : Prop where
  binary : ∀ x, ∀ c < ρ, Binary (X x c)
  prompt : ∀ x, ∀ c < ρ, ∀ t < (0:ℤ), X x c t = P x c t
  rule : ∀ x, ∀ c < ρ, ∀ t : ℤ, 0 ≤ t →
    (X x c t = 1 ↔ t < H ∧ On x c t ∧ h c t ≤ gather ρ N w (X x) c t)
  shown : ∀ x, (∃ t : ℤ, 0 ≤ t ∧ X x 0 t = 1) ↔ y x = true

/-- Finitely many rational numbers have a common denominator. -/
private lemma clear {ι : Type} (s : Finset ι) (f : ι → ℚ) :
    ∃ Q : ℤ, 0 < Q ∧ ∀ i ∈ s, ∃ z : ℤ, (z:ℚ) = Q * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ h => absurd h (notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨Q, hQ, h⟩ := ih
    refine ⟨Q * (f a).den, mul_pos hQ (by exact_mod_cast (f a).den_pos), fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl | hi
    · refine ⟨Q * (f i).num, ?_⟩
      push_cast
      rw [mul_assoc, mul_comm ((f i).den:ℚ), Rat.mul_den_eq_num]
    · obtain ⟨z, hz⟩ := h i hi
      exact ⟨z * (f a).den, by push_cast; rw [hz]; ring⟩

/-- The channels after a start bit, an enable channel and a channel that keeps the answer. Every
frame comes one step later. -/
noncomputable def clocked (ρ H : ℕ) (On : ℕ → ℤ → Prop) (X : ℕ → ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, t => if t = -1 then 1 else 0
  | 1, t => open Classical in
    if ∃ c < ρ, ∃ s : ℤ, 1 ≤ s ∧ s ≤ H ∧ On c (s-1) ∧ t = s - (c+1)*(H+1) then 1 else 0
  | 2, t => open Classical in if ∃ s < t, X 0 (s-1) = 1 then 1 else 0
  | c+3, t => X c (t-1)

/-- The weights of these channels. -/
def wiring (H : ℕ) (U : ℤ) (v : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 2, 2, l => if l = 1 then 1 else 0
  | 2, 3, l => if l = 1 then 1 else 0
  | c+3, 0, l => if 2 ≤ l ∧ l ≤ H+1 then U - h c (l-2) else 0
  | c+3, 1, l => if l = (c+1)*(H+1) then U else 0
  | c+3, j+3, l => v c j l
  | _, _, _ => 0

/-- Their thresholds. -/
def bar (U : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | _ => 2 * U

section

variable {ρ N H : ℕ} {On : ℕ → ℤ → Prop} {X : ℕ → ℤ → ℤ}

private lemma clocked_binary (hb : ∀ c < ρ, Binary (X c)) {a : ℕ} (ha : a < ρ+3) :
    Binary (clocked ρ H On X a) := by
  intro t
  unfold clocked
  split
  · split <;> simp
  · split <;> simp
  · split <;> simp
  · exact hb _ (by omega) _

private lemma one_term {n m : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) (c : ℤ) (f : ℕ → ℤ) :
    ∑ l ∈ lags n, (if l = m then c else 0) * f l = c * f m := by
  rw [sum_eq_single_of_mem m (mem_Icc.mpr ⟨hm, hn⟩) fun l _ hl => by rw [ite_eq_right hl, zero_mul],
    ite_eq_left rfl]

private lemma binary_abs {z : ℤ → ℤ} (hz : Binary z) (t : ℤ) (c : ℤ) : |c * z t| ≤ |c| := by
  rcases hz t with e | e <;> rw [e] <;> simp

/-- The client's part of the sum of channel `c`. -/
private lemma total_client (U : ℤ) (v : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ → ℤ) (c : ℕ) (t : ℤ) :
    total (ρ+3) N (wiring H U v h) (clocked ρ H On X) (c+3) t =
      ∑ l ∈ lags N, (if 2 ≤ l ∧ l ≤ H+1 then U - h c (l-2) else 0) * clocked ρ H On X 0 (t-l) +
      ∑ l ∈ lags N, (if l = (c+1)*(H+1) then U else 0) * clocked ρ H On X 1 (t-l) +
      total ρ N v X c (t-1) := by
  rw [total, add_comm ρ 3, sum_range_add]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  congr 1
  · rw [show ∑ l ∈ lags N, wiring H U v h (c+3) 2 l * clocked ρ H On X 2 (t-l) = 0 from
      sum_eq_zero fun l _ => zero_mul _, add_zero]
    rfl
  · refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rw [add_comm 3 j]
    change v c j l * X j (t - l - 1) = v c j l * X j (t - 1 - l)
    rw [sub_right_comm]

/-- All channels follow their rules. -/
private lemma clocked_rule (hρ : 0 < ρ) (hb : ∀ c < ρ, Binary (X c)) (quiet : ∀ c < ρ, X c (-1) = 0)
    {v : ℕ → ℕ → ℕ → ℤ} {h : ℕ → ℤ → ℤ} {U : ℤ}
    (rule : ∀ c < ρ, ∀ t : ℤ, 0 ≤ t →
      (X c t = 1 ↔ t < H ∧ On c t ∧ h c t ≤ total ρ N v X c t))
    (room : (ρ+1)*(H+1) ≤ N)
    (big : ∀ c < ρ, ∀ t, ∑ j ∈ range ρ, ∑ l ∈ lags N, |v c j l| + |h c t| < U)
    {a : ℕ} (ha : a < ρ+3) {t : ℤ} (ht : 0 ≤ t) :
    clocked ρ H On X a t = 1 ↔
      bar U a ≤ total (ρ+3) N (wiring H U v h) (clocked ρ H On X) a t := by
  have N1 : 1 ≤ N := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) room
  match a, ha with
  | 0, _ =>
    have z : total (ρ+3) N (wiring H U v h) (clocked ρ H On X) 0 t = 0 :=
      sum_eq_zero fun j _ => sum_eq_zero fun l _ => by simp [wiring]
    rw [z]
    simp only [clocked, bar]
    rw [ite_eq_right (by omega)]
    norm_num
  | 1, _ =>
    have z : total (ρ+3) N (wiring H U v h) (clocked ρ H On X) 1 t = 0 :=
      sum_eq_zero fun j _ => sum_eq_zero fun l _ => by simp [wiring]
    rw [z]
    simp only [clocked, bar]
    rw [ite_eq_right]
    · norm_num
    · rintro ⟨c, _, s, _, s2, _, e⟩
      have : (H:ℤ) + 1 ≤ (c+1)*(H+1) := le_mul_of_one_le_left (by omega) (by omega)
      omega
  | 2, _ =>
    have z : total (ρ+3) N (wiring H U v h) (clocked ρ H On X) 2 t =
        clocked ρ H On X 2 (t-1) + clocked ρ H On X 3 (t-1) := by
      obtain ⟨n, rfl⟩ : ∃ n, ρ = n + 1 := ⟨ρ-1, by omega⟩
      rw [total, show n+1+3 = 4 + n by ring, sum_range_add,
        sum_eq_zero (s := range n) fun j _ => sum_eq_zero fun l _ => ?_]
      · simp only [sum_range_succ, range_zero, sum_empty, zero_add, add_zero]
        rw [sum_eq_zero (f := fun l => wiring H U v h 2 0 l * _) fun l _ => by simp [wiring],
          sum_eq_zero (f := fun l => wiring H U v h 2 1 l * _) fun l _ => by simp [wiring],
          zero_add, zero_add]
        congr 1
        · have := one_term le_rfl N1 1 (fun l => clocked (n+1) H On X 2 (t-l))
          rwa [one_mul, Nat.cast_one] at this
        · have := one_term le_rfl N1 1 (fun l => clocked (n+1) H On X 3 (t-l))
          rwa [one_mul, Nat.cast_one] at this
      · rw [show 4 + j = (j+1) + 3 by ring]
        simp [wiring]
    rw [z]
    have b2 := clocked_binary (H := H) (On := On) hb (a := 2) (by omega) (t-1)
    have b3 := clocked_binary (H := H) (On := On) hb (a := 3) (by omega) (t-1)
    have key : clocked ρ H On X 2 t = 1 ↔
        clocked ρ H On X 2 (t-1) = 1 ∨ clocked ρ H On X 3 (t-1) = 1 := by
      simp only [clocked]
      constructor
      · intro k
        obtain ⟨s, hs, e⟩ := by_contra fun n => by rw [ite_eq_right n] at k; exact zero_ne_one k
        rcases (show s ≤ t - 1 by omega).lt_or_eq with l | rfl
        · exact Or.inl (ite_eq_left ⟨s, l, e⟩)
        · exact Or.inr e
      · rintro (k | k)
        · obtain ⟨s, hs, e⟩ := by_contra fun n => by rw [ite_eq_right n] at k; exact zero_ne_one k
          exact ite_eq_left ⟨s, by omega, e⟩
        · exact ite_eq_left ⟨t-1, by omega, k⟩
    rw [key]
    change _ ↔ 1 ≤ _
    rcases b2 with e | e <;> rcases b3 with e' | e' <;> rw [e, e'] <;> norm_num
  | c+3, ha =>
    have hc : c < ρ := by omega
    rw [total_client]
    change X c (t-1) = 1 ↔ 2 * U ≤ _
    -- the client's own sum is small
    have sum_le (t : ℤ) : |total ρ N v X c t| ≤ ∑ j ∈ range ρ, ∑ l ∈ lags N, |v c j l| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      exact binary_abs (hb j (mem_range.mp hj)) _ _
    have low := abs_le.mp (sum_le (t-1))
    have hH : (c+1)*(H+1) ≤ N :=
      (Nat.mul_le_mul_right _ (by omega : c+1 ≤ ρ+1)).trans room
    have en : ∑ l ∈ lags N, (if l = (c+1)*(H+1) then U else 0) * clocked ρ H On X 1 (t-l) =
        U * clocked ρ H On X 1 (t - (c+1)*(H+1)) := by
      rw [one_term (Nat.one_le_iff_ne_zero.mpr (by positivity)) hH U
        fun l => clocked ρ H On X 1 (t-l)]
      push_cast
      rfl
    have be := clocked_binary (H := H) (On := On) hb (a := 1) (by omega) (t - (c+1)*(H+1))
    rw [en]
    by_cases r : 1 ≤ t ∧ t ≤ H
    · -- an active frame
      have st : ∑ l ∈ lags N, (if 2 ≤ l ∧ l ≤ H+1 then U - h c (l-2) else 0) *
          clocked ρ H On X 0 (t-l) = U - h c (t-1) := by
        have HN : H + 1 ≤ N := (Nat.le_mul_of_pos_left _ (by omega)).trans room
        rw [sum_eq_single_of_mem (t.toNat+1) (mem_Icc.mpr ⟨by omega, by omega⟩)]
        · rw [ite_eq_left ⟨by omega, by omega⟩]
          have e1 : t - ((t.toNat+1 : ℕ):ℤ) = -1 := by omega
          have e2 : ((t.toNat+1 : ℕ):ℤ) - 2 = t - 1 := by omega
          rw [e1, e2]
          simp [clocked]
        · intro l _ ne
          have : ¬ t - (l:ℤ) = -1 := by omega
          simp [clocked, this]
      rw [st, rule c hc (t-1) (by omega)]
      have b := big c hc (t-1)
      have b' := abs_le.mp (le_refl |h c (t-1)|)
      have on : clocked ρ H On X 1 (t - (c+1)*(H+1)) = 1 ↔ On c (t-1) := by
        simp only [clocked]
        constructor
        · intro k
          obtain ⟨c', _, s, s1, s2, o, e⟩ :=
            by_contra fun n => by rw [ite_eq_right n] at k; exact zero_ne_one k
          have := mark_parts (p := (H:ℤ)+1) (a := t) (b := s) (t := -((c:ℤ)+1))
            (s := -((c':ℤ)+1)) (by omega) (by omega) (by omega) (by omega) (by linarith)
          obtain rfl : c = c' := by omega
          rwa [this.2]
        · exact fun o => ite_eq_left ⟨c, hc, t, r.1, r.2, o, rfl⟩
      rcases be with e | e
      · have : ¬ On c (t-1) := fun o => by rw [on.mpr o] at e; exact one_ne_zero e
        rw [e]
        constructor
        · exact fun k => absurd k.2.1 this
        · intro k
          exfalso
          linarith [low.2, b'.1]
      · rw [e]
        constructor
        · rintro ⟨_, _, k⟩
          linarith
        · intro k
          exact ⟨by omega, on.mp e, by linarith⟩
    · -- no comparison
      have st : ∑ l ∈ lags N, (if 2 ≤ l ∧ l ≤ H+1 then U - h c (l-2) else 0) *
          clocked ρ H On X 0 (t-l) = 0 := by
        refine sum_eq_zero fun l _ => ?_
        by_cases e : t - (l:ℤ) = -1
        · rw [ite_eq_right (by omega), zero_mul]
        · simp [clocked, e]
      have zero : ¬ X c (t-1) = 1 := by
        by_cases t0 : t = 0
        · rw [t0, zero_sub, quiet c hc]
          exact zero_ne_one
        · exact fun k => absurd ((rule c hc (t-1) (by omega)).mp k).1 (by omega)
      have b := big c hc 0
      have b' := abs_nonneg (h c 0)
      have U0 : 0 ≤ U := by linarith [low.1, low.2]
      rw [st]
      constructor
      · exact fun k => absurd k zero
      · intro k
        exfalso
        rcases be with e | e <;> rw [e] at k <;> linarith [low.2]

end

/-- A family of systems with a clock gives a shattered set. -/
theorem read_timed {R : Type} [Fintype R] {ρ N H d T : ℕ} (hd : 0 < d) (hρ : 0 < ρ)
    (room : (ρ+1)*(H+1) ≤ N) (fit : (N+1) * 4^(2*(ρ+3)+4) ≤ d)
    (long : (H+2) * 4^(2*(ρ+3)+4) ≤ T) (P : R → ℕ → ℤ → ℤ) (On : R → ℕ → ℤ → Prop)
    (quiet : ∀ x, ∀ c < ρ, P x c (-1) = 0) (silent : ∀ x t, P x 0 t = 0)
    (make : ∀ y : R → Bool, ∃ w h X, Timed ρ N H P On y w h X) :
    CanRead hd T (Fintype.card R) := by
  classical
  have N1 : 1 ≤ N := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) room
  refine read_exact (ρ := ρ+3) (N := N) (o := 2) hd N1 fit (by omega)
    (fun x => clocked ρ H (On x) (P x)) fun y => ?_
  obtain ⟨w, h, X, run⟩ := make y
  -- a common denominator
  obtain ⟨Q₁, h1, hw⟩ := clear (range ρ ×ˢ range ρ ×ˢ lags N) fun i => w i.1 i.2.1 i.2.2
  obtain ⟨Q₂, h2, hh⟩ := clear (range ρ ×ˢ range H) fun i => h i.1 i.2
  have hQ : 0 < Q₁ * Q₂ := mul_pos h1 h2
  have hw' (c j l : ℕ) : ∃ z : ℤ, (c < ρ ∧ j < ρ ∧ l ∈ lags N → (z:ℚ) = (Q₁*Q₂:ℤ) * w c j l) ∧
      (¬ (c < ρ ∧ j < ρ ∧ l ∈ lags N) → z = 0) := by
    by_cases k : c < ρ ∧ j < ρ ∧ l ∈ lags N
    · obtain ⟨z, hz⟩ := hw (c, j, l) (by simp only [mem_product, mem_range]; exact k)
      exact ⟨z * Q₂, fun _ => by push_cast; rw [hz]; ring, fun n => absurd k n⟩
    · exact ⟨0, fun n => absurd n k, fun _ => rfl⟩
  have hh' (c : ℕ) (t : ℤ) : ∃ z : ℤ, (c < ρ ∧ 0 ≤ t ∧ t < H → (z:ℚ) = (Q₁*Q₂:ℤ) * h c t) ∧
      (¬ (c < ρ ∧ 0 ≤ t ∧ t < H) → z = 0) := by
    by_cases k : c < ρ ∧ 0 ≤ t ∧ t < H
    · obtain ⟨z, hz⟩ := hh (c, t.toNat) (by simp only [mem_product, mem_range]; omega)
      have : ((t.toNat : ℕ):ℤ) = t := by omega
      simp only [this] at hz
      exact ⟨z * Q₁, fun _ => by push_cast; rw [hz]; ring, fun n => absurd k n⟩
    · exact ⟨0, fun n => absurd n k, fun _ => rfl⟩
  choose v v1 v0 using hw'
  choose k k1 k0 using hh'
  -- a bound for all weights
  let V := ∑ c ∈ range ρ, ∑ j ∈ range ρ, ∑ l ∈ lags N, |v c j l|
  let Z := ∑ c ∈ range ρ, ∑ t ∈ range H, |k c t|
  obtain ⟨U, hU⟩ : ∃ U, U = V + Z + 1 := ⟨_, rfl⟩
  have V0 (c : ℕ) : 0 ≤ ∑ j ∈ range ρ, ∑ l ∈ lags N, |v c j l| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have Z0 (c : ℕ) : 0 ≤ ∑ t ∈ range H, |k c t| := sum_nonneg fun _ _ => abs_nonneg _
  have VV : 0 ≤ V := sum_nonneg fun c _ => V0 c
  have ZZ : 0 ≤ Z := sum_nonneg fun c _ => Z0 c
  have hV {c : ℕ} (hc : c < ρ) : ∑ j ∈ range ρ, ∑ l ∈ lags N, |v c j l| ≤ V :=
    single_le_sum (f := fun c => ∑ j ∈ range ρ, ∑ l ∈ lags N, |v c j l|) (fun c _ => V0 c)
      (mem_range.mpr hc)
  have hZ (c : ℕ) (t : ℤ) : |k c t| ≤ Z := by
    by_cases r : c < ρ ∧ 0 ≤ t ∧ t < H
    · have e : ((t.toNat : ℕ):ℤ) = t := by omega
      have h1 := single_le_sum (f := fun t : ℕ => |k c t|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr (show t.toNat < H by omega))
      simp only [e] at h1
      exact h1.trans (single_le_sum (f := fun c => ∑ t ∈ range H, |k c t|) (fun c _ => Z0 c)
        (mem_range.mpr r.1))
    · rw [k0 c t r, abs_zero]
      exact ZZ
  have hv (c j l : ℕ) : |v c j l| ≤ V := by
    by_cases r : c < ρ ∧ j < ρ ∧ l ∈ lags N
    · exact (single_le_sum (f := fun l => |v c j l|) (fun _ _ => abs_nonneg _) r.2.2).trans
        ((single_le_sum (f := fun j => ∑ l ∈ lags N, |v c j l|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_range.mpr r.2.1)).trans (hV r.1))
    · rw [v0 c j l r, abs_zero]
      exact VV
  have bound (a j l : ℕ) : |wiring H U v k a j l| ≤ 2 * U := by
    unfold wiring
    split
    · split <;> simp <;> omega
    · split <;> simp <;> omega
    · rename_i c
      split
      · have := abs_le.mp (hZ c (l-2))
        rw [abs_le]
        constructor <;> omega
      · rw [abs_zero]; omega
    · split
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_zero]; omega
    · rename_i c j
      have := hv c j l
      omega
    · rw [abs_zero]; omega
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 4 * (N+1) * U ≤ 2^b := by
    refine ⟨(4 * (N+1) * U).toNat, ?_⟩
    have := Nat.lt_two_pow_self (n := (4 * (N+1) * U).toNat)
    have : (((4 * (N+1) * U).toNat : ℕ):ℤ) < 2^(4 * (N+1) * U).toNat := by exact_mod_cast this
    omega
  have U1 : 1 ≤ U := by omega
  have NU : 8 * U ≤ 4 * (N+1) * U := mul_le_mul_of_nonneg_right (by omega) (by omega)
  -- the rules with integer weights
  have rule (x : R) {c : ℕ} (hc : c < ρ) {t : ℤ} (ht : 0 ≤ t) :
      X x c t = 1 ↔ t < H ∧ On x c t ∧ k c t ≤ total ρ N v (X x) c t := by
    rw [run.rule x c hc t ht]
    refine and_congr_right fun tH => and_congr_right fun _ => ?_
    have e : ((total ρ N v (X x) c t : ℤ):ℚ) = (Q₁*Q₂:ℤ) * gather ρ N w (X x) c t := by
      rw [total, gather, Int.cast_sum, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [Int.cast_sum, mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [Int.cast_mul, v1 c j l ⟨hc, mem_range.mp hj, hl⟩, mul_assoc]
    rw [← Int.cast_le (R := ℚ), e, k1 c t ⟨hc, ht, tH⟩]
    exact (mul_le_mul_iff_right₀ (by exact_mod_cast hQ)).symm
  have quiet' (x : R) {c : ℕ} (hc : c < ρ) : X x c (-1) = 0 := by
    rw [run.prompt x c hc _ (by norm_num), quiet x c hc]
  refine ⟨b, wiring H U v k, bar U, fun x => clocked ρ H (On x) (X x),
    fun a => ?_, fun a j l => ?_, fun a j => ?_, fun x a ha => ?_, fun x a ha t ht => ?_,
    fun x a ha t ht => ?_, fun x n hn => ?_⟩
  · unfold bar
    split
    · rw [abs_one]; omega
    · rw [abs_one]; omega
    · rw [abs_one]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  · have := bound a j l
    omega
  · have : ∑ l ∈ lags N, max (wiring H U v k a j l) 0 ≤ ∑ _l ∈ lags N, 2 * U :=
      sum_le_sum fun l _ => max_le ((le_abs_self _).trans (bound a j l)) (by omega)
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at this
    nlinarith
  · exact clocked_binary (run.binary x) ha
  · refine clocked_rule hρ (run.binary x) (fun c hc => quiet' x hc) (fun c hc t ht => rule x hc ht)
      room (fun c hc t => ?_) ha ht
    have := hV hc
    have := hZ c t
    omega
  · match a, ha with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ =>
      simp only [clocked]
      rw [ite_eq_right, ite_eq_right]
      · rintro ⟨s, _, e⟩
        rw [silent] at e
        exact zero_ne_one e
      · rintro ⟨s, _, e⟩
        rw [run.prompt x 0 hρ _ (by omega), silent] at e
        exact zero_ne_one e
    | c+3, ha => exact run.prompt x c (by omega) _ (by omega)
  · have nH : (H:ℤ) + 1 ≤ n := by
      have h1 : (((H+2) * 4^(2*(ρ+3)+4) : ℕ):ℤ) ≤ (n+1) * 4^(2*(ρ+3)+4) :=
        le_trans (by exact_mod_cast long) hn
      push_cast at h1
      have := le_of_mul_le_mul_right h1 (by positivity)
      omega
    rw [← run.shown x]
    simp only [clocked]
    constructor
    · intro e
      obtain ⟨s, _, e⟩ := by_contra fun n => by rw [ite_eq_right n] at e; exact zero_ne_one e
      refine ⟨s-1, ?_, e⟩
      by_contra neg
      rw [run.prompt x 0 hρ _ (by omega), silent] at e
      exact zero_ne_one e
    · rintro ⟨t, ht, e⟩
      have := ((run.rule x 0 hρ t ht).mp e).1
      exact ite_eq_left ⟨t+1, by omega, by rw [add_sub_cancel_right]; exact e⟩

end Threshold.Short
