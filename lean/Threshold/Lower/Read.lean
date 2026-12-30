module

public import Threshold.Lower.Time
public import Threshold.Lower.Scalar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! What a channel receives, written as a sum over the ones of the other channels. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit

section digits

variable {p : ℕ} [NeZero p]

/-- The representatives in `{0, ..., p-1}`. -/
def dig (u : Fin 3 → ZMod p) (i : Fin 3) : ℤ := (u i).val

lemma dig_range (u : Fin 3 → ZMod p) (i : Fin 3) : 0 ≤ dig u i ∧ dig u i < p :=
  ⟨Int.natCast_nonneg _, by unfold dig; exact_mod_cast ZMod.val_lt (u i)⟩

lemma dig_inj {u v : Fin 3 → ZMod p} (h : dig u = dig v) : u = v :=
  funext fun i => ZMod.val_injective p (by have := congrFun h i; unfold dig at this; omega)

lemma dig_sub_zero {u v : Fin 3 → ZMod p} : (fun i => dig u i - dig v i) = 0 ↔ u = v :=
  ⟨fun h => dig_inj (funext fun i => sub_eq_zero.mp (congrFun h i)),
    fun h => h ▸ funext fun _ => sub_self _⟩

/-- The residues of integer coordinates. -/
def res (p : ℕ) (v : Fin 3 → ℤ) (i : Fin 3) : ZMod p := (v i : ZMod p)

lemma res_sub (u v : Fin 3 → ZMod p) : res p (fun i => dig u i - dig v i) = u - v := by
  funext i
  simp [res, dig]

end digits

/-- The bit sequence with ones at the times of the events. -/
noncomputable def bits {ι : Type} (P : ι → Prop) (τ : ι → ℤ) (t : ℤ) : ℤ :=
  open Classical in if ∃ e, P e ∧ τ e = t then 1 else 0

lemma bits_binary {ι : Type} (P : ι → Prop) (τ : ι → ℤ) : Binary (bits P τ) := by
  intro t
  unfold bits
  split <;> simp

lemma bits_one {ι : Type} {P : ι → Prop} {τ : ι → ℤ} {t : ℤ} :
    bits P τ t = 1 ↔ ∃ e, P e ∧ τ e = t := by
  unfold bits
  split <;> simp_all

lemma bits_zero {ι : Type} {P : ι → Prop} {τ : ι → ℤ} {t : ℤ} (h : ¬ ∃ e, P e ∧ τ e = t) :
    bits P τ t = 0 := by
  unfold bits
  exact ite_eq_right h

/-- The same ones again after every `G` frames. -/
noncomputable def lasting (z : ℤ → ℤ) (G t : ℤ) : ℤ :=
  open Classical in if ∃ m : ℕ, z (t - m * G) = 1 then 1 else 0

lemma lasting_binary (z : ℤ → ℤ) (G : ℤ) : Binary (lasting z G) := by
  intro t
  unfold lasting
  split <;> simp

lemma lasting_one {z : ℤ → ℤ} {G t : ℤ} : lasting z G t = 1 ↔ ∃ m : ℕ, z (t - m * G) = 1 := by
  unfold lasting
  split <;> simp_all

lemma lasting_rule (z : ℤ → ℤ) (G t : ℤ) :
    lasting z G t = 1 ↔ z t = 1 ∨ lasting z G (t - G) = 1 := by
  rw [lasting_one, lasting_one]
  constructor
  · rintro ⟨m, h⟩
    rcases m with _ | m
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨m, by rw [← h]; congr 1; push_cast; ring⟩
  · rintro (h | ⟨m, h⟩)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨m+1, by rw [← h]; congr 1; push_cast; ring⟩

/-- The same ones again with the period `G` in both directions. -/
noncomputable def cyclic (z : ℤ → ℤ) (G t : ℤ) : ℤ :=
  open Classical in if ∃ m : ℤ, z (t - m * G) = 1 then 1 else 0

lemma cyclic_binary (z : ℤ → ℤ) (G : ℤ) : Binary (cyclic z G) := by
  intro t
  unfold cyclic
  split <;> simp

lemma cyclic_one {z : ℤ → ℤ} {G t : ℤ} : cyclic z G t = 1 ↔ ∃ m : ℤ, z (t - m * G) = 1 := by
  unfold cyclic
  split <;> simp_all

lemma cyclic_rule (z : ℤ → ℤ) (G t : ℤ) : cyclic z G (t - G) = cyclic z G t := by
  have : cyclic z G (t - G) = 1 ↔ cyclic z G t = 1 := by
    rw [cyclic_one, cyclic_one]
    constructor
    · rintro ⟨m, h⟩
      exact ⟨m+1, by rwa [show t - (m+1) * G = t - G - m * G by ring]⟩
    · rintro ⟨m, h⟩
      exact ⟨m-1, by rwa [show t - G - (m-1) * G = t - m * G by ring]⟩
  rcases cyclic_binary z G (t - G) with a | a <;> rcases cyclic_binary z G t with b | b <;>
    simp_all

/-- A sum over lags is a sum over events. -/
lemma sum_events {R ι : Type} [Ring R] [Fintype ι] {P : ι → Prop} [DecidablePred P] {τ : ι → ℤ}
    (inj : ∀ e f, P e → P f → τ e = τ f → e = f) (W : ℤ → R) (N : ℕ) (t : ℤ) :
    ∑ l ∈ lags N, W l * (bits P τ (t - l) : ℤ) =
      ∑ e with P e ∧ 1 ≤ t - τ e ∧ t - τ e ≤ N, W (t - τ e) := by
  symm
  refine sum_of_injOn (fun e => (t - τ e).toNat) ?_ ?_ ?_ ?_
  · intro e he f hf h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he hf h
    exact inj e f he.1 hf.1 (by omega)
  · intro e he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_Icc, Set.mem_Icc] at he ⊢
    omega
  · intro l hl no
    rw [bits_zero, Int.cast_zero, mul_zero]
    rintro ⟨e, he, ht⟩
    have := mem_Icc.mp hl
    refine no ⟨e, ?_, ?_⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨he, by omega, by omega⟩
    · simp only [ht]; omega
  · intro e he
    obtain ⟨_, he, h1, h2⟩ := mem_filter.mp he
    rw [show (((t - τ e).toNat : ℕ) : ℤ) = t - τ e by omega,
      bits_one.mpr ⟨e, he, by ring⟩, Int.cast_one, mul_one]

lemma read_events {ι : Type} [Fintype ι] {P : ι → Prop} [DecidablePred P] {τ : ι → ℤ}
    (inj : ∀ e f, P e → P f → τ e = τ f → e = f) (W : ℤ → ℤ) (N : ℕ) (t : ℤ) :
    ∑ l ∈ lags N, W l * bits P τ (t - l) =
      ∑ e with P e ∧ 1 ≤ t - τ e ∧ t - τ e ≤ N, W (t - τ e) := by
  simpa only [Int.cast_id] using sum_events inj W N t

/-- The weight `ω i` at the lag `τ i` and zero elsewhere. -/
noncomputable def spread {R ι : Type} [Zero R] (τ : ι → ℤ) (ω : ι → R) : ℤ → R :=
  Function.extend τ ω 0

lemma spread_mem {ι : Type} (τ ω : ι → ℤ) (l : ℤ) : spread τ ω l = 0 ∨ ∃ i, spread τ ω l = ω i := by
  unfold spread Function.extend
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- A sum over lags is a sum over taps. -/
lemma read_taps {R ι : Type} [Ring R] [Fintype ι] {τ : ι → ℤ} (inj : Function.Injective τ) {N : ℕ}
    (range : ∀ i, 1 ≤ τ i ∧ τ i ≤ N) (ω : ι → R) (f : ℤ → R) (t : ℤ) :
    ∑ l ∈ lags N, spread τ ω l * f (t - l) = ∑ i, ω i * f (t - τ i) := by
  symm
  refine sum_of_injOn (fun i => (τ i).toNat) ?_ ?_ ?_ ?_
  · intro i _ j _ h
    have := range i; have := range j
    exact inj (by simp only at h; omega)
  · intro i _
    have := range i
    simp only [coe_Icc, Set.mem_Icc]
    omega
  · intro l _ no
    rw [spread, Function.extend_apply', Pi.zero_apply, zero_mul]
    rintro ⟨i, hi⟩
    exact no ⟨i, by simp, by simp only [hi]; omega⟩
  · intro i _
    have := range i
    rw [show (((τ i).toNat : ℕ) : ℤ) = τ i by omega, spread, inj.extend_apply]

/-- A sum with one lag. -/
lemma read_one {G : ℤ} {N : ℕ} (h1 : 1 ≤ G) (hN : G ≤ N) (c : ℤ) (f : ℤ → ℤ) (t : ℤ) :
    ∑ l ∈ lags N, (if (l:ℤ) = G then c else 0) * f (t - l) = c * f (t - G) := by
  rw [sum_eq_single_of_mem G.toNat (by simp only [mem_Icc]; omega)]
  · rw [show ((G.toNat : ℕ) : ℤ) = G by omega, ite_eq_left rfl]
  · intro l _ ne
    rw [ite_eq_right (by omega), zero_mul]

/-- At most `K` positive lags have a positive weight. -/
def Few (K : ℤ) (W : ℤ → ℤ) : Prop := ∃ S : Finset ℤ, #S ≤ K ∧ ∀ l, 0 < l → l ∉ S → W l ≤ 0

/-- Few positive weights give a small sum. -/
lemma Few.read_le {K B : ℤ} {W f : ℤ → ℤ} (h : Few K W) (hf : Binary f) (hB : 0 ≤ B)
    (le : ∀ l, W l ≤ B) (N : ℕ) (t : ℤ) : ∑ l ∈ lags N, W l * f (t - l) ≤ K * B := by
  obtain ⟨S, card, far⟩ := h
  calc _ ≤ ∑ l ∈ (lags N).filter (fun l : ℕ => (l:ℤ) ∈ S), B := by
        rw [sum_filter]
        refine sum_le_sum fun l hl => ?_
        have := (mem_Icc.mp hl).1
        split
        next h => rcases hf (t-l) with e | e <;> rw [e] <;> simp [hB, le]
        next h =>
          have : W l ≤ 0 := far l (by omega) h
          rcases hf (t-l) with e | e <;> rw [e] <;> simp [this]
    _ ≤ ∑ l ∈ S, B := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ?_) hB
        refine card_le_card_of_injOn (fun l : ℕ => (l:ℤ)) (fun l hl => ?_)
          fun _ _ _ _ h => Int.ofNat_inj.mp h
        exact (mem_filter.mp hl).2
    _ ≤ K * B := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right card hB

open Frame

/-- The weight `ω v` at the lag with the coordinates `v`. -/
noncomputable def table {R : Type} [Zero R] (p J : ℤ) (ω : Frame → R) (l : ℤ) : R :=
  open Classical in if h : ∃ v, Small p J v ∧ v.time p J = l then ω h.choose else 0

/-- A weight that acts within one bank only. -/
def Near {R : Type} [Zero R] (ω : Frame → R) : Prop := ∀ v, v.k ≠ 0 → ω v = 0

section

variable {p J : ℤ}

lemma table_apply {R : Type} [Zero R] {ω : Frame → R} {v : Frame} (h : Small p J v) :
    table p J ω (v.time p J) = ω v := by
  have ex : ∃ w, Small p J w ∧ w.time p J = v.time p J := ⟨v, h, rfl⟩
  rw [table, dite_eq_left ex]
  exact congrArg ω (time_inj (ex.choose_spec.1.close h) ex.choose_spec.2)

variable {ω : Frame → ℤ}

lemma table_mem (l : ℤ) :
    table p J ω l = 0 ∨ ∃ v, Small p J v ∧ v.time p J = l ∧ table p J ω l = ω v := by
  unfold table
  split
  next h => exact Or.inr ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
  next => exact Or.inl rfl

lemma table_le {B : ℤ} (hB : 0 ≤ B) (h : ∀ v, Small p J v → ω v ≤ B) (l : ℤ) :
    table p J ω l ≤ B := by
  rcases table_mem (p := p) (J := J) (ω := ω) l with z | ⟨v, sv, _, z⟩
  · exact z.trans_le hB
  · exact z.trans_le (h v sv)

lemma Near.few (h : Near ω) (H : 0 ≤ horizon p J) : Few (horizon p J) (table p J ω) := by
  refine ⟨Icc 1 (horizon p J), by simp [H], fun l hl no => ?_⟩
  rcases table_mem (p := p) (J := J) (ω := ω) l with z | ⟨v, sv, rfl, z⟩
  · exact z.le
  · by_cases k : v.k = 0
    · have := abs_lt.mp (sv.time_lt k)
      exact absurd (mem_Icc.mpr ⟨by omega, by omega⟩) no
    · exact (z.trans (h v k)).le

variable {ι : Type} [Fintype ι] {P : ι → Prop} [DecidablePred P] {f : ι → Frame}

/-- What a frame receives from a channel through the lags up to `R`: every event contributes the
weight of the difference of the coordinates. -/
theorem read_table (prop : ∀ e, P e → Proper p J (f e))
    (inj : ∀ e e', P e → P e' → f e = f e' → e = e') {N : ℕ} {R : ℤ} (hR : R ≤ N) {a : Frame}
    (ha : Proper p J a) :
    ∑ l ∈ lags N, (if (l:ℤ) ≤ R then table p J ω l else 0) *
        bits P (fun e => (f e).time p J) (a.time p J - l) =
      ∑ e with P e ∧ (f e).time p J < a.time p J ∧ a.time p J - (f e).time p J ≤ R,
        ω (a - f e) := by
  rw [read_events (W := fun l => if l ≤ R then table p J ω l else 0) fun e e' he he' h =>
    inj e e' he he' (time_inj ((prop e he).small.close (prop e' he').small) h)]
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases l : P e ∧ (f e).time p J < a.time p J ∧ a.time p J - (f e).time p J ≤ R
  · have l' : P e ∧ 1 ≤ a.time p J - (f e).time p J ∧ a.time p J - (f e).time p J ≤ N :=
      ⟨l.1, by omega, by omega⟩
    rw [ite_eq_left l, ite_eq_left l', ite_eq_left l.2.2, ← time_sub,
      table_apply (ha.sub (prop e l.1))]
  · rw [ite_eq_right l]
    split
    next k => exact ite_eq_right fun k' => l ⟨k.1, by omega, k'⟩
    next => rfl

/-- The same for weights that act within one bank. -/
theorem sum_near {R : Type} [Ring R] {ω : Frame → R} (near : Near ω)
    (prop : ∀ e, P e → Proper p J (f e)) (inj : ∀ e e', P e → P e' → f e = f e' → e = e') {N : ℕ}
    (hN : horizon p J ≤ N) {a : Frame} (ha : Proper p J a) :
    ∑ l ∈ lags N, table p J ω l * (bits P (fun e => (f e).time p J) (a.time p J - l) : ℤ) =
      ∑ e with P e ∧ (f e).time p J < a.time p J, ω (a - f e) := by
  rw [sum_events fun e e' he he' h =>
    inj e e' he he' (time_inj ((prop e he).small.close (prop e' he').small) h), sum_filter, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : P e ∧ (f e).time p J < a.time p J
  · have sm := ha.sub (prop e h.1)
    rw [ite_eq_left h, ← time_sub, table_apply sm]
    split
    next => rfl
    next k =>
      refine (near _ fun z => k ⟨h.1, ?_, ?_⟩).symm
      · rw [time_sub]; omega
      · exact (abs_lt.mp (sm.time_lt z)).2.le.trans hN
  · rw [ite_eq_right h, ite_eq_right fun k => h ⟨k.1, by omega⟩]

theorem read_near (near : Near ω) (prop : ∀ e, P e → Proper p J (f e))
    (inj : ∀ e e', P e → P e' → f e = f e' → e = e') {N : ℕ} (hN : horizon p J ≤ N) {a : Frame}
    (ha : Proper p J a) :
    ∑ l ∈ lags N, table p J ω l * bits P (fun e => (f e).time p J) (a.time p J - l) =
      ∑ e with P e ∧ (f e).time p J < a.time p J, ω (a - f e) := by
  simpa only [Int.cast_id] using sum_near near prop inj hN ha

end

section passes

variable (p J g : ℕ)

/-- The number of frames in a pass. -/
def period : ℤ := g * horizon p J

/-- The distance of two ones of the start channel. -/
def stride : ℤ := period p J g + layer p

/-- The start channel has one one for every pass. In each pass it comes one layer later. -/
noncomputable def start : ℤ → ℤ := bits (fun _ : Fin J => True) fun i => i * stride p J g - 1

variable {p J g} {ω : Frame → ℤ}

lemma time_pass (v : Frame) (i : ℕ) :
    (v.shift i (g*i)).time p J = v.time p J + i * stride p J g := by
  rw [time_shift]
  unfold stride period
  ring

/-- In pass `i` the start channel adds the weight of the frame that lies `i` layers earlier. -/
lemma read_start (near : Near ω) (low : ∀ v, 0 < v.l → ω v = 0) (g0 : 0 < g) (H : 0 < horizon p J)
    {N : ℕ} (hN : horizon p J ≤ N) {v : Frame} (sv : Small p J v) (k : v.k = 0) (l : v.l ≤ 0)
    (t0 : 0 ≤ v.time p J) (i : Fin J) :
    ∑ l ∈ lags N, table p J ω (l - 1) * start p J g ((v.shift i (g*i)).time p J - l) = ω v := by
  have p0 : (0:ℤ) < p := (abs_nonneg _).trans_lt (sv.u 0)
  have L0 : 0 < layer p := by unfold layer; positivity
  have S0 : 0 < stride p J g := add_pos (mul_pos (by exact_mod_cast g0) H) L0
  have vt := (abs_lt.mp (sv.time_lt k)).2
  rw [start, read_events (W := fun l => table p J ω (l - 1)) fun a b _ _ h => ?_]
  · have mem : 1 ≤ (v.shift i (g*i)).time p J - (i * stride p J g - 1) ∧
        (v.shift i (g*i)).time p J - (i * stride p J g - 1) ≤ N := by
      rw [time_pass]
      constructor <;> linarith
    rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _, trivial, mem⟩) fun a _ ne => ?_]
    · rw [time_pass, show v.time p J + i * stride p J g - (i * stride p J g - 1) - 1 =
        v.time p J by ring, table_apply sv]
    · rw [show (v.shift i (g*i)).time p J - (a * stride p J g - 1) - 1 =
          (v.shift (i - a) (g * (i - a))).time p J by
        rw [time_shift, time_shift]; unfold stride period; ring]
      rcases table_mem (p := p) (J := J) (ω := ω) ((v.shift (i - a) (g * (i - a))).time p J) with
        z | ⟨w, sw, e, z⟩
      · exact z
      · rw [z]
        by_contra h
        have wk : w.k = 0 := by_contra fun h' => h (near w h')
        have wl : w.l ≤ 0 := by_contra fun h' => h (low w (not_le.mp h'))
        have c : Close p J w (v.shift (i - a) (g * (i - a))) := by
          have c := sw.close sv
          refine ⟨c.u, c.s, ?_, c.x, c.y, c.r, c.c⟩
          have h1 := abs_lt.mp sw.l
          have h2 := abs_lt.mp sv.l
          have h3 := i.isLt
          have h4 := a.isLt
          change |w.l - (v.l + (i - a))| < 2 * J
          rw [abs_lt]
          constructor <;> omega
        have kk : w.k = v.k + g * (i - a) := congrArg Frame.k (time_inj c e)
        rw [wk, k, zero_add] at kk
        rcases mul_eq_zero.mp kk.symm with h | h
        · omega
        · exact ne (Fin.ext (by omega))
  · have : (a:ℤ) = b := mul_right_cancel₀ S0.ne' (by linarith)
    exact Fin.ext (by exact_mod_cast this)

/-- Elsewhere the start channel adds nothing. -/
lemma read_start_zero {N : ℕ} {t : ℤ} (h : ∀ i : Fin J, ∀ v, Small p J v → 0 ≤ v.time p J →
    (v.shift i (g*i)).time p J = t → ω v = 0) :
    ∑ l ∈ lags N, table p J ω (l - 1) * start p J g (t - l) = 0 := by
  refine sum_eq_zero fun l hl => ?_
  rcases bits_binary (fun _ : Fin J => True) (fun i => i * stride p J g - 1) (t - l) with e | e
  · rw [start, e, mul_zero]
  · obtain ⟨i, _, hi⟩ := bits_one.mp e
    rcases table_mem (p := p) (J := J) (ω := ω) (l - 1) with z | ⟨v, sv, vt, z⟩
    · rw [z, zero_mul]
    · have := (mem_Icc.mp hl).1
      rw [z, h i v sv (by omega) (by rw [time_pass]; linarith), zero_mul]

/-- The start channel adds nothing, or it adds the weight of the frame that it sees. -/
lemma read_start_cases (near : Near ω) (low : ∀ v, 0 < v.l → ω v = 0) (g0 : 0 < g)
    (H : 0 < horizon p J) {N : ℕ} (hN : horizon p J ≤ N) (t : ℤ) :
    ∑ l ∈ lags N, table p J ω (l - 1) * start p J g (t - l) = 0 ∨
      ∃ (i : Fin J) (v : Frame), Small p J v ∧ v.k = 0 ∧ v.l ≤ 0 ∧ 0 ≤ v.time p J ∧
        (v.shift i (g*i)).time p J = t ∧
        ∑ l ∈ lags N, table p J ω (l - 1) * start p J g (t - l) = ω v := by
  by_cases h : ∀ i : Fin J, ∀ v, Small p J v → 0 ≤ v.time p J → (v.shift i (g*i)).time p J = t →
      ω v = 0
  · exact Or.inl (read_start_zero h)
  · push Not at h
    obtain ⟨i, v, sv, t0, rfl, ne⟩ := h
    have k : v.k = 0 := by_contra fun h => ne (near v h)
    have l : v.l ≤ 0 := by_contra fun h => ne (low v (not_le.mp h))
    exact Or.inr ⟨i, v, sv, k, l, t0, rfl, read_start near low g0 H hN sv k l t0 i⟩

open Classical in
/-- A channel that counts the ones of another channel. In an open frame it is one exactly if it
sees at least `need v` of them. -/
theorem count_rule {ι κ : Type} [Fintype ι] {P : ι → Prop} {Q : κ → Prop} {f : ι → Frame}
    {e : κ → Frame} (hf : ∀ i, P i → Proper p J (f i))
    (inj : ∀ i j, P i → P j → f i = f j → i = j) {Open Tap : Frame → Prop}
    [DecidablePred Open] [DecidablePred Tap] {need : Frame → ℤ} (near : ∀ v, Tap v → v.k = 0)
    (ho : ∀ v, Open v → Proper p J v ∧ v.k = 0 ∧ v.l = 0)
    (mem : ∀ k, Q k → ∃ i : Fin J, ∃ v, Open v ∧ e k = v.shift i (g*i))
    (key : ∀ (i : Fin J) (v : Frame), Open v → ((∃ k, Q k ∧ e k = v.shift i (g*i)) ↔
      need v ≤ ∑ j with P j ∧ (f j).time p J < (v.shift i (g*i)).time p J,
        if Tap (v.shift i (g*i) - f j) then 1 else 0))
    (g0 : 0 < g) (H : 0 < horizon p J) {N : ℕ} (hN : horizon p J ≤ N) {Γ : ℤ}
    (hΓ : horizon p J < Γ) (t : ℤ) :
    bits Q (fun k => (e k).time p J) t = 1 ↔
      2 * Γ ≤ ∑ l ∈ lags N, table p J (fun v => if Open v then 2 * Γ - need v else 0) (l - 1) *
          start p J g (t - l) +
        ∑ l ∈ lags N, table p J (fun v => if Tap v then 1 else 0) l *
          bits P (fun i => (f i).time p J) (t - l) := by
  have nearT : Near fun v => if Tap v then (1:ℤ) else 0 := fun v k =>
    ite_eq_right fun h => k (near v h)
  by_cases h : ∃ (i : Fin J) (v : Frame), Open v ∧ (v.shift i (g*i)).time p J = t
  · obtain ⟨i, v, hv, rfl⟩ := h
    obtain ⟨pv, k0, l0⟩ := ho v hv
    have pw (i : Fin J) {v : Frame} (hv : Open v) : Proper p J (v.shift i (g*i)) := by
      obtain ⟨pv, k0, l0⟩ := ho v hv
      refine ⟨pv.u, pv.s, ?_, pv.x, pv.y, pv.r, pv.c⟩
      change 0 ≤ v.l + (i:ℤ) ∧ v.l + (i:ℤ) < J
      have := i.isLt
      omega
    rw [read_start (fun v k => ite_eq_right fun h => k (ho v h).2.1)
      (fun v l => ite_eq_right fun h => by have := (ho v h).2.2; omega) g0 H hN pv.small k0 l0.le
      (pv.time_range k0).1 i, ite_eq_left hv, read_near nearT hf inj hN (pw i hv), bits_one]
    have same : (∃ k, Q k ∧ (e k).time p J = (v.shift i (g*i)).time p J) ↔
        ∃ k, Q k ∧ e k = v.shift i (g*i) :=
      exists_congr fun k => and_congr_right fun hk => by
        obtain ⟨j, w, hw, ew⟩ := mem k hk
        rw [ew]
        exact ⟨time_inj ((pw j hw).small.close (pw i hv).small), fun h => by rw [h]⟩
    rw [same, key i v hv]
    constructor <;> intro <;> linarith
  · have b0 : bits Q (fun k => (e k).time p J) t = 0 := bits_zero fun ⟨k, hk, kt⟩ => by
      obtain ⟨i, v, hv, ev⟩ := mem k hk
      exact h ⟨i, v, hv, by rw [← ev]; exact kt⟩
    have small := (nearT.few H.le).read_le (bits_binary P fun i => (f i).time p J)
      (B := 1) zero_le_one (table_le zero_le_one fun v _ => by split <;> simp) N t
    rw [read_start_zero fun i v _ _ vt => ite_eq_right fun o => h ⟨i, v, o, vt⟩, b0]
    constructor <;> intro <;> omega

/-- A channel that is one in an open frame exactly if it sees a one of another channel. -/
theorem or_rule {ι κ : Type} [Fintype ι] {P : ι → Prop} {Q : κ → Prop} {f : ι → Frame}
    {e : κ → Frame} (hf : ∀ i, P i → Proper p J (f i))
    (inj : ∀ i j, P i → P j → f i = f j → i = j) {Open Tap : Frame → Prop}
    [DecidablePred Open] [DecidablePred Tap] (near : ∀ v, Tap v → v.k = 0)
    (ho : ∀ v, Open v → Proper p J v ∧ v.k = 0 ∧ v.l = 0)
    (mem : ∀ k, Q k → ∃ i : Fin J, ∃ v, Open v ∧ e k = v.shift i (g*i))
    (key : ∀ (i : Fin J) (v : Frame), Open v → ((∃ k, Q k ∧ e k = v.shift i (g*i)) ↔
      ∃ j, P j ∧ (f j).time p J < (v.shift i (g*i)).time p J ∧ Tap (v.shift i (g*i) - f j)))
    (g0 : 0 < g) (H : 0 < horizon p J) {N : ℕ} (hN : horizon p J ≤ N) {Γ : ℤ}
    (hΓ : horizon p J < Γ) (t : ℤ) :
    bits Q (fun k => (e k).time p J) t = 1 ↔
      2 * Γ ≤ ∑ l ∈ lags N, table p J (fun v => if Open v then 2 * Γ - 1 else 0) (l - 1) *
          start p J g (t - l) +
        ∑ l ∈ lags N, table p J (fun v => if Tap v then 1 else 0) l *
          bits P (fun i => (f i).time p J) (t - l) := by
  classical
  refine count_rule (need := fun _ => 1) hf inj near ho mem (fun i v hv => ?_) g0 H hN hΓ t
  rw [key i v hv, sum_boole, Nat.one_le_cast, Nat.succ_le_iff, card_pos, Finset.Nonempty]
  simp only [mem_filter, mem_univ, true_and, and_assoc]

end passes

end Threshold.Lower
