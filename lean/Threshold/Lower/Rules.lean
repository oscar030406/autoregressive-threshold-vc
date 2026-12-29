module

public import Threshold.Lower.Plan
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rules of the copies, the marks, the replays, the enable channel, the start channel and the
answer. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]

private lemma dig_eq {u v : Fin 3 → ZMod p} (h : (fun i => dig u i - dig v i) = 0) : u = v :=
  dig_inj (funext fun i => sub_eq_zero.mp (congrFun h i))

/-- The numbers `1, ..., m` below `n`. -/
lemma count_yes {m n : ℕ} (h : m < n) (c : ℤ) :
    ∑ i : Fin n, (if 1 ≤ i.val ∧ i.val ≤ m then c else 0) = m * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if 1 ≤ i ∧ i ≤ m then c else 0), ← sum_filter,
    sum_const, nsmul_eq_mul,
    show ({i ∈ range n | 1 ≤ i ∧ i ≤ m} : Finset ℕ) = Icc 1 m by
      ext i; simp only [mem_filter, mem_range, mem_Icc]; omega,
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma p6 : 0 < (p:ℤ)^6 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 6

namespace Plan

variable {J M q : ℕ} {L : Plan p K M q} {g : ℕ}

/-- The frame of a round as the start channel sees it in the pass that belongs to its layer. -/
def base (L : Plan p K M q) (j : Fin M) (u : Fin 3 → ZMod p) (s : ℤ) : Frame :=
  spot L.co u s 0 (L.x j) (L.y j) 0 (L.c j) 0

lemma base_shift (h : Fin J × Fin M) (u : Fin 3 → ZMod p) (s : ℤ) :
    (L.base h.2 u s).shift h.1 (g * h.1) = L.at_ g h u s h.1 := by
  simp [base, at_, spot, Frame.shift]

lemma base_proper (hJ : 0 < J) (j : Fin M) (u : Fin 3 → ZMod p) {s : ℤ}
    (hs : 0 ≤ s ∧ s < 8 * (p:ℤ)^6) : Proper p J (L.base j u s) :=
  spot_proper L.co u hs ⟨le_rfl, by exact_mod_cast hJ⟩ _ _ (Or.inl rfl) _ _

private lemma same_slot (g0 : 0 < g) {j h : Fin J × Fin M} {u v : Fin 3 → ZMod p} {s t l m : ℤ}
    (hx : (L.at_ g j u s l - L.at_ g h v t m).x = 0)
    (hy : (L.at_ g j u s l - L.at_ g h v t m).y = 0)
    (hc : (L.at_ g j u s l - L.at_ g h v t m).c = 0)
    (hk : (L.at_ g j u s l - L.at_ g h v t m).k = 0) : j = h := by
  have e : (g:ℤ) * j.1 = g * h.1 := sub_eq_zero.mp hk
  have : (j.1:ℤ) = h.1 := mul_left_cancel₀ (by exact_mod_cast g0.ne' : (g:ℤ) ≠ 0) e
  exact Prod.ext (Fin.ext (by exact_mod_cast this)) (L.slot_inj (L.co.injective (dig_eq hx))
    (L.co.injective (dig_eq hy)) (L.co.injective (dig_eq hc)))

variable (L)

/-- The frames in which a copy may be one. -/
def CopyOpen (v : Frame) : Prop := ∃ (j : Fin M) (u : Fin 3 → ZMod p),
  v = L.base j u (num (K := K) (.inr (L.line j)))

/-- A copy reads the tests of its round at the same offset, in all layers. -/
def CopyTap (v : Frame) : Prop := v.u = 0 ∧ v.x = 0 ∧ v.y = 0 ∧ v.c = 0 ∧ v.k = 0

/-- The frames of the marks that show whether a digit is at least `i`. -/
def MarkFor (v : Frame) (i : Fin q) : Prop := ∃ (j : Fin M) (z : Cell K) (u : Fin 3 → ZMod p),
  1 ≤ i.val ∧ InStar (L.line j) (L.ξ i) z ∧ L.β (L.c j) ⬝ᵥ u = -1 ∧
    v = L.base j u (num (K := K) (.inl z))

/-- The frames in which a mark may be one. -/
def MarkOpen (v : Frame) : Prop := ∃ i, L.MarkFor v i

open Classical in
/-- The number of tests with the result one that a mark has to see. -/
noncomputable def need (v : Frame) : ℤ := if h : L.MarkOpen v then h.choose.val else 1

variable {L} in
lemma need_eq {v : Frame} {i : Fin q} (h : L.MarkFor v i) : L.need v = i.val := by
  have e : L.MarkOpen v := ⟨i, h⟩
  rw [need, dite_eq_left e]
  obtain ⟨j, z, u, _, hz, _, rfl⟩ := h
  obtain ⟨j', z', u', _, hz', _, eq⟩ := e.choose_spec
  obtain ⟨_, hs, _, hx, hy, _, hc, _⟩ := spot_inj eq
  obtain rfl := L.slot_inj hx hy hc
  obtain rfl := Sum.inl_injective (num_inj hs)
  rw [L.ξ_inj (star_disjoint hz' hz)]

lemma need_pos (v : Frame) : 1 ≤ L.need v := by
  unfold need
  split
  next h =>
    obtain ⟨_, _, _, i1, _⟩ := h.choose_spec
    exact_mod_cast i1
  next => exact le_rfl

lemma need_le (v : Frame) : L.need v ≤ (p:ℤ)^3 := by
  unfold need
  split
  next h =>
    have c := Fintype.card_le_of_injective L.ξ L.ξ_inj
    rw [Fintype.card_fin, card_field L.co] at c
    exact_mod_cast h.choose.isLt.le.trans c
  next => exact one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)

/-- A mark reads all tests of its round. -/
def MarkTap (v : Frame) : Prop := v.x = 0 ∧ v.y = 0 ∧ v.c = 0 ∧ v.k = 0

/-- The frames in which a digit may be replayed for the first time. -/
def ReplayOpen (v : Frame) : Prop := ∃ (j : Fin M) (u : Fin 3 → ZMod p) (b : K × K) (s : K),
  v = spot L.co u (num (K := K) (.inr b)) 0 s (L.c j * s) 1 (L.c j) 0

/-- A replay reads the copies of its epoch at the same offset of the same block and layer. -/
def ReplayTap (v : Frame) : Prop := v.u = 0 ∧ v.s = 0 ∧ v.l = 0 ∧ v.c = 0 ∧ v.k = 0

variable {L} (V : L.Offsets) {a : Fin J × Fin M → ℕ}

/-- A test comes before all later blocks of its round. -/
lemma Offsets.test_before (g : ℕ) (e : (Fin J × Fin M) × Fin q) (u : Fin 3 → ZMod p) {s : ℤ}
    (s0 : 0 < s) (pr : Proper p J (L.at_ g e.1 u s e.1.1)) :
    (V.testAt g e).time p J < (L.at_ g e.1 u s e.1.1).time p J := by
  rcases (pass_range e.1.1).1.lt_or_eq with h | h
  · exact (V.test_proper g _).time_lt_layer pr rfl h
  · exact (V.test_proper g _).time_lt_block pr rfl h s0

open Classical in
/-- A later block of a round sees the tests of this round and no others. -/
lemma round_sum (g0 : 0 < g) (F : Frame → ℤ) (h : Fin J × Fin M) (u : Fin 3 → ZMod p) {s : ℤ}
    (s0 : 0 < s) (pr : Proper p J (L.at_ g h u s h.1)) :
    ∑ e with Yes a e ∧ (V.testAt g e).time p J < (L.at_ g h u s h.1).time p J,
      (if MarkTap (L.at_ g h u s h.1 - V.testAt g e) then F (L.at_ g h u s h.1 - V.testAt g e)
        else 0) =
    ∑ i : Fin q, if 1 ≤ i.val ∧ i.val ≤ a h then F (L.at_ g h u s h.1 - V.testAt g (h, i)) else 0
    := by
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single_of_mem h (mem_univ _)]
  · refine sum_congr rfl fun i _ => ?_
    have tap : MarkTap (L.at_ g h u s h.1 - V.testAt g (h, i)) :=
      ⟨funext fun _ => sub_self _, funext fun _ => sub_self _, funext fun _ => sub_self _,
        sub_self _⟩
    simp only [tap, V.test_before g (h, i) u s0 pr, and_true, Yes, ite_true]
  · intro h' _ ne
    refine sum_eq_zero fun i _ => ?_
    split
    · exact ite_eq_right fun ⟨hx, hy, hc, hk⟩ => ne (same_slot g0 hx hy hc hk).symm
    · rfl

lemma copy_key (g0 : 0 < g) (i : Fin J) {v : Frame} (hv : L.CopyOpen v) :
    (∃ k, Yes a k ∧ V.copyAt g k = v.shift i (g*i)) ↔ ∃ e, Yes a e ∧
      (V.testAt g e).time p J < (v.shift i (g*i)).time p J ∧
      CopyTap (v.shift i (g*i) - V.testAt g e) := by
  obtain ⟨j, u, rfl⟩ := hv
  rw [base_shift (g := g) (i, j)]
  constructor
  · rintro ⟨k, hk, e⟩
    rw [← e]
    refine ⟨k, hk, ?_, funext fun _ => sub_self _, funext fun _ => sub_self _,
      funext fun _ => sub_self _, funext fun _ => sub_self _, sub_self _⟩
    exact V.test_before g k _ (zero_lt_one.trans_le (num_range L.co (.inr (L.line k.1.2))).1)
      (V.copy_proper g k)
  · rintro ⟨⟨h, n⟩, hi, _, hu, hx, hy, hc, hk⟩
    obtain rfl := same_slot g0 hx hy hc hk
    obtain rfl := dig_eq hu
    exact ⟨((i, j), n), hi, rfl⟩

open Classical in
lemma mark_key (g0 : 0 < g) (ha : ∀ j, a j < q) (n : Fin J) {v : Frame} (hv : L.MarkOpen v) :
    (∃ k, L.MarkOn a k ∧ L.markAt g k = v.shift n (g*n)) ↔
      L.need v ≤ ∑ e with Yes a e ∧ (V.testAt g e).time p J < (v.shift n (g*n)).time p J,
        if MarkTap (v.shift n (g*n) - V.testAt g e) then 1 else 0 := by
  obtain ⟨i, hi⟩ := hv
  rw [need_eq hi]
  obtain ⟨j, z, u, i1, hz, hu, rfl⟩ := hi
  have r := num_range L.co (.inl z)
  have P := p6 (p := p)
  rw [base_shift (g := g) (n, j), round_sum V g0 (fun _ => 1) (n, j) u (zero_lt_one.trans_le r.1)
    (L.at_proper g _ _ ⟨by omega, by omega⟩ (pass_range _)), count_yes (ha _), mul_one,
    Nat.cast_le]
  constructor
  · rintro ⟨⟨⟨⟨h, i'⟩, z'⟩, u'⟩, ⟨h1, h2, _⟩, eq⟩
    obtain ⟨hj, _, hs, _⟩ := L.at_inj g0 eq
    dsimp only at hj hs h1 h2
    subst hj
    obtain rfl := Sum.inl_injective (num_inj hs)
    obtain rfl := L.ξ_inj (star_disjoint h2 hz)
    exact h1.2
  · exact fun le => ⟨((((n, j), i), z), u), ⟨⟨i1, le⟩, hz, hu⟩, rfl⟩

lemma replay_key (i : Fin J) {v : Frame} (hv : L.ReplayOpen v) :
    (∃ k : ((Fin J × Fin M) × Fin q) × K, Yes a k.1 ∧ V.replayAt g k = v.shift i (g*i)) ↔
    ∃ e, Yes a e ∧ (V.copyAt g e).time p J < (v.shift i (g*i)).time p J ∧
      ReplayTap (v.shift i (g*i) - V.copyAt g e) := by
  obtain ⟨j, u, b, s, rfl⟩ := hv
  have shape : (spot L.co u (num (K := K) (.inr b)) 0 s (L.c j * s) 1 (L.c j) 0).shift i (g*i) =
      spot L.co u (num (K := K) (.inr b)) i s (L.c j * s) 1 (L.c j) (g*i) := by
    simp [spot, Frame.shift]
  rw [shape]
  constructor
  · rintro ⟨⟨e, s'⟩, h1, eq⟩
    refine ⟨e, h1, ?_, ?_⟩
    · rw [← eq]
      exact (V.copy_proper g _).time_lt (V.replay_proper g _)
        ((V.copy_proper g _).round_lt_half (V.replay_proper g _) rfl rfl zero_lt_one)
    · rw [← eq]
      exact ⟨funext fun _ => sub_self _, sub_self _, sub_self _, funext fun _ => sub_self _,
        sub_self _⟩
  · rintro ⟨⟨⟨i', h⟩, n⟩, hi, _, hu, hs, hl, hc, _⟩
    obtain rfl := dig_eq hu
    obtain rfl := Sum.inr_injective (num_inj (sub_eq_zero.mp hs))
    have e : L.c j = L.c h := L.co.injective (dig_eq hc)
    have e' : ((i:ℕ):ℤ) = (i':ℕ) := sub_eq_zero.mp hl
    obtain rfl : i = i' := Fin.ext (by exact_mod_cast e')
    refine ⟨(((i, h), n), s), hi, ?_⟩
    rw [Offsets.replayAt, e]

/-- The frame of the answer for bit `b` of the digit `h`. -/
def answerAt (L : Plan p K M q) (g : ℕ) (h : Fin J × Fin M) (b : ℕ) : Frame :=
  L.at_ g h 0 (3 * (p:ℤ)^6 + 1 + b) h.1

private lemma answer_block {b : ℕ} (hb : b < p) :
    0 ≤ 3 * (p:ℤ)^6 + 1 + b ∧ 3 * (p:ℤ)^6 + 1 + b < 8 * (p:ℤ)^6 := by
  have h1 : (b:ℤ) < p := by exact_mod_cast hb
  have h2 : (p:ℤ) ≤ (p:ℤ)^6 := by exact_mod_cast Nat.le_self_pow (by norm_num) p
  exact ⟨by positivity, by omega⟩

lemma answer_proper (h : Fin J × Fin M) {b : ℕ} (hb : b < p) :
    Proper p J (L.answerAt g h b) := L.at_proper g _ _ (answer_block hb) (pass_range _)

/-- The frame before layer `i`, where the start channel is one again in pass `i`. -/
def restart (i : ℤ) : Frame := ⟨![-1, 0, 0], 0, i, 0, 0, 0, 0, 0⟩

lemma restart_time (p J i : ℤ) : (restart i).time p J = i * layer p - 1 := by
  simp [restart, time, round, tri, layer]
  ring

lemma restart_small {i : ℤ} (h : 0 ≤ i ∧ i < J) : Small p J (restart i) := by
  have p2 : (2:ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have z : |(0:ℤ)| < p := by rw [abs_zero]; omega
  refine ⟨fun n => ?_, ?_, ?_, fun _ => z, fun _ => z, ?_, fun _ => z⟩
  · fin_cases n
    · change |(-1:ℤ)| < p
      norm_num
      omega
    · exact z
    · exact z
  · change |(0:ℤ)| < 8 * (p:ℤ)^6
    rw [abs_zero]
    exact mul_pos (by norm_num) p6
  · change |i| < J
    rw [abs_of_nonneg h.1]
    exact h.2
  · change |(0:ℤ)| < 2
    norm_num

/-- The frames that the prompt enables in every pass: the tests, the frame of the answer, and the
ones of the start channel in all passes but the first. -/
def Offsets.Enabled (V : L.Offsets) (h : Fin J × Fin M) (b : ℕ) (v : Frame) : Prop :=
  (∃ (j : Fin M) (i : Fin q), 1 ≤ i.val ∧ v = L.base j (V.U j i) 0) ∨
  v = (L.base h.2 0 (3 * (p:ℤ)^6 + 1 + b)).shift h.1 0 ∨
  ∃ i : ℕ, 1 ≤ i ∧ i < J ∧ v = restart i

/-- The enable channel. -/
noncomputable def Offsets.enable (V : L.Offsets) (g : ℕ) (h : Fin J × Fin M) (b : ℕ) : ℤ → ℤ :=
  cyclic (bits (V.Enabled h b) fun v => v.time p J) (period p J g)

lemma Offsets.Enabled.small {V : L.Offsets} {h : Fin J × Fin M} {b : ℕ} (hb : b < p) {v : Frame}
    (hv : V.Enabled h b v) : Small p J v ∧ 0 ≤ v.l ∧ v.l < J ∧ v.k = 0 := by
  have hJ : 0 < J := (Nat.zero_le _).trans_lt h.1.isLt
  have P := p6 (p := p)
  rcases hv with ⟨j, i, _, rfl⟩ | rfl | ⟨i, _, h2, rfl⟩
  · exact ⟨(L.base_proper hJ _ _ ⟨le_rfl, by omega⟩).small, le_rfl, Int.natCast_pos.mpr hJ, rfl⟩
  · have pr := L.base_proper hJ h.2 0 (answer_block hb)
    have r : 0 ≤ 0 + ((h.1:ℕ):ℤ) ∧ 0 + ((h.1:ℕ):ℤ) < J := by
      rw [zero_add]
      exact pass_range h.1
    have pr' : Proper p J ((L.base h.2 0 (3 * (p:ℤ)^6 + 1 + b)).shift h.1 0) :=
      ⟨pr.u, pr.s, r, pr.x, pr.y, pr.r, pr.c⟩
    exact ⟨pr'.small, r.1, r.2, rfl⟩
  · have r : 0 ≤ ((i:ℕ):ℤ) ∧ ((i:ℕ):ℤ) < J := ⟨Int.natCast_nonneg _, by exact_mod_cast h2⟩
    exact ⟨restart_small r, r.1, r.2, rfl⟩

/-- The enable channel at the frames that the start channel can support. -/
lemma enable_at {h : Fin J × Fin M} {b : ℕ} (hb : b < p) {w : Frame}
    (sw : Small p J w) (k : w.k = 0) {i : ℤ} (l : |w.l + i| < J) (m : ℤ) :
    V.enable g h b ((w.shift i (g * m)).time p J) = 1 ↔ V.Enabled h b (w.shift i 0) := by
  have unroll (v : Frame) (n : ℤ) :
      v.time p J = (w.shift i (g*m)).time p J - n * period p J g ↔
        (v.shift 0 (g*n)).time p J = (w.shift i (g*m)).time p J := by
    rw [time_shift _ _ v]
    unfold period
    constructor <;> intro h <;> linear_combination h
  rw [Offsets.enable, cyclic_one]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨v, hv, e⟩ := bits_one.mp hn
    obtain ⟨sv, l0, l1, kv⟩ := hv.small hb
    have c : Close p J (v.shift 0 (g*n)) (w.shift i (g*m)) := by
      have c := sv.close sw
      refine ⟨c.u, c.s, ?_, c.x, c.y, c.r, c.c⟩
      have := abs_lt.mp l
      change |v.l + 0 - (w.l + i)| < 2 * J
      rw [abs_lt]
      constructor <;> omega
    have eq := time_inj c ((unroll v n).mp e)
    have : v = w.shift i 0 := by
      ext x
      · exact congrFun (congrArg Frame.u eq) x
      · have : (v.shift 0 (g*n)).s = (w.shift i (g*m)).s := congrArg Frame.s eq
        exact this
      · have : v.l + 0 = w.l + i := congrArg Frame.l eq
        change v.l = w.l + i
        omega
      · exact congrFun (congrArg Frame.x eq) x
      · exact congrFun (congrArg Frame.y eq) x
      · have : (v.shift 0 (g*n)).r = (w.shift i (g*m)).r := congrArg Frame.r eq
        exact this
      · exact congrFun (congrArg Frame.c eq) x
      · change v.k = w.k + 0
        rw [kv, k, add_zero]
    rwa [← this]
  · intro hv
    exact ⟨m, bits_one.mpr ⟨_, hv, by rw [time_shift, time_shift]; unfold period; ring⟩⟩

/-- The start channel survives one more pass exactly if it meets an enabled frame. -/
theorem start_rule (g0 : 0 < g) (H : 0 < horizon p J) {h : Fin J × Fin M} {b : ℕ} (hb : b < p)
    {t : ℤ} (ht : 0 ≤ t) : start p J g t = 1 ↔
      2 ≤ start p J g (t - stride p J g) + V.enable g h b (t - period p J g) := by
  have p0 : (0:ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have L0 : 0 < layer p := by unfold layer; positivity
  have G0 : 0 < period p J g := mul_pos (by exact_mod_cast g0) H
  have S0 : 0 < stride p J g := add_pos G0 L0
  have sr : Small p J (restart 0) :=
    restart_small ⟨le_rfl, Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt h.1.isLt)⟩
  have at_restart (i : ℕ) (hi : i < J) (e : t = i * stride p J g - 1) :
      V.enable g h b t = 1 ↔ V.Enabled h b (restart i) := by
    have e' : t = ((restart 0).shift i (g*i)).time p J := by
      rw [time_shift, restart_time, e]
      unfold stride period
      ring
    rw [e', enable_at V hb sr rfl (by simpa [restart] using hi) i]
    simp [Frame.shift, restart]
  rw [Offsets.enable, cyclic_rule, ← Offsets.enable]
  have bin := bits_binary (fun _ : Fin J => True) (fun i => i * stride p J g - 1)
    (t - stride p J g)
  have bin' : V.enable g h b t = 0 ∨ V.enable g h b t = 1 := cyclic_binary _ _ t
  rw [show 2 ≤ start p J g (t - stride p J g) + V.enable g h b t ↔
      start p J g (t - stride p J g) = 1 ∧ V.enable g h b t = 1 by
    unfold start; rcases bin with x | x <;> rcases bin' with y | y <;> rw [x, y] <;> norm_num]
  constructor
  · intro hs
    obtain ⟨⟨i, hi⟩, _, e⟩ := bits_one.mp hs
    dsimp only at e
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by
      rcases i with _ | n
      · simp at e; omega
      · simp⟩
    refine ⟨bits_one.mpr ⟨⟨n, by omega⟩, trivial, ?_⟩, ?_⟩
    · push_cast at e ⊢
      linear_combination e
    · exact (at_restart (n+1) hi e.symm).mpr
        (Or.inr (Or.inr ⟨n+1, by omega, hi, rfl⟩))
  · rintro ⟨hs, he⟩
    obtain ⟨⟨i, hi⟩, _, e⟩ := bits_one.mp hs
    dsimp only at e
    have next : t = ((i+1 : ℕ):ℤ) * stride p J g - 1 := by push_cast; linear_combination -e
    by_cases h1 : i + 1 < J
    · exact bits_one.mpr ⟨⟨i+1, h1⟩, trivial, next.symm⟩
    · exfalso
      have iJ : i + 1 = J := by omega
      rw [Offsets.enable, cyclic_one] at he
      obtain ⟨m, hm⟩ := he
      obtain ⟨v, hv, ev⟩ := bits_one.mp hm
      obtain ⟨sv, l0, l1, _⟩ := hv.small hb
      have c : Close p J (v.shift 0 (g*m)) ((restart 0).shift (i+1) (g*(i+1))) := by
        have c := sv.close sr
        refine ⟨c.u, c.s, ?_, c.x, c.y, c.r, c.c⟩
        change |v.l + 0 - (0 + ((i:ℤ)+1))| < 2 * J
        rw [abs_lt]
        constructor <;> omega
      have eq := time_inj c (by
        rw [time_shift, time_shift, restart_time, ev, next]
        unfold stride period
        push_cast
        ring)
      have : v.l + 0 = 0 + ((i:ℤ)+1) := congrArg Frame.l eq
      omega

/-- Bit `b` of `i` minus bit `b` of `i-1`. -/
def flip (b i : ℕ) : ℤ := (if i.testBit b then 1 else 0) - if (i-1).testBit b then 1 else 0

lemma flip_le (b i : ℕ) : flip b i ≤ 1 := by unfold flip; split_ifs <;> norm_num

lemma flip_sum {m n : ℕ} (h : m < n) (b : ℕ) :
    ∑ i : Fin n, (if 1 ≤ i.val ∧ i.val ≤ m then flip b i else 0) =
      if m.testBit b then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if 1 ≤ i ∧ i ≤ m then flip b i else 0)]
  have go (k : ℕ) : ∑ i ∈ range (k+1), (if 1 ≤ i ∧ i ≤ m then flip b i else 0) =
      if (min k m).testBit b then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      by_cases hk : k + 1 ≤ m
      · have c : 1 ≤ k + 1 ∧ k + 1 ≤ m := ⟨by omega, hk⟩
        simp only [c, and_self, ite_true, min_eq_left hk, min_eq_left (show k ≤ m by omega), flip,
          Nat.add_sub_cancel]
        ring
      · have c : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ m) := by omega
        simp only [c, ite_false, min_eq_right (show m ≤ k + 1 by omega),
          min_eq_right (show m ≤ k by omega), add_zero]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  rw [go, min_eq_right (by omega)]

open Classical in
/-- The answer reads the tests of its round. -/
noncomputable def answerTap (p : ℤ) (v : Frame) : ℤ :=
  if MarkTap v then flip (v.s - 3 * p^6 - 1).toNat (-v.u 0).toNat else 0

/-- What the start channel adds to the answer. -/
def answerStart (Γ : ℤ) (v : Frame) : ℤ := if v.s ≠ 0 ∧ v.l = 0 ∧ v.k = 0 then Γ - 1 else 0

open Classical in
lemma answer_sum (g0 : 0 < g) {h : Fin J × Fin M} {b : ℕ} (hb : b < p) (ha : a h < q) :
    ∑ e with Yes a e ∧ (V.testAt g e).time p J < (L.answerAt g h b).time p J,
      answerTap p (L.answerAt g h b - V.testAt g e) = if (a h).testBit b then 1 else 0 := by
  have pos : 0 < 3 * (p:ℤ)^6 + 1 + b := by positivity
  have sum := round_sum V (a := a) g0
    (fun v => flip (v.s - 3 * (p:ℤ)^6 - 1).toNat (-v.u 0).toNat) h 0 pos (answer_proper h hb)
  unfold answerTap answerAt
  rw [← flip_sum ha b, sum]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  · change (3 * (p:ℤ)^6 + 1 + b - 0 - 3 * (p:ℤ)^6 - 1).toNat = b
    omega
  · change (-(dig (0 : Fin 3 → ZMod p) 0 - dig (V.U h.2 i) 0)).toNat = i
    rw [V.dig_first]
    simp [dig]

/-- The answer is one in its frame exactly if the bit of the digit is one. -/
theorem answer_rule (g0 : 0 < g) (H : 0 < horizon p J) {h : Fin J × Fin M} {b : ℕ} (hb : b < p)
    (ha : a h < q) {N : ℕ} (hN : horizon p J ≤ N) {Γ : ℤ} (hΓ : horizon p J < Γ) (t : ℤ) :
    bits (fun _ : Unit => (a h).testBit b = true) (fun _ => (L.answerAt g h b).time p J) t = 1 ↔
      2 * Γ ≤ ∑ l ∈ lags N, table p J (answerStart Γ) (l - 1) * start p J g (t - l) +
        Γ * V.enable g h b (t - period p J g) +
        ∑ l ∈ lags N, table p J (answerTap p) l *
          bits (Yes a) (fun e => (V.testAt g e).time p J) (t - l) := by
  classical
  have hJ : 0 < J := (Nat.zero_le _).trans_lt h.1.isLt
  have pa := answer_proper (L := L) (g := g) h hb
  have near : Near (answerStart Γ) := fun v k => ite_eq_right fun o => k o.2.2
  have low : ∀ v : Frame, 0 < v.l → answerStart Γ v = 0 := fun v l =>
    ite_eq_right fun o => by have := o.2.1; omega
  have nearT : Near (answerTap p) := fun v k => ite_eq_right fun o => k o.2.2.2
  have shape : (L.base h.2 0 (3 * (p:ℤ)^6 + 1 + b)).shift h.1 (g * h.1) = L.answerAt g h b :=
    base_shift h 0 _
  have Γ0 : 0 < Γ := H.trans hΓ
  rw [Offsets.enable, cyclic_rule, ← Offsets.enable]
  have bin : V.enable g h b t = 0 ∨ V.enable g h b t = 1 := cyclic_binary _ _ t
  by_cases ht : (L.answerAt g h b).time p J = t
  · subst ht
    have pb := L.base_proper hJ h.2 0 (answer_block hb)
    have on : V.enable g h b ((L.answerAt g h b).time p J) = 1 := by
      rw [← shape]
      refine (enable_at V hb pb.small rfl ?_ _).mpr (Or.inr (Or.inl rfl))
      have := pass_range h.1
      change |0 + ((h.1 : ℕ):ℤ)| < J
      rw [abs_lt]
      constructor <;> omega
    have s : ∑ l ∈ lags N, table p J (answerStart Γ) (l - 1) *
        start p J g ((L.answerAt g h b).time p J - l) = Γ - 1 := by
      rw [← shape, read_start near low g0 H hN pb.small rfl le_rfl (pb.time_range rfl).1 h.1]
      refine ite_eq_left ⟨?_, rfl, rfl⟩
      change 3 * (p:ℤ)^6 + 1 + b ≠ 0
      positivity
    rw [on, s, read_near nearT (fun e _ => V.test_proper g e) (fun _ _ _ _ => V.test_inj g0) hN pa,
      answer_sum V g0 hb ha, bits_one]
    simp only [and_true, exists_const]
    split <;> simp_all <;> omega
  · have b0 : bits (fun _ : Unit => (a h).testBit b = true)
        (fun _ => (L.answerAt g h b).time p J) t = 0 := bits_zero fun ⟨_, _, k⟩ => ht k
    have small := (nearT.few H.le).read_le (bits_binary (Yes a) fun e => (V.testAt g e).time p J)
      (B := 1) zero_le_one (table_le zero_le_one fun v _ => by
        unfold answerTap; split
        · exact flip_le _ _
        · exact zero_le_one) N t
    have clash : ∑ l ∈ lags N, table p J (answerStart Γ) (l - 1) * start p J g (t - l) = 0 ∨
        (V.enable g h b t = 0 ∧
          ∑ l ∈ lags N, table p J (answerStart Γ) (l - 1) * start p J g (t - l) ≤ Γ - 1) := by
      rcases read_start_cases near low g0 H hN t with z | ⟨i, v, sv, k, l, _, vt, z⟩
      · exact Or.inl z
      · rw [z]
        by_cases o : v.s ≠ 0 ∧ v.l = 0 ∧ v.k = 0
        · refine Or.inr ⟨bin.resolve_right fun on => ?_, by rw [answerStart, ite_eq_left o]⟩
          have ir := pass_range i
          rw [← vt, enable_at V hb sv k (by rw [o.2.1, abs_lt]; constructor <;> omega)] at on
          rcases on with ⟨_, _, _, e⟩ | e | ⟨_, _, _, e⟩
          · exact o.1 (congrArg Frame.s e)
          · refine ht ?_
            rw [← vt, ← shape]
            have el : v.l + (i:ℤ) = 0 + (h.1:ℕ) := congrArg Frame.l e
            have ei : (i:ℤ) = (h.1:ℕ) := by omega
            have shift2 (w : Frame) (i m : ℤ) : (w.shift i 0).shift 0 m = w.shift i m := by
              simp [Frame.shift]
            rw [← shift2 v, ← shift2 (L.base _ _ _), e, ei]
          · exact o.1 (congrArg Frame.s e)
        · exact Or.inl (ite_eq_right o)
    rw [b0]
    rcases clash with z | ⟨z, z'⟩
    · rw [z]
      rcases bin with e | e <;> rw [e] <;> constructor <;> intro <;> omega
    · rw [z]
      constructor <;> intro <;> omega

end Plan

end Threshold.Lower
