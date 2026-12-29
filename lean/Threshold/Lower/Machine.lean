module

public import Threshold.Lower.Tests
public import Threshold.Lower.System
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The nine channels: start, enable, data, tests, copies, marks, replays, answer and output. They
have the numbers 0 to 8, and all of them follow their rules. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- What a channel receives from the channel `x`. -/
def part (w : ℤ → ℤ) (N : ℕ) (x : ℤ → ℤ) (t : ℤ) : ℤ := ∑ l ∈ lags N, w l * x (t - l)

/-- Channels with weight zero can be left out. -/
private lemma sparse {n N : ℕ} {w : ℕ → ℤ → ℤ} (X : ℕ → ℤ → ℤ) (t : ℤ) {S : Finset ℕ}
    (hS : S ⊆ range n) (h : ∀ j < n, j ∉ S → w j = 0) :
    ∑ j ∈ range n, part (w j) N (X j) t = ∑ j ∈ S, part (w j) N (X j) t :=
  (sum_subset hS fun j hj no => by rw [h j (mem_range.mp hj) no]; simp [part]).symm

/-- A connection with a single lag. -/
def delay' (l₀ c l : ℤ) : ℤ := if l = l₀ then c else 0

private lemma part_delay {l₀ : ℤ} {N : ℕ} (h1 : 1 ≤ l₀) (hN : l₀ ≤ N) (c : ℤ) (x : ℤ → ℤ) (t : ℤ) :
    part (delay' l₀ c) N x t = c * x (t - l₀) := read_one h1 hN c x t

namespace Plan

variable {J M q g : ℕ}

open Classical in
/-- The weight of the second channel in the first one. The weights depend on the numbers `θ` of the
rows and not on the prompt. -/
noncomputable def wires (L : Plan p K M q) {A : Type} [Fintype A] (α : A → Pos p)
    (θ : A → Shift p J g → ℤ) (Γ D : ℤ) : ℕ → ℕ → ℤ → ℤ
  | 0, 0 => delay' (stride p J g) 1
  | 0, 1 => delay' (period p J g) 1
  | 1, 1 => delay' (period p J g) 1
  | 2, 2 => delay' (period p J g) 1
  | 3, 0 => fun l => table p J (L.testStart J Γ D) (l-1)
  | 3, 1 => delay' (period p J g) Γ
  | 3, 2 => dataWeight (rowWeight α θ D)
  | 3, 5 => table p J fun v => -(p:ℤ)^9 * L.markWeight J v
  | 3, 6 => fun l => if l ≤ period p J g then
      table p J (fun v => -(p:ℤ)^8 * L.replayWeight g J v) l else 0
  | 4, 0 => fun l => table p J (fun v => if L.CopyOpen v then 2 * Γ - 1 else 0) (l-1)
  | 4, 3 => table p J fun v => if CopyTap v then 1 else 0
  | 5, 0 => fun l => table p J (fun v => if L.MarkOpen v then 2 * Γ - L.need v else 0) (l-1)
  | 5, 3 => table p J fun v => if MarkTap v then 1 else 0
  | 6, 0 => fun l => table p J (fun v => if L.ReplayOpen v then 2 * Γ - 1 else 0) (l-1)
  | 6, 4 => table p J fun v => if ReplayTap v then 1 else 0
  | 6, 6 => delay' (period p J g) (2 * Γ)
  | 7, 0 => fun l => table p J (answerStart Γ) (l-1)
  | 7, 1 => delay' (period p J g) Γ
  | 7, 3 => table p J (answerTap p)
  | 8, 7 => delay' 1 1
  | 8, 8 => delay' 1 1
  | _, _ => 0

/-- The thresholds. -/
def level (Γ : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 8 => 1
  | _ => 2 * Γ

variable {L : Plan p K M q} (V : L.Offsets)

/-- The channels for a prompt: the plane `α` and the shift `s` select a row, `h` a digit and `b` a
bit of it. The row has the digits `a`. -/
noncomputable def signal (α : Pos p) (s : Shift p J g) (a : Fin J × Fin M → ℕ) (h : Fin J × Fin M)
    (b : ℕ) : ℕ → ℤ → ℤ
  | 0 => start p J g
  | 1 => V.enable g h b
  | 2 => data α s
  | 3 => bits (Yes a) fun e => (V.testAt g e).time p J
  | 4 => bits (Yes a) fun e => (V.copyAt g e).time p J
  | 5 => bits (L.MarkOn a) fun e => (L.markAt g e).time p J
  | 6 => V.replays g a
  | 7 => bits (fun _ : Unit => (a h).testBit b = true) fun _ => (L.answerAt g h b).time p J
  | 8 => lasting (fun t => bits (fun _ : Unit => (a h).testBit b = true)
      (fun _ => (L.answerAt g h b).time p J) (t-1)) 1
  | _ => 0

lemma signal_binary (α : Pos p) (s : Shift p J g) (a : Fin J × Fin M → ℕ) (h : Fin J × Fin M)
    (b c : ℕ) : Binary (signal V α s a h b c) := by
  unfold signal
  split
  all_goals first
    | exact cyclic_binary _ _
    | exact bits_binary _ _
    | exact lasting_binary _ _
    | exact fun _ => Or.inl rfl

private lemma p6 : 0 < (p:ℤ)^6 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 6

private lemma answer_late (h : Fin J × Fin M) (b : ℕ) : 0 < (L.answerAt g h b).time p J :=
  at_late h 0 (by positivity) h.1

/-- Before the computation all channels that depend on the digits are zero. -/
lemma signal_prompt (α : Pos p) (s : Shift p J g) (a : Fin J × Fin M → ℕ) (h : Fin J × Fin M)
    (b : ℕ) {c : ℕ} (hc : 3 ≤ c) {t : ℤ} (ht : t ≤ 0) : signal V α s a h b c t = 0 := by
  have P := p6 (p := p)
  have J0 : 0 < J := (Nat.zero_le _).trans_lt h.1.isLt
  have G0 : 0 ≤ period p J g :=
    mul_nonneg (Int.natCast_nonneg _) (horizon_pos (p := p) J0).le
  have ap := answer_late (L := L) (g := g) h b
  have none {z : ℤ → ℤ} {G : ℤ} (hG : 0 ≤ G) (hz : ∀ t ≤ 0, z t = 0) : lasting z G t = 0 :=
    (lasting_binary z G t).resolve_right fun on => by
      obtain ⟨m, hm⟩ := lasting_one.mp on
      have : 0 ≤ (m:ℤ) * G := mul_nonneg (Int.natCast_nonneg _) hG
      rw [hz _ (by omega)] at hm
      omega
  unfold signal
  split
  · omega
  · omega
  · omega
  · refine bits_zero fun ⟨e, _, k⟩ => ?_
    have := at_late (L := L) (g := g) e.1 (V.U e.1.2 e.2) le_rfl ⟨0, J0⟩
    change (L.at_ g e.1 _ 0 0).time p J = t at k
    simp only [Nat.cast_zero] at this
    omega
  · refine bits_zero fun ⟨e, _, k⟩ => ?_
    have := at_late (L := L) (g := g) e.1 (V.U e.1.2 e.2)
      (zero_le_one.trans (num_range L.co (.inr (L.line e.1.2))).1) e.1.1
    change (L.at_ g e.1 _ _ _).time p J = t at k
    omega
  · refine bits_zero fun ⟨e, _, k⟩ => ?_
    have := at_late (L := L) (g := g) e.1.1.1 e.2
      (zero_le_one.trans (num_range L.co (.inl e.1.2)).1) e.1.1.1.1
    change (L.at_ g e.1.1.1 _ _ _).time p J = t at k
    omega
  · refine none G0 fun t ht => bits_zero fun ⟨e, _, k⟩ => ?_
    have pr := V.replay_proper g e
    have rd := pr.round_pos (mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg _)) rfl
    have := time_late (J := J) pr.u pr.s.1 (by have := pr.l.1; omega) rd (Int.natCast_pos.mpr J0)
    omega
  · exact bits_zero fun ⟨_, _, k⟩ => by omega
  · exact none zero_le_one fun t ht => bits_zero fun ⟨_, _, k⟩ => by omega
  · rfl

private lemma table_nonneg {J' : ℤ} {ω : Frame → ℤ} (h : ∀ v, 0 ≤ ω v) (l : ℤ) :
    0 ≤ table p J' ω l := by
  rcases table_mem (p := p) (J := J') (ω := ω) l with z | ⟨v, _, _, z⟩
  · exact z.ge
  · exact (h v).trans z.ge

private lemma part_nonneg {w x : ℤ → ℤ} (hw : ∀ l, 0 ≤ w l) (hx : Binary x) (N : ℕ) (t : ℤ) :
    0 ≤ part w N x t := sum_nonneg fun l _ => mul_nonneg (hw l) (by
  rcases hx (t-l) with e | e <;> rw [e]; exact zero_le_one)

open Classical in
private lemma replay_rule (g0 : 0 < g) (H : 0 < horizon p J) {a : Fin J × Fin M → ℕ} {N : ℕ}
    (hN1 : horizon p J ≤ N) (hN2 : period p J g ≤ N) {Γ : ℤ} (hΓ : horizon p J < Γ) (t : ℤ) :
    V.replays g a t = 1 ↔ 2 * Γ ≤
      part (fun l => table p J (fun v => if L.ReplayOpen v then 2 * Γ - 1 else 0) (l-1)) N
        (start p J g) t +
      (part (table p J fun v => if ReplayTap v then 1 else 0) N
        (bits (Yes a) fun e => (V.copyAt g e).time p J) t +
      part (delay' (period p J g) (2 * Γ)) N (V.replays g a) t) := by
  have P := p6 (p := p)
  have G1 : 1 ≤ period p J g := mul_pos (by exact_mod_cast g0) H
  have first := or_rule (Q := fun e : ((Fin J × Fin M) × Fin q) × K => Yes a e.1)
    (e := V.replayAt g) (fun i (_ : Yes a i) => V.copy_proper g i)
    (fun _ _ _ _ => V.copy_inj g0) (fun v h => h.2.2.2.2) (Open := L.ReplayOpen) ?_ ?_
    (fun i v hv => replay_key V i hv) g0 H hN1 hΓ t
  · have n1 := part_nonneg (w := fun l => table p J
      (fun v => if L.ReplayOpen v then 2 * Γ - 1 else 0) (l-1)) (fun l => table_nonneg (fun v => by
        split
        · omega
        · rfl) (l-1)) (bits_binary (fun _ : Fin J => True) fun i => i * stride p J g - 1) N t
    have n2 := part_nonneg (w := table p J fun v => if ReplayTap v then 1 else 0)
      (table_nonneg fun v => by split <;> norm_num)
      (bits_binary (Yes a) fun e => (V.copyAt g e).time p J) N t
    have old := part_delay G1 hN2 (2 * Γ) (V.replays g a) t
    have rule : V.replays g a t = 1 ↔ _ := lasting_rule _ (period p J g) t
    unfold part at n1 n2 old ⊢
    dsimp only at n1
    unfold start at first ⊢
    rw [rule, first, old]
    change _ ∨ V.replays g a (t - period p J g) = 1 ↔ _
    have bin : V.replays g a (t - period p J g) = 0 ∨ V.replays g a (t - period p J g) = 1 :=
      lasting_binary _ _ _
    rcases bin with z | z <;> rw [z]
    · simp only [zero_ne_one, or_false, mul_zero, add_zero]
    · simp only [or_true, true_iff]
      omega
  · rintro v ⟨j, u, b, s, rfl⟩
    have := num_range L.co (.inr b)
    exact ⟨spot_proper L.co _ (by constructor <;> omega) ⟨le_rfl, by
      have := horizon_pos (p := p) (J := J)
      by_contra no
      have : (J:ℤ) = 0 := by omega
      unfold horizon at H
      rw [this] at H
      simp at H⟩ _ _ (Or.inr rfl) _ _, rfl, rfl⟩
  · rintro ⟨⟨j, i⟩, s⟩ _
    exact ⟨j.1, _, ⟨j.2, V.U j.2 i, L.line j.2, s, rfl⟩, by
      simp [Offsets.replayAt, spot, Frame.shift]⟩

open Classical in
/-- All nine channels follow their rules. -/
theorem signal_rule (g0 : 0 < g) {A : Type} [Fintype A] {α : A → Pos p}
    (inj : Function.Injective α) (ne : ∀ r, α r ≠ 0) {θ : A → Shift p J g → ℤ} {W D Γ : ℤ}
    (hW : ∑ k, worth J M q k ≤ W) (hθ : ∀ r s, 0 ≤ θ r s ∧ θ r s ≤ W)
    (hD : Fintype.card A * W ≤ D)
    (hΓ : (p:ℤ)^11 * D + (p:ℤ)^12 * W + horizon p J * ((p:ℤ)^9 * W) +
      2 * horizon p J * ((p:ℤ)^11 * W) < Γ) (hΓ' : horizon p J < Γ) {N : ℕ}
    (hN : (g+1) * horizon p J ≤ N) {a : Fin J × Fin M → ℕ}
    (ha : ∀ j, a j < q) (r : A) (hV : ∀ j i, α r ⬝ᵥ V.pos j i = 0) (s : Shift p J g)
    (num : θ r s = ∑ h, (a h:ℤ) * worth J M q h) (h : Fin J × Fin M) {b : ℕ} (hb : b < p) {t : ℤ}
    (ht : 0 ≤ t) {c : ℕ} (hc : c < 9) :
    signal V (α r) s a h b c t = 1 ↔ level Γ c ≤
      total 9 N (fun a j l => L.wires α θ Γ D a j l) (signal V (α r) s a h b) c t := by
  have J0 : 0 < J := (Nat.zero_le _).trans_lt h.1.isLt
  have H := horizon_pos (p := p) J0
  have g1 : (1:ℤ) ≤ g := by exact_mod_cast g0
  have hN1 : horizon p J ≤ N := le_trans (by nlinarith) hN
  have hN2 : period p J g ≤ N := le_trans (by unfold period; nlinarith) hN
  have G1 : 1 ≤ period p J g := by unfold period; nlinarith
  have P := p6 (p := p)
  have L0 : 0 < layer p := by
    have : (0:ℤ) < (p:ℤ)^9 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 9
    unfold layer
    positivity
  have LH : layer p ≤ horizon p J := by
    have h1 : (p:ℤ)^9 ≤ (p:ℤ)^18 := pow_le_pow_right₀
      (by exact_mod_cast (Fact.out : p.Prime).one_le) (by norm_num)
    have h2 : (1:ℤ) ≤ J := by exact_mod_cast J0
    have h3 : (p:ℤ)^18 ≤ J * (p:ℤ)^18 := le_mul_of_one_le_left (by positivity) h2
    unfold layer horizon
    nlinarith
  have hN3 : stride p J g ≤ N := le_trans (by unfold stride period; nlinarith) hN
  have S1 : 1 ≤ stride p J g := by unfold stride; omega
  have N1 : (1:ℤ) ≤ N := G1.trans hN2
  have base_pr (j : Fin M) (u : Fin 3 → ZMod p) {s : ℤ} (hs : 0 ≤ s ∧ s < 8 * (p:ℤ)^6) :
      Proper p J (L.base j u s) ∧ (L.base j u s).k = 0 ∧ (L.base j u s).l = 0 :=
    ⟨L.base_proper J0 j u hs, rfl, rfl⟩
  have bin (x : ℤ → ℤ) (hx : Binary x) (t : ℤ) : x t = 1 ↔ 1 ≤ x t := by
    rcases hx t with e | e <;> rw [e] <;> norm_num
  change _ ↔ _ ≤ ∑ j ∈ range 9, part (L.wires α θ Γ D c j) N (signal V (α r) s a h b j) t
  interval_cases c
  · rw [sparse (S := {0, 1}) _ t (by decide) (by
      intro j hj no; interval_cases j <;> first | exact absurd (by decide) no | rfl),
      sum_pair (by decide)]
    change start p J g t = 1 ↔ 2 ≤ part (delay' (stride p J g) 1) N (start p J g) t +
        part (delay' (period p J g) 1) N (V.enable g h b) t
    rw [part_delay S1 hN3, part_delay G1 hN2, one_mul, one_mul]
    exact start_rule V g0 H hb ht
  · rw [sparse (S := {1}) _ t (by decide) (by
      intro j hj no; interval_cases j <;> first | exact absurd (by decide) no | rfl),
      sum_singleton]
    change V.enable g h b t = 1 ↔ 1 ≤ part (delay' (period p J g) 1) N (V.enable g h b) t
    rw [part_delay G1 hN2, one_mul, Offsets.enable, cyclic_rule]
    exact bin _ (cyclic_binary _ _) t
  · rw [sparse (S := {2}) _ t (by decide) (by
      intro j hj no; interval_cases j <;> first | exact absurd (by decide) no | rfl),
      sum_singleton]
    change data (α r) s t = 1 ↔ 1 ≤ part (delay' (period p J g) 1) N (data (α r) s) t
    rw [part_delay G1 hN2, one_mul, data, cyclic_rule]
    exact bin _ (cyclic_binary _ _) t
  · rw [sparse (S := {0, 1, 2, 5, 6}) _ t (by decide) (by
      intro j hj no; interval_cases j <;> first | exact absurd (by decide) no | rfl),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    have := test_rule V g0 inj ne hW hθ hD hΓ hN ha r hV s num h hb t
    rw [testTotal, ← part_delay G1 hN2 Γ (V.enable g h b) t] at this
    simp only [add_assoc] at this
    exact this
  · rw [sparse (S := {0, 3}) _ t (by decide) (by
      intro j hj no; interval_cases j <;> first | exact absurd (by decide) no | rfl),
      sum_pair (by decide)]
    refine or_rule (fun i _ => V.test_proper g i) (fun _ _ _ _ => V.test_inj g0)
      (fun v h => h.2.2.2.2) ?_ ?_ (fun i v hv => copy_key V g0 i hv) g0 H hN1 hΓ' t
    · rintro v ⟨j, u, rfl⟩
      have := num_range L.co (.inr (L.line j))
      exact base_pr _ _ (by constructor <;> omega)
    · rintro ⟨j, i⟩ _
      exact ⟨j.1, _, ⟨j.2, V.U j.2 i, rfl⟩, (base_shift j _ _).symm⟩
  · rw [sparse (S := {0, 3}) _ t (by decide) (by
      intro j hj no; interval_cases j <;> first | exact absurd (by decide) no | rfl),
      sum_pair (by decide)]
    refine count_rule (fun i _ => V.test_proper g i) (fun _ _ _ _ => V.test_inj g0)
      (fun v h => h.2.2.2) ?_ ?_ (fun i v hv => mark_key V g0 ha i hv) g0 H hN1 hΓ' t
    · rintro v ⟨i, j, z, u, _, _, _, rfl⟩
      have := num_range L.co (.inl z)
      exact base_pr _ _ (by constructor <;> omega)
    · rintro ⟨⟨⟨j, i⟩, z⟩, u⟩ hk
      exact ⟨j.1, _, ⟨i, j.2, z, u, hk.1.1, hk.2.1, hk.2.2, rfl⟩, (base_shift j _ _).symm⟩
  · rw [sparse (S := {0, 4, 6}) _ t (by decide) (by
      intro j hj no; interval_cases j <;> first | exact absurd (by decide) no | rfl),
      sum_insert (by decide), sum_pair (by decide)]
    exact replay_rule V g0 H hN1 hN2 hΓ' t
  · rw [sparse (S := {0, 1, 3}) _ t (by decide) (by
      intro j hj no; interval_cases j <;> first | exact absurd (by decide) no | rfl),
      sum_insert (by decide), sum_pair (by decide), ← add_assoc]
    have := answer_rule V g0 H hb (ha h) hN1 hΓ' t
    rw [← part_delay G1 hN2 Γ (V.enable g h b) t] at this
    exact this
  · rw [sparse (S := {7, 8}) _ t (by decide) (by
      intro j hj no; interval_cases j <;> first | exact absurd (by decide) no | rfl),
      sum_pair (by decide)]
    change signal V (α r) s a h b 8 t = 1 ↔ 1 ≤ part (delay' 1 1) N (signal V (α r) s a h b 7) t +
      part (delay' 1 1) N (signal V (α r) s a h b 8) t
    have rule : signal V (α r) s a h b 8 t = 1 ↔ signal V (α r) s a h b 7 (t-1) = 1 ∨
      signal V (α r) s a h b 8 (t-1) = 1 :=
        lasting_rule (fun t => signal V (α r) s a h b 7 (t-1)) 1 t
    rw [part_delay le_rfl N1, part_delay le_rfl N1, one_mul, one_mul, rule]
    rcases signal_binary V (α r) s a h b 7 (t-1) with x | x <;>
      rcases signal_binary V (α r) s a h b 8 (t-1) with y | y <;> rw [x, y] <;> norm_num

end Plan

end Threshold.Lower
