module

public import Threshold.Lower.Tests
public import Threshold.Short.Known
public import Threshold.Short.Numbers
public import Threshold.Short.Clock
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The program with several digits in every slot. It has six channels: answer, data, comparisons,
copies, marks and replays. They have the numbers 0 to 5. -/

@[expose] public section

namespace Threshold.Short

open Finset Circuit Lower Frame

/-- A channel that follows its rule in the open frames. -/
private lemma open_rule {p J : ℤ} {κ : Type} {Q : κ → Prop} {e : κ → Frame} {Open : Frame → Prop}
    {θ : Frame → ℚ} {G : ℤ → ℚ} (ho : ∀ v, Open v → Proper p J v ∧ v.k = 0)
    (mem : ∀ k, Q k → Open (e k))
    (key : ∀ v, Open v → ((∃ k, Q k ∧ e k = v) ↔ θ v ≤ G (v.time p J))) (t : ℤ) :
    bits Q (fun k => (e k).time p J) t = 1 ↔
      t < horizon p J ∧ (∃ v, Open v ∧ v.time p J = t) ∧ table p J θ t ≤ G t := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := bits_one.mp h
    obtain ⟨pr, k0⟩ := ho _ (mem k hk)
    refine ⟨(pr.time_range k0).2, ⟨_, mem k hk, rfl⟩, ?_⟩
    rw [table_apply pr.small]
    exact (key _ (mem k hk)).mp ⟨k, hk, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
    rw [table_apply (ho v hv).1.small] at h
    obtain ⟨k, hk, rfl⟩ := (key v hv).mpr h
    exact bits_one.mpr ⟨k, hk, rfl⟩

/-- Channels with weight zero can be left out. -/
private lemma gather_eq {ρ N : ℕ} {w : ℕ → ℕ → ℕ → ℚ} {X : ℕ → ℤ → ℤ} {c : ℕ} {t : ℤ} (S : Finset ℕ)
    (hS : S ⊆ range ρ) (h : ∀ j < ρ, j ∉ S → w c j = 0) :
    gather ρ N w X c t = ∑ j ∈ S, ∑ l ∈ lags N, w c j l * X j (t - l) :=
  (sum_subset hS fun j hj no => sum_eq_zero fun l _ => by
    rw [h j (mem_range.mp hj) no, Pi.zero_apply, zero_mul]).symm

private lemma one_le_count {ι : Type} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (1:ℚ) ≤ ∑ i ∈ s, (if P i then 1 else 0) ↔ ∃ i ∈ s, P i := by
  rw [sum_boole, Nat.one_le_cast, Nat.succ_le_iff, card_pos, Finset.Nonempty]
  simp only [mem_filter]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {e J n M q g : ℕ} (L : Plan p K M q) (W : Waves p e J n)
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The frame of the answer for bit `b` of the digit `h`. -/
def answerAt (h : Fin M × Fin n) (b : ℕ) : Frame := frameOf L W h 0 (3 * (p:ℤ)^6 + 1 + b)

/-- The lag shows that a comparison belongs to the same digit. -/
def SameDigit (v : Frame) : Prop := v.l = 0 ∧ v.x = 0 ∧ v.y = 0 ∧ v.c = 0 ∧ v.k = 0

open Classical in
/-- A weight for the comparisons of the same digit. -/
noncomputable def fromTests (G : Frame → ℚ) (v : Frame) : ℚ := if SameDigit v then G v else 0

/-- The frames of the marks that show whether a digit is at least `i`. -/
def MarkFor (v : Frame) (i : Fin q) : Prop :=
  ∃ (h : Fin M × Fin n) (z : Cell K) (u : Fin 3 → ZMod p), 1 ≤ i.val ∧
    InStar (L.line h.1) (L.ξ i) z ∧ L.β (L.c h.1) ⬝ᵥ u = -1 ∧
      v = frameOf L W h u (num (K := K) (.inl z))

open Classical in
/-- The thresholds. -/
noncomputable def level : ℕ → Frame → ℚ
  | 2, v => ∑ j, if v.x = dig (L.co (L.x j)) ∧ v.y = dig (L.co (L.y j)) ∧ v.c = dig (L.co (L.c j))
      then (v.u 0 * lead M n q j : ℤ) else 0
  | 4, v => if h : ∃ i, MarkFor L W v i then (h.choose.val : ℚ) else 0
  | _, _ => 1

open Classical in
/-- The weight of the second channel in the first one. The numbers `f` of the rows are the only part
that depends on the labels. -/
noncomputable def wires (f : Fin (8*p^6) → Fin g → F × F → Pos p × Fin n → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, 2 => fun l => table p J (fromTests fun v =>
      (Plan.flip (v.s - 3 * (p:ℤ)^6 - 1).toNat (-v.u 0).toNat : ℚ)) l
  | 2, 1 => fun l => spread (fun t => (lagAt W t).time p J) (store n q f) l
  | 2, 4 => fun l => table p J (markWeight L W) l
  | 2, 5 => fun l => table p J (replayWeight L W) l
  | 3, 2 => fun l => table p J (fromTests fun v => if v.u = 0 then 1 else 0) l
  | 4, 2 => fun l => table p J (fromTests fun _ => 1) l
  | 5, 3 => fun l => table p J (fun v => if Plan.ReplayTap v then (1:ℚ) else 0) l
  | _, _ => 0

/-- What a prompt asks for: a row, given by the plane `α ⬝ x = t`, a block, a bank and a line, and a
bit of one of its digits. The enabled comparisons lie on the parallel plane through zero. -/
structure Ask (g : ℕ) (F : Type) where
  α : (Fin 4 × Fin 3) ⊕ Fin e → ZMod p
  t : ZMod p
  s : Fin (8*p^6)
  i : Fin g
  m : F × F
  h : Fin M × Fin n
  b : ℕ
  small : b < p
  V : Fin n → L.Offsets
  on : ∀ (h : Fin M × Fin n) (i : Fin q), α ⬝ᵥ point W ((V h.2).pos h.1 i, h.2) = 0

variable {L W} (x : Ask L W g F)

/-- The frames that a prompt enables. -/
def Ask.Open : ℕ → Frame → Prop
  | 0, v => v = answerAt L W x.h x.b
  | 2, v => ∃ f : (Fin M × Fin n) × Fin q, 1 ≤ f.2.val ∧ v = testAt L W x.V f
  | 3, v => ∃ h u, v = frameOf L W h u (num (K := K) (.inr (L.line h.1)))
  | 4, v => ∃ i, MarkFor L W v i
  | 5, v => ∃ (h : Fin M × Fin n) (u : Fin 3 → ZMod p) (b : K × K) (s : K),
      v = spot L.co u (num (K := K) (.inr b)) (W.l h.2) s (L.c h.1 * s) 1 (L.c h.1) 0
  | _, _ => False

/-- The channels for a prompt whose row has the digits `a`. -/
noncomputable def Ask.signal (a : Fin M × Fin n → ℕ) : ℕ → ℤ → ℤ
  | 0 => bits (fun _ : Unit => (a x.h).testBit x.b = true) fun _ => (answerAt L W x.h x.b).time p J
  | 1 => data W x.α (-x.t) x.s (cells W q x.i x.m)
  | 2 => bits (Plan.Yes a) fun f => (testAt L W x.V f).time p J
  | 3 => bits (Plan.Yes a) fun f => (copyAt L W x.V f).time p J
  | 4 => bits (MarkOn L a) fun f => (markAt L W f).time p J
  | 5 => bits (fun f => Plan.Yes a f.1) fun f => (replayAt L W x.V f).time p J
  | _ => 0

omit [Fact p.Prime] in
private lemma answer_block {b : ℕ} (hb : b < p) :
    0 < 3 * (p:ℤ)^6 + 1 + b ∧ 3 * (p:ℤ)^6 + 1 + b < 8 * (p:ℤ)^6 := by
  have h1 : (b:ℤ) < p := by exact_mod_cast hb
  have h2 : (p:ℤ) ≤ (p:ℤ)^6 := by exact_mod_cast Nat.le_self_pow (by norm_num) p
  exact ⟨by positivity, by omega⟩

variable {a : Fin M × Fin n → ℕ} {V : Fin n → L.Offsets}

open Classical in
/-- A later block of a round sees the comparisons for its digit and no others. -/
private lemma digit_sum (G : Frame → ℚ) (h : Fin M × Fin n) (u : Fin 3 → ZMod p) {s : ℤ}
    (hs : 0 < s ∧ s < 8 * (p:ℤ)^6) {N : ℕ} (hN : horizon p J ≤ N) :
    ∑ l ∈ lags N, table p J (fromTests G) l *
        (bits (Plan.Yes a) (fun f => (testAt L W V f).time p J)
          ((frameOf L W h u s).time p J - l) : ℤ) =
      ∑ i : Fin q, if 1 ≤ i.val ∧ i.val ≤ a h then G (frameOf L W h u s - testAt L W V (h, i))
        else 0 := by
  have near : Near (fromTests G) := fun v k => ite_eq_right fun o => k o.2.2.2.2
  rw [sum_near near (fun f _ => frame_proper L W f.1 _ zero_block) (fun _ _ _ _ => test_inj) hN
    (frame_proper L W h u ⟨hs.1.le, hs.2⟩), sum_filter, Fintype.sum_prod_type,
    sum_eq_single_of_mem h (mem_univ _)]
  · refine sum_congr rfl fun i _ => ?_
    have same : SameDigit (frameOf L W h u s - testAt L W V (h, i)) :=
      ⟨sub_self _, funext fun _ => sub_self _, funext fun _ => sub_self _, funext fun _ => sub_self _,
        sub_self _⟩
    have early := frame_lt (L := L) (W := W) h ((V h.2).U h.1 i) u zero_block ⟨hs.1.le, hs.2⟩ hs.1
    rw [fromTests, ite_eq_left same]
    exact ite_congr (propext ⟨fun k => k.1, fun k => ⟨k, early⟩⟩) (fun _ => rfl) fun _ => rfl
  · intro h' _ ne
    refine sum_eq_zero fun i _ => ?_
    split
    · exact ite_eq_right fun ⟨hl, hx, hy, hc, _⟩ => ne (same_digit hl hx hy hc).symm
    · rfl

private lemma copy_key (h : Fin M × Fin n) (u : Fin 3 → ZMod p) {N : ℕ} (hN : horizon p J ≤ N) :
    (∃ k, Plan.Yes a k ∧ copyAt L W V k = frameOf L W h u (num (K := K) (.inr (L.line h.1)))) ↔
      1 ≤ ∑ l ∈ lags N, table p J (fromTests fun v => open Classical in if v.u = 0 then 1 else 0) l *
        (bits (Plan.Yes a) (fun f => (testAt L W V f).time p J)
          ((frameOf L W h u (num (K := K) (.inr (L.line h.1)))).time p J - l) : ℤ) := by
  classical
  have r := num_range L.co (.inr (L.line h.1))
  rw [digit_sum _ h u ⟨zero_lt_one.trans_le r.1, (num_block L _).2⟩ hN]
  have join (i : Fin q) : (if 1 ≤ i.val ∧ i.val ≤ a h then
      if (frameOf L W h u (num (K := K) (.inr (L.line h.1))) - testAt L W V (h, i)).u = 0
        then (1:ℚ) else 0 else 0) =
      if (1 ≤ i.val ∧ i.val ≤ a h) ∧ u = (V h.2).U h.1 i then 1 else 0 := by
    by_cases y : 1 ≤ i.val ∧ i.val ≤ a h
    · rw [ite_eq_left y]
      exact ite_congr (propext (dig_sub_zero.trans (and_iff_right y).symm)) (fun _ => rfl)
        fun _ => rfl
    · rw [ite_eq_right y, ite_eq_right fun k => y k.1]
  rw [sum_congr rfl fun i _ => join i, one_le_count]
  constructor
  · rintro ⟨⟨j, i⟩, y, eq⟩
    obtain ⟨hj, hu, _⟩ := frame_inj eq
    dsimp only at hj hu
    subst hj
    exact ⟨i, mem_univ _, y, hu.symm⟩
  · rintro ⟨i, _, y, rfl⟩
    exact ⟨(h, i), y, rfl⟩

private lemma level_mark {v : Frame} {i : Fin q} (h : MarkFor L W v i) : level L W 4 v = i.val := by
  have ex : ∃ i, MarkFor L W v i := ⟨i, h⟩
  rw [level, dite_eq_left ex]
  obtain ⟨j, z, u, _, hz, _, rfl⟩ := h
  obtain ⟨j', z', u', _, hz', _, eq⟩ := ex.choose_spec
  obtain ⟨hj, _, hs⟩ := frame_inj eq
  subst hj
  obtain rfl := Sum.inl_injective (num_inj hs)
  rw [L.ξ_inj (star_disjoint hz' hz)]

private lemma mark_key (ha : ∀ h, a h < q) {v : Frame} {i : Fin q} (hv : MarkFor L W v i) {N : ℕ}
    (hN : horizon p J ≤ N) :
    (∃ k, MarkOn L a k ∧ markAt L W k = v) ↔
      level L W 4 v ≤ ∑ l ∈ lags N, table p J (fromTests fun _ => 1) l *
        (bits (Plan.Yes a) (fun f => (testAt L W V f).time p J) (v.time p J - l) : ℤ) := by
  classical
  rw [level_mark hv]
  obtain ⟨h, z, u, i1, hz, hu, rfl⟩ := hv
  have r := num_range L.co (.inl z)
  rw [digit_sum _ h u ⟨zero_lt_one.trans_le r.1, (num_block L _).2⟩ hN, count_yes (ha h), mul_one,
    Nat.cast_le]
  constructor
  · rintro ⟨⟨⟨⟨h', i'⟩, z'⟩, u'⟩, ⟨h1, h2, _⟩, eq⟩
    obtain ⟨hj, _, hs⟩ := frame_inj eq
    dsimp only at hj hs h1 h2
    subst hj
    obtain rfl := Sum.inl_injective (num_inj hs)
    obtain rfl := L.ξ_inj (star_disjoint h2 hz)
    exact h1.2
  · exact fun le => ⟨(((h, i), z), u), ⟨⟨i1, le⟩, hz, hu⟩, rfl⟩

private lemma answer_key (h : Fin M × Fin n) (ha : a h < q) {b : ℕ} (hb : b < p) {N : ℕ}
    (hN : horizon p J ≤ N) :
    ((a h).testBit b = true) ↔
      1 ≤ ∑ l ∈ lags N, table p J (fromTests fun v =>
          (Plan.flip (v.s - 3 * (p:ℤ)^6 - 1).toNat (-v.u 0).toNat : ℚ)) l *
        (bits (Plan.Yes a) (fun f => (testAt L W V f).time p J)
          ((answerAt L W h b).time p J - l) : ℤ) := by
  classical
  have value (i : Fin q) : (Plan.flip ((answerAt L W h b - testAt L W V (h, i)).s -
      3 * (p:ℤ)^6 - 1).toNat (-(answerAt L W h b - testAt L W V (h, i)).u 0).toNat : ℚ) =
      Plan.flip b i := by
    congr 2
    · change (3 * (p:ℤ)^6 + 1 + b - 0 - 3 * (p:ℤ)^6 - 1).toNat = b
      omega
    · change (-(dig (0 : Fin 3 → ZMod p) 0 - dig ((V h.2).U h.1 i) 0)).toNat = i
      rw [(V h.2).dig_first]
      simp [dig]
  have sum := congrArg (Int.cast : ℤ → ℚ) (Plan.flip_sum ha b)
  rw [Int.cast_sum] at sum
  rw [answerAt, digit_sum _ h 0 (answer_block hb) hN, ← answerAt]
  simp only [value]
  rw [show ∑ i : Fin q, (if 1 ≤ i.val ∧ i.val ≤ a h then (Plan.flip b i : ℚ) else 0) =
    ((if (a h).testBit b = true then 1 else 0 : ℤ) : ℚ) from
      (sum_congr rfl fun i _ => by split <;> simp).trans sum]
  split <;> simp_all

private lemma replay_key (h : Fin M × Fin n) (u : Fin 3 → ZMod p) (b : K × K) (s : K) {N : ℕ}
    (hN : horizon p J ≤ N) :
    (∃ k : ((Fin M × Fin n) × Fin q) × K, Plan.Yes a k.1 ∧ replayAt L W V k =
        spot L.co u (num (K := K) (.inr b)) (W.l h.2) s (L.c h.1 * s) 1 (L.c h.1) 0) ↔
      1 ≤ ∑ l ∈ lags N,
        table p J (fun v => open Classical in if Plan.ReplayTap v then (1:ℚ) else 0) l *
          (bits (Plan.Yes a) (fun f => (copyAt L W V f).time p J)
            ((spot L.co u (num (K := K) (.inr b)) (W.l h.2) s (L.c h.1 * s) 1
              (L.c h.1) 0).time p J - l) : ℤ) := by
  classical
  have near : Near fun v => if Plan.ReplayTap v then (1:ℚ) else 0 := fun v k =>
    ite_eq_right fun o => k o.2.2.2.2
  have pc (f : (Fin M × Fin n) × Fin q) : Proper p J (copyAt L W V f) :=
    frame_proper L W f.1 _ (num_block L _)
  have pr : Proper p J (spot L.co u (num (K := K) (.inr b)) (W.l h.2) s (L.c h.1 * s) 1
      (L.c h.1) 0) := spot_proper _ _ (num_block L _) (W.range _) _ _ (Or.inr rfl) _ _
  rw [sum_near near (fun f _ => pc f) (fun _ _ _ _ => copy_inj) hN pr, one_le_count]
  constructor
  · rintro ⟨⟨f, s'⟩, y, eq⟩
    refine ⟨f, mem_filter.mpr ⟨mem_univ _, y, ?_⟩, ?_⟩
    · rw [← eq]
      exact (pc f).time_lt (replay_proper L W V _)
        ((pc f).round_lt_half (replay_proper L W V _) rfl rfl zero_lt_one)
    · rw [← eq]
      exact ⟨funext fun _ => sub_self _, sub_self _, sub_self _, funext fun _ => sub_self _,
        sub_self _⟩
  · rintro ⟨⟨⟨j, m⟩, i⟩, hf, hu, hs, hl, hc, _⟩
    obtain rfl := dig_sub_zero.mp hu
    obtain rfl := Sum.inr_injective (num_inj (sub_eq_zero.mp hs))
    have c : L.c h.1 = L.c j := L.co.injective (dig_sub_zero.mp hc)
    have l : h.2 = m := W.mono.injective (sub_eq_zero.mp hl)
    refine ⟨(((j, m), i), s), (mem_filter.mp hf).2.1, ?_⟩
    rw [replayAt, c, l]

private lemma level_test (k : (Fin M × Fin n) × Fin q) :
    level L W 2 (testAt L W V k) = (k.2.val * lead M n q k.1.1 : ℤ) := by
  rw [level, sum_eq_single_of_mem k.1.1 (mem_univ _)]
  · rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
    congr 2
    exact (V k.1.2).dig_first _ _
  · intro j _ ne
    exact ite_eq_right fun ⟨hx, hy, hc⟩ => ne (L.slot_inj (L.co.injective (dig_inj hx.symm))
      (L.co.injective (dig_inj hy.symm)) (L.co.injective (dig_inj hc.symm)))

/-- A comparison receives the number of its row without the earlier digits. -/
private lemma test_key (ha : ∀ h, a h < q) (hF : q^(2*n) ≤ Fintype.card F) (hJ : 0 < J) {N : ℕ}
    (hN : (Fintype.card (Fin g × Cell F) + 2) * horizon p J ≤ N)
    {f : Fin (8*p^6) → Fin g → F × F → Pos p × Fin n → ℚ}
    (num : ∑ b with x.α ⬝ᵥ point W b = x.t, f x.s x.i x.m b =
      (∑ h, (a h:ℤ) * worth M n q h : ℤ)) (k : (Fin M × Fin n) × Fin q) (hk : 1 ≤ k.2.val) :
    (∃ k', Plan.Yes a k' ∧ testAt L W x.V k' = testAt L W x.V k) ↔
      level L W 2 (testAt L W x.V k) ≤
        gather 6 N (wires L W f) (x.signal a) 2 ((testAt L W x.V k).time p J) := by
  classical
  have hq : 0 < q := (Nat.zero_le _).trans_lt k.2.isLt
  have H := horizon_pos (p := p) hJ
  have hN1 : horizon p J ≤ N := le_trans (le_mul_of_one_le_left H.le (by omega)) hN
  have near1 : Near (markWeight L W) := fun v k => ite_eq_right fun o => k o.2
  have near2 : Near (replayWeight L W) := fun v k => ite_eq_right k
  have pt := frame_proper L W k.1 ((x.V k.1.2).U k.1.1 k.2) zero_block
  have numbers := number_read W hq hF hJ f hN x.α (-x.t) x.s x.i x.m
    ((x.V k.1.2).pos k.1.1 k.2, k.1.2)
  have plane (b : Pos p × Fin n) :
      x.α ⬝ᵥ (point W ((x.V k.1.2).pos k.1.1 k.2, k.1.2) - point W b) = -x.t ↔
        x.α ⬝ᵥ point W b = x.t := by
    rw [dotProduct_sub, x.on, zero_sub, neg_inj]
  simp only [plane, num] at numbers
  have marks := sum_near near1 (P := MarkOn L a) (f := markAt L W)
    (fun f _ => frame_proper L W f.1.1.1 f.2 (num_block L _)) (fun _ _ => mark_inj) hN1 pt
  have replays := sum_near near2 (P := fun f : ((Fin M × Fin n) × Fin q) × K => Plan.Yes a f.1)
    (f := replayAt L W x.V) (fun f _ => replay_proper L W x.V f) (fun _ _ _ _ => replay_inj) hN1 pt
  have total : gather 6 N (wires L W f) (x.signal a) 2 ((testAt L W x.V k).time p J) =
      (q:ℚ)^k.1.2.val * ((∑ h, (a h:ℤ) * worth M n q h : ℤ) -
        (∑ h with Earlier h k.1, (a h:ℤ) * worth M n q h : ℤ)) := by
    rw [gather_eq {1, 4, 5} (by decide) (by
      intro j hj no; interval_cases j <;> first | exact absurd (by decide) no | rfl),
      sum_insert (by decide), sum_pair (by decide), mul_sub, sub_eq_add_neg,
      ← known_sum (L := L) (W := W) (V := x.V) hq ha k]
    exact congrArg₂ _ numbers (congrArg₂ _ marks replays)
  rw [total, level_test, lead_eq, ← Int.cast_sub]
  have pos : (0:ℚ) < (q:ℚ)^k.1.2.val := pow_pos (by exact_mod_cast hq) _
  rw [show ((k.2.val * ((q:ℤ)^k.1.2.val * worth M n q k.1) : ℤ) : ℚ) =
    (q:ℚ)^k.1.2.val * (k.2.val * worth M n q k.1 : ℤ) by push_cast; ring,
    mul_le_mul_iff_right₀ pos, Int.cast_le, ← sub_nonneg, digit_rule ha k.1 k.2]
  constructor
  · rintro ⟨k', y, eq⟩
    exact test_inj eq ▸ y.2
  · exact fun le => ⟨k, ⟨hk, le⟩, rfl⟩

/-- All six channels follow their rules. -/
theorem Ask.rule (ha : ∀ h, a h < q) (hF : q^(2*n) ≤ Fintype.card F) (hJ : 0 < J) {N : ℕ}
    (hN : (Fintype.card (Fin g × Cell F) + 2) * horizon p J ≤ N)
    {f : Fin (8*p^6) → Fin g → F × F → Pos p × Fin n → ℚ}
    (num : ∑ b with x.α ⬝ᵥ point W b = x.t, f x.s x.i x.m b =
      (∑ h, (a h:ℤ) * worth M n q h : ℤ)) {c : ℕ} (hc : c < 6) {t : ℤ} (ht : 0 ≤ t) :
    x.signal a c t = 1 ↔ t < horizon p J ∧ (∃ v, x.Open c v ∧ v.time p J = t) ∧
      table p J (level L W c) t ≤ gather 6 N (wires L W f) (x.signal a) c t := by
  have H := horizon_pos (p := p) hJ
  have hN1 : horizon p J ≤ N := le_trans (le_mul_of_one_le_left H.le (by omega)) hN
  have only {c : ℕ} (j : ℕ) (hj : j < 6) (h : ∀ i < 6, i ≠ j → wires L W f c i = 0) (t : ℤ) :
      gather 6 N (wires L W f) (x.signal a) c t =
        ∑ l ∈ lags N, wires L W f c j l * x.signal a j (t - l) := by
    rw [gather_eq {j} (singleton_subset_iff.mpr (mem_range.mpr hj)) fun i hi no =>
      h i hi (notMem_singleton.mp no), sum_singleton]
  interval_cases c
  · refine open_rule (Open := x.Open 0) ?_ (fun _ _ => rfl) ?_ t
    · rintro v rfl
      exact ⟨frame_proper L W _ _ ⟨(answer_block x.small).1.le, (answer_block x.small).2⟩, rfl⟩
    · rintro v rfl
      rw [only 2 (by decide) (by intro i hi ne; interval_cases i <;> first | exact absurd rfl ne | rfl)]
      refine Iff.trans ?_ (answer_key x.h (ha _) x.small hN1)
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨(), h, rfl⟩⟩
  · refine iff_of_false (fun h => ?_) fun ⟨_, ⟨_, h, _⟩, _⟩ => h
    have := data_early hJ h
    omega
  · refine open_rule (Open := x.Open 2) ?_ (fun k hk => ⟨k, hk.1, rfl⟩) ?_ t
    · rintro v ⟨k, _, rfl⟩
      exact ⟨frame_proper L W _ _ zero_block, rfl⟩
    · rintro v ⟨k, hk, rfl⟩
      exact test_key x ha hF hJ hN num k hk
  · refine open_rule (Open := x.Open 3) ?_ (fun k _ => ⟨k.1, _, rfl⟩) ?_ t
    · rintro v ⟨h, u, rfl⟩
      exact ⟨frame_proper L W _ _ (num_block L _), rfl⟩
    · rintro v ⟨h, u, rfl⟩
      rw [only 2 (by decide) (by intro i hi ne; interval_cases i <;> first | exact absurd rfl ne | rfl)]
      exact copy_key h u hN1
  · refine open_rule (Open := x.Open 4) ?_ (fun k hk => ⟨k.1.1.2, k.1.1.1, k.1.2, k.2, hk.1.1,
      hk.2.1, hk.2.2, rfl⟩) ?_ t
    · rintro v ⟨i, h, z, u, _, _, _, rfl⟩
      exact ⟨frame_proper L W _ _ (num_block L _), rfl⟩
    · rintro v ⟨i, hi⟩
      rw [only 2 (by decide) (by intro i hi ne; interval_cases i <;> first | exact absurd rfl ne | rfl)]
      exact mark_key ha hi hN1
  · refine open_rule (Open := x.Open 5) ?_ (fun k _ => ⟨k.1.1, _, _, _, rfl⟩) ?_ t
    · rintro v ⟨h, u, b, s, rfl⟩
      exact ⟨spot_proper _ _ (num_block L _) (W.range _) _ _ (Or.inr rfl) _ _, rfl⟩
    · rintro v ⟨h, u, b, s, rfl⟩
      rw [only 3 (by decide) (by intro i hi ne; interval_cases i <;> first | exact absurd rfl ne | rfl)]
      exact replay_key h u b s hN1

omit [DecidableEq F] in
lemma Ask.answer_range : 0 ≤ (answerAt L W x.h x.b).time p J ∧
    (answerAt L W x.h x.b).time p J < horizon p J :=
  (frame_proper L W _ _ ⟨(answer_block x.small).1.le, (answer_block x.small).2⟩).time_range rfl

omit [DecidableEq K] [DecidableEq F] in
lemma Ask.signal_binary (c : ℕ) : Binary (x.signal a c) := by
  unfold Ask.signal
  split
  all_goals first
    | exact bits_binary _ _
    | exact data_binary
    | exact fun _ => Or.inl rfl

omit [DecidableEq F] in
/-- Before frame zero all channels but the data are zero. -/
lemma Ask.signal_prompt {c : ℕ} (hc : c ≠ 1) {t : ℤ} (ht : t < 0) : x.signal a c t = 0 := by
  have no {ι : Type} {Q : ι → Prop} {e : ι → Frame} (h : ∀ k, Proper p J (e k) ∧ (e k).k = 0) :
      bits Q (fun k => (e k).time p J) t = 0 := bits_zero fun ⟨k, _, eq⟩ => by
    have := ((h k).1.time_range (h k).2).1
    omega
  unfold Ask.signal
  split
  · exact no fun _ => ⟨frame_proper L W _ _ ⟨(answer_block x.small).1.le, (answer_block x.small).2⟩,
      rfl⟩
  · exact absurd rfl hc
  · exact no fun _ => ⟨frame_proper L W _ _ zero_block, rfl⟩
  · exact no fun _ => ⟨frame_proper L W _ _ (num_block L _), rfl⟩
  · exact no fun _ => ⟨frame_proper L W _ _ (num_block L _), rfl⟩
  · exact no fun _ => ⟨replay_proper L W _ _, rfl⟩
  · rfl

end Threshold.Short
