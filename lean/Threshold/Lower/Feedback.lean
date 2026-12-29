module

public import Threshold.Lower.Data
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! What a test receives from the marks of its epoch and from the replays. Together they remove all
earlier digits. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]

private lemma dig_sub_zero {u v : Fin 3 → ZMod p} :
    (fun i => dig u i - dig v i) = 0 ↔ u = v :=
  ⟨fun h => dig_inj (funext fun i => sub_eq_zero.mp (congrFun h i)),
    fun h => h ▸ funext fun _ => sub_self _⟩

private lemma p6 : 0 < (p:ℤ)^6 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 6

namespace Plan

variable {J M q : ℕ} (L : Plan p K M q) (g : ℕ)

/-- The weight of the marks as a function of the difference of the coordinates. Marks of other
epochs and of other passes have weight zero. -/
noncomputable def markWeight (J : ℕ) (v : Frame) : ℤ :=
  open Classical in
  if v.c = 0 ∧ v.k = 0 then
    ∑ z : Cell K, if v.s = -num (K := K) (.inl z) then
      ∑ k : Fin J × Fin M, if v.l = -k.1 then worth J M q k *
        (cellWeight (L.line k.2) z * plane (L.β (L.c k.2)) (res p v.u)) else 0 else 0 else 0

/-- The weight of the replays as a function of the difference of the coordinates. -/
noncomputable def replayWeight (J : ℕ) (v : Frame) : ℤ :=
  open Classical in
  if v.k = 0 ∨ v.k = g then
    ∑ k : Fin J × Fin M, if v.l = -k.1 ∧ v.s = -num (K := K) (.inr (L.line k.2)) then
      worth J M q k * (1 - (Fintype.card K : ℤ) *
        if L.co.symm (res p v.y) = L.c k.2 * L.co.symm (res p v.x) then 1 else 0) else 0 else 0

/-- The number of the epoch of a test. -/
def epoch (L : Plan p K M q) (j : Fin M) : ℤ := tri p (dig (L.co (L.c j)))

lemma epoch_inj {j h : Fin M} (e : L.epoch j = L.epoch h) : L.c j = L.c h := by
  have P : (0:ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pr (u : Fin 3 → ZMod p) : Proper p 1 (⟨dig u, 0, 0, 0, 0, 0, 0, 0⟩ : Frame) :=
    ⟨dig_range u, ⟨le_rfl, mul_pos (by norm_num) p6⟩, ⟨le_rfl, zero_lt_one⟩,
      fun _ => ⟨le_rfl, P⟩, fun _ => ⟨le_rfl, P⟩, Or.inl rfl, fun _ => ⟨le_rfl, P⟩⟩
  have t (u : Fin 3 → ZMod p) :
      (⟨dig u, 0, 0, 0, 0, 0, 0, 0⟩ : Frame).time p 1 = tri p (dig u) := by
    simp [time, round, tri]
  have := time_inj ((pr (L.co (L.c j))).small.close (pr (L.co (L.c h))).small)
    (by rw [t, t]; exact e)
  exact L.co.injective (dig_inj (congrArg Frame.u this))

/-- Every earlier digit belongs to an earlier epoch or pass, or it is an earlier digit of the same
epoch. -/
lemma earlier (f : Fin J × Fin M) [DecidablePred (Earlier · f)] (F : Fin J × Fin M → ℤ) :
    ∑ h with Earlier h f, F h = ∑ h with h.1 = f.1 ∧ h.2 < f.2 ∧ L.c h.2 = L.c f.2, F h +
      ∑ h with h.1 < f.1 ∨ h.1 = f.1 ∧ L.epoch h.2 < L.epoch f.2, F h := by
  have pr (h : Fin M) : Proper p 1 (spot L.co 0 0 0 (L.x h) (L.y h) 0 (L.c h) 0) :=
    spot_proper L.co 0 ⟨le_rfl, by have := p6 (p := p); omega⟩ ⟨le_rfl, zero_lt_one⟩ _ _
      (Or.inl rfl) _ _
  have lt {h k : Fin M} (l : L.epoch h < L.epoch k) : h < k :=
    L.ordered.lt_iff_lt.mp ((pr h).round_lt_epoch (pr k) rfl l)
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_union]
    unfold Earlier
    constructor
    · rintro (l | ⟨e, l⟩)
      · exact Or.inr (Or.inl l)
      · rcases lt_trichotomy (L.epoch h.2) (L.epoch f.2) with k | k | k
        · exact Or.inr (Or.inr ⟨e, k⟩)
        · exact Or.inl ⟨e, l, L.epoch_inj k⟩
        · exact absurd (lt k) (not_lt.mpr l.le)
    · rintro (⟨e, l, _⟩ | l | ⟨e, l⟩)
      · exact Or.inr ⟨e, l⟩
      · exact Or.inl l
      · exact Or.inr ⟨e, lt l⟩
  · refine disjoint_filter.mpr fun h _ ⟨e, _, c⟩ l => ?_
    rcases l with l | ⟨_, l⟩
    · exact absurd e l.ne
    · rw [epoch, epoch, c] at l
      exact lt_irrefl _ l

variable {L g} (V : L.Offsets)

private lemma mark_before (e : (((Fin J × Fin M) × Fin q) × Cell K) × (Fin 3 → ZMod p))
    (f : (Fin J × Fin M) × Fin q) (same : e.1.1.1.1 = f.1.1) :
    (L.markAt g e).time p J < (V.testAt g f).time p J ↔ e.1.1.1.2 < f.1.2 := by
  have P := p6 (p := p)
  have r := num_range L.co (.inl e.1.2)
  have lt {j h : Fin M} (l : j < h) (k : ℤ) :
      (spot L.co 0 0 0 (L.x j) (L.y j) 0 (L.c j) k).round p <
        (spot L.co 0 0 0 (L.x h) (L.y h) 0 (L.c h) k).round p := by
    have := L.ordered l
    unfold spot round at this ⊢
    dsimp only at this ⊢
    linarith
  have go {j h : Fin J × Fin M} {u v : Fin 3 → ZMod p} {s t l m : ℤ} (e : j.1 = h.1)
      (l' : j.2 < h.2) : (L.at_ g j u s l).round p < (L.at_ g h v t m).round p := by
    have := lt l' (g * j.1)
    unfold at_ spot round at *
    rw [e] at this ⊢
    exact this
  constructor
  · intro h
    by_contra no
    rcases (not_lt.mp no).lt_or_eq with l | l
    · exact lt_asymm h ((V.test_proper g f).time_lt (L.mark_proper g e) (go same.symm l))
    · have s : f.1 = e.1.1.1 := Prod.ext same.symm l
      have rd : (V.testAt g f).round p = (L.markAt g e).round p := by
        change (L.at_ g f.1 _ _ _).round p = (L.at_ g e.1.1.1 _ _ _).round p
        rw [s]
        rfl
      refine lt_asymm h ?_
      rcases (pass_range e.1.1.1.1).1.lt_or_eq with k | k
      · exact (V.test_proper g f).time_lt_layer (L.mark_proper g e) rd k
      · refine (V.test_proper g f).time_lt_block (L.mark_proper g e) rd k ?_
        change 0 < num (K := K) (.inl e.1.2)
        omega
  · exact fun l => (L.mark_proper g e).time_lt (V.test_proper g f) (go same l)

private lemma mark_value (g0 : 0 < g) (f : (Fin J × Fin M) × Fin q) (h : Fin J × Fin M) (i : Fin q)
    (z : Cell K) (u : Fin 3 → ZMod p) [Decidable (h.1 = f.1.1 ∧ L.c h.2 = L.c f.1.2)] :
    L.markWeight J (V.testAt g f - L.markAt g (((h, i), z), u)) =
      if h.1 = f.1.1 ∧ L.c h.2 = L.c f.1.2 then ∑ k, worth J M q (h.1, k) *
        (cellWeight (L.line k) z * plane (L.β (L.c k)) (V.U f.1.2 f.2 - u)) else 0 := by
  have hc : (V.testAt g f - L.markAt g (((h, i), z), u)).c = 0 ↔ L.c h.2 = L.c f.1.2 :=
    dig_sub_zero.trans ⟨fun e => (L.co.injective e).symm, fun e => by rw [e]⟩
  have hk : (V.testAt g f - L.markAt g (((h, i), z), u)).k = 0 ↔ h.1 = f.1.1 := by
    change (g:ℤ) * f.1.1 - g * h.1 = 0 ↔ _
    rw [← mul_sub, mul_eq_zero, or_iff_right (by exact_mod_cast g0.ne'), sub_eq_zero]
    exact ⟨fun e => Fin.ext (by exact_mod_cast e.symm), fun e => by rw [e]⟩
  have hu : res p (V.testAt g f - L.markAt g (((h, i), z), u)).u = V.U f.1.2 f.2 - u :=
    res_sub _ _
  have hs : (V.testAt g f - L.markAt g (((h, i), z), u)).s =
      0 - num (K := K) (.inl z) := rfl
  have hl : (V.testAt g f - L.markAt g (((h, i), z), u)).l = 0 - ((h.1 : ℕ) : ℤ) := rfl
  unfold markWeight
  by_cases e : h.1 = f.1.1 ∧ L.c h.2 = L.c f.1.2
  · rw [ite_eq_left ⟨hc.mpr e.2, hk.mpr e.1⟩, ite_eq_left e, sum_eq_single_of_mem z (mem_univ _),
      hs, hu, hl, ite_eq_left (zero_sub _), Fintype.sum_prod_type,
      sum_eq_single_of_mem h.1 (mem_univ _)]
    · exact sum_congr rfl fun k _ => ite_eq_left (zero_sub _)
    · intro n _ ne
      refine sum_eq_zero fun k _ => ite_eq_right fun eq => ne (Fin.ext ?_)
      dsimp only at eq
      omega
    · intro z' _ ne
      rw [hs, ite_eq_right]
      intro eq
      exact ne (Sum.inl_injective (num_inj (by linarith)))
  · rw [ite_eq_right fun k => e ⟨hk.mp k.2, hc.mp k.1⟩, ite_eq_right e]

open Classical in
private lemma mark_total (v : Fin M → ℤ) (j h : Fin M) (n i : Fin q) (hc : L.c h = L.c j) :
    ∑ z with InStar (L.line h) (L.ξ i) z, ∑ u with L.β (L.c h) ⬝ᵥ u = -1,
      ∑ k, v k * (cellWeight (L.line k) z * plane (L.β (L.c k)) (V.U j n - u)) =
      (p:ℤ)^2 * v h := by
  have card : (#{x : Fin 3 → ZMod p | L.β (L.c h) ⬝ᵥ x = 1} : ℤ) = (p:ℤ)^2 := by
    have h := card_plane (L.β_ne h)
    rw [Fintype.card_fin, pow_succ'] at h
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h
  have pl (k : Fin M) : ∑ u with L.β (L.c h) ⬝ᵥ u = -1, plane (L.β (L.c k)) (V.U j n - u) =
      if L.c k = L.c h then (p:ℤ)^2 else 0 := by
    have zero : L.β (L.c h) ⬝ᵥ V.U j n = 0 := by rw [hc]; exact V.zero _ _
    have sub : ∑ u with L.β (L.c h) ⬝ᵥ u = -1, plane (L.β (L.c k)) (V.U j n - u) =
        ∑ x with L.β (L.c h) ⬝ᵥ x = 1, plane (L.β (L.c k)) x :=
      sum_equiv (Equiv.subLeft (V.U j n)) (fun u => by
        simp only [mem_filter, mem_univ, true_and, Equiv.subLeft_apply, dotProduct_sub, zero]
        rw [zero_sub, neg_eq_iff_eq_neg]) fun _ _ => rfl
    rw [sub, plane_sum (L.β_ne k) (L.β_ne h), card]
    by_cases e : L.c k = L.c h
    · rw [ite_eq_left e, ite_eq_left (by rw [e])]
    · rw [ite_eq_right e, ite_eq_right fun b => e (L.β_inj k h b)]
  calc _ = ∑ k, v k * ((∑ z with InStar (L.line h) (L.ξ i) z, cellWeight (L.line k) z) *
        ∑ u with L.β (L.c h) ⬝ᵥ u = -1, plane (L.β (L.c k)) (V.U j n - u)) := by
        rw [(sum_congr rfl fun z _ => sum_comm).trans sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_mul_sum, mul_sum]
        exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
    _ = _ := by
        rw [sum_eq_single_of_mem h (mem_univ _)]
        · rw [star_sum, pl, ite_eq_left rfl, ite_eq_left rfl]
          ring
        · intro k _ ne
          rw [star_sum, pl]
          by_cases e : L.line k = L.line h
          · rw [ite_eq_right (t := (p:ℤ)^2) fun g => ne (L.slot_inj (congrArg Prod.fst e)
              (congrArg Prod.snd e) g)]
            ring
          · rw [ite_eq_right e]
            ring

open Classical in
/-- The marks remove the earlier digits of the same epoch and the same pass. -/
theorem mark_sum (g0 : 0 < g) {a : Fin J × Fin M → ℕ} (ha : ∀ j, a j < q)
    (f : (Fin J × Fin M) × Fin q) :
    ∑ e with L.MarkOn a e ∧ (L.markAt g e).time p J < (V.testAt g f).time p J,
      L.markWeight J (V.testAt g f - L.markAt g e) =
    (p:ℤ)^2 * ∑ h with h.1 = f.1.1 ∧ h.2 < f.1.2 ∧ L.c h.2 = L.c f.1.2,
      (a h:ℤ) * worth J M q h := by
  rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum,
    sum_filter]
  refine sum_congr rfl fun h _ => ?_
  by_cases c : h.1 = f.1.1 ∧ h.2 < f.1.2 ∧ L.c h.2 = L.c f.1.2
  · rw [ite_eq_left c, mul_left_comm, ← count_yes (ha h)]
    refine sum_congr rfl fun i _ => ?_
    by_cases y : 1 ≤ i.val ∧ i.val ≤ a h
    · rw [ite_eq_left y, ← mark_total V (fun k => worth J M q (h.1, k)) f.1.2 h.2 f.2 i c.2.2,
        sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases s : InStar (L.line h.2) (L.ξ i) z
      · rw [ite_eq_left s, sum_filter]
        refine sum_congr rfl fun u _ => ?_
        by_cases b : L.β (L.c h.2) ⬝ᵥ u = -1
        · rw [ite_eq_left ⟨⟨y, s, b⟩, (mark_before V _ f c.1).mpr c.2.1⟩, ite_eq_left b,
            mark_value V g0, ite_eq_left ⟨c.1, c.2.2⟩]
        · rw [ite_eq_right fun k => b k.1.2.2, ite_eq_right b]
      · rw [ite_eq_right s]
        exact sum_eq_zero fun u _ => ite_eq_right fun k => s k.1.2.1
    · rw [ite_eq_right y]
      exact sum_eq_zero fun z _ => sum_eq_zero fun u _ => ite_eq_right fun k => y k.1.1
  · rw [ite_eq_right c]
    refine sum_eq_zero fun i _ => sum_eq_zero fun z _ => sum_eq_zero fun u _ => ?_
    split
    next k =>
      rw [mark_value V g0,
        ite_eq_right fun e => c ⟨e.1, (mark_before V _ f e.1).mp k.2, e.2⟩]
    next => rfl

namespace Offsets

/-- The replay `e` as it returns in pass `i`. -/
noncomputable def replayIn (g : ℕ) (i : ℤ) (e : ((Fin J × Fin M) × Fin q) × K) : Frame :=
  spot L.co (V.U e.1.1.2 e.1.2) (num (K := K) (.inr (L.line e.1.1.2))) e.1.1.1 e.2
    (L.c e.1.1.2 * e.2) 1 (L.c e.1.1.2) (g * i)

/-- The last pass in which a replay of the digit `h` comes before the test `f`. -/
noncomputable def last (_ : L.Offsets) (h f : Fin J × Fin M) : ℤ :=
  if L.epoch h.2 < L.epoch f.2 then f.1 else f.1 - 1

lemma last_iff (h f : Fin J × Fin M) :
    (h.1:ℤ) ≤ V.last h f ↔ h.1 < f.1 ∨ h.1 = f.1 ∧ L.epoch h.2 < L.epoch f.2 := by
  rw [Fin.lt_def, Fin.ext_iff]
  unfold last
  split
  next l => simp only [l, and_true]; omega
  next l => simp only [l, and_false, or_false]; omega

lemma replayIn_proper (i : ℤ) (e : ((Fin J × Fin M) × Fin q) × K) :
    Proper p J (V.replayIn g i e) := by
  have := num_range L.co (.inr (L.line e.1.1.2))
  have := p6 (p := p)
  exact spot_proper _ _ ⟨by omega, by omega⟩ (pass_range _) _ _ (Or.inr rfl) _ _

lemma replayIn_inj {i i' : ℤ} {e e' : ((Fin J × Fin M) × Fin q) × K}
    (h : V.replayIn g i e = V.replayIn g i' e') : e = e' := by
  obtain ⟨⟨⟨n, j⟩, i⟩, s⟩ := e
  obtain ⟨⟨⟨n', j'⟩, i'⟩, s'⟩ := e'
  obtain ⟨hu, hs, hl, hx, _, _, hc, _⟩ := spot_inj h
  dsimp only at hu hs hl hx hc
  have l := Sum.inr_injective (num_inj hs)
  obtain rfl := L.slot_inj (congrArg Prod.fst l) (congrArg Prod.snd l) hc
  obtain rfl : n = n' := Fin.ext (by exact_mod_cast hl)
  rw [V.index hu, hx]

private lemma replayIn_time (i j : ℤ) (e : ((Fin J × Fin M) × Fin q) × K) :
    (V.replayIn g i e).time p J = (V.replayIn g j e).time p J + (i - j) * period p J g := by
  rw [show V.replayIn g i e = (V.replayIn g j e).shift 0 (g * (i - j)) by
    simp only [replayIn, spot, Frame.shift, add_zero]
    congr 1
    ring, time_shift]
  unfold period
  ring

/-- Within one pass before a test every replay comes once. -/
lemma window (g0 : 0 < g) (i : ℤ) (e : ((Fin J × Fin M) × Fin q) × K)
    (f : (Fin J × Fin M) × Fin q) :
    ((V.replayIn g i e).time p J < (V.testAt g f).time p J ∧
      (V.testAt g f).time p J - (V.replayIn g i e).time p J ≤ period p J g) ↔
      i = V.last e.1.1 f.1 := by
  have H := horizon_pos (p := p) ((Nat.zero_le _).trans_lt f.1.1.isLt)
  have HG : horizon p J ≤ period p J g := by
    have : (1:ℤ) ≤ g := by exact_mod_cast g0
    unfold period
    nlinarith
  have pr := V.replayIn_proper (g := g) f.1.1 e
  have near := abs_lt.mp (((V.test_proper g f).sub pr).time_lt (sub_self _))
  rw [time_sub] at near
  have order : (V.replayIn g f.1.1 e).time p J < (V.testAt g f).time p J ↔
      L.epoch e.1.1.2 < L.epoch f.1.2 := by
    constructor
    · intro h
      by_contra no
      refine lt_asymm h ((V.test_proper g f).time_lt pr ?_)
      rcases (not_lt.mp no).lt_or_eq with l | l
      · exact (V.test_proper g f).round_lt_epoch pr rfl l
      · exact (V.test_proper g f).round_lt_half pr rfl l zero_lt_one
    · exact fun l => pr.time_lt (V.test_proper g f) (pr.round_lt_epoch (V.test_proper g f) rfl l)
  rw [V.replayIn_time i f.1.1 e]
  unfold last
  split
  next l =>
    have l := order.mpr l
    constructor
    · rintro ⟨h1, h2⟩
      by_contra ne
      rcases lt_or_gt_of_ne ne with k | k
      · nlinarith
      · nlinarith
    · rintro rfl
      constructor <;> linarith
  next l =>
    have l := not_lt.mp fun h => l (order.mp h)
    constructor
    · rintro ⟨h1, h2⟩
      by_contra ne
      rcases lt_or_gt_of_ne ne with k | k
      · nlinarith [show i - f.1.1 + 2 ≤ 0 by omega]
      · nlinarith [show 0 ≤ i - f.1.1 by omega]
    · rintro rfl
      constructor <;> linarith

variable {a : Fin J × Fin M → ℕ}

/-- The replay channel. -/
noncomputable def replays (g : ℕ) (a : Fin J × Fin M → ℕ) : ℤ → ℤ :=
  lasting (bits (fun e : ((Fin J × Fin M) × Fin q) × K => Yes a e.1)
    fun e => (V.replayAt g e).time p J) (period p J g)

private lemma replays_window (g0 : 0 < g) (f : (Fin J × Fin M) × Fin q) {l : ℤ} (l0 : 1 ≤ l)
    (l1 : l ≤ period p J g) : V.replays g a ((V.testAt g f).time p J - l) =
      bits (fun e : ((Fin J × Fin M) × Fin q) × K => Yes a e.1 ∧ (e.1.1.1:ℤ) ≤ V.last e.1.1 f.1)
        (fun e => (V.replayIn g (V.last e.1.1 f.1) e).time p J) ((V.testAt g f).time p J - l) := by
  have same : V.replays g a ((V.testAt g f).time p J - l) = 1 ↔
      bits (fun e : ((Fin J × Fin M) × Fin q) × K => Yes a e.1 ∧ (e.1.1.1:ℤ) ≤ V.last e.1.1 f.1)
        (fun e => (V.replayIn g (V.last e.1.1 f.1) e).time p J)
        ((V.testAt g f).time p J - l) = 1 := by
    rw [replays, lasting_one, bits_one]
    constructor
    · rintro ⟨m, h⟩
      obtain ⟨e, y, h⟩ := bits_one.mp h
      have t : (V.replayIn g (e.1.1.1 + m) e).time p J = (V.testAt g f).time p J - l := by
        have := V.replayIn_time (g := g) (e.1.1.1 + m) e.1.1.1 e
        rw [show V.replayIn g e.1.1.1 e = V.replayAt g e from rfl, h] at this
        rw [this]
        ring
      have w := (V.window g0 (e.1.1.1 + m) e f).mp ⟨by omega, by omega⟩
      exact ⟨e, ⟨y, by omega⟩, by rw [← w]; exact t⟩
    · rintro ⟨e, ⟨y, k⟩, t⟩
      refine ⟨(V.last e.1.1 f.1 - e.1.1.1).toNat, bits_one.mpr ⟨e, y, ?_⟩⟩
      have := V.replayIn_time (g := g) (V.last e.1.1 f.1) e.1.1.1 e
      rw [show V.replayIn g e.1.1.1 e = V.replayAt g e from rfl, t] at this
      rw [Int.toNat_of_nonneg (by omega)]
      linear_combination -this
  rcases lasting_binary (bits (fun e : ((Fin J × Fin M) × Fin q) × K => Yes a e.1)
    fun e => (V.replayAt g e).time p J) (period p J g) ((V.testAt g f).time p J - l) with x | x <;>
  rcases bits_binary (fun e : ((Fin J × Fin M) × Fin q) × K =>
    Yes a e.1 ∧ (e.1.1.1:ℤ) ≤ V.last e.1.1 f.1)
    (fun e => (V.replayIn g (V.last e.1.1 f.1) e).time p J)
    ((V.testAt g f).time p J - l) with y | y <;>
  · change V.replays g a _ = _ at x
    simp_all

private lemma replay_total (f : (Fin J × Fin M) × Fin q) (h : Fin J × Fin M)
    (i : Fin q) : ∑ s : K, L.replayWeight g J
      (V.testAt g f - V.replayIn g (V.last h f.1) ((h, i), s)) = (p:ℤ)^3 * worth J M q h := by
  have card : (Fintype.card K : ℤ) = (p:ℤ)^3 := by rw [card_field L.co]; push_cast; rfl
  have value (s : K) : L.replayWeight g J
      (V.testAt g f - V.replayIn g (V.last h f.1) ((h, i), s)) =
      ∑ k : Fin J × Fin M, if k.1 = h.1 ∧ L.line k.2 = L.line h.2 then worth J M q k *
        (1 - (Fintype.card K : ℤ) *
          if L.y f.1.2 - L.c h.2 * s = L.c k.2 * (L.x f.1.2 - s) then 1 else 0) else 0 := by
    set v := V.testAt g f - V.replayIn g (V.last h f.1) ((h, i), s)
    have hk : v.k = 0 ∨ v.k = g := by
      change (g:ℤ) * f.1.1 - g * V.last h f.1 = 0 ∨ (g:ℤ) * f.1.1 - g * V.last h f.1 = g
      unfold last
      split
      · exact Or.inl (sub_self _)
      · exact Or.inr (by ring)
    have hl : v.l = 0 - ((h.1 : ℕ) : ℤ) := rfl
    have hs : v.s = 0 - num (K := K) (.inr (L.line h.2)) := rfl
    have hx : L.co.symm (res p v.x) = L.x f.1.2 - s := by
      rw [show res p v.x = L.co (L.x f.1.2) - L.co s from
        res_sub _ _, ← map_sub, AddEquiv.symm_apply_apply]
    have hy : L.co.symm (res p v.y) = L.y f.1.2 - L.c h.2 * s := by
      rw [show res p v.y = L.co (L.y f.1.2) - L.co (L.c h.2 * s) from
        res_sub _ _, ← map_sub, AddEquiv.symm_apply_apply]
    unfold replayWeight
    rw [ite_eq_left hk, hs, hx, hy, hl]
    refine sum_congr rfl fun k _ => ?_
    by_cases e : k.1 = h.1 ∧ L.line k.2 = L.line h.2
    · rw [ite_eq_left e, ite_eq_left ⟨by rw [e.1, zero_sub], by rw [e.2, zero_sub]⟩]
    · rw [ite_eq_right e, ite_eq_right]
      rintro ⟨e1, e2⟩
      exact e ⟨Fin.ext (by omega), Sum.inr_injective (num_inj (by linarith))⟩
  rw [sum_congr rfl fun s _ => value s, sum_comm, sum_eq_single_of_mem h (mem_univ _)]
  · simp only [and_self, ite_true, ← mul_sum]
    rw [replay_sum (L.missed f.1.2 h.2), ite_eq_left rfl, card, mul_comm]
  · intro k _ ne
    by_cases e : k.1 = h.1 ∧ L.line k.2 = L.line h.2
    · simp only [e, and_self, ite_true, ← mul_sum]
      rw [replay_sum (L.missed f.1.2 h.2), ite_eq_right fun g => ne (Prod.ext e.1
        (L.slot_inj (congrArg Prod.fst e.2) (congrArg Prod.snd e.2) g)), mul_zero]
    · exact sum_eq_zero fun s _ => ite_eq_right e

open Classical in
/-- The replays remove the digits of all earlier epochs and passes. -/
theorem replays_sum (g0 : 0 < g) (ha : ∀ j, a j < q) (c : ℤ) {N : ℕ} (hN : period p J g ≤ N)
    (f : (Fin J × Fin M) × Fin q) :
    ∑ l ∈ lags N, (if (l:ℤ) ≤ period p J g then
        table p J (fun v => c * L.replayWeight g J v) l else 0) *
        V.replays g a ((V.testAt g f).time p J - l) =
      c * ((p:ℤ)^3 * ∑ h with h.1 < f.1.1 ∨ h.1 = f.1.1 ∧ L.epoch h.2 < L.epoch f.1.2,
        (a h:ℤ) * worth J M q h) := by
  refine Eq.trans (sum_congr rfl fun l hl => ?_)
    ((read_table (ω := fun v => c * L.replayWeight g J v)
      (P := fun e : ((Fin J × Fin M) × Fin q) × K => Yes a e.1 ∧ (e.1.1.1:ℤ) ≤ V.last e.1.1 f.1)
      (f := fun e => V.replayIn g (V.last e.1.1 f.1) e)
      (fun e _ => V.replayIn_proper _ e) (fun _ _ _ _ => V.replayIn_inj) hN
      (V.test_proper g f)).trans ?_)
  · split
    next k =>
      rw [V.replays_window g0 f (by exact_mod_cast (mem_Icc.mp hl).1) k]
    next => rw [zero_mul, zero_mul]
  · rw [← mul_sum]
    congr 1
    rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum, sum_filter]
    refine sum_congr rfl fun h _ => ?_
    by_cases s : (h.1:ℤ) ≤ V.last h f.1
    · rw [ite_eq_left ((V.last_iff h f.1).mp s), mul_left_comm, ← count_yes (ha h)]
      refine sum_congr rfl fun i _ => ?_
      by_cases y : 1 ≤ i.val ∧ i.val ≤ a h
      · rw [ite_eq_left y, ← V.replay_total f h i]
        exact sum_congr rfl fun x _ => ite_eq_left
          ⟨⟨y, s⟩, (V.window g0 (V.last h f.1) ((h, i), x) f).mpr rfl⟩
      · rw [ite_eq_right y]
        exact sum_eq_zero fun x _ => ite_eq_right fun k => y k.1.1
    · rw [ite_eq_right fun k => s ((V.last_iff h f.1).mpr k)]
      exact sum_eq_zero fun i _ => sum_eq_zero fun x _ => ite_eq_right fun k => s k.1.2

end Offsets

variable (L)

lemma markWeight_le {W : ℤ} (hW : ∑ k, worth J M q k ≤ W) (v : Frame) :
    |L.markWeight J v| ≤ W := by
  have W0 : 0 ≤ W := (sum_nonneg fun k _ => worth_nonneg k).trans hW
  unfold markWeight
  split
  · by_cases ex : ∃ z : Cell K, v.s = -num (K := K) (.inl z)
    · obtain ⟨z, hz⟩ := ex
      rw [sum_eq_single_of_mem z (mem_univ _), ite_eq_left hz]
      · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => ?_).trans hW)
        split
        · have h1 : |cellWeight (L.line k.2) z| ≤ 1 := by
            rcases z with z | z <;> simp only [cellWeight] <;> split <;> simp
          have h2 : |plane (L.β (L.c k.2)) (res p v.u)| ≤ 1 := by
            unfold plane; split <;> split <;> simp_all
          rw [abs_mul, abs_of_nonneg (worth_nonneg k), abs_mul]
          exact mul_le_of_le_one_right (worth_nonneg k)
            ((mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
        · rw [abs_zero]
          exact worth_nonneg k
      · intro z' _ ne
        rw [ite_eq_right]
        intro e
        exact ne (Sum.inl_injective (num_inj (by linarith)))
    · rw [sum_eq_zero fun z _ => ite_eq_right fun e => ex ⟨z, e⟩, abs_zero]
      exact W0
  · rw [abs_zero]
    exact W0

lemma mark_near (c : ℤ) : Near fun v => c * L.markWeight J v := fun v k => by
  dsimp only
  rw [markWeight, ite_eq_right fun h => k h.2, mul_zero]

lemma replayWeight_le {W : ℤ} (hW : ∑ k, worth J M q k ≤ W) (v : Frame) :
    |L.replayWeight g J v| ≤ (p:ℤ)^3 * W := by
  have P : (1:ℤ) ≤ (p:ℤ)^3 := by exact_mod_cast Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have W0 : 0 ≤ W := (sum_nonneg fun k _ => worth_nonneg k).trans hW
  have card : (Fintype.card K : ℤ) = (p:ℤ)^3 := by rw [card_field L.co]; push_cast; rfl
  unfold replayWeight
  split
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k, (p:ℤ)^3 * worth J M q k := sum_le_sum fun k _ => ?_
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hW (by linarith)
    split
    · rw [abs_mul, abs_of_nonneg (worth_nonneg k), mul_comm, card]
      refine mul_le_mul_of_nonneg_right ?_ (worth_nonneg k)
      split
      · rw [abs_le]; constructor <;> linarith
      · rw [mul_zero, sub_zero, abs_one]; exact P
    · rw [abs_zero]
      exact mul_nonneg (by linarith) (worth_nonneg k)
  · rw [abs_zero]
    exact mul_nonneg (by linarith) W0

/-- The weights of the replays are zero outside two banks. -/
lemma replay_few (H : 0 ≤ horizon p J) (c : ℤ) : Few (2 * horizon p J) fun l =>
    if l ≤ period p J g then table p J (fun v => c * L.replayWeight g J v) l else 0 := by
  refine ⟨Icc 1 (horizon p J) ∪ Icc (period p J g - horizon p J + 1) (period p J g), ?_,
    fun l hl no => ?_⟩
  · have := card_union_le (Icc 1 (horizon p J))
      (Icc (period p J g - horizon p J + 1) (period p J g))
    rw [Int.card_Icc, Int.card_Icc] at this
    omega
  · rw [mem_union, not_or, mem_Icc, mem_Icc] at no
    dsimp only
    split
    next k =>
      rcases table_mem (p := p) (J := J) (ω := fun v => c * L.replayWeight g J v) l with
        z | ⟨v, sv, rfl, z⟩
      · exact z.le
      · rw [z]
        have shape : v = (⟨v.u, v.s, v.l, v.x, v.y, v.r, v.c, 0⟩ : Frame).shift 0 v.k := by
          simp [Frame.shift]
        have near := abs_lt.mp (Small.time_lt (v := ⟨v.u, v.s, v.l, v.x, v.y, v.r, v.c, 0⟩)
          ⟨sv.u, sv.s, sv.l, sv.x, sv.y, sv.r, sv.c⟩ rfl)
        have t := congrArg (Frame.time p J) shape
        rw [time_shift] at t
        rw [replayWeight, ite_eq_right, mul_zero]
        rintro (k0 | k0)
        · rw [k0] at t
          exact no.1 ⟨by omega, by omega⟩
        · rw [k0] at t
          unfold period at *
          exact no.2 ⟨by omega, by omega⟩
    next => rfl

end Plan

end Threshold.Lower
