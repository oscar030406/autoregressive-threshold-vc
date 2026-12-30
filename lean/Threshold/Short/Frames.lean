module

public import Threshold.Lower.Feedback
public import Threshold.Short.Waves
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The program with several digits in every slot: the frames of its ones, and what a comparison
receives from the marks and the replays. -/

@[expose] public section

namespace Threshold.Short

open Finset Circuit Lower Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {e J n M q : ℕ}

/-- The order in which a slot `k` and its digit `0` appear in the number of a row, up to the factor
of the later digits of the slot. -/
def lead (M n q : ℕ) (k : Fin M) : ℤ := (q:ℤ)^(M*n - 1 - n*k)

/-- Digit `i` of a slot has the place value of the slot divided by `q^i`. -/
lemma lead_eq (h : Fin M × Fin n) : lead M n q h.1 = (q:ℤ)^h.2.val * worth M n q h := by
  have lt := (finProdFinEquiv h).isLt
  have e : (finProdFinEquiv h).val = h.2 + n * h.1 := rfl
  rw [lead, worth, power, ← pow_add]
  congr 1
  omega

lemma zero_block : (0:ℤ) ≤ 0 ∧ (0:ℤ) < 8 * (p:ℤ)^6 :=
  ⟨le_rfl, mul_pos (by norm_num) (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 6)⟩

lemma num_block (L : Plan p K M q) (b : Block K) : 0 ≤ num b ∧ num b < 8 * (p:ℤ)^6 := by
  have := num_range L.co b
  have := pow_pos (show (0:ℤ) < p by exact_mod_cast (Fact.out : p.Prime).pos) 6
  constructor <;> omega

variable (L : Plan p K M q) (W : Waves p e J n) (V : Fin n → L.Offsets)

/-- The frame with offset `u` in block `s` of the round of a slot, in the layer of the digit `h`. -/
def frameOf (h : Fin M × Fin n) (u : Fin 3 → ZMod p) (s : ℤ) : Frame :=
  spot L.co u s (W.l h.2) (L.x h.1) (L.y h.1) 0 (L.c h.1) 0

/-- The ones of the comparisons. -/
def testAt (f : (Fin M × Fin n) × Fin q) : Frame := frameOf L W f.1 ((V f.1.2).U f.1.1 f.2) 0

/-- The ones of the copies. They lie in the block of the line. -/
noncomputable def copyAt (f : (Fin M × Fin n) × Fin q) : Frame :=
  frameOf L W f.1 ((V f.1.2).U f.1.1 f.2) (num (K := K) (.inr (L.line f.1.1)))

/-- The ones of the marks. -/
def MarkOn (a : Fin M × Fin n → ℕ)
    (f : (((Fin M × Fin n) × Fin q) × Cell K) × (Fin 3 → ZMod p)) : Prop :=
  Plan.Yes a f.1.1 ∧ InStar (L.line f.1.1.1.1) (L.ξ f.1.1.2) f.1.2 ∧
    L.β (L.c f.1.1.1.1) ⬝ᵥ f.2 = -1

noncomputable def markAt (f : (((Fin M × Fin n) × Fin q) × Cell K) × (Fin 3 → ZMod p)) : Frame :=
  frameOf L W f.1.1.1 f.2 (num (K := K) (.inl f.1.2))

/-- The ones of the replays. -/
noncomputable def replayAt (f : ((Fin M × Fin n) × Fin q) × K) : Frame :=
  spot L.co ((V f.1.1.2).U f.1.1.1 f.1.2) (num (K := K) (.inr (L.line f.1.1.1))) (W.l f.1.1.2) f.2
    (L.c f.1.1.1 * f.2) 1 (L.c f.1.1.1) 0

lemma frame_proper (h : Fin M × Fin n) (u : Fin 3 → ZMod p) {s : ℤ}
    (hs : 0 ≤ s ∧ s < 8 * (p:ℤ)^6) : Proper p J (frameOf L W h u s) :=
  spot_proper L.co u hs (W.range _) _ _ (Or.inl rfl) _ _

lemma replay_proper (f : ((Fin M × Fin n) × Fin q) × K) : Proper p J (replayAt L W V f) :=
  spot_proper _ _ (num_block L _) (W.range _) _ _ (Or.inr rfl) _ _

variable {L W}

lemma frame_inj {h h' : Fin M × Fin n} {u u' : Fin 3 → ZMod p} {s s' : ℤ}
    (e : frameOf L W h u s = frameOf L W h' u' s') : h = h' ∧ u = u' ∧ s = s' := by
  obtain ⟨h1, h2, h3, h4, h5, _, h6, _⟩ := spot_inj e
  exact ⟨Prod.ext (L.slot_inj h4 h5 h6) (W.mono.injective h3), h1, h2⟩

/-- The lag shows whether two frames belong to the same digit. -/
lemma same_digit {h h' : Fin M × Fin n} {u u' : Fin 3 → ZMod p} {s s' : ℤ}
    (hl : (frameOf L W h u s - frameOf L W h' u' s').l = 0)
    (hx : (frameOf L W h u s - frameOf L W h' u' s').x = 0)
    (hy : (frameOf L W h u s - frameOf L W h' u' s').y = 0)
    (hc : (frameOf L W h u s - frameOf L W h' u' s').c = 0) : h = h' :=
  Prod.ext (L.slot_inj (L.co.injective (dig_sub_zero.mp hx)) (L.co.injective (dig_sub_zero.mp hy))
    (L.co.injective (dig_sub_zero.mp hc))) (W.mono.injective (sub_eq_zero.mp hl))

/-- In a round the block decides. -/
lemma frame_lt (h : Fin M × Fin n) (u u' : Fin 3 → ZMod p) {s s' : ℤ}
    (hs : 0 ≤ s ∧ s < 8 * (p:ℤ)^6) (hs' : 0 ≤ s' ∧ s' < 8 * (p:ℤ)^6) (lt : s < s') :
    (frameOf L W h u s).time p J < (frameOf L W h u' s').time p J :=
  (frame_proper L W h u hs).time_lt_block (frame_proper L W h u' hs') rfl rfl lt

variable {V}

lemma test_inj {f f' : (Fin M × Fin n) × Fin q} (h : testAt L W V f = testAt L W V f') : f = f' := by
  obtain ⟨j, i⟩ := f
  obtain ⟨j', i'⟩ := f'
  obtain ⟨hj, hu, _⟩ := frame_inj h
  dsimp only at hj hu
  subst hj
  rw [(V j.2).index hu]

lemma copy_inj {f f' : (Fin M × Fin n) × Fin q} (h : copyAt L W V f = copyAt L W V f') : f = f' := by
  obtain ⟨j, i⟩ := f
  obtain ⟨j', i'⟩ := f'
  obtain ⟨hj, hu, _⟩ := frame_inj h
  dsimp only at hj hu
  subst hj
  rw [(V j.2).index hu]

lemma mark_inj {a : Fin M × Fin n → ℕ}
    {f f' : (((Fin M × Fin n) × Fin q) × Cell K) × (Fin 3 → ZMod p)}
    (hf : MarkOn L a f) (hf' : MarkOn L a f') (h : markAt L W f = markAt L W f') : f = f' := by
  obtain ⟨⟨⟨j, i⟩, z⟩, u⟩ := f
  obtain ⟨⟨⟨j', i'⟩, z'⟩, u'⟩ := f'
  obtain ⟨hj, hu, hs⟩ := frame_inj h
  dsimp only at hj hu hs
  subst hj hu
  obtain rfl := Sum.inl_injective (num_inj hs)
  obtain rfl := L.ξ_inj (star_disjoint hf.2.1 hf'.2.1)
  rfl

lemma replay_inj {f f' : ((Fin M × Fin n) × Fin q) × K}
    (h : replayAt L W V f = replayAt L W V f') : f = f' := by
  obtain ⟨⟨⟨j, m⟩, i⟩, s⟩ := f
  obtain ⟨⟨⟨j', m'⟩, i'⟩, s'⟩ := f'
  obtain ⟨hu, hs, hl, hx, _, _, hc, _⟩ := spot_inj h
  dsimp only at hu hs hl hx hc
  have l := Sum.inr_injective (num_inj hs)
  obtain rfl := L.slot_inj (congrArg Prod.fst l) (congrArg Prod.snd l) hc
  obtain rfl := W.mono.injective hl
  rw [(V m).index hu, hx]

omit [Fintype K] [DecidableEq K] in
private lemma round_lt {j h : Fin M} (l : j < h) (i m : Fin n) (u v : Fin 3 → ZMod p) (s t : ℤ) :
    (frameOf L W (j, i) u s).round p < (frameOf L W (h, m) v t).round p := L.ordered l

/-- The marks of the same epoch that come before a comparison are those of the earlier digits. -/
lemma mark_before (f : (((Fin M × Fin n) × Fin q) × Cell K) × (Fin 3 → ZMod p))
    (t : (Fin M × Fin n) × Fin q) :
    (markAt L W f).time p J < (testAt L W V t).time p J ↔ Earlier f.1.1.1 t.1 := by
  have r := num_range L.co (.inl f.1.2)
  have pm := frame_proper L W f.1.1.1 f.2 (num_block L (.inl f.1.2))
  have pt := frame_proper L W t.1 ((V t.1.2).U t.1.1 t.2) zero_block
  have same (e : f.1.1.1.1 = t.1.1) : (markAt L W f).round p = (testAt L W V t).round p := by
    simp only [markAt, testAt, frameOf, e, spot, round]
  constructor
  · intro h
    by_contra no
    refine lt_asymm h ?_
    rcases lt_trichotomy f.1.1.1.1 t.1.1 with l | l | l
    · exact absurd (Or.inl l) no
    · rcases lt_trichotomy f.1.1.1.2 t.1.2 with k | k | k
      · exact absurd (Or.inr ⟨l, k⟩) no
      · exact pt.time_lt_block pm (same l).symm (congrArg W.l k).symm (by
          change 0 < num (K := K) (.inl f.1.2); omega)
      · exact pt.time_lt_layer pm (same l).symm (W.mono k)
    · exact pt.time_lt pm (round_lt l _ _ _ _ _ _)
  · rintro (l | ⟨l, k⟩)
    · exact pm.time_lt pt (round_lt l _ _ _ _ _ _)
    · exact pm.time_lt_layer pt (same l) (W.mono k)

/-- The replays that come before a comparison are those of the digits from earlier epochs. -/
lemma replay_before (f : ((Fin M × Fin n) × Fin q) × K) (t : (Fin M × Fin n) × Fin q) :
    (replayAt L W V f).time p J < (testAt L W V t).time p J ↔
      Earlier f.1.1 t.1 ∧ L.c f.1.1.1 ≠ L.c t.1.1 := by
  have pr := replay_proper L W V f
  have pt := frame_proper L W t.1 ((V t.1.2).U t.1.1 t.2) zero_block
  have lt {a b : (Fin M × Fin n) × Fin q} (l : L.epoch a.1.1 < L.epoch b.1.1) : a.1.1 < b.1.1 := by
    have h : (frameOf L W a.1 0 0).round p < (frameOf L W b.1 0 0).round p :=
      (frame_proper L W a.1 0 zero_block).round_lt_epoch (frame_proper L W b.1 0 zero_block) rfl l
    exact L.ordered.lt_iff_lt.mp h
  rcases lt_trichotomy (L.epoch f.1.1.1) (L.epoch t.1.1) with l | l | l
  · exact iff_of_true (pr.time_lt pt (pr.round_lt_epoch pt rfl l)) ⟨Or.inl (lt (a := f.1) l),
      fun h => l.ne (by rw [Plan.epoch, Plan.epoch, h])⟩
  · exact iff_of_false (pt.time_lt pr (pt.round_lt_half pr rfl l.symm zero_lt_one)).asymm
      fun h => h.2 (L.epoch_inj l)
  · refine iff_of_false (pt.time_lt pr (pt.round_lt_epoch pr rfl l)).asymm ?_
    rintro ⟨h | ⟨h, _⟩, _⟩
    · exact lt_asymm h (lt (b := f.1) l)
    · exact l.ne (by rw [Plan.epoch, Plan.epoch, h])

end Threshold.Short
