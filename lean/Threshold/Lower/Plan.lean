module

public import Threshold.Lower.Planes
public import Threshold.Lower.Read
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The order of the computation and the ones of all channels. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The frame with offset `u` in block `s` and layer `l` of the round of `x` and `y` in epoch `c`. -/
def spot (co : K ≃+ (Fin 3 → ZMod p)) (u : Fin 3 → ZMod p) (s l : ℤ) (x y : K) (r : ℤ) (c : K)
    (k : ℤ) : Frame := ⟨dig u, s, l, dig (co x), dig (co y), r, dig (co c), k⟩

lemma spot_inj {co : K ≃+ (Fin 3 → ZMod p)} {u u' : Fin 3 → ZMod p} {s s' l l' r r' k k' : ℤ}
    {x x' y y' c c' : K} (h : spot co u s l x y r c k = spot co u' s' l' x' y' r' c' k') :
    u = u' ∧ s = s' ∧ l = l' ∧ x = x' ∧ y = y' ∧ r = r' ∧ c = c' ∧ k = k' := by
  simp only [spot, Frame.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨dig_inj h1, h2, h3, co.injective (dig_inj h4), co.injective (dig_inj h5), h6,
    co.injective (dig_inj h7), h8⟩

lemma spot_proper {J : ℤ} (co : K ≃+ (Fin 3 → ZMod p)) (u : Fin 3 → ZMod p) {s : ℤ}
    (hs : 0 ≤ s ∧ s < 8 * (p:ℤ)^6) {l : ℤ} (hl : 0 ≤ l ∧ l < J) (x y : K) {r : ℤ}
    (hr : r = 0 ∨ r = 1) (c : K) (k : ℤ) : Proper p J (spot co u s l x y r c k) :=
  ⟨dig_range u, hs, hl, dig_range _, dig_range _, hr, dig_range _⟩

/-- A block of a round belongs to a cell or to a line. -/
abbrev Block (K : Type) := Cell K ⊕ (K × K)

/-- The number of a block. -/
noncomputable def num (b : Block K) : ℤ := (Fintype.equivFin (Block K) b).val + 1

lemma num_inj {a b : Block K} (h : num a = num b) : a = b := by
  unfold num at h
  exact (Fintype.equivFin (Block K)).injective (Fin.ext (by omega))

lemma card_field (co : K ≃+ (Fin 3 → ZMod p)) : Fintype.card K = p^3 := by
  rw [Fintype.card_congr co.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma num_range (co : K ≃+ (Fin 3 → ZMod p)) (b : Block K) :
    1 ≤ num b ∧ num b ≤ 3 * (p:ℤ)^6 := by
  have e : Fintype.card (Block K) = 3 * p^6 := by
    simp only [Block, Cell, Fintype.card_sum, Fintype.card_prod, card_field co]
    ring
  have h := (Fintype.equivFin (Block K) b).isLt.trans_eq e
  unfold num
  constructor
  · omega
  · have : ((Fintype.equivFin (Block K) b).val : ℤ) < 3 * (p:ℤ)^6 := by exact_mod_cast h
    omega

/-- The `M` tests of a pass. Test `j` belongs to the epoch `c j`, to the line `Y = (x j) X + y j`,
and it finds a digit below `q`. -/
structure Plan (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (M q : ℕ) where
  /-- coordinates of the field -/
  co : K ≃+ (Fin 3 → ZMod p)
  /-- the points of a line that belong to the values of a digit -/
  ξ : Fin q → K
  /-- the planes of the epochs -/
  β : K → Fin 3 → ZMod p
  x : Fin M → K
  y : Fin M → K
  c : Fin M → K
  ξ_inj : Function.Injective ξ
  β_ne : ∀ j, β (c j) ≠ 0
  β_inj : ∀ j h, β (c j) = β (c h) → c j = c h
  missed : ∀ j h, y j ≠ c h * x j
  ordered : StrictMono fun j => (spot co 0 0 0 (x j) (y j) 0 (c j) 0).round p

namespace Plan

variable {J M q : ℕ} (L : Plan p K M q) (g : ℕ)

/-- The frame with offset `u` in block `s` and layer `l` of the round of test `h.2` in pass
`h.1`. -/
def at_ (h : Fin J × Fin M) (u : Fin 3 → ZMod p) (s l : ℤ) : Frame :=
  spot L.co u s l (L.x h.2) (L.y h.2) 0 (L.c h.2) (g * h.1)

lemma slot_inj {j h : Fin M} (hx : L.x j = L.x h) (hy : L.y j = L.y h) (hc : L.c j = L.c h) :
    j = h := L.ordered.injective (by simp only [hx, hy, hc])

variable {g}

lemma at_inj (g0 : 0 < g) {h h' : Fin J × Fin M} {u v : Fin 3 → ZMod p} {s t l m : ℤ}
    (e : L.at_ g h u s l = L.at_ g h' v t m) : h = h' ∧ u = v ∧ s = t ∧ l = m := by
  obtain ⟨h1, h2, h3, h4, h5, _, h6, h7⟩ := spot_inj e
  have : (h.1:ℤ) = h'.1 := mul_left_cancel₀ (by exact_mod_cast g0.ne' : (g:ℤ) ≠ 0) h7
  exact ⟨Prod.ext (Fin.ext (by exact_mod_cast this)) (L.slot_inj h4 h5 h6), h1, h2, h3⟩

variable (g)

lemma pass_range (i : Fin J) : 0 ≤ (i:ℤ) ∧ (i:ℤ) < J :=
  ⟨Int.natCast_nonneg _, by exact_mod_cast i.isLt⟩

lemma at_proper (h : Fin J × Fin M) (u : Fin 3 → ZMod p) {s : ℤ} (hs : 0 ≤ s ∧ s < 8 * (p:ℤ)^6)
    {l : ℤ} (hl : 0 ≤ l ∧ l < J) : Proper p J (L.at_ g h u s l) :=
  spot_proper L.co u hs hl _ _ (Or.inl rfl) _ _

/-- The line of a test. -/
def line (j : Fin M) : K × K := (L.x j, L.y j)

/-- Comparison `e.2` for the digit `e.1` succeeds. -/
def Yes (a : Fin J × Fin M → ℕ) (e : (Fin J × Fin M) × Fin q) : Prop :=
  1 ≤ e.2.val ∧ e.2.val ≤ a e.1

/-- The ones of the marks. -/
def MarkOn (a : Fin J × Fin M → ℕ)
    (e : (((Fin J × Fin M) × Fin q) × Cell K) × (Fin 3 → ZMod p)) : Prop :=
  Yes a e.1.1 ∧ InStar (L.line e.1.1.1.2) (L.ξ e.1.1.2) e.1.2 ∧
    L.β (L.c e.1.1.1.2) ⬝ᵥ e.2 = -1

noncomputable def markAt (e : (((Fin J × Fin M) × Fin q) × Cell K) × (Fin 3 → ZMod p)) : Frame :=
  L.at_ g e.1.1.1 e.2 (num (K := K) (.inl e.1.2)) e.1.1.1.1

private lemma p6 : 0 < (p:ℤ)^6 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 6

lemma mark_proper (e : (((Fin J × Fin M) × Fin q) × Cell K) × (Fin 3 → ZMod p)) :
    Proper p J (L.markAt g e) := by
  have := num_range L.co (.inl e.1.2)
  have := p6 (p := p)
  exact L.at_proper g _ _ ⟨by omega, by omega⟩ (pass_range _)

variable {g}

lemma mark_inj (g0 : 0 < g) {a : Fin J × Fin M → ℕ}
    {e f : (((Fin J × Fin M) × Fin q) × Cell K) × (Fin 3 → ZMod p)}
    (he : L.MarkOn a e) (hf : L.MarkOn a f) (h : L.markAt g e = L.markAt g f) : e = f := by
  obtain ⟨⟨⟨j, i⟩, z⟩, u⟩ := e
  obtain ⟨⟨⟨j', i'⟩, z'⟩, u'⟩ := f
  obtain ⟨hj, hu, hs, _⟩ := L.at_inj g0 h
  dsimp only at hj hu hs
  subst hj hu
  obtain rfl := Sum.inl_injective (num_inj hs)
  obtain rfl := L.ξ_inj (star_disjoint he.2.1 hf.2.1)
  rfl

/-- The offsets of the enabled tests. -/
structure Offsets where
  /-- offset of the comparison with `i` in test `j` -/
  U : Fin M → Fin q → Fin 3 → ZMod p
  first : ∀ j i, U j i 0 = (i.val : ZMod p)
  small : q ≤ p
  zero : ∀ j i, L.β (L.c j) ⬝ᵥ U j i = 0

variable {L} (V : L.Offsets)

namespace Offsets

lemma index {j : Fin M} {i i' : Fin q} (h : V.U j i = V.U j i') : i = i' := by
  have e : (i.val : ZMod p) = i'.val := by rw [← V.first j i, ← V.first j i', h]
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (i.isLt.trans_le V.small),
    ZMod.val_cast_of_lt (i'.isLt.trans_le V.small)] at this
  exact Fin.ext this

lemma dig_first (j : Fin M) (i : Fin q) : dig (V.U j i) 0 = i.val := by
  rw [dig, V.first, ZMod.val_cast_of_lt (i.isLt.trans_le V.small)]

variable (g)

/-- The ones of the tests. They lie in layer zero. -/
def testAt (e : (Fin J × Fin M) × Fin q) : Frame := L.at_ g e.1 (V.U e.1.2 e.2) 0 0

/-- The ones of the copies. They lie in the block of the line. Everything else that pass `i` writes
goes to layer `i`. -/
noncomputable def copyAt (e : (Fin J × Fin M) × Fin q) : Frame :=
  L.at_ g e.1 (V.U e.1.2 e.2) (num (K := K) (.inr (L.line e.1.2))) e.1.1

/-- The first ones of the replays. -/
noncomputable def replayAt (e : ((Fin J × Fin M) × Fin q) × K) : Frame :=
  spot L.co (V.U e.1.1.2 e.1.2) (num (K := K) (.inr (L.line e.1.1.2))) e.1.1.1 e.2
    (L.c e.1.1.2 * e.2) 1 (L.c e.1.1.2) (g * e.1.1.1)

lemma test_proper (e : (Fin J × Fin M) × Fin q) : Proper p J (V.testAt g e) :=
  L.at_proper g _ _ ⟨le_rfl, by have := p6 (p := p); omega⟩
    ⟨le_rfl, (pass_range e.1.1).1.trans_lt (pass_range e.1.1).2⟩

lemma copy_proper (e : (Fin J × Fin M) × Fin q) : Proper p J (V.copyAt g e) := by
  have := num_range L.co (.inr (L.line e.1.2))
  have := p6 (p := p)
  exact L.at_proper g _ _ ⟨by omega, by omega⟩ (pass_range _)

lemma replay_proper (e : ((Fin J × Fin M) × Fin q) × K) : Proper p J (V.replayAt g e) := by
  have := num_range L.co (.inr (L.line e.1.1.2))
  have := p6 (p := p)
  exact spot_proper _ _ ⟨by omega, by omega⟩ (pass_range _) _ _ (Or.inr rfl) _ _

variable {g}

lemma test_inj (g0 : 0 < g) {e f : (Fin J × Fin M) × Fin q} (h : V.testAt g e = V.testAt g f) :
    e = f := by
  obtain ⟨j, i⟩ := e
  obtain ⟨j', i'⟩ := f
  obtain ⟨hj, hu, _⟩ := L.at_inj g0 h
  dsimp only at hj hu
  subst hj
  rw [V.index hu]

lemma copy_inj (g0 : 0 < g) {e f : (Fin J × Fin M) × Fin q} (h : V.copyAt g e = V.copyAt g f) :
    e = f := by
  obtain ⟨j, i⟩ := e
  obtain ⟨j', i'⟩ := f
  obtain ⟨hj, hu, _⟩ := L.at_inj g0 h
  dsimp only at hj hu
  subst hj
  rw [V.index hu]

end Offsets

end Plan

end Threshold.Lower
