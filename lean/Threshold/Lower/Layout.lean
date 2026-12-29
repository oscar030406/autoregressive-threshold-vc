module

public import Threshold.Lower.Rows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The epochs and the tests of the construction. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- An epoch `(b, s, g)` with `s < (p-1)/2` and `g ≠ 0`. -/
abbrev Epochs (p : ℕ) := ZMod p × Fin ((p-1)/2) × (ZMod p)ˣ

/-- A slope whose second coordinate is at least `(p-1)/2`. It is different from all epochs. -/
abbrev Slopes (p : ℕ) := ZMod p × Fin ((p+1)/2) × ZMod p

/-- A test: an epoch, a slope `x ≠ 0` of its line and the quotient `y / x`. -/
abbrev Slots (p : ℕ) (K : Type) [Field K] := Epochs p × Kˣ × Slopes p

section slots

variable (co : K ≃+ (Fin 3 → ZMod p))

/-- The epoch as an element of the field. -/
def epochOf (e : Epochs p) : K := co.symm ![e.1, ((e.2.1 : ℕ) : ZMod p), (e.2.2 : ZMod p)]

/-- The slope as an element of the field. -/
def slopeOf (t : Slopes p) : K := co.symm ![t.1, upper p t.2.1, t.2.2]

lemma epoch_ne (e : Epochs p) (t : Slopes p) : slopeOf co t ≠ epochOf co e := by
  intro h
  have := congrFun (co.symm.injective h) 1
  exact upper_ne e.2.1.isLt t.2.1.isLt this

private lemma epochOf_inj : Function.Injective (epochOf co) := by
  rintro ⟨b, s, g⟩ ⟨b', s', g'⟩ h
  have h := co.symm.injective h
  have h0 : b = b' := congrFun h 0
  have h1 : ((s:ℕ) : ZMod p) = (s':ℕ) := congrFun h 1
  have h2 : (g : ZMod p) = g' := congrFun h 2
  have P := (Fact.out : p.Prime).two_le
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  rw [h0, Fin.ext h1, Units.ext h2]

private lemma slopeOf_inj : Function.Injective (slopeOf co) := by
  rintro ⟨b, s, g⟩ ⟨b', s', g'⟩ h
  have h := co.symm.injective h
  have h0 : b = b' := congrFun h 0
  have h1 : upper p s = upper p s' := congrFun h 1
  have h2 : g = g' := congrFun h 2
  rw [h0, Fin.ext (upper_inj s.isLt s'.isLt h1), h2]

/-- The number of the round of a test. -/
def order (s : Slots p K) : ℤ :=
  (spot co 0 0 0 (s.2.1 : K) (slopeOf co s.2.2 * s.2.1) 0 (epochOf co s.1) 0).round p

lemma order_inj : Function.Injective (order co) := by
  rintro ⟨e, x, t⟩ ⟨e', x', t'⟩ h
  have P : (0:ℤ) ≤ 0 ∧ (0:ℤ) < 8 * (p:ℤ)^6 :=
    ⟨le_rfl, mul_pos (by norm_num) (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 6)⟩
  have l : (0:ℤ) ≤ 0 ∧ (0:ℤ) < 1 := ⟨le_rfl, zero_lt_one⟩
  have h1 := spot_proper co 0 P l (x:K) (slopeOf co t * x) (Or.inl rfl) (epochOf co e) 0
  have h2 := spot_proper co 0 P l (x':K) (slopeOf co t' * x') (Or.inl rfl) (epochOf co e') 0
  have tm := time_inj (h1.small.close h2.small) (by
    unfold order at h
    unfold time
    rw [h]
    rfl)
  obtain ⟨_, _, _, hx, hy, _, hc, _⟩ := spot_inj tm
  have xx : x = x' := Units.ext hx
  subst xx
  rw [epochOf_inj co hc, slopeOf_inj co (mul_right_cancel₀ x.ne_zero hy)]

private lemma epoch_two (e : Epochs p) : co (epochOf co e) 2 = e.2.2 := by
  rw [epochOf, AddEquiv.apply_symm_apply]
  rfl

variable {M q : ℕ}

/-- The plan with the given tests. -/
def layout (ξ : Fin q ↪ K) (slot : Fin M → Slots p K)
    (ord : StrictMono fun j => order co (slot j)) : Plan p K M q where
  co := co
  ξ := ξ
  β c := (co c 2)⁻¹ • ![co c 0, 1, co c 1]
  x j := (slot j).2.1
  y j := slopeOf co (slot j).2.2 * (slot j).2.1
  c j := epochOf co (slot j).1
  ξ_inj := ξ.injective
  β_ne j h := by
    have h1 : (co (epochOf co (slot j).1) 2)⁻¹ * 1 = 0 := congrFun h 1
    rw [mul_one, epoch_two] at h1
    exact inv_ne_zero (slot j).1.2.2.ne_zero h1
  β_inj j h e := by
    have n : (co (epochOf co (slot j).1) 2)⁻¹ ≠ 0 := by
      rw [epoch_two]; exact inv_ne_zero (slot j).1.2.2.ne_zero
    have e1 : (co (epochOf co (slot j).1) 2)⁻¹ * 1 = (co (epochOf co (slot h).1) 2)⁻¹ * 1 :=
      congrFun e 1
    rw [mul_one, mul_one] at e1
    have e0 : (co (epochOf co (slot j).1) 2)⁻¹ * co (epochOf co (slot j).1) 0 =
      (co (epochOf co (slot h).1) 2)⁻¹ * co (epochOf co (slot h).1) 0 := congrFun e 0
    have e2 : (co (epochOf co (slot j).1) 2)⁻¹ * co (epochOf co (slot j).1) 1 =
      (co (epochOf co (slot h).1) 2)⁻¹ * co (epochOf co (slot h).1) 1 := congrFun e 2
    rw [← e1] at e0 e2
    apply co.injective
    funext i
    fin_cases i
    · exact mul_left_cancel₀ n e0
    · exact mul_left_cancel₀ n e2
    · exact inv_injective e1
  missed j h e := epoch_ne co (slot h).1 (slot j).2.2 (mul_right_cancel₀ (slot j).2.1.ne_zero e)
  ordered := ord

/-- The offset of a test lies on two planes and has a given first coordinate. -/
private lemma solve {F : Type} [Field F] {a s w : F} (ha : a ≠ 0) (h : w ≠ s) (b a₀ e i : F) :
    ∃ u : Fin 3 → F, u 0 = i ∧ b * u 0 + u 1 + s * u 2 = 0 ∧
      a₀ * u 0 + a * u 1 + w * a * u 2 + e = 0 := by
  have n : a * (w - s) ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr h)
  obtain ⟨v, hv⟩ : ∃ v, a * (w - s) * v = -(e + i * (a₀ - a * b)) :=
    ⟨-(e + i * (a₀ - a * b)) / (a * (w - s)), mul_div_cancel₀ _ n⟩
  refine ⟨![i, -(b * i) - s * v, v], rfl, ?_, ?_⟩
  · change b * i + (-(b * i) - s * v) + s * v = 0
    ring
  · change a₀ * i + a * (-(b * i) - s * v) + w * a * v + e = 0
    linear_combination hv

/-- Every row has offsets for all tests. -/
lemma exists_offsets (ξ : Fin q ↪ K) (slot : Fin M → Slots p K)
    (ord : StrictMono fun j => order co (slot j)) (hq : q ≤ p) (r : Rows p) :
    ∃ V : (layout co ξ slot ord).Offsets, ∀ j i, normal r ⬝ᵥ V.pos j i = 0 := by
  let L := layout co ξ slot ord
  let E (j : Fin M) : ZMod p := ∑ i, normal r (1,i) * co (L.x j) i +
    ∑ i, normal r (2,i) * co (L.y j) i + ∑ i, normal r (3,i) * co (L.c j) i
  have key (j : Fin M) (i : Fin q) : ∃ u : Fin 3 → ZMod p, u 0 = (i.val : ZMod p) ∧
      L.β (L.c j) ⬝ᵥ u = 0 ∧ ∑ i, normal r (0,i) * u i + E j = 0 := by
    obtain ⟨u, h0, h1, h2⟩ := solve r.1.ne_zero (upper_ne (slot j).1.2.1.isLt r.2.1.isLt)
      (slot j).1.1 (normal r (0,0)) (E j) (i.val : ZMod p)
    refine ⟨u, h0, ?_, ?_⟩
    · have c0 : co (epochOf co (slot j).1) 0 = (slot j).1.1 := by
        rw [epochOf, AddEquiv.apply_symm_apply]; rfl
      have c1 : co (epochOf co (slot j).1) 1 = ((slot j).1.2.1 : ℕ) := by
        rw [epochOf, AddEquiv.apply_symm_apply]; rfl
      change ((co (epochOf co (slot j).1) 2)⁻¹ •
        ![co (epochOf co (slot j).1) 0, 1, co (epochOf co (slot j).1) 1]) ⬝ᵥ u = 0
      rw [smul_dotProduct, dotProduct, Fin.sum_univ_three, c0, c1]
      change (co (epochOf co (slot j).1) 2)⁻¹ •
        ((slot j).1.1 * u 0 + 1 * u 1 + ((slot j).1.2.1 : ℕ) * u 2) = 0
      rw [one_mul, h1, smul_zero]
    · rw [Fin.sum_univ_three, normal_one, normal_two]
      exact h2
  choose U h0 h1 h2 using key
  refine ⟨⟨U, h0, hq, h1⟩, fun j i => ?_⟩
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
  refine Eq.trans ?_ (h2 j i)
  rw [add_assoc, add_assoc]
  exact congrArg (fun t => ∑ e, normal r (0,e) * U j i e + t) (add_assoc _ _ _).symm

end slots

end Threshold.Lower
