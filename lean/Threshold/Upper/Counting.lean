module

public import Threshold.Model
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! Counting nonnegative sign patterns by shattering and linear independence. -/

@[expose] public section

namespace Threshold

open Finset Module

variable {I J E : Type} [Fintype J] [DecidableEq J]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The nonnegative signs of a family of linear forms. -/
noncomputable def signs (q : J → Module.Dual ℝ E) (w : E) : Finset J :=
  univ.filter fun j => 0 ≤ q j w

omit [DecidableEq J] [FiniteDimensional ℝ E] in
lemma mem_signs (q : J → Module.Dual ℝ E) (w : E) (j : J) :
    j ∈ signs q w ↔ 0 ≤ q j w := by
  simp [signs]

omit [FiniteDimensional ℝ E] in
lemma cut_independent (q : J → Module.Dual ℝ E) (w : I → E) (s : Finset I)
    (u : Finset J) (hu : (s.image fun i => signs q (w i)).Shatters u) :
    LinearIndependent ℝ (fun j : u => q j.val) := by
  classical
  have realize (P : u → Prop) : ∃ a : E, ∀ j : u, 0 ≤ q j.val a ↔ P j := by
    let t := u.attach.filter P
    have ht : t.image Subtype.val ⊆ u := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := mem_image.mp hj
      exact k.property
    obtain ⟨_, h, eq⟩ := hu ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    refine ⟨w i, fun j => ?_⟩
    have eq' := Finset.ext_iff.mp eq j.val
    simpa [j.property, mem_signs, t, Subtype.val_inj] using eq'
  rw [Fintype.linearIndependent_iff]
  intro c h i
  obtain ⟨a, ha⟩ := realize (fun j => 0 ≤ c j)
  obtain ⟨b, hb⟩ := realize (fun j => c j < 0)
  have val (x : E) : ∑ j : u, c j * q j.val x = 0 := by
    have e := congrArg (fun L : Module.Dual ℝ E => L x) h
    simpa [LinearMap.sum_apply, LinearMap.smul_apply] using e
  have strict (j : u) (hj : c j ≠ 0) : c j * q j.val b < c j * q j.val a := by
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · exact mul_lt_mul_of_neg_left
        (lt_of_lt_of_le (not_le.mp (mt (ha j).mp hneg.not_ge)) ((hb j).mpr hneg)) hneg
    · exact mul_lt_mul_of_pos_left
        (lt_of_lt_of_le (not_le.mp (mt (hb j).mp hpos.not_gt)) ((ha j).mpr hpos.le)) hpos
  by_contra hi
  have lt : ∑ j : u, c j * q j.val b < ∑ j : u, c j * q j.val a := by
    refine sum_lt_sum ?_ ⟨i, mem_univ _, strict i hi⟩
    intro j _
    by_cases hj : c j = 0
    · simp [hj]
    exact (strict j hj).le
  rw [val, val] at lt
  exact lt_irrefl _ lt

lemma sum_choose_le (n p : ℕ) : ∑ i ∈ Iic p, n.choose i ≤ (n + 1) ^ p := by
  rw [← Nat.range_succ_eq_Iic]
  refine (sum_le_sum fun i _ => Nat.choose_le_pow n i).trans ?_
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ', pow_succ]
    simp_rw [pow_succ n, ← sum_mul]
    have h : 1 ≤ (n + 1) ^ p := Nat.one_le_pow p (n + 1) (by omega)
    exact (Nat.add_le_add (Nat.mul_le_mul_right n ih) h).trans_eq (by ring)

/-- A batch of q nonnegative linear comparisons in dimension p has at most
(q + 1)^p binary patterns. The bound includes weights on the boundaries. -/
theorem signs_bound (q : J → Module.Dual ℝ E) (w : I → E) (s : Finset I) :
    (s.image fun i => signs q (w i)).card ≤ (Fintype.card J + 1) ^ finrank ℝ E := by
  let A := s.image fun i => signs q (w i)
  have hv : A.vcDim ≤ finrank ℝ E := by
    refine Finset.sup_le ?_
    intro u hu
    simpa using (cut_independent q w s u (mem_shatterer.mp hu)).fintype_card_le_finrank
  exact (card_le_card_shatterer A).trans (card_shatterer_le_sum_vcDim.trans
    ((sum_choose_le _ _).trans (Nat.pow_le_pow_right (by omega) hv)))

section Images

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

lemma image_bound (s : Finset I) (f : I → X) (g : I → Y)
    (h : ∀ i ∈ s, ∀ j ∈ s, g i = g j → f i = f j) :
    (s.image f).card ≤ (s.image g).card := by
  classical
  let t := s.image f
  have get (x : t) : ∃ i ∈ s, f i = x.val := mem_image.mp x.property
  choose r hr eq using get
  let lift (x : t) : s.image g := ⟨g (r x), mem_image_of_mem g (hr x)⟩
  have inj : Function.Injective lift := by
    intro x y hh
    have he := h _ (hr x) _ (hr y) (congrArg Subtype.val hh)
    exact Subtype.ext ((eq x).symm.trans (he.trans (eq y)))
  simpa [t] using Fintype.card_le_of_injective lift inj

lemma split_image (s : Finset I) (f : I → X) (g : I → Y) (B : ℕ)
    (h : ∀ t : Finset I, t ⊆ s → (∀ i ∈ t, ∀ j ∈ t, g i = g j) →
      (t.image f).card ≤ B) :
    (s.image f).card ≤ (s.image g).card * B := by
  classical
  let cells (y : Y) := s.filter fun i => g i = y
  have sub : s.image f ⊆ (s.image g).biUnion fun y => (cells y).image f := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨g i, mem_image_of_mem _ hi,
      mem_image_of_mem _ (mem_filter.mpr ⟨hi, rfl⟩)⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => B) ?_).trans_eq (by simp)
  intro y _
  apply h (cells y) (filter_subset _ _)
  intro i hi j hj
  exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

end Images

end Threshold
