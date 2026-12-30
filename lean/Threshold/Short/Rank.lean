module

public import Threshold.Lower.Planes
public import Mathlib.Algebra.Ring.Rat
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Hyperplanes with prescribed sums over a part of the space. -/

@[expose] public section

namespace Threshold.Short

open Finset Lower

/-- As many rows as the rank says have independent sums. -/
private lemma read_rows {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℚ) :
    ∃ row : Fin M.rank → I, Function.Injective row ∧
      ∀ θ : Fin M.rank → ℚ, ∃ w : J → ℚ, ∀ j, ∑ i, M (row j) i * w i = θ j := by
  classical
  obtain ⟨s, hs, card, _, hli⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range M.row)
  rw [← M.rank_eq_finrank_span_row] at card
  let e := (Fintype.equivFinOfCardEq (α := s) ((Fintype.card_coe _).trans card)).symm
  choose row h using show ∀ j, ∃ i, M.row i = (e j).val from fun j => hs (e j).property
  have li : LinearIndependent ℚ ((↑) : s → J → ℚ) := hli
  have ni : LinearIndependent ℚ (Matrix.of fun j => (e j).val).row := li.comp e e.injective
  refine ⟨row, fun i j eq => e.injective (Subtype.ext (by rw [← h i, ← h j, eq])), fun θ => ?_⟩
  obtain ⟨w, hw⟩ := ni.mulVec_surjective θ
  refine ⟨w, fun j => (sum_congr rfl fun i _ => ?_).trans (congrFun hw j)⟩
  rw [show M (row j) i = (e j).val i from congrFun (h j) i]
  rfl

variable {ι A X : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype X]
variable {p : ℕ} [Fact p.Prime]

/-- The planes `α r ⬝ x = 1` have independent sums over the whole space. -/
private lemma full_rank {α : A → ι → ZMod p} (inj : Function.Injective α) (ne : ∀ r, α r ≠ 0) :
    (Matrix.of fun r x => if α r ⬝ᵥ x = 1 then (1:ℚ) else 0).rank = Fintype.card A := by
  classical
  set P : Matrix A (ι → ZMod p) ℚ := Matrix.of fun r x => if α r ⬝ᵥ x = 1 then 1 else 0
  have surj : Function.Surjective P.mulVec := fun θ => by
    let n (r : A) : ℚ := (#{x : ι → ZMod p | α r ⬝ᵥ x = 1} : ℚ)
    have n0 (r : A) : n r ≠ 0 := fun z => by
      have h := card_plane (ne r)
      rw [Nat.cast_eq_zero.mp z, mul_zero] at h
      exact (pow_pos (Fact.out : p.Prime).pos _).ne h
    refine ⟨fun x => ∑ r, θ r / n r * plane (α r) x, funext fun r₀ => ?_⟩
    have pl (r : A) : ∑ x with α r₀ ⬝ᵥ x = 1, (plane (α r) x : ℚ) = if r = r₀ then n r₀ else 0 := by
      have := congrArg (Int.cast : ℤ → ℚ) (plane_sum (ne r) (ne r₀))
      rw [Int.cast_sum] at this
      rw [this]
      by_cases h : r = r₀
      · rw [ite_eq_left (by rw [h]), ite_eq_left h, Int.cast_natCast]
      · rw [ite_eq_right fun k => h (inj k), ite_eq_right h, Int.cast_zero]
    calc ∑ x, (if α r₀ ⬝ᵥ x = 1 then (1:ℚ) else 0) * ∑ r, θ r / n r * plane (α r) x
        = ∑ x with α r₀ ⬝ᵥ x = 1, ∑ r, θ r / n r * plane (α r) x := by
          rw [sum_filter]
          exact sum_congr rfl fun x _ => by split <;> simp
      _ = ∑ r, θ r / n r * ∑ x with α r₀ ⬝ᵥ x = 1, (plane (α r) x : ℚ) := by
          rw [sum_comm]
          exact sum_congr rfl fun r _ => (mul_sum _ _ _).symm
      _ = θ r₀ := by
          rw [sum_eq_single_of_mem r₀ (mem_univ _) fun r _ h => by
            rw [pl, ite_eq_right h, mul_zero], pl, ite_eq_left rfl, div_mul_cancel₀ _ (n0 r₀)]
  have top : LinearMap.range P.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr surj
  rw [Matrix.rank, top, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- Among the planes parallel to those with the normal vectors `α` there are proportionally many
with independent sums over the given points. -/
theorem exists_planes {α : A → ι → ZMod p} (inj : Function.Injective α) (ne : ∀ r, α r ≠ 0)
    {pt : X → ι → ZMod p} (hpt : Function.Injective pt) :
    ∃ (u : ι → ZMod p) (k : ℕ) (row : Fin k → A), Function.Injective row ∧
      Fintype.card A * Fintype.card X ≤ p ^ Fintype.card ι * k ∧
      ∀ θ : Fin k → ℚ, ∃ w : X → ℚ, ∀ j, ∑ x with α (row j) ⬝ᵥ (pt x + u) = 1, w x = θ j := by
  classical
  set P : Matrix A (ι → ZMod p) ℚ := Matrix.of fun r x => if α r ⬝ᵥ x = 1 then 1 else 0
  obtain ⟨s, hs, card, _, hli⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range P.col)
  rw [← P.rank_eq_finrank_span_cols, full_rank inj ne] at card
  choose g hg using show ∀ j : s, ∃ x, P.col x = j.val from fun j => hs j.property
  have gi : Function.Injective g := fun i j h => Subtype.ext (by rw [← hg i, ← hg j, h])
  -- some translate of the points contains many of the columns
  let Q (u : ι → ZMod p) : Finset X := {x | ∃ j, pt x + u = g j}
  obtain ⟨u, _, best⟩ := exists_max_image univ (fun u => #(Q u)) univ_nonempty
  have big : Fintype.card A * Fintype.card X ≤ p ^ Fintype.card ι * #(Q u) := by
    have each (x : X) : #{u | ∃ j, pt x + u = g j} = Fintype.card A := by
      rw [← card, ← Fintype.card_coe s, ← card_univ, ← card_image_of_injective univ gi]
      refine card_nbij' (fun u => pt x + u) (fun v => v - pt x) ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨j, hj⟩ := (mem_filter.mp hu).2
        exact mem_image.mpr ⟨j, mem_univ _, hj.symm⟩
      · intro v hv
        obtain ⟨j, _, hj⟩ := mem_image.mp hv
        exact mem_filter.mpr ⟨mem_univ _, j, by rw [hj, add_sub_cancel]⟩
      · intro u _; simp
      · intro v _; simp
    calc _ = ∑ x : X, #{u | ∃ j, pt x + u = g j} := by
          rw [sum_congr rfl fun x _ => each x, sum_const, card_univ, smul_eq_mul, mul_comm]
      _ = ∑ u, #(Q u) := by simp only [Q, card_filter]; exact sum_comm
      _ ≤ ∑ _u : ι → ZMod p, #(Q u) := sum_le_sum best
      _ = _ := by simp [ZMod.card]
  let N : Matrix A X ℚ := Matrix.of fun r x => P r (pt x + u)
  choose a ha using show ∀ i : Q u, ∃ j, pt i.val + u = g j from fun i => (mem_filter.mp i.2).2
  have ai : Function.Injective a := fun i j e =>
    Subtype.ext (hpt (add_right_cancel (by rw [ha, ha, e])))
  have li : LinearIndependent ℚ ((↑) : s → A → ℚ) := hli
  have eq : N.col ∘ ((↑) : Q u → X) = ((↑) : s → A → ℚ) ∘ a := by
    funext i
    change P.col (pt i.val + u) = _
    rw [ha, hg]
    rfl
  have lin := li.comp a ai
  rw [← eq, linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe] at lin
  have low : #(Q u) ≤ N.rank := by
    rw [lin, N.rank_eq_finrank_span_cols]
    exact Set.finrank_mono (Set.range_comp_subset_range _ _)
  obtain ⟨row, hrow, solve⟩ := read_rows N
  refine ⟨u, N.rank, row, hrow, big.trans (Nat.mul_le_mul_left _ low), fun θ => ?_⟩
  obtain ⟨w, hw⟩ := solve θ
  refine ⟨w, fun j => Eq.trans ?_ (hw j)⟩
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  change _ = (if α (row j) ⬝ᵥ (pt x + u) = 1 then (1:ℚ) else 0) * w x
  split <;> simp

end Threshold.Short
