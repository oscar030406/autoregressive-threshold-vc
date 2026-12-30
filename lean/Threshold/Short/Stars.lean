module

public import Threshold.Lower.Planes
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-! Sets of cells that add up to a multiple of the number of a line. -/

@[expose] public section

namespace Threshold.Short

open Finset Lower

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The union of the stars of the first `a` points of the line `l`. -/
def InStars (l : F × F) (a : ℕ) (z : Cell F) : Prop :=
  ∃ ξ, (Fintype.equivFin F ξ).val < a ∧ InStar l ξ z

open Classical in
/-- The first `a` stars have the weight `a` for the line `l` and zero for all other lines. -/
theorem stars_sum (l m : F × F) {a : ℕ} (ha : a ≤ Fintype.card F) :
    ∑ z with InStars l a z, cellWeight m z = if m = l then (a:ℤ) else 0 := by
  let S : Finset F := {ξ | (Fintype.equivFin F ξ).val < a}
  have card : #S = a := by
    rw [← card_map (Fintype.equivFin F).toEmbedding, show S.map (Fintype.equivFin F).toEmbedding =
      ({i | i.val < a} : Finset (Fin (Fintype.card F))) by ext i; simp [S], Fin.card_filter_val_lt]
    exact min_eq_right ha
  have split : ({z | InStars l a z} : Finset (Cell F)) =
      S.biUnion fun ξ => ({z | InStar l ξ z} : Finset (Cell F)) := by
    ext z
    rw [mem_filter, mem_biUnion]
    refine (and_iff_right (mem_univ _)).trans (exists_congr fun ξ => ?_)
    rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
  have apart : Set.PairwiseDisjoint (S : Set F) fun ξ => ({z | InStar l ξ z} : Finset (Cell F)) :=
    fun ξ _ η _ ne => disjoint_filter.mpr fun z _ h k => ne (star_disjoint h k)
  rw [split]
  refine (sum_biUnion apart).trans ((sum_congr rfl fun ξ _ => star_sum l m ξ).trans ?_)
  rw [sum_const, card, nsmul_eq_mul, mul_ite, mul_one, mul_zero]

end Threshold.Short
