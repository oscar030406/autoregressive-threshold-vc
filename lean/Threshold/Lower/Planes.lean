module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Three identities in which all wrong weights cancel: planes, cells and replays. -/

@[expose] public section

namespace Threshold.Lower

open Finset

section planes

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One on the plane `a ⬝ x = 1`, minus one on the parallel plane through zero. -/
def plane (a x : ι → ZMod p) : ℤ := (if a ⬝ᵥ x = 1 then 1 else 0) - if a ⬝ᵥ x = 0 then 1 else 0

private lemma exists_dot_one {a : ι → ZMod p} (ha : a ≠ 0) : ∃ w, a ⬝ᵥ w = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  exact ⟨Pi.single i (a i)⁻¹, by simpa using mul_inv_cancel₀ hi⟩

/-- A plane contains one point in `p`. -/
lemma card_plane {a : ι → ZMod p} (ha : a ≠ 0) :
    p * #{x : ι → ZMod p | a ⬝ᵥ x = 1} = p ^ Fintype.card ι := by
  obtain ⟨w, hw⟩ := exists_dot_one ha
  have fiber (t : ZMod p) : #{x : ι → ZMod p | a ⬝ᵥ x = t} = #{x : ι → ZMod p | a ⬝ᵥ x = 1} := by
    refine card_bij' (fun x _ => x + (1-t) • w) (fun x _ => x - (1-t) • w) ?_ ?_ ?_ ?_
    · intro x hx; simp_all [dotProduct_add]
    · intro x hx; simp_all [dotProduct_sub]
    · intro x _; simp
    · intro x _; simp
  have total := card_eq_sum_card_fiberwise (f := fun x : ι → ZMod p => a ⬝ᵥ x)
    (s := univ) (t := univ) (fun _ _ => mem_univ _)
  simp only [fiber, sum_const, card_univ, ZMod.card, smul_eq_mul, Fintype.card_fun] at total
  exact total.symm

/-- The planes that do not belong to `b` cancel on the plane of `b`. -/
theorem plane_sum {a b : ι → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ x with b ⬝ᵥ x = 1, plane a x = if a = b then (#{x : ι → ZMod p | b ⬝ᵥ x = 1} : ℤ) else 0 := by
  split
  next h =>
    subst h
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_congr rfl fun x hx => by simp [plane, (mem_filter.mp hx).2]
  next h =>
    by_cases par : ∃ w, b ⬝ᵥ w = 0 ∧ a ⬝ᵥ w = 1
    · obtain ⟨w, w0, w1⟩ := par
      simp only [plane, sum_sub_distrib, sub_eq_zero]
      refine sum_bij' (fun x _ => x - w) (fun x _ => x + w) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp_all [dotProduct_sub]
      · intro x hx; simp_all [dotProduct_add]
      · intro x _; simp
      · intro x _; simp
      · intro x _; simp [dotProduct_sub, w1, sub_eq_zero]
    · push Not at par
      obtain ⟨v, hv⟩ := exists_dot_one hb
      have mult (x : ι → ZMod p) : a ⬝ᵥ x = (a ⬝ᵥ v) * (b ⬝ᵥ x) := by
        by_contra ne
        let c := a ⬝ᵥ x - (a ⬝ᵥ v) * (b ⬝ᵥ x)
        have hc : c ≠ 0 := sub_ne_zero.mpr ne
        refine par (c⁻¹ • (x - (b ⬝ᵥ x) • v)) ?_ ?_
        · simp [dotProduct_sub, hv]
        · rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            mul_comm (b ⬝ᵥ x)]
          exact inv_mul_cancel₀ hc
      have t0 : a ⬝ᵥ v ≠ 0 := fun z => by
        obtain ⟨w, hw⟩ := exists_dot_one ha
        rw [mult w, z, zero_mul] at hw
        exact zero_ne_one hw
      have t1 : a ⬝ᵥ v ≠ 1 := fun z => h <| by
        ext i
        have := mult (Pi.single i 1)
        simpa [z] using this
      refine sum_eq_zero fun x hx => ?_
      have hx := (mem_filter.mp hx).2
      simp [plane, mult x, hx, t0, t1]

end planes

section cells

variable {K : Type} [Field K] [DecidableEq K]

/-- A cell is a point or a line `Y = x X + y` of the plane. -/
abbrev Cell (K : Type) := (K × K) ⊕ (K × K)

/-- The weight of a cell for the line `l`. -/
def cellWeight (l : K × K) : Cell K → ℤ
  | .inl z => if z.2 = l.1 * z.1 + l.2 then 1 else 0
  | .inr m => if m = l then -1 else 0

/-- The point of the line `l` over `ξ` and the other lines through this point. -/
def InStar (l : K × K) (ξ : K) : Cell K → Prop
  | .inl z => z = (ξ, l.1 * ξ + l.2)
  | .inr m => m ≠ l ∧ m.1 * ξ + m.2 = l.1 * ξ + l.2

instance (l : K × K) (ξ : K) : DecidablePred (InStar l ξ) := fun z => by
  cases z <;> unfold InStar <;> infer_instance

/-- The star of a point on the line `l` has weight one for `l` and zero for all other lines. -/
theorem star_sum [Fintype K] (l m : K × K) (ξ : K) :
    ∑ z with InStar l ξ z, cellWeight m z = if m = l then 1 else 0 := by
  rw [sum_filter, Fintype.sum_sum_type]
  have pts : ∑ z : K × K, (if InStar l ξ (.inl z) then cellWeight m (.inl z) else 0) =
      if l.1 * ξ + l.2 = m.1 * ξ + m.2 then 1 else 0 := by
    simp [InStar, cellWeight]
  have lns : ∑ n : K × K, (if InStar l ξ (.inr n) then cellWeight m (.inr n) else 0) =
      if m ≠ l ∧ m.1 * ξ + m.2 = l.1 * ξ + l.2 then -1 else 0 := by
    rw [sum_eq_single_of_mem m (mem_univ _)]
    · simp [InStar, cellWeight]
    · intro n _ ne; simp [cellWeight, ne]
  rw [pts, lns]
  by_cases h : m = l
  · simp [h]
  · by_cases e : m.1 * ξ + m.2 = l.1 * ξ + l.2 <;> simp [h, e, Ne.symm]

/-- Stars of different points on the same line are disjoint. -/
lemma star_disjoint {l : K × K} {ξ η : K} {z : Cell K} (h : InStar l ξ z) (k : InStar l η z) :
    ξ = η := by
  rcases z with z | m
  · simp only [InStar] at h k
    rw [h] at k
    exact congrArg Prod.fst k
  · obtain ⟨ne, e⟩ := h
    obtain ⟨_, f⟩ := k
    by_contra d
    have s : m.1 = l.1 := by
      have : (m.1 - l.1) * (ξ - η) = 0 := by linear_combination e - f
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr d))
    exact ne (Prod.ext s (by rw [s] at e; exact add_left_cancel e))

/-- The points `(x - s, y - c s)` form a line of slope `c`. If it misses zero, then exactly the
weights of `c` survive. -/
theorem replay_sum [Fintype K] {c e x y : K} (h : y ≠ c * x) :
    ∑ s : K, (1 - (Fintype.card K : ℤ) * if y - c * s = e * (x - s) then 1 else 0) =
      if e = c then (Fintype.card K : ℤ) else 0 := by
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
  split
  next i =>
    subst i
    rw [sum_eq_zero fun s _ => ?_]
    · simp
    · rw [ite_eq_right]
      intro k
      exact h (by linear_combination k)
  next i =>
    have d : c - e ≠ 0 := sub_ne_zero.mpr (Ne.symm i)
    rw [sum_eq_single_of_mem ((y - e * x) / (c - e)) (mem_univ _)]
    · rw [ite_eq_left]
      · ring
      · field_simp; ring
    · intro s _ ne
      rw [ite_eq_right]
      intro k
      exact ne (by rw [eq_div_iff d]; linear_combination -k)

end cells

end Threshold.Lower
