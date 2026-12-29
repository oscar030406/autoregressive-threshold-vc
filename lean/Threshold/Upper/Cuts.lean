module

public import Threshold.Upper.Counting

/-! A gap scale and a side of its midpoint identify an entire comparison table. -/

@[expose] public section

namespace Threshold

open Finset

variable {X L I : Type}

/-- A multiplicative cover of every strictly positive difference. -/
def Covers (C : ℝ) (f : X → ℝ) (σ : L → ℝ) : Prop :=
  (∀ l, 0 < σ l) ∧
    ∀ x y, f x < f y → ∃ l, σ l ≤ f y - f x ∧ f y - f x ≤ C * σ l

/-- The weak order and the membership of differences in each band agree. -/
def Aligned (C : ℝ) (f g : X → ℝ) (σ τ : L → ℝ) : Prop :=
  (∀ x y, f x ≤ f y ↔ g x ≤ g y) ∧
    ∀ x y l, (σ l ≤ f y - f x ∧ f y - f x ≤ C * σ l) ↔
      (τ l ≤ g y - g x ∧ g y - g x ≤ C * τ l)

/-- The set of mask values passing a weak threshold comparison. -/
noncomputable def table [Fintype X] (f : X → ℝ) (A : ℝ) : Finset X :=
  univ.filter fun x => A ≤ f x

private def bracket (C : ℝ) (f : X → ℝ) (σ : L → ℝ) (A : ℝ) (j : L) (b : Bool) :=
  ∃ x y, f x < A ∧ A ≤ f y ∧
    (∀ z, f z < A → f z ≤ f x) ∧ (∀ z, A ≤ f z → f y ≤ f z) ∧
    (σ j ≤ f y - f x ∧ f y - f x ≤ C * σ j) ∧
    (b = true ↔ 2 * A ≤ f x + f y)

private def certifies (C : ℝ) (f : X → ℝ) (σ : L → ℝ) (A : ℝ) :
    Option L × Bool → Prop
  | (none, b) => ∀ z, (A ≤ f z ↔ b = true)
  | (some j, b) => bracket C f σ A j b

private lemma has_key [Fintype X] (C : ℝ) (f : X → ℝ) (σ : L → ℝ) (A : ℝ)
    (hc : Covers C f σ) : ∃ key, certifies C f σ A key := by
  classical
  by_cases he : ∃ x, f x < A
  · by_cases hp : ∃ y, A ≤ f y
    · have hx : (univ.filter fun x => f x < A).Nonempty := by
        obtain ⟨x, h⟩ := he
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      have hy : (univ.filter fun y => A ≤ f y).Nonempty := by
        obtain ⟨y, h⟩ := hp
        exact ⟨y, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      obtain ⟨x, hx, hm⟩ := exists_max_image _ f hx
      obtain ⟨y, hy, hn⟩ := exists_min_image _ f hy
      have lx := (mem_filter.mp hx).2
      have ly := (mem_filter.mp hy).2
      obtain ⟨j, hj⟩ := hc.2 x y (lx.trans_le ly)
      refine ⟨(some j, decide (2 * A ≤ f x + f y)), x, y, lx, ly, ?_, ?_, hj, ?_⟩
      · exact fun z hz => hm z (mem_filter.mpr ⟨mem_univ _, hz⟩)
      · exact fun z hz => hn z (mem_filter.mpr ⟨mem_univ _, hz⟩)
      · simp
    · exact ⟨(none, false), fun z => by simp [show ¬ A ≤ f z from fun h => hp ⟨z, h⟩]⟩
  · exact ⟨(none, true), fun z => by simp [show A ≤ f z from le_of_not_gt fun h => he ⟨z, h⟩]⟩

private lemma brackets_nested {C : ℝ} (hC : 1 ≤ C)
    {f g : X → ℝ} {σ τ : L → ℝ} {A B : ℝ} {j : L} {b : Bool}
    (hf : Covers C f σ) (hg : Covers C g τ) (hal : Aligned C f g σ τ)
    (hn : ∀ l y u,
      let z := (f y + f u - 2 * A) / σ l - (g y + g u - 2 * B) / τ l
      1 ≤ (C + 1) * z → z ≤ 4 * C → False)
    (c : bracket C f σ A j b) (c' : bracket C g τ B j b) (z : X) (hz : A ≤ f z) :
    B ≤ g z := by
  by_contra! hb
  obtain ⟨x, y, hx, hy, _, fy, hxy, bit⟩ := c
  obtain ⟨u, v, hu, hv, gu, _, huv, bit'⟩ := c'
  have hyu : f y ≤ f u := (fy z hz).trans ((hal.1 z u).mpr (gu z hb))
  have gyu := (hal.1 y u).mp hyu
  have fuv := (hal.2 u v j).mpr huv
  have gxy := (hal.2 x y j).mp hxy
  have hu' : f u < f v := by linarith [hf.1 j, fuv.1]
  have hx' : g x < g y := by linarith [hg.1 j, gxy.1]
  obtain ⟨l, outer⟩ := hf.2 x v (by linarith)
  have outer' := (hal.2 x v l).mp outer
  have sp := hf.1 l
  have tp := hg.1 l
  let p := (f y + f u - 2 * A) / σ l
  let q := (g y + g u - 2 * B) / τ l
  have pn : 0 ≤ p := div_nonneg (by linarith) sp.le
  have qn : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) tp.le
  apply hn l y u
  · change 1 ≤ (C + 1) * (p - q)
    have cp : 0 ≤ C + 1 := by linarith
    by_cases b0 : b = true
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (show p ≤ p - q by linarith) cp)
      unfold p
      rw [← mul_div_assoc, le_div_iff₀ sp]
      have big := mul_le_mul_of_nonneg_left hxy.1 (show 0 ≤ C by linarith)
      nlinarith [fuv.2, outer.1, bit.mp b0]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (show -q ≤ p - q by linarith) cp)
      unfold q
      rw [← neg_div, ← mul_div_assoc, le_div_iff₀ tp]
      have big := mul_le_mul_of_nonneg_left huv.1 (show 0 ≤ C by linarith)
      have right := not_le.mp (mt bit'.mpr b0)
      nlinarith [gxy.2, outer'.1]
  · have pl : p ≤ 2 * C := (div_le_iff₀ sp).mpr (by linarith [outer.2])
    have ql : -(2 * C) ≤ q := (le_div_iff₀ tp).mpr (by linarith [outer'.2])
    change p - q ≤ 4 * C
    linarith

/-- A family with common gap information and no separated pair of
normalized residuals realizes at most two cuts per level and two constants. -/
theorem tables_bound [Fintype X] [DecidableEq X] [Fintype L] (s : Finset I)
    (C : ℝ) (hC : 1 ≤ C) (f : I → X → ℝ) (σ : I → L → ℝ) (A : I → ℝ)
    (hc : ∀ i, Covers C (f i) (σ i))
    (ha : ∀ i ∈ s, ∀ j ∈ s, Aligned C (f i) (f j) (σ i) (σ j))
    (hn : ∀ i ∈ s, ∀ j ∈ s, ∀ l y u,
      let z := (f i y + f i u - 2 * A i) / σ i l - (f j y + f j u - 2 * A j) / σ j l
      1 ≤ (C + 1) * z → z ≤ 4 * C → False) :
    (s.image fun i => table (f i) (A i)).card ≤ 2 * Fintype.card L + 2 := by
  classical
  choose key good using fun i => has_key C (f i) (σ i) (A i) (hc i)
  refine (image_bound s _ key ?_).trans ((card_le_univ _).trans_eq ?_)
  · intro i hi j hj eq
    have c := good i
    have c' := good j
    rw [← eq] at c'
    revert c c'
    rcases key i with ⟨_ | l, b⟩
    · intro c c'
      ext x
      simp only [table, mem_filter, mem_univ, true_and]
      exact (c x).trans (c' x).symm
    · intro c c'
      ext x
      simp only [table, mem_filter, mem_univ, true_and]
      exact ⟨brackets_nested hC (hc i) (hc j) (ha i hi j hj) (hn i hi j hj) c c' x,
        brackets_nested hC (hc j) (hc i) (ha j hj i hi) (hn j hj i hi) c' c x⟩
  · simp
    ring

end Threshold
