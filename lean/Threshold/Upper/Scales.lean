module

public import Threshold.Upper.Cuts
public import Mathlib.Tactic.FieldSimp

/-! A linear number of gap scales suffices for all mask comparisons. -/

@[expose] public section

namespace Threshold

open Finset

/-- A separation factor for k-dimensional masks. -/
def height (k : ℕ) : ℕ := 8 * (k + 1)

/-- The band width factor after converting separated gaps to a cover. -/
def ratio (k : ℕ) : ℕ := (height k)^2

private def spaced (h : ℕ) (s : Finset ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → (h : ℝ) * x < y

private lemma geom_bound {h : ℕ} {s : Finset ℝ}
    (pos : ∀ x ∈ s, 0 < x) (sep : spaced h s)
    (t : Finset s) (B : ℝ) (hp : 0 < B)
    (hu : ∀ i ∈ t, (h : ℝ) * i.val < B) :
    ∑ i ∈ t, ((h : ℝ) - 1) * i.val < B := by
  classical
  induction t using Finset.strongInductionOn generalizing B with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨j, hj, maxj⟩ := exists_max_image t Subtype.val ht
      have sub : ∀ i ∈ t.erase j, (h : ℝ) * i.val < j.val := by
        intro i hi
        obtain ⟨ne, hi⟩ := mem_erase.mp hi
        exact sep _ i.property _ j.property (lt_of_le_of_ne (maxj i hi) (mt Subtype.ext ne))
      have small := ih _ (erase_ssubset hj) _ (pos _ j.property) sub
      rw [← sum_erase_add _ _ hj]
      linarith [hu j hj]
    · rw [not_nonempty_iff_eq_empty.mp ht, sum_empty]
      exact hp

private lemma spaced_injective {h : ℕ} {s : Finset ℝ}
    (pos : ∀ x ∈ s, 0 < x) (sep : spaced h s) :
    Function.Injective (fun a : s → Fin h => ∑ i, ((a i).val : ℝ) * i.val) := by
  classical
  intro a b eq
  by_contra ne
  let t := univ.filter fun i => a i ≠ b i
  have ht : t.Nonempty := by
    obtain ⟨i, he⟩ := Function.ne_iff.mp ne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  obtain ⟨j, hj, hmax⟩ := exists_max_image t Subtype.val ht
  have p := pos _ j.property
  have sub : ∀ i ∈ t.erase j, (h : ℝ) * i.val < j.val := by
    intro i hi
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    exact sep _ i.property _ j.property (lt_of_le_of_ne (hmax i hi) (mt Subtype.ext hne))
  have small := geom_bound pos sep (t.erase j) _ p sub
  have bound (u : s → Fin h) :
      0 ≤ ∑ i ∈ t.erase j, ((u i).val : ℝ) * i.val ∧
      ∑ i ∈ t.erase j, ((u i).val : ℝ) * i.val < j.val := by
    constructor
    · exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pos _ i.property).le
    · refine lt_of_le_of_lt (sum_le_sum ?_) small
      intro i _
      apply mul_le_mul_of_nonneg_right _ (pos _ i.property).le
      have hv : ((u i).val : ℝ) + 1 ≤ h := by exact_mod_cast (u i).isLt
      linarith
  have same : ∑ i ∈ t, ((a i).val : ℝ) * i.val = ∑ i ∈ t, ((b i).val : ℝ) * i.val := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    change ∑ i, ((a i).val : ℝ) * i.val = ∑ i, ((b i).val : ℝ) * i.val at eq
    rw [← sub_eq_zero, ← sum_sub_distrib] at eq
    unfold t
    rw [sum_filter]
    refine Eq.trans (sum_congr rfl ?_) eq
    intro i _
    by_cases hi : a i = b i <;> simp [hi]
  rw [← sum_erase_add _ _ hj, ← sum_erase_add _ _ hj] at same
  have lower (u v : Fin h) (lt : u < v) :
      (u.val : ℝ) * j.val + j.val ≤ (v.val : ℝ) * j.val := by
    have hb : (u.val : ℝ) + 1 ≤ v.val := by exact_mod_cast lt
    simpa [add_mul] using mul_le_mul_of_nonneg_right hb p.le
  rcases lt_or_gt_of_ne (mem_filter.mp hj).2 with l | g
  · linarith [(bound a).2, (bound b).1, lower _ _ l]
  · linarith [(bound b).2, (bound a).1, lower _ _ g]

private lemma spaced_size {k : ℕ} (hk : 0 < k) (w : Fin k → ℝ)
    (s : Finset ℝ) (pos : ∀ x ∈ s, 0 < x) (sep : spaced (height k) s)
    (realize : ∀ r ∈ s, ∃ x y, r = score w y - score w x) :
    s.card ≤ 3 * k := by
  classical
  by_contra! h
  obtain ⟨t, sub, size⟩ := exists_subset_card_eq h.le
  let H := height k
  have unique := spaced_injective (s := t) (h := H) (fun x hx => pos _ (sub hx))
    (fun _ hx _ hy hlt => sep _ (sub hx) _ (sub hy) hlt)
  choose x y xy using fun i : t => realize i.val (sub i.property)
  let u (a : t → Fin H) (i : t) (j : Fin k) :=
    (if y i j then (a i).val else 0) + (if x i j then H - (a i).val else 0)
  have ub (a : t → Fin H) (i : t) (j : Fin k) : u a i j ≤ H := by
    have := (a i).isLt
    unfold u
    split_ifs <;> omega
  let pack (a : t → Fin H) (j : Fin k) : Fin (3 * k * H + 1) :=
    ⟨∑ i, u a i j, Nat.lt_succ_of_le (by
      have b := sum_le_sum (s := univ) (fun i _ => ub a i j)
      simpa [size] using b)⟩
  have identity (a : t → Fin H) :
      ∑ j, ((pack a j).val : ℝ) * w j =
        ∑ i, ((a i).val : ℝ) * i.val + ∑ i, (H : ℝ) * score w (x i) := by
    unfold pack
    simp only [Nat.cast_sum, sum_mul]
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [xy i]
    unfold score
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold u
    have bound := (a i).isLt.le
    split_ifs <;> push_cast [Nat.cast_sub bound] <;> ring
  have inj : Function.Injective pack := by
    intro a b eq
    have same := identity a
    rw [eq, identity b] at same
    exact unique (add_right_cancel same.symm)
  have count := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, size] at count
  rw [pow_mul] at count
  have clash : 3 * k * H + 1 < H ^ 3 := by
    unfold H height
    have h3 : 0 ≤ k^3 := by positivity
    nlinarith
  exact (Nat.pow_lt_pow_left clash hk.ne').not_ge count

/-- Every positive difference of two binary subset sums belongs to at
least one of 3k bands, each of multiplicative width at most (8(k+1))². -/
theorem scales_exist {k : ℕ} (hk : 0 < k) (w : Fin k → ℝ) :
    ∃ σ : Fin (3 * k) → ℝ, Covers (ratio k : ℝ) (score w) σ := by
  classical
  let H := height k
  have pp : 0 < (H : ℝ) := by unfold H height; positivity
  have one : (1 : ℝ) ≤ H := by
    exact_mod_cast (show 1 ≤ H by unfold H height; omega)
  let gaps := (univ.image fun z : (Fin k → Bool) × (Fin k → Bool) =>
    score w z.2 - score w z.1).filter fun r => 0 < r
  let good := gaps.powerset.filter (spaced H)
  have empty : ∅ ∈ good := by simp [good, spaced]
  obtain ⟨s, hs, hm⟩ := exists_max_image good Finset.card ⟨∅, empty⟩
  obtain ⟨sub, sep⟩ := mem_filter.mp hs
  have sub' := mem_powerset.mp sub
  have pos : ∀ x ∈ s, 0 < x := fun x hx => (mem_filter.mp (sub' hx)).2
  have realize : ∀ r ∈ s, ∃ x y, r = score w y - score w x := by
    intro r hr
    obtain ⟨⟨x, y⟩, _, eq⟩ := mem_image.mp (mem_filter.mp (sub' hr)).1
    exact ⟨x, y, eq.symm⟩
  have size := spaced_size hk w s pos sep realize
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := s) (β := Fin (3*k)) (by simpa)
  let val (i : s) := i.val / H
  let σ := Function.extend e val (fun _ => (1 : ℝ))
  refine ⟨σ, ?_, ?_⟩
  · intro l
    by_cases h : ∃ i, e i = l
    · obtain ⟨i, rfl⟩ := h
      rw [show σ (e i) = _ from e.injective.extend_apply val (fun _ => 1) i]
      exact div_pos (pos _ i.property) pp
    · simp [σ, h]
  intro x y hxy
  let r := score w y - score w x
  have rp : 0 < r := sub_pos.mpr hxy
  have hr : r ∈ gaps := mem_filter.mpr ⟨mem_image.mpr ⟨(x, y), mem_univ _, rfl⟩, rp⟩
  have near : ∃ i ∈ s, i ≤ (H : ℝ) * r ∧ r ≤ (H : ℝ) * i := by
    by_contra! hn
    have insert_ok : insert r s ∈ good := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hr sub'), ?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · exact (lt_irrefl _ hab).elim
      · by_contra! fail
        have less := hn _ hb fail
        nlinarith [pos _ hb]
      · exact hn a ha (by nlinarith [pos _ ha])
      · exact sep _ ha _ hb hab
    have e' := eq_of_subset_of_card_le (subset_insert r s) (hm _ insert_ok)
    have rs : r ∈ s := e'.symm ▸ mem_insert_self r s
    have less := hn _ rs (by nlinarith)
    nlinarith
  obtain ⟨i, hi, hi₁, hi₂⟩ := near
  refine ⟨e ⟨i, hi⟩, ?_⟩
  unfold σ
  rw [e.injective.extend_apply]
  change i / (H : ℝ) ≤ r ∧ r ≤ (↑(H^2) : ℝ) * (i / H)
  push_cast
  refine ⟨(div_le_iff₀' pp).mpr hi₁, ?_⟩
  convert hi₂ using 1
  field_simp

end Threshold
