module

public import Threshold.Upper.Cuts
public import Threshold.Upper.Residue
public import Threshold.Upper.Scales

/-! A common finite description works for all binary old states. -/

@[expose] public section

namespace Threshold

open Finset Module

/-- Upper bound for the number of static descriptions. The prefix
coordinates may be duplicated to keep their masks separate. -/
def headerCount (d k : ℕ) : ℕ :=
  (2 ^ k * (2 ^ k * (3 * k * 2 + 1)) + 1) ^ (k + 3 * k) *
    alphabet (d + k + 1) (ratio k) ^ ((d + k + 1) * (3 * k))

/-- The subset-sum test as a linear form on the weights. -/
noncomputable def scoreForm {n : ℕ} (x : Fin n → Bool) : Module.Dual ℝ (Fin n → ℝ) where
  toFun w := score w x
  map_add' u v := by
    simp only [score, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by split <;> simp)
  map_smul' r u := by
    simp only [score, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl (fun i _ => by split <;> simp)

private abbrev Point (k : ℕ) := (Fin k → ℝ) × (Fin (3*k) → ℝ)
private abbrev Test (k : ℕ) :=
  (Fin k → Bool) × (Fin k → Bool) × Option (Fin (3*k) × Bool)

private noncomputable def compareBands (k : ℕ) (q : Test k) : Module.Dual ℝ (Point k) :=
  let gap := (scoreForm q.2.1 - scoreForm q.1).comp (LinearMap.fst ℝ _ (Fin (3*k) → ℝ))
  let radius (j : Fin (3*k)) : Module.Dual ℝ (Point k) :=
    (LinearMap.proj j).comp (LinearMap.snd ℝ _ _)
  match q.2.2 with
  | none => gap
  | some (l, false) => gap - radius l
  | some (l, true) => (ratio k : ℝ) • radius l - gap

private lemma aligned_signs {k : ℕ} {p q : Fin k → ℝ} {σ τ : Fin (3*k) → ℝ}
    (h : signs (compareBands k) (p, σ) = signs (compareBands k) (q, τ)) :
    Aligned (ratio k : ℝ) (score p) (score q) σ τ := by
  have signs_eq (z : Test k) := (mem_signs (compareBands k) (p, σ) z).symm.trans
    ((Finset.ext_iff.mp h z).trans (mem_signs (compareBands k) (q, τ) z))
  constructor
  · intro x y
    have e := signs_eq (x, y, none)
    change 0 ≤ score p y - score p x ↔ 0 ≤ score q y - score q x at e
    simpa only [sub_nonneg] using e
  · intro x y l
    have le := signs_eq (x, y, some (l, false))
    have ge := signs_eq (x, y, some (l, true))
    change 0 ≤ score p y - score p x - σ l ↔ 0 ≤ score q y - score q x - τ l at le
    change 0 ≤ (ratio k : ℝ) * σ l - (score p y - score p x) ↔
      0 ≤ (ratio k : ℝ) * τ l - (score q y - score q x) at ge
    simp only [sub_nonneg] at le ge
    exact and_congr le ge

private abbrev Coord (d k : ℕ) := Option (Fin d ⊕ Fin k)

private def coefficients {d k : ℕ} (v : Fin d → Bool) (y u : Fin k → Bool) :
    Coord d k → ℤ
  | none => -2
  | some (.inl i) => if v i then 2 else 0
  | some (.inr j) => (if y j then 1 else 0) + (if u j then 1 else 0)

private lemma coeff_bound {d k : ℕ} (v : Fin d → Bool) (y u : Fin k → Bool)
    (i : Coord d k) : |(coefficients v y u i : ℝ)| ≤ 4 := by
  rcases i with _ | (i | j)
  · norm_num [coefficients]
  · cases h : v i <;> norm_num [coefficients, h]
  · cases h : y j <;> cases e : u j <;> norm_num [coefficients, h, e]

private noncomputable def coords {d k : ℕ} (w : Fin d → ℝ) (p : Fin k → ℝ) (t : ℝ) :
    Coord d k → ℝ
  | none => 1 / t
  | some (.inl i) => w i / t
  | some (.inr j) => p j / t

private lemma eval_coeff {d k : ℕ} (v : Fin d → Bool) (y u : Fin k → Bool)
    (w : Fin d → ℝ) (p : Fin k → ℝ) (t : ℝ) :
    (score p y + score p u - 2 * (1 - score w v)) / t =
      ∑ i, (coefficients v y u i : ℝ) * coords w p t i := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  have hw : ∑ i, (coefficients v y u (some (.inl i)) : ℝ) * coords w p t (some (.inl i)) =
      2 * score w v / t := by
    simp only [score, div_eq_mul_inv, mul_sum, sum_mul]
    refine sum_congr rfl ?_
    intro i _
    cases h : v i <;> simp [coefficients, coords, h, div_eq_mul_inv]
    ring
  have hp : ∑ i, (coefficients v y u (some (.inr i)) : ℝ) * coords w p t (some (.inr i)) =
      (score p y + score p u) / t := by
    simp only [score, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl ?_
    intro i _
    cases h : y i <;> cases e : u i <;> simp [coefficients, coords, h, e, div_eq_mul_inv]
    ring
  rw [hw, hp]
  simp only [coefficients, coords, Int.cast_neg, Int.cast_ofNat]
  ring

/-- Every finite family admits short codes independent of the old state.
In a fixed code class, at most 6k+2 tables are possible for any old state. -/
theorem header_exists {I : Type} [Fintype I] {d k : ℕ} (hk : 0 < k)
    (w : I → Fin d → ℝ) (p : I → Fin k → ℝ) :
    ∃ code : I → Fin (headerCount d k), ∀ s : Finset I,
      (∀ i ∈ s, ∀ j ∈ s, code i = code j) → ∀ v : Fin d → Bool,
      (s.image fun i => table (score (p i)) (1 - score (w i) v)).card ≤ 6 * k + 2 := by
  classical
  choose σ hc using fun i => scales_exist hk (p i)
  let D := d + k + 1
  have hp : 0 < D := by unfold D; omega
  let band (i : I) := signs (compareBands k) (p i, σ i)
  let Rec := Fin (3*k) → Coord d k → Fin (alphabet D (ratio k))
  let digits (i : I) : Rec := fun l j =>
    digit D (ratio k) hp (coords (w i) (p i) (σ i l) j)
  let B := univ.image band
  have bound : B.card ≤ (2 ^ k * (2 ^ k * (3 * k * 2 + 1)) + 1) ^ (k + 3*k) := by
    have h := signs_bound (compareBands k) (fun i => (p i, σ i)) univ
    simpa only [Point, Test, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option, finrank_prod, finrank_pi] using h
  have count : Fintype.card (B × Rec) ≤ Fintype.card (Fin (headerCount d k)) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    unfold headerCount
    refine Nat.mul_le_mul bound ?_
    simp only [Rec, Coord, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      Fintype.card_sum, D, pow_mul]
    exact le_rfl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le count
  let pair (i : I) : B × Rec := (⟨band i, mem_image_of_mem band (mem_univ _)⟩, digits i)
  refine ⟨fun i => e (pair i), ?_⟩
  intro s he v
  have eq (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) :
      band i = band j ∧ digits i = digits j := by
    have eq' := e.injective (he i hi j hj)
    exact ⟨congrArg (fun t : B × Rec => t.1.val) eq', congrArg Prod.snd eq'⟩
  have hr : (1 : ℝ) ≤ ratio k := by
    exact_mod_cast (show 1 ≤ ratio k by unfold ratio height; exact Nat.one_le_pow _ _ (by omega))
  refine (tables_bound s (ratio k : ℝ) hr (fun i => score (p i)) σ
    (fun i => 1 - score (w i) v) hc (fun i hi j hj => aligned_signs (eq i hi j hj).1)
    ?_).trans_eq (by rw [Fintype.card_fin]; ring)
  intro i hi j hj l y u z lo high
  have hd : Fintype.card (Coord d k) = D := by simp [Coord, D]
  refine residue_separates D (ratio k) hp hd
    (coords (w i) (p i) (σ i l)) (coords (w j) (p j) (σ j l))
    (coefficients v y u) (coeff_bound v y u) ?_ z ?_ lo high
  · exact fun a => congrFun (congrFun (eq i hi j hj).2 l) a
  · unfold z
    rw [eval_coeff, eval_coeff, ← sum_sub_distrib]
    exact sum_congr rfl (fun a _ => (mul_sub _ _ _).symm)

lemma extra_bit {x e : ℕ} (h : x ≤ 2^e) : x + 1 ≤ 2^(e+1) := by
  have : 0 < 2^e := by positivity
  rw [pow_succ]
  omega

private lemma gap_tests {k : ℕ} (hk : 0 < k) :
    2 ^ k * (2 ^ k * (3 * k * 2 + 1)) + 1 ≤ 2 ^ (7*k) := by
  have h : 3 * k * 2 + 1 ≤ 2 ^ 3 * 2 ^ k := by
    have : k < 2^k := Nat.lt_two_pow_self
    omega
  have h' := Nat.mul_le_mul_left (2^k) (Nat.mul_le_mul_left (2^k) h)
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at h'
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k + (k + (3 + k)) + 1 ≤ 7 * k by omega))
  exact extra_bit h'

private lemma coordinate_bits {d k r : ℕ} (hkd : k ≤ d) (hr : 0 < r)
    (hdr : d ≤ 2^r) : alphabet (d+k+1) (ratio k) ≤ 2 ^ (31 * r) := by
  have hp : 0 < 2^r := by positivity
  have hD : d+k+1 ≤ 2^2 * 2^r := by omega
  have h1 : height k ≤ 2^4 * 2^r := by unfold height; omega
  have h2 := Nat.pow_le_pow_left h1 2
  rw [← Nat.pow_add, ← Nat.pow_mul] at h2
  have h3 : ratio k + 1 ≤ 2^((4+r)*2+1) := by
    rw [pow_succ]
    unfold ratio
    have : 0 < 2^((4+r)*2) := by positivity
    omega
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2^3) hD) h3)
    (Nat.mul_le_mul_left (2^3) h3)
  simp only [← Nat.pow_add] at h4
  exact h4.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma header_bits {d k r : ℕ} (hd : 0 < d) (hk : 0 < k) (hkd : k ≤ d)
    (hr : 0 < r) (hdr : d ≤ 2 ^ r) :
    headerCount d k ≤ 2 ^ (512*d*k*r) := by
  refine (Nat.mul_le_mul
    (Nat.pow_le_pow_left (gap_tests hk) (k+3*k))
    (Nat.pow_le_pow_left (coordinate_bits hkd hr hdr) ((d+k+1)*(3*k)))).trans ?_
  simp only [← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a := Nat.mul_le_mul_right k hkd
  have b := Nat.mul_le_mul_right (d*k) hr
  have c := Nat.mul_le_mul_right (k*r) hd
  have e := Nat.mul_le_mul_right (k*r) hkd
  nlinarith

end Threshold
