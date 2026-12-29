module

public import Threshold.Lower.Layout
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The number of points for a prime `p`. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

variable {p : ℕ} [Fact p.Prime]

private lemma card_slots {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (co : K ≃+ (Fin 3 → ZMod p)) : Fintype.card (Slots p K) =
      (p * ((p-1)/2 * (p-1))) * ((p^3 - 1) * (p * ((p+1)/2 * p))) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin, Fintype.card_units, card_field co]

private lemma card_rows : Fintype.card (Rows p) = (p-1) * ((p+1)/2 * p^10) := by
  have : Fintype.card Rest = 10 := by decide
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card_units, Fintype.card_fun, ZMod.card, this]

/-- A family of at least a constant times `p^18 J g` rows with `J M` digits of `B` bits. -/
theorem points {B J g M : ℕ} (hB : 1 ≤ B) (hJ : 1 ≤ J) (hg : 1 ≤ g) (hq : 2^B ≤ p)
    (hM : M ≤ (p * ((p-1)/2 * (p-1))) * ((p^3 - 1) * (p * ((p+1)/2 * p)))) {d T b : ℕ} (hd : 0 < d)
    (fit : ((g+1) * (2^19 * J * p^18) + 1) * 4^22 ≤ d)
    (long : (((J-1) * g + 1) * (2^19 * J * p^18) + 1) * 4^22 ≤ T)
    (size : 2^42 * J^2 * p^59 * 2^(B*(J*M)) ≤ 2^b) :
    StableRead hd T (b+3) ((p-1) * ((p+1)/2 * p^10) * (8*p^6 * (J * g)) * (J * M * B)) := by
  classical
  let K := GaloisField p 3
  let _ : Fintype K := Fintype.ofFinite K
  let co : K ≃+ (Fin 3 → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) K (GaloisField.finrank p (by norm_num))).equivFun.toAddEquiv
  have hS : M ≤ #(univ.image (order (p := p) co)) := by
    rw [card_image_of_injective _ (order_inj co), card_univ, card_slots co]
    exact hM
  let e := (univ.image (order (p := p) co)).orderEmbOfCardLe hS
  have he (j : Fin M) : ∃ s : Slots p K, order co s = e j := by
    obtain ⟨s, _, hs⟩ := mem_image.mp (orderEmbOfCardLe_mem _ hS j)
    exact ⟨s, hs⟩
  choose slot hs using he
  have ord : StrictMono fun j => order co (slot j) := fun i j l => by
    dsimp only
    rw [hs, hs]
    exact e.strictMono l
  obtain ⟨ξ⟩ : Nonempty (Fin (2^B) ↪ K) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, card_field co]
    exact hq.trans (Nat.le_self_pow (by norm_num) p))
  choose V hV using exists_offsets co ξ slot ord hq
  have := Plan.shatter normal_inj normal_ne hB hJ hg (layout co ξ slot ord) V hV hd fit long size
  have card : Fintype.card (Rows p × Shift p J g × (Fin J × Fin M) × Fin B) =
      (p-1) * ((p+1)/2 * p^10) * (8*p^6 * (J * g)) * (J * M * B) := by
    rw [Fintype.card_prod (Rows p), card_rows]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rwa [card] at this

end Threshold.Lower
