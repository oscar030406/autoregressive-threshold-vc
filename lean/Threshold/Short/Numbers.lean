module

public import Threshold.Lower.Data
public import Threshold.Short.Stars
public import Threshold.Short.Waves
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The numbers of the rows. A comparison for digit `i` of a slot receives the number of its row
with the factor `q^i`. -/

@[expose] public section

namespace Threshold.Short

open Finset Circuit Lower Frame

section places

variable {p : ℕ} [Fact p.Prime] {e J n : ℕ} (W : Waves p e J n)

/-- A position in the layer of a digit, as a point of `F^(12+e)`. -/
def point (a : Pos p × Fin n) : (Fin 4 × Fin 3) ⊕ Fin e → ZMod p := Sum.elim a.1 (W.ω a.2)

lemma point_inj : Function.Injective (point W) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have h1 : a = b := funext fun x => congrFun h (.inl x)
  have h2 : i = j := W.inj (funext fun x => congrFun h (.inr x))
  rw [h1, h2]

/-- The difference of two points, read off from the difference of their frames. -/
def turnOf (v : Frame) : (Fin 4 × Fin 3) ⊕ Fin e → ZMod p :=
  Sum.elim (fun i => res p ((![v.u, v.x, v.y, v.c] : Fin 4 → Fin 3 → ℤ) i.1) i.2) (W.turn v.l)

lemma turnOf_sub (a b : Pos p × Fin n) (s t k m : ℤ) :
    turnOf W (place a.1 s (W.l a.2) k - place b.1 t (W.l b.2) m) = point W a - point W b := by
  funext i
  rcases i with ⟨j, i⟩ | j
  · have h (x y : Fin 3 → ZMod p) : res p (fun i => dig x i - dig y i) i = x i - y i :=
      congrFun (res_sub x y) i
    fin_cases j
    · exact h (fun i => a.1 (0,i)) fun i => b.1 (0,i)
    · exact h (fun i => a.1 (1,i)) fun i => b.1 (1,i)
    · exact h (fun i => a.1 (2,i)) fun i => b.1 (2,i)
    · exact h (fun i => a.1 (3,i)) fun i => b.1 (3,i)
  · exact congrFun (W.turn_sub _ _) j

lemma place_proper (a : Pos p × Fin n) {s : ℤ} (hs : 0 ≤ s ∧ s < 8 * (p:ℤ)^6) (k : ℤ) :
    Proper p J (place a.1 s (W.l a.2) k) :=
  ⟨dig_range _, hs, W.range _, dig_range _, dig_range _, Or.inl rfl, dig_range _⟩

private lemma zero_block : (0:ℤ) ≤ 0 ∧ (0:ℤ) < 8 * (p:ℤ)^6 :=
  ⟨le_rfl, mul_pos (by norm_num) (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 6)⟩

omit [Fact p.Prime] in
private lemma block (s : Fin (8*p^6)) : (0:ℤ) ≤ (s:ℕ) ∧ ((s:ℕ):ℤ) < 8 * (p:ℤ)^6 :=
  ⟨Int.natCast_nonneg _, by exact_mod_cast s.isLt⟩

/-- The indices of the weights: a position with its layer, a block and a cell of a bank. -/
abbrev Tap (p n : ℕ) (C : Type) := (Pos p × Fin n) × Fin (8*p^6) × C

variable {C : Type} [Fintype C]

/-- The lag of a weight. -/
noncomputable def lagAt (t : Tap p n C) : Frame :=
  place t.1.1 (t.2.1 : ℕ) (W.l t.1.2) ((Fintype.equivFin C t.2.2).val + 2)

private lemma lag_proper (t : Tap p n C) : Proper p J (lagAt W t) := place_proper W t.1 (block t.2.1) _

/-- The differences of frames at which a prompt is one: the points differ by a vector on the plane
`α ⬝ x = t`, the block is `s`, and the cell belongs to a set that depends on the layers. -/
def Reads (α : (Fin 4 × Fin 3) ⊕ Fin e → ZMod p) (t : ZMod p) (s : Fin (8*p^6)) (S : ℤ → C → Prop)
    (v : Frame) : Prop :=
  α ⬝ᵥ turnOf W v = t ∧ v.s = -(s:ℕ) ∧ ∃ c, S v.l c ∧ v.k = -((Fintype.equivFin C c).val + 2)

/-- The data channel of a prompt. -/
noncomputable def data (α : (Fin 4 × Fin 3) ⊕ Fin e → ZMod p) (t : ZMod p) (s : Fin (8*p^6))
    (S : ℤ → C → Prop) : ℤ → ℤ :=
  bits (fun v => Small p J v ∧ Reads W α t s S v) fun v => v.time p J

variable {W} {α : (Fin 4 × Fin 3) ⊕ Fin e → ZMod p} {t : ZMod p} {s : Fin (8*p^6)}
  {S : ℤ → C → Prop}

lemma data_binary : Binary (data W α t s S) := bits_binary _ _

/-- The data channel is zero from frame `-1` on. -/
lemma data_early (hJ : 0 < J) {x : ℤ} (h : data W α t s S x = 1) : x < -1 := by
  obtain ⟨v, ⟨sv, _, _, c, _, k⟩, rfl⟩ := bits_one.mp h
  have H := horizon_pos (p := p) hJ
  have shape : v = (⟨v.u, v.s, v.l, v.x, v.y, v.r, v.c, 0⟩ : Frame).shift 0 v.k := by
    simp [Frame.shift]
  have near := abs_lt.mp (Small.time_lt (v := ⟨v.u, v.s, v.l, v.x, v.y, v.r, v.c, 0⟩)
    ⟨sv.u, sv.s, sv.l, sv.x, sv.y, sv.r, sv.c⟩ rfl)
  rw [shape, time_shift, zero_mul, add_zero]
  have : v.k * horizon p J ≤ (-2) * horizon p J := mul_le_mul_of_nonneg_right (by omega) H.le
  linarith

lemma data_at {v : Frame} (sv : Small p J v) :
    data W α t s S (v.time p J) = 1 ↔ Reads W α t s S v := by
  rw [data, bits_one]
  constructor
  · rintro ⟨w, ⟨sw, h⟩, e⟩
    rwa [← time_inj (sw.close sv) e]
  · exact fun h => ⟨v, ⟨sv, h⟩, rfl⟩

private lemma lag_inj : Function.Injective fun t : Tap p n C => (lagAt W t).time p J := by
  rintro ⟨a, s, c⟩ ⟨a', s', c'⟩ h
  have e := time_inj ((lag_proper W _).small.close (lag_proper W _).small) h
  have hs : (((s:ℕ)):ℤ) = (s':ℕ) := congrArg Frame.s e
  have hk : ((Fintype.equivFin C c).val : ℤ) + 2 = (Fintype.equivFin C c').val + 2 :=
    congrArg Frame.k e
  have hp : point W a = point W a' := by
    have h := turnOf_sub W a a' (s:ℕ) (s':ℕ) ((Fintype.equivFin C c).val + 2)
      ((Fintype.equivFin C c').val + 2)
    have z := turnOf_sub W a a (s:ℕ) (s:ℕ) ((Fintype.equivFin C c).val + 2)
      ((Fintype.equivFin C c).val + 2)
    unfold lagAt at e
    dsimp only at e
    rw [← e, z, sub_self] at h
    exact sub_eq_zero.mp h.symm
  have hc : c = c' := (Fintype.equivFin C).injective (Fin.ext (by omega))
  rw [point_inj W hp, Fin.ext (show s.val = s'.val by omega), hc]

private lemma lag_range {N : ℕ} (hJ : 0 < J) (hN : (Fintype.card C + 2) * horizon p J ≤ N)
    (t : Tap p n C) : 1 ≤ (lagAt W t).time p J ∧ (lagAt W t).time p J ≤ N := by
  have H := horizon_pos (p := p) hJ
  obtain ⟨h1, h2⟩ := (place_proper W t.1 (block t.2.1) 0).time_range rfl
  have shape : lagAt W t = (place t.1.1 (t.2.1 : ℕ) (W.l t.1.2) 0).shift 0
      ((Fintype.equivFin C t.2.2).val + 2) := by simp [lagAt, place, Frame.shift]
  have hk := (Fintype.equivFin C t.2.2).isLt
  have := mul_le_mul_of_nonneg_right
    (show ((Fintype.equivFin C t.2.2).val : ℤ) + 3 ≤ Fintype.card C + 2 by omega) H.le
  have : 0 ≤ ((Fintype.equivFin C t.2.2).val : ℤ) * horizon p J :=
    mul_nonneg (Int.natCast_nonneg _) H.le
  rw [shape, time_shift, zero_mul, add_zero]
  constructor <;> linarith

open Classical in
/-- A comparison receives the weights whose position, block and cell belong to its prompt. -/
lemma data_read (hJ : 0 < J) (ω : Tap p n C → ℚ) {N : ℕ}
    (hN : (Fintype.card C + 2) * horizon p J ≤ N) (a : Pos p × Fin n) :
    ∑ l ∈ lags N, spread (fun t => (lagAt W t).time p J) ω l *
        (data W α t s S ((place a.1 0 (W.l a.2) 0).time p J - l) : ℤ) =
      ∑ b with α ⬝ᵥ (point W a - point W b) = t, ∑ c with S (W.l a.2 - W.l b.2) c, ω (b, s, c) := by
  have one (b : Tap p n C) :
      ((data W α t s S ((place a.1 0 (W.l a.2) 0).time p J - (lagAt W b).time p J) : ℤ) : ℚ) =
        if α ⬝ᵥ (point W a - point W b.1) = t ∧ b.2.1 = s ∧ S (W.l a.2 - W.l b.1.2) b.2.2 then 1
          else 0 := by
    have key : data W α t s S ((place a.1 0 (W.l a.2) 0).time p J - (lagAt W b).time p J) = 1 ↔
        α ⬝ᵥ (point W a - point W b.1) = t ∧ b.2.1 = s ∧ S (W.l a.2 - W.l b.1.2) b.2.2 := by
      rw [← time_sub, data_at ((place_proper W a zero_block _).sub (lag_proper W b)), Reads, lagAt,
        turnOf_sub]
      refine and_congr_right fun _ => and_congr ?_ ?_
      · change 0 - (((b.2.1 : ℕ)):ℤ) = -((s : ℕ):ℤ) ↔ _
        rw [zero_sub, neg_inj, Int.ofNat_inj]
        exact ⟨Fin.ext, fun h => h ▸ rfl⟩
      · change (∃ c, S (W.l a.2 - W.l b.1.2) c ∧
          0 - (((Fintype.equivFin C b.2.2).val : ℤ) + 2) = -((Fintype.equivFin C c).val + 2)) ↔ _
        constructor
        · rintro ⟨c, h, k⟩
          rwa [(Fintype.equivFin C).injective (Fin.ext (show (Fintype.equivFin C b.2.2).val =
            (Fintype.equivFin C c).val by omega))]
        · exact fun h => ⟨_, h, zero_sub _⟩
    split
    next h => rw [key.mpr h, Int.cast_one]
    next h =>
      rw [(data_binary _).resolve_right fun k => h (key.mp k), Int.cast_zero]
  rw [read_taps lag_inj (lag_range hJ hN) ω fun x => ((data W α t s S x : ℤ) : ℚ)]
  simp only [one, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem s (mem_univ _) fun s' _ ne =>
    sum_eq_zero fun c _ => ite_eq_right fun h => ne h.2.1]
  by_cases h : α ⬝ᵥ (point W a - point W b) = t
  · rw [ite_eq_left h, sum_filter]
    exact sum_congr rfl fun c _ => by simp only [h, true_and]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun c _ => ite_eq_right fun k => h k.1

end places

section numbers

variable {p : ℕ} [Fact p.Prime] {e J n : ℕ} (W : Waves p e J n)
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {g : ℕ}

/-- The weights for the functions `f`. Every block and every line of a bank has its own function on
the positions. -/
noncomputable def store (n q : ℕ) (f : Fin (8*p^6) → Fin g → F × F → Pos p × Fin n → ℚ)
    (t : Tap p n (Fin g × Cell F)) : ℚ :=
  (q:ℚ)^((t.1.2:ℤ) - (n - 1)) * ∑ m, f t.2.1 t.2.2.1 m t.1 * cellWeight m t.2.2.2

/-- The cells for the line `l` of the bank `i`. How many of its stars are read depends on the
layers. -/
def cells (q : ℕ) (i : Fin g) (l : F × F) (d : ℤ) (c : Fin g × Cell F) : Prop :=
  c.1 = i ∧ InStars l (q^((n:ℤ) - 1 + W.step d).toNat) c.2

open Classical in
/-- The comparisons for digit `i` read the sum of a function over a plane with the factor `q^i`. -/
theorem number_read {q : ℕ} (hq : 0 < q) (hF : q^(2*n) ≤ Fintype.card F) (hJ : 0 < J)
    (f : Fin (8*p^6) → Fin g → F × F → Pos p × Fin n → ℚ) {N : ℕ}
    (hN : (Fintype.card (Fin g × Cell F) + 2) * horizon p J ≤ N)
    (α : (Fin 4 × Fin 3) ⊕ Fin e → ZMod p) (t : ZMod p) (s : Fin (8*p^6)) (i : Fin g) (m : F × F)
    (a : Pos p × Fin n) :
    ∑ l ∈ lags N, spread (fun t => (lagAt W t).time p J) (store n q f) l *
        (data W α t s (cells W q i m) ((place a.1 0 (W.l a.2) 0).time p J - l) : ℤ) =
      (q:ℚ)^a.2.val * ∑ b with α ⬝ᵥ (point W a - point W b) = t, f s i m b := by
  rw [data_read hJ _ hN, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have q0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have ha := a.2.isLt
  have hb := b.2.isLt
  obtain ⟨E, hE⟩ : ∃ E : ℕ, (E:ℤ) = (n:ℤ) - 1 + W.step (W.l a.2 - W.l b.2) :=
    ⟨((n:ℤ) - 1 + W.step (W.l a.2 - W.l b.2)).toNat, Int.toNat_of_nonneg (by rw [W.step_sub]; omega)⟩
  have El : q^E ≤ Fintype.card F := by
    rw [W.step_sub] at hE
    exact (Nat.pow_le_pow_right hq (by omega)).trans hF
  have stars (k : F × F) : ∑ z with InStars m (q^E) z, (cellWeight k z : ℚ) =
      if k = m then (q:ℚ)^E else 0 := by
    have := congrArg (Int.cast : ℤ → ℚ) (stars_sum m k El)
    rw [Int.cast_sum] at this
    rw [this]
    split <;> simp
  have power : (q:ℚ)^((b.2:ℤ) - (n - 1)) * (q:ℚ)^E = (q:ℚ)^a.2.val := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ q0, hE, W.step_sub]
    congr 1
    ring
  calc ∑ c with cells W q i m (W.l a.2 - W.l b.2) c, store n q f (b, s, c)
      = ∑ z with InStars m (q^E) z, store n q f (b, s, (i, z)) := by
        have hE' : ((n:ℤ) - 1 + W.step (W.l a.2 - W.l b.2)).toNat = E := by omega
        rw [sum_filter, Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ _) fun j _ ne =>
          sum_eq_zero fun z _ => ite_eq_right fun h => ne h.1, sum_filter]
        exact sum_congr rfl fun z _ => by simp only [cells, hE', true_and]
    _ = (q:ℚ)^((b.2:ℤ) - (n - 1)) *
        ∑ k, f s i k b * ∑ z with InStars m (q^E) z, (cellWeight k z : ℚ) := by
        simp only [store, ← mul_sum]
        rw [sum_comm]
        simp only [mul_sum]
    _ = _ := by
        rw [sum_eq_single_of_mem m (mem_univ _) fun k _ ne => by
          rw [stars, ite_eq_right ne, mul_zero], stars, ite_eq_left rfl, mul_left_comm, power,
          mul_comm]

end numbers

end Threshold.Short
