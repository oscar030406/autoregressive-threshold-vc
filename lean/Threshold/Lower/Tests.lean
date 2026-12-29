module

public import Threshold.Lower.Feedback
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rule of the tests. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]

namespace Plan

variable {J M q : ℕ} (L : Plan p K M q)

/-- The place value of the test in the round of a frame. The layer in which the start channel sees
the frame gives the pass. -/
noncomputable def value (J : ℕ) (v : Frame) : ℤ :=
  open Classical in
  ∑ j : Fin J × Fin M, if v.l = -j.1 ∧ v.x = dig (L.co (L.x j.2)) ∧ v.y = dig (L.co (L.y j.2)) ∧
    v.c = dig (L.co (L.c j.2)) then worth J M q j else 0

lemma value_range {W : ℤ} (hW : ∑ k, worth J M q k ≤ W) (v : Frame) :
    0 ≤ L.value J v ∧ L.value J v ≤ W := by
  unfold value
  constructor
  · exact sum_nonneg fun k _ => by split <;> simp [worth_nonneg k]
  · exact (sum_le_sum fun k _ => by split <;> simp [worth_nonneg k]).trans hW

/-- What the start channel adds to a test. -/
noncomputable def testStart (J : ℕ) (Γ D : ℤ) (v : Frame) : ℤ :=
  if v.s = 0 ∧ v.l ≤ 0 ∧ v.k = 0 then
    Γ + (p:ℤ)^11 * D - (p:ℤ)^11 * (v.u 0 * L.value J v) else 0

lemma testStart_near (Γ D : ℤ) : Near (L.testStart J Γ D) := fun _ k =>
  ite_eq_right fun h => k h.2.2

lemma testStart_low (Γ D : ℤ) (v : Frame) (l : 0 < v.l) : L.testStart J Γ D v = 0 :=
  ite_eq_right fun h => by omega

variable {L} (V : L.Offsets) {g : ℕ}

/-- The position of a test. -/
def Offsets.pos (j : Fin M) (i : Fin q) : Pos p := fun e =>
  (![V.U j i, L.co (L.x j), L.co (L.y j), L.co (L.c j)] : Fin 4 → Fin 3 → ZMod p) e.1 e.2

lemma place_pos (f : (Fin J × Fin M) × Fin q) :
    place (V.pos f.1.2 f.2) 0 0 (g * f.1.1) = V.testAt g f := rfl

/-- A test as the start channel sees it. -/
def Offsets.seen (f : (Fin J × Fin M) × Fin q) : Frame :=
  spot L.co (V.U f.1.2 f.2) 0 (-f.1.1) (L.x f.1.2) (L.y f.1.2) 0 (L.c f.1.2) 0

lemma seen_shift (f : (Fin J × Fin M) × Fin q) :
    (V.seen f).shift f.1.1 (g * f.1.1) = V.testAt g f := by
  simp [Offsets.seen, Offsets.testAt, at_, spot, Frame.shift]

lemma seen_small (f : (Fin J × Fin M) × Fin q) : Small p J (V.seen f) := by
  have h := (V.test_proper 0 f).small
  refine ⟨h.u, h.s, ?_, h.x, h.y, h.r, h.c⟩
  have := pass_range f.1.1
  change |-(f.1.1:ℤ)| < J
  rw [abs_neg, abs_of_nonneg this.1]
  exact this.2

private lemma tri_pos {u : Fin 3 → ZMod p} (h : u ≠ 0) : 1 ≤ tri p (dig u) := by
  have P : (0:ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h0 := (dig_range u 0).1
  have h1 := (dig_range u 1).1
  have h2 := (dig_range u 2).1
  have pos : 1 ≤ dig u i := by
    have := (dig_range u i).1
    have : dig u i ≠ 0 := fun z => hi (by
      have : (u i).val = 0 := by unfold dig at z; exact_mod_cast z
      rw [ZMod.val_eq_zero] at this
      exact this)
    omega
  have p2 : 1 ≤ 2 * (p:ℤ) := by omega
  have a1 : dig u 1 ≤ 2 * p * dig u 1 := le_mul_of_one_le_left h1 p2
  have a2 : dig u 2 ≤ 2 * p * dig u 2 := le_mul_of_one_le_left h2 p2
  have a3 : dig u 1 + 2 * p * dig u 2 ≤ 2 * p * (dig u 1 + 2 * p * dig u 2) :=
    le_mul_of_one_le_left (by omega) p2
  unfold tri
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> omega

/-- No test belongs to the first round. -/
lemma round_pos (j : Fin M) {u : Fin 3 → ZMod p} {s l k : ℤ} (hk : 0 ≤ k) :
    1 ≤ (spot L.co u s l (L.x j) (L.y j) 0 (L.c j) k).round p := by
  have hx := (tri_range (dig_range (L.co (L.x j)))).1
  have hy := (tri_range (dig_range (L.co (L.y j)))).1
  have hc := (tri_range (dig_range (L.co (L.c j)))).1
  have P : (1:ℤ) ≤ (p:ℤ)^3 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  change 1 ≤ tri p (dig (L.co (L.x j))) + 8*(p:ℤ)^3 * (tri p (dig (L.co (L.y j))) +
    8*(p:ℤ)^3 * (0 + 4 * (tri p (dig (L.co (L.c j))) + 8*(p:ℤ)^3 * k)))
  have rest : 0 ≤ 8*(p:ℤ)^3 * (0 + 4 * (tri p (dig (L.co (L.c j))) + 8*(p:ℤ)^3 * k)) := by
    positivity
  by_cases x0 : L.x j = 0
  · have y0 : L.co (L.y j) ≠ 0 := fun e => L.missed j j (by
      rw [x0, mul_zero]
      exact L.co.injective (e.trans L.co.map_zero.symm))
    have := tri_pos y0
    nlinarith
  · have x0 : L.co (L.x j) ≠ 0 := fun e => x0 (L.co.injective (e.trans L.co.map_zero.symm))
    have := tri_pos x0
    have : 0 ≤ 8*(p:ℤ)^3 * (tri p (dig (L.co (L.y j))) +
      8*(p:ℤ)^3 * (0 + 4 * (tri p (dig (L.co (L.c j))) + 8*(p:ℤ)^3 * k))) := by positivity
    omega

/-- The start channel becomes one before the tests of the pass. -/
lemma seen_late (f : (Fin J × Fin M) × Fin q) : 0 < (V.seen f).time p J := by
  have J0 : 0 < J := (Nat.zero_le _).trans_lt f.1.1.isLt
  have r := pass_range f.1.1
  exact time_late (dig_range _) le_rfl (by change -(J:ℤ) < -(f.1.1:ℤ); omega) (round_pos _ le_rfl)
    (Int.natCast_pos.mpr J0)

/-- All tests, copies, marks and answers come after frame zero. -/
lemma at_late (h : Fin J × Fin M) (u : Fin 3 → ZMod p) {s : ℤ} (hs : 0 ≤ s) (i : Fin J) :
    0 < (L.at_ g h u s i).time p J := by
  have J0 : 0 < J := (Nat.zero_le _).trans_lt i.isLt
  have r := pass_range i
  exact time_late (dig_range _) hs (by change -(J:ℤ) < (i:ℤ); omega) (round_pos _ (by positivity))
    (Int.natCast_pos.mpr J0)

lemma value_seen (f : (Fin J × Fin M) × Fin q) : L.value J (V.seen f) = worth J M q f.1 := by
  unfold value
  rw [sum_eq_single_of_mem f.1 (mem_univ _)]
  · exact ite_eq_left ⟨rfl, rfl, rfl, rfl⟩
  · intro k _ ne
    refine ite_eq_right fun ⟨hl, hx, hy, hc⟩ => ne ?_
    have hl : -((f.1.1:ℕ):ℤ) = -(k.1:ℕ) := hl
    exact Prod.ext (Fin.ext (by omega)) (L.slot_inj (L.co.injective (dig_inj hx))
      (L.co.injective (dig_inj hy)) (L.co.injective (dig_inj hc))).symm

/-- The weights of the data: `θ` holds the numbers of the rows. -/
noncomputable def rowWeight {A : Type} [Fintype A] (α : A → Pos p) (θ : A → Shift p J g → ℤ)
    (D : ℤ) (e : Pos p × Shift p J g) : ℤ := ∑ r, θ r e.2 * plane (α r) e.1 - D

lemma rowWeight_le {A : Type} [Fintype A] (α : A → Pos p) {θ : A → Shift p J g → ℤ} {W D : ℤ}
    (hθ : ∀ r s, 0 ≤ θ r s ∧ θ r s ≤ W) (hD : Fintype.card A * W ≤ D) (e : Pos p × Shift p J g) :
    rowWeight α θ D e ≤ 0 := by
  have : ∑ r, θ r e.2 * plane (α r) e.1 ≤ ∑ _r : A, W := sum_le_sum fun r _ => by
    refine le_trans ?_ (hθ r e.2).2
    refine mul_le_of_le_one_right (hθ _ _).1 ?_
    unfold plane; split <;> split <;> norm_num
  rw [sum_const, card_univ, nsmul_eq_mul] at this
  unfold rowWeight
  linarith

/-- The total that a test receives. -/
noncomputable def testTotal {A : Type} [Fintype A] (α : A → Pos p) (θ : A → Shift p J g → ℤ)
    (Γ D : ℤ) (N : ℕ) (a : Fin J × Fin M → ℕ) (r : A) (s : Shift p J g) (h : Fin J × Fin M)
    (b : ℕ) (t : ℤ) : ℤ :=
  ∑ l ∈ lags N, table p J (L.testStart J Γ D) (l - 1) * start p J g (t - l) +
  Γ * V.enable g h b (t - period p J g) +
  ∑ l ∈ lags N, dataWeight (rowWeight α θ D) l * data (α r) s (t - l) +
  ∑ l ∈ lags N, table p J (fun v => -(p:ℤ)^9 * L.markWeight J v) l *
    bits (L.MarkOn a) (fun e => (L.markAt g e).time p J) (t - l) +
  ∑ l ∈ lags N, (if (l:ℤ) ≤ period p J g then
    table p J (fun v => -(p:ℤ)^8 * L.replayWeight g J v) l else 0) * V.replays g a (t - l)

private lemma enable_seen {h : Fin J × Fin M} {b : ℕ} (hb : b < p)
    (f : (Fin J × Fin M) × Fin q) (hf : 1 ≤ f.2.val) :
    V.enable g h b ((V.testAt g f).time p J - period p J g) = 1 := by
  have J0 : 0 < J := (Nat.zero_le _).trans_lt h.1.isLt
  have pr := L.base_proper J0 f.1.2 (V.U f.1.2 f.2)
    ⟨le_rfl, mul_pos (by norm_num) (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 6)⟩
  have shape : (L.base f.1.2 (V.U f.1.2 f.2) 0).shift 0 (g * f.1.1) = V.testAt g f := by
    simp [base, Offsets.testAt, at_, spot, Frame.shift]
  rw [Offsets.enable, cyclic_rule, ← Offsets.enable, ← shape]
  refine (enable_at V hb pr.small rfl ?_ _).mpr (Or.inl ⟨f.1.2, f.2, hf, ?_⟩)
  · change |(0:ℤ) + 0| < J
    simpa using J0
  · simp [base, spot, Frame.shift]

/-- In its frame an enabled test receives the number of its row without the earlier digits. -/
lemma test_total (g0 : 0 < g) {A : Type} [Fintype A] {α : A → Pos p} (inj : Function.Injective α)
    (ne : ∀ r, α r ≠ 0) (θ : A → Shift p J g → ℤ) (Γ D : ℤ) {N : ℕ}
    (hN : (g+1) * horizon p J ≤ N) {a : Fin J × Fin M → ℕ}
    (ha : ∀ j, a j < q) (r : A) (hV : ∀ j i, α r ⬝ᵥ V.pos j i = 0) (s : Shift p J g)
    (h : Fin J × Fin M) {b : ℕ} (hb : b < p) (f : (Fin J × Fin M) × Fin q) (hf : 1 ≤ f.2.val)
    [DecidablePred (Earlier · f.1)] :
    testTotal V α θ Γ D N a r s h b ((V.testAt g f).time p J) = 2 * Γ + (p:ℤ)^11 *
      ((θ r s - ∑ k with Earlier k f.1, (a k:ℤ) * worth J M q k) - f.2.val * worth J M q f.1) := by
  classical
  have H := horizon_pos (p := p) ((Nat.zero_le _).trans_lt h.1.isLt)
  have g1 : (1:ℤ) ≤ g := by exact_mod_cast g0
  have hN1 : horizon p J ≤ N := le_trans (by nlinarith) hN
  have hN2 : period p J g ≤ N := le_trans (by unfold period; nlinarith) hN
  have P := V.test_proper g f
  have e1 : ∑ l ∈ lags N, table p J (L.testStart J Γ D) (l - 1) *
      start p J g ((V.testAt g f).time p J - l) =
      Γ + (p:ℤ)^11 * D - (p:ℤ)^11 * (f.2.val * worth J M q f.1) := by
    rw [← seen_shift, read_start (L.testStart_near Γ D) (L.testStart_low Γ D) g0 H hN1
      (seen_small V f) rfl (neg_nonpos.mpr (pass_range f.1.1).1) (seen_late V f).le f.1.1,
      testStart, ite_eq_left ⟨rfl, neg_nonpos.mpr (pass_range f.1.1).1, rfl⟩, value_seen]
    congr 3
    exact V.dig_first _ _
  have e2 : ∑ l ∈ lags N, dataWeight (rowWeight α θ D) l *
      data (α r) s ((V.testAt g f).time p J - l) = (p:ℤ)^11 * θ r s - (p:ℤ)^11 * D := by
    rw [← place_pos, data_read _ hN _ _ (hV f.1.2 f.2)]
    exact rows_read inj ne (fun r => θ r s) D r
  unfold testTotal
  rw [e1, e2, enable_seen V hb f hf,
    read_near (L.mark_near _) (fun e _ => L.mark_proper g e) (fun _ _ => L.mark_inj g0) hN1 P,
    V.replays_sum g0 ha _ hN2 f, ← mul_sum, mark_sum V g0 ha, L.earlier f.1]
  ring

private lemma start_le {W D Γ : ℤ} (hW : ∑ k, worth J M q k ≤ W) (hD : 0 ≤ D) (hΓ : 0 ≤ Γ)
    {v : Frame} (sv : Small p J v) :
    L.testStart J Γ D v ≤ Γ + (p:ℤ)^11 * D + (p:ℤ)^12 * W := by
  have P : (0:ℤ) ≤ p := Int.natCast_nonneg p
  obtain ⟨v0, v1⟩ := L.value_range hW v
  have h1 : 0 ≤ (p:ℤ)^11 * D := mul_nonneg (pow_nonneg P 11) hD
  have h2 : 0 ≤ (p:ℤ)^12 * W := mul_nonneg (pow_nonneg P 12) (v0.trans v1)
  unfold testStart
  split
  · have u0 := (abs_lt.mp (sv.u 0)).1
    have : -(v.u 0 * L.value J v) ≤ p * W := by nlinarith
    have := mul_le_mul_of_nonneg_left this (pow_nonneg P 11)
    linarith [show (p:ℤ)^11 * (p * W) = (p:ℤ)^12 * W by ring]
  · linarith

/-- A test is one exactly if its frame is enabled and the comparison succeeds. -/
theorem test_rule (g0 : 0 < g) {A : Type} [Fintype A] {α : A → Pos p}
    (inj : Function.Injective α) (ne : ∀ r, α r ≠ 0) {θ : A → Shift p J g → ℤ} {W D Γ : ℤ}
    (hW : ∑ k, worth J M q k ≤ W) (hθ : ∀ r s, 0 ≤ θ r s ∧ θ r s ≤ W)
    (hD : Fintype.card A * W ≤ D)
    (hΓ : (p:ℤ)^11 * D + (p:ℤ)^12 * W + horizon p J * ((p:ℤ)^9 * W) +
      2 * horizon p J * ((p:ℤ)^11 * W) < Γ) {N : ℕ}
    (hN : (g+1) * horizon p J ≤ N) {a : Fin J × Fin M → ℕ}
    (ha : ∀ j, a j < q) (r : A) (hV : ∀ j i, α r ⬝ᵥ V.pos j i = 0) (s : Shift p J g)
    (num : θ r s = ∑ h, (a h:ℤ) * worth J M q h) (h : Fin J × Fin M) {b : ℕ} (hb : b < p) (t : ℤ) :
    bits (Yes a) (fun e => (V.testAt g e).time p J) t = 1 ↔
      2 * Γ ≤ testTotal V α θ Γ D N a r s h b t := by
  classical
  have P : (0:ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have H := horizon_pos (p := p) ((Nat.zero_le _).trans_lt h.1.isLt)
  have W0 : 0 ≤ W := (hθ r s).1.trans (hθ r s).2
  have D0 : 0 ≤ D := (mul_nonneg (Int.natCast_nonneg _) W0).trans hD
  have h9 : 0 ≤ (p:ℤ)^9 * W := mul_nonneg (pow_nonneg P.le 9) W0
  have h11 : 0 ≤ (p:ℤ)^11 * W := mul_nonneg (pow_nonneg P.le 11) W0
  by_cases ex : ∃ f : (Fin J × Fin M) × Fin q, 1 ≤ f.2.val ∧ (V.testAt g f).time p J = t
  · obtain ⟨f, hf, rfl⟩ := ex
    rw [test_total V g0 inj ne θ Γ D hN ha r hV s h hb f hf, bits_one, num]
    have same : (∃ e, Yes a e ∧ (V.testAt g e).time p J = (V.testAt g f).time p J) ↔
        f.2.val ≤ a f.1 := by
      constructor
      · rintro ⟨e, he, t⟩
        rw [← V.test_inj g0
          (time_inj ((V.test_proper g e).small.close (V.test_proper g f).small) t)]
        exact he.2
      · exact fun h => ⟨f, ⟨hf, h⟩, rfl⟩
    rw [same, ← digit_rule ha f.1 f.2.val, le_add_iff_nonneg_right,
      mul_nonneg_iff_of_pos_left (pow_pos P 11)]
  · have b0 : bits (Yes a) (fun e => (V.testAt g e).time p J) t = 0 :=
      bits_zero fun ⟨e, he, k⟩ => ex ⟨e, he.1, k⟩
    have h1 : 0 ≤ (p:ℤ)^11 * D := mul_nonneg (pow_nonneg P.le 11) D0
    have h2 : 0 ≤ (p:ℤ)^12 * W := mul_nonneg (pow_nonneg P.le 12) W0
    have h3 : 0 ≤ horizon p J * ((p:ℤ)^9 * W) := mul_nonneg H.le h9
    have h4 : 0 ≤ 2 * horizon p J * ((p:ℤ)^11 * W) := mul_nonneg (by omega) h11
    have Γ0 : 0 ≤ Γ := by linarith
    have se : ∑ l ∈ lags N, table p J (L.testStart J Γ D) (l - 1) * start p J g (t - l) +
        Γ * V.enable g h b (t - period p J g) ≤ Γ + (p:ℤ)^11 * D + (p:ℤ)^12 * W := by
      rw [Offsets.enable, cyclic_rule, ← Offsets.enable]
      have g1 : (1:ℤ) ≤ g := by exact_mod_cast g0
      have bin : V.enable g h b t = 0 ∨ V.enable g h b t = 1 := cyclic_binary _ _ t
      rcases read_start_cases (L.testStart_near Γ D) (L.testStart_low Γ D) g0 H
        (le_trans (by nlinarith) hN) t with z | ⟨i, v, sv, k, l, vt, rfl, z⟩
      · rw [z]
        rcases bin with e | e <;> rw [e] <;> linarith
      · rw [z]
        rcases bin with e | e
        · rw [e]
          linarith [L.start_le hW D0 Γ0 sv]
        · by_cases o : v.s = 0 ∧ v.l ≤ 0 ∧ v.k = 0
          · exfalso
            have ir := pass_range i
            have lv := abs_lt.mp sv.l
            rw [enable_at V hb sv k (by rw [abs_lt]; constructor <;> omega)] at e
            rcases e with ⟨j, n, hn, e⟩ | e | ⟨n, hn, _, e⟩
            · refine ex ⟨((i, j), n), hn, ?_⟩
              have : v.shift i (g*i) = (v.shift i 0).shift 0 (g*i) := by simp [Frame.shift]
              rw [this, e]
              simp [base, Offsets.testAt, at_, spot, Frame.shift]
            · have : v.s = 3 * (p:ℤ)^6 + 1 + b := congrArg Frame.s e
              have : (0:ℤ) ≤ 3 * (p:ℤ)^6 := by positivity
              omega
            · have back : v = restart (n - i) := by
                have el : v.l + i = n := congrArg Frame.l e
                ext x
                · exact congrFun (congrArg Frame.u e) x
                · exact o.1
                · change v.l = n - i
                  omega
                · exact congrFun (congrArg Frame.x e) x
                · exact congrFun (congrArg Frame.y e) x
                · have : (v.shift i 0).r = (restart n).r := congrArg Frame.r e
                  exact this
                · exact congrFun (congrArg Frame.c e) x
                · exact k
              have L0 : 0 < layer p := by unfold layer; positivity
              have el : v.l = n - i := congrArg Frame.l back
              rw [back, restart_time] at vt
              nlinarith
          · rw [testStart, ite_eq_right o, e]
            linarith
    have m := ((L.mark_near (J := J) (-(p:ℤ)^9)).few H.le).read_le
      (bits_binary (L.MarkOn a) fun e => (L.markAt g e).time p J) h9 (table_le h9 fun v _ => by
        have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (L.markWeight_le hW v))
          (pow_nonneg P.le 9)
        linarith) N t
    have z := (L.replay_few (g := g) H.le (-(p:ℤ)^8)).read_le
      (lasting_binary (bits (fun e : ((Fin J × Fin M) × Fin q) × K => Yes a e.1)
        fun e => (V.replayAt g e).time p J) (period p J g)) h11 (fun l => by
        split
        · refine table_le h11 (fun v _ => ?_) l
          have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (L.replayWeight_le (g := g) hW v))
            (pow_nonneg P.le 8)
          linarith [show (p:ℤ)^8 * (-((p:ℤ)^3 * W)) = -((p:ℤ)^11 * W) by ring]
        · exact h11) N t
    have d := data_le (rowWeight_le α hθ hD) (α r) s N t
    change _ ≤ 2 * horizon p J * ((p:ℤ)^11 * W) at z
    unfold testTotal Offsets.replays
    rw [b0]
    constructor <;> intro <;> linarith

end Plan

end Threshold.Lower
