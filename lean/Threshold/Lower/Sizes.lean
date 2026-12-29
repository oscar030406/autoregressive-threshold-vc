module

public import Threshold.Lower.Machine
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The size of the weights. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Weights at most `B` in absolute value, and at most `n` positive lags with a positive weight. -/
def Mild (n B : ℤ) (w : ℤ → ℤ) : Prop := (∀ l, |w l| ≤ B) ∧ Few n w

namespace Mild

variable {n B : ℤ}

lemma mass {w : ℤ → ℤ} (h : Mild n B w) (N : ℕ) : ∑ l ∈ lags N, max (w l) 0 ≤ n * B := by
  obtain ⟨b, S, card, far⟩ := h
  have B0 : 0 ≤ B := (abs_nonneg _).trans (b 0)
  have few : Few n fun l => max (w l) 0 := ⟨S, card, fun l hl no => max_le (far l hl no) le_rfl⟩
  have := few.read_le (f := fun _ => 1) (fun _ => Or.inr rfl) B0
    (fun l => max_le (le_of_abs_le (b l)) B0) N 0
  simpa only [mul_one] using this

private lemma few_mono {n m : ℤ} (h : n ≤ m) {w : ℤ → ℤ} (k : Few n w) : Few m w :=
  let ⟨S, card, far⟩ := k; ⟨S, card.trans h, far⟩

private lemma few_next {n : ℤ} {w : ℤ → ℤ} (k : Few n w) : Few (n + 1) fun l => w (l-1) := by
  obtain ⟨S, card, far⟩ := k
  refine ⟨insert 1 (S.image (· + 1)), ?_, fun l hl no => ?_⟩
  · have h1 := card_insert_le 1 (S.image (· + 1))
    have h2 := card_image_le (s := S) (f := (· + 1))
    omega
  · rw [mem_insert, not_or] at no
    exact far (l-1) (by omega) fun h => no.2 (mem_image.mpr ⟨l-1, h, by ring⟩)

lemma single (hn : 1 ≤ n) {l₀ c : ℤ} (h : |c| ≤ B) : Mild n B (delay' l₀ c) := by
  refine ⟨fun l => ?_, few_mono hn ⟨{l₀}, by simp, fun l _ no => ?_⟩⟩
  · unfold delay'
    split
    · exact h
    · rw [abs_zero]; exact (abs_nonneg _).trans h
  · exact (ite_eq_right fun e => no (mem_singleton.mpr e)).le

lemma nonpos (hn : 0 ≤ n) {w : ℤ → ℤ} (b : ∀ l, |w l| ≤ B) (h : ∀ l, w l ≤ 0) : Mild n B w :=
  ⟨b, few_mono hn ⟨∅, by simp, fun l _ _ => h l⟩⟩

private lemma abs_table {p J : ℤ} {ω : Frame → ℤ} (B0 : 0 ≤ B) (h : ∀ v, Small p J v → |ω v| ≤ B)
    (l : ℤ) : |table p J ω l| ≤ B := by
  rcases table_mem (p := p) (J := J) (ω := ω) l with z | ⟨v, sv, _, z⟩
  · rw [z, abs_zero]; exact B0
  · rw [z]; exact h v sv

variable {p J : ℤ} {ω : Frame → ℤ}

lemma table (B0 : 0 ≤ B) (H : 0 ≤ horizon p J) (hn : horizon p J ≤ n) (near : Near ω)
    (h : ∀ v, Small p J v → |ω v| ≤ B) : Mild n B (Lower.table p J ω) :=
  ⟨abs_table B0 h, few_mono hn (near.few H)⟩

lemma table' (B0 : 0 ≤ B) (H : 0 ≤ horizon p J) (hn : horizon p J + 1 ≤ n) (near : Near ω)
    (h : ∀ v, Small p J v → |ω v| ≤ B) : Mild n B fun l => Lower.table p J ω (l-1) :=
  ⟨fun l => abs_table B0 h (l-1), few_mono hn (few_next (near.few H))⟩

end Mild

namespace Plan

variable {J M q g : ℕ}

open Classical in
/-- All weights are at most `2 Γ`, and few of them are positive. -/
lemma wires_mild (J0 : 0 < J) (L : Plan p K M q) {A : Type} [Fintype A] (α : A → Pos p)
    {θ : A → Shift p J g → ℤ} {W D Γ : ℤ} (hW : ∑ k, worth J M q k ≤ W) (W0 : 0 ≤ W)
    (hθ : ∀ r s, 0 ≤ θ r s ∧ θ r s ≤ W) (hD : Fintype.card A * W ≤ D)
    (hΓ : (p:ℤ)^11 * D + (p:ℤ)^12 * W + horizon p J * ((p:ℤ)^9 * W) +
      2 * horizon p J * ((p:ℤ)^11 * W) < Γ) (hΓ' : horizon p J < Γ) (a j : ℕ) :
    Mild (2 * horizon p J) (2 * Γ) (L.wires α θ Γ D a j) := by
  have H := horizon_pos (p := p) J0
  have P : (1:ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have D0 : 0 ≤ D := (mul_nonneg (Int.natCast_nonneg _) W0).trans hD
  have hD' : D ≤ (p:ℤ)^11 * D := le_mul_of_one_le_left D0 (one_le_pow₀ P)
  have h12 : 0 ≤ (p:ℤ)^12 * W := by positivity
  have h9 : 0 ≤ (p:ℤ)^9 * W := by positivity
  have h11 : 0 ≤ (p:ℤ)^11 * W := by positivity
  have h9' : (p:ℤ)^9 * W ≤ horizon p J * ((p:ℤ)^9 * W) := le_mul_of_one_le_left h9 H
  have h11' : (p:ℤ)^11 * W ≤ 2 * horizon p J * ((p:ℤ)^11 * W) :=
    le_mul_of_one_le_left h11 (by omega)
  have Γ0 : 0 ≤ 2 * Γ := by omega
  have one : |(1:ℤ)| ≤ 2 * Γ := by rw [abs_one]; omega
  have half : |Γ| ≤ 2 * Γ := by rw [abs_of_nonneg (by omega)]; omega
  have twice : |2 * Γ| ≤ 2 * Γ := (abs_of_nonneg Γ0).le
  have n1 : 1 ≤ 2 * horizon p J := by omega
  have p3 : (p:ℤ)^3 < Γ := by
    refine lt_of_le_of_lt ?_ hΓ'
    have h1 : (p:ℤ)^3 ≤ (p:ℤ)^18 := pow_le_pow_right₀ P (by norm_num)
    have h2 : (p:ℤ)^18 ≤ J * (p:ℤ)^18 :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast J0)
    have h3 : 0 ≤ (p:ℤ)^18 := by positivity
    unfold horizon
    linarith
  have ind (Q : Frame → Prop) [DecidablePred Q] (c : ℤ) (h1 : 0 ≤ c) (h2 : c ≤ 2 * Γ) (v : Frame) :
      |if Q v then c else 0| ≤ 2 * Γ := by
    split
    · rwa [abs_of_nonneg h1]
    · rwa [abs_zero]
  have openNear (Q : Frame → Prop) [DecidablePred Q] (h : ∀ v, Q v → v.k = 0) (c : ℤ) :
      Near fun v => if Q v then c else 0 := fun v k => ite_eq_right fun q => k (h v q)
  have opened (Q : Frame → Prop) [DecidablePred Q] (h : ∀ v, Q v → v.k = 0) :
      Mild (2 * horizon p J) (2 * Γ)
        fun l => table p J (fun v => if Q v then 2 * Γ - 1 else 0) (l-1) :=
    Mild.table' Γ0 H.le (by omega) (openNear Q h _) fun v _ => ind Q _ (by omega) (by omega) v
  have tapped (Q : Frame → Prop) [DecidablePred Q] (h : ∀ v, Q v → v.k = 0) :
      Mild (2 * horizon p J) (2 * Γ) (table p J fun v => if Q v then 1 else 0) :=
    Mild.table Γ0 H.le (by omega) (openNear Q h _) fun v _ => ind Q _ (by omega) (by omega) v
  unfold wires
  split
  · exact Mild.single n1 one
  · exact Mild.single n1 one
  · exact Mild.single n1 one
  · exact Mild.single n1 one
  · refine Mild.table' Γ0 H.le (by omega) (L.testStart_near Γ D) fun v sv => ?_
    unfold testStart
    split
    · obtain ⟨v0, v1⟩ := L.value_range hW v
      obtain ⟨u0, u1⟩ := abs_lt.mp (sv.u 0)
      have h1 : -(p * W) ≤ v.u 0 * L.value J v := by nlinarith
      have h2 : v.u 0 * L.value J v ≤ p * W := by nlinarith
      have := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans P) 11)
      have := mul_le_mul_of_nonneg_left h2 (pow_nonneg (zero_le_one.trans P) 11)
      have e : (p:ℤ)^11 * (p * W) = (p:ℤ)^12 * W := by ring
      have := h11'.trans' h11
      have := h9'.trans' h9
      rw [abs_le]
      constructor <;> linarith
    · rwa [abs_zero]
  · exact Mild.single n1 half
  · have neg := dataWeight_le (g := g) (rowWeight_le α hθ hD)
    refine Mild.nonpos (by omega) (fun l => ?_) neg
    rw [abs_le]
    refine ⟨?_, (neg l).trans Γ0⟩
    rcases spread_mem (dataLag p J g) (rowWeight α θ D) l with z | ⟨e, z⟩
    · rw [dataWeight, z]; omega
    · rw [dataWeight, z]
      have : ∑ _r : A, -W ≤ ∑ r, θ r e.2 * plane (α r) e.1 := sum_le_sum fun r _ => by
        obtain ⟨t0, t1⟩ := hθ r e.2
        have : -1 ≤ plane (α r) e.1 := by unfold plane; split <;> split <;> norm_num
        nlinarith
      rw [sum_const, card_univ, nsmul_eq_mul] at this
      unfold rowWeight
      linarith
  · refine Mild.table Γ0 H.le (by omega) (L.mark_near _) fun v _ => ?_
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (L.markWeight_le hW v) (show 0 ≤ (p:ℤ)^9 by positivity)
    linarith
  · refine ⟨fun l => ?_, L.replay_few H.le _⟩
    dsimp only
    split
    · rcases table_mem (p := p) (J := J) (ω := fun v => -(p:ℤ)^8 * L.replayWeight g J v) l with
        z | ⟨v, sv, _, z⟩
      · rw [z, abs_zero]; exact Γ0
      · rw [z, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left (L.replayWeight_le (g := g) hW v)
          (show 0 ≤ (p:ℤ)^8 by positivity)
        have e : (p:ℤ)^8 * ((p:ℤ)^3 * W) = (p:ℤ)^11 * W := by ring
        linarith
    · rwa [abs_zero]
  · exact opened _ fun v ⟨_, _, e⟩ => by rw [e]; rfl
  · exact tapped _ fun v h => h.2.2.2.2
  · refine Mild.table' Γ0 H.le (by omega) (fun v k => ite_eq_right fun ⟨_, _, _, _, _, _, _, e⟩ =>
      k (by rw [e]; rfl)) fun v _ => ?_
    have := L.need_pos v
    have := (L.need_le v).trans_lt p3
    split
    · rw [abs_of_nonneg (by omega)]; omega
    · rwa [abs_zero]
  · exact tapped _ fun v h => h.2.2.2
  · exact opened _ fun v ⟨_, _, _, _, e⟩ => by rw [e]; rfl
  · exact tapped _ fun v h => h.2.2.2.2
  · exact Mild.single n1 twice
  · refine Mild.table' Γ0 H.le (by omega) (fun v k => ite_eq_right fun o => k o.2.2) fun v _ => ?_
    exact ind (fun v => v.s ≠ 0 ∧ v.l = 0 ∧ v.k = 0) (Γ - 1) (by omega) (by omega) v
  · exact Mild.single n1 half
  · refine Mild.table Γ0 H.le (by omega) (fun v k => ite_eq_right fun o => k o.2.2.2) fun v _ => ?_
    have : |answerTap p v| ≤ 1 := by
      unfold answerTap flip
      split_ifs <;> norm_num
    omega
  · exact Mild.single n1 one
  · exact Mild.single n1 one
  · exact Mild.nonpos (by omega) (fun _ => by simpa using Γ0) fun _ => le_rfl

/-- Size of the numbers in the tests. -/
lemma room {P W H Γ D j : ℤ} (hP : 1 ≤ P) (hj : 1 ≤ j) (hW : 1 ≤ W) (hH : H = 2^19 * j * P^18)
    (hD : D = P^12 * W) (hΓ : Γ = 2^21 * j * P^41 * W) :
    P^11 * D + P^12 * W + H * (P^9 * W) + 2 * H * (P^11 * W) < Γ ∧ H < Γ ∧
      4 * H * Γ = 2^42 * j^2 * P^59 * W := by
  have pw (k : ℕ) (hk : k ≤ 41) : P^k * W ≤ j * (P^41 * W) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP hk) (by omega)).trans
      (le_mul_of_one_le_left (by positivity) hj)
  have pj (k : ℕ) (hk : k ≤ 41) : j * (P^k * W) ≤ j * (P^41 * W) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP hk) (by omega))
      (by omega)
  have pos : 0 < j * (P^41 * W) := by positivity
  have h18 : j * P^18 ≤ j * (P^18 * W) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hW) (by omega)
  subst hD hH hΓ
  refine ⟨?_, ?_, by ring⟩
  · have e1 : P^11 * (P^12 * W) = P^23 * W := by ring
    have e2 : 2^19 * j * P^18 * (P^9 * W) = 2^19 * (j * (P^27 * W)) := by ring
    have e3 : 2 * (2^19 * j * P^18) * (P^11 * W) = 2^20 * (j * (P^29 * W)) := by ring
    have e4 : 2^21 * j * P^41 * W = 2^21 * (j * (P^41 * W)) := by ring
    rw [e1, e2, e3, e4]
    have := pw 23 (by norm_num)
    have := pw 12 (by norm_num)
    have := pj 27 (by norm_num)
    have := pj 29 (by norm_num)
    linarith
  · have e4 : 2^21 * j * P^41 * W = 2^21 * (j * (P^41 * W)) := by ring
    have := pj 18 (by norm_num)
    rw [e4]
    linarith

end Plan

end Threshold.Lower
