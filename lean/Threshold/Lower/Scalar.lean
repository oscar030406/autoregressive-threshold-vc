module

public import Threshold.Lower.Marks
public import Threshold.Grid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! One scalar rule runs a system of channels. Channel `i` at frame `t` sits at
position `t * 4^K + 4^i`, and the weight of channel `j` in channel `i` at frame lag
`l` becomes the scalar weight at lag `l * 4^K + 4^i - 4^j`. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit

/-- The frame lags of a window of length `N`. -/
abbrev lags (N : ℕ) : Finset ℕ := Icc 1 N

/-- The sum that channel `i` receives in frame `t`. -/
def received (K N : ℕ) (W : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ → ℤ) (i : ℕ) (t : ℤ) : ℤ :=
  ∑ j ∈ range K with j ≠ i, ∑ l ∈ lags N, W i j l * X j (t - l)

/-- All triples of a reading channel, a different source and a lag. -/
def taps (K N : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((range K ×ˢ range K).filter fun e => e.1 ≠ e.2) ×ˢ lags N

/-- The scalar lag of a triple. -/
def delay (K : ℕ) (e : (ℕ × ℕ) × ℕ) : ℤ := e.2 * mark K + mark e.1.1 - mark e.1.2

lemma mem_taps {K N : ℕ} {e : (ℕ × ℕ) × ℕ} :
    e ∈ taps K N ↔ (e.1.1 < K ∧ e.1.2 < K) ∧ e.1.1 ≠ e.1.2 ∧ 1 ≤ e.2 ∧ e.2 ≤ N := by
  simp [taps, and_assoc]

lemma delay_range {K N d : ℕ} (fit : (N+1) * 4^K ≤ d) {e : (ℕ × ℕ) × ℕ} (he : e ∈ taps K N) :
    1 ≤ delay K e ∧ delay K e ≤ d := by
  obtain ⟨⟨hi, hj⟩, _, l1, l2⟩ := mem_taps.mp he
  have a := mark_gap hi
  have b := mark_gap hj
  have pa := mark_pos e.1.1
  have pb := mark_pos e.1.2
  have f : ((N:ℤ)+1) * mark K ≤ d := by unfold mark; exact_mod_cast fit
  have pk := mark_pos K
  have u : (1:ℤ) * mark K ≤ e.2 * mark K :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast l1) pk.le
  have v : (e.2:ℤ) * mark K ≤ N * mark K :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast l2) pk.le
  unfold delay
  constructor <;> nlinarith

/-- Differences of phases are different for different pairs. -/
lemma delay_inj {K N : ℕ} {e f : (ℕ × ℕ) × ℕ} (he : e ∈ taps K N) (hf : f ∈ taps K N)
    (h : delay K e = delay K f) : e = f := by
  obtain ⟨⟨hi, hj⟩, hn, _⟩ := mem_taps.mp he
  obtain ⟨⟨hi', hj'⟩, hn', _⟩ := mem_taps.mp hf
  have a := mark_gap hi; have b := mark_gap hj
  have a' := mark_gap hi'; have b' := mark_gap hj'
  have pa := mark_pos e.1.1; have pb := mark_pos e.1.2
  have pa' := mark_pos f.1.1; have pb' := mark_pos f.1.2
  unfold delay at h
  obtain ⟨t, s⟩ := mark_parts (t := e.2) (s := f.2) (p := mark K)
    (a := mark e.1.1 + mark f.1.2) (b := mark f.1.1 + mark e.1.2)
    (by omega) (by omega) (by omega) (by omega) (by linarith)
  have p1 := pair_member s
  have p2 := pair_member (i := f.1.2) (j := e.1.1) (a := f.1.1) (b := e.1.2) (by omega)
  have e1 : e.1.1 = f.1.1 := by omega
  have e2 : e.1.2 = f.1.2 := by omega
  exact Prod.ext (Prod.ext e1 e2) (by exact_mod_cast t)

/-- The numerators of the scalar weights. -/
noncomputable def numer (K N d : ℕ) (W : ℕ → ℕ → ℕ → ℤ) (j : Fin d) : ℤ :=
  ∑ e ∈ taps K N, if delay K e = j.val + 1 then W e.1.1 e.1.2 e.2 else 0

lemma numer_le {K N d : ℕ} {W : ℕ → ℕ → ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B)
    (h : ∀ i j l, |W i j l| ≤ B) (j : Fin d) : |numer K N d W j| ≤ B := by
  unfold numer
  by_cases ex : ∃ e ∈ taps K N, delay K e = j.val + 1
  · obtain ⟨e, he, hd⟩ := ex
    rw [sum_eq_single_of_mem e he, ite_eq_left hd]
    · exact h _ _ _
    · intro f hf ne
      rw [ite_eq_right]
      intro hf'
      exact ne (delay_inj hf he (hf'.trans hd.symm))
  · push Not at ex
    rw [sum_eq_zero fun e he => ite_eq_right (ex e he)]
    simpa using hB

lemma total_numer {K N d : ℕ} (fit : (N+1) * 4^K ≤ d) (W : ℕ → ℕ → ℕ → ℤ) {z : ℤ → ℤ}
    (hz : Binary z) (n : ℤ) :
    totalScore (numer K N d W) (window d z n) =
      ∑ e ∈ taps K N, W e.1.1 e.1.2 e.2 * z (n - delay K e) := by
  have unfoldBit (j : Fin d) : (if window d z n j then numer K N d W j else 0) =
      ∑ e ∈ taps K N, if delay K e = j.val + 1 then W e.1.1 e.1.2 e.2 * z (n - delay K e)
        else 0 := by
    rcases hz (n - 1 - j.val) with h|h
    · rw [ite_eq_right (by simp [window, h])]
      refine (sum_eq_zero fun e _ => ?_).symm
      split
      next he => rw [he, show n - ((j.val:ℤ)+1) = n - 1 - j.val by ring, h, mul_zero]
      next => rfl
    · rw [ite_eq_left (by simp [window, h]), numer]
      refine sum_congr rfl fun e _ => ?_
      split
      next he => rw [he, show n - ((j.val:ℤ)+1) = n - 1 - j.val by ring, h, mul_one]
      next => rfl
  unfold totalScore
  rw [sum_congr rfl fun j _ => unfoldBit j, sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨r1, r2⟩ := delay_range fit he
  have lt : (delay K e - 1).toNat < d := by omega
  rw [sum_eq_single_of_mem ⟨(delay K e - 1).toNat, lt⟩ (mem_univ _), ite_eq_left (by simp; omega)]
  intro j _ ne
  rw [ite_eq_right]
  intro h
  apply ne
  ext
  simp
  omega

/-- At the position of channel `i` the scalar score is the sum of channel `i`. -/
lemma score_phase {K N d : ℕ} (fit : (N+1) * 4^K ≤ d) (W : ℕ → ℕ → ℕ → ℤ)
    {X : ℕ → ℤ → ℤ} (hb : ∀ i < K, Binary (X i)) {i : ℕ} (hi : i < K) (t : ℤ) :
    totalScore (numer K N d W) (window d (tape K X) (t * mark K + mark i)) =
      received K N W X i t := by
  rw [total_numer fit W (tape_binary K X), taps, sum_product, received]
  rw [show ((range K ×ˢ range K).filter fun e => e.1 ≠ e.2).sum
      (fun p => ∑ l ∈ lags N, W p.1 p.2 l * tape K X (t * mark K + mark i - delay K (p, l))) =
      ∑ p ∈ (range K ×ˢ range K).filter (fun e => e.1 ≠ e.2),
        if p.1 = i then ∑ l ∈ lags N, W i p.2 l * X p.2 (t - l) else 0 from ?_]
  · rw [sum_filter, sum_product, sum_eq_single_of_mem i (mem_range.mpr hi)]
    · rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [h, eq_comm]
    · intro j _ ne
      refine sum_eq_zero fun k _ => ?_
      simp [ne]
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨hm, hne⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hm
    have r (l : ℕ) := read_wire hb hi (mem_range.mp h1) (mem_range.mp h2) hne t l
    simp only [delay, r]
    by_cases h : i = p.1
    · simp [h]
    · simp [h, Ne.symm h]

/-- A tap that meets a one at a position outside the phases. -/
private def live (K N : ℕ) (X : ℕ → ℤ → ℤ) (n : ℤ) (p : ℕ × ℕ) : Prop :=
  p.1 < K ∧ p.2 < K ∧ p.1 ≠ p.2 ∧ ∃ l ∈ lags N, tape K X (n - delay K (p, l)) = 1

/-- Two pairs that are live at the same position outside the phases have the same source,
and the reader of the second is one of two channels that depend on the first. -/
private lemma live_pair {K N : ℕ} {X : ℕ → ℤ → ℤ} {n : ℤ}
    (blank : ∀ i < K, ∀ t : ℤ, n ≠ t * mark K + mark i) {p : ℕ × ℕ} (hp : live K N X n p) :
    ∃ c : ℕ, ∀ q, live K N X n q → q = p ∨ q = (c, p.2) := by
  obtain ⟨h1, h2, ne, l, _, hl⟩ := hp
  obtain ⟨c, hc, s, e, _⟩ := tape_one.mp hl
  refine ⟨c, fun q ⟨k1, k2, ne', l', _, hl'⟩ => ?_⟩
  obtain ⟨c', hc', s', e', _⟩ := tape_one.mp hl'
  simp only [delay] at e e'
  have g1 := mark_gap h1; have g2 := mark_gap h2; have g3 := mark_gap hc
  have g4 := mark_gap k1; have g5 := mark_gap k2; have g6 := mark_gap hc'
  have p1 := mark_pos p.1; have p2 := mark_pos p.2; have p3 := mark_pos c
  have p4 := mark_pos q.1; have p5 := mark_pos q.2; have p6 := mark_pos c'
  have eq := (mark_parts (t := s + l) (s := s' + l') (p := mark K)
    (a := mark c + mark p.1 + mark q.2) (b := mark c' + mark q.1 + mark p.2)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination e' - e)).2
  have cp : c ≠ p.2 := by
    rintro rfl
    exact blank p.1 h1 (s + l) (by linear_combination e)
  have cq : c' ≠ q.2 := by
    rintro rfl
    exact blank q.1 k1 (s' + l') (by linear_combination e')
  have m1 := triple_member (i := p.2) (j := c') (k := q.1) (a := c) (b := p.1) (c := q.2)
    (by omega)
  have src : p.2 = q.2 := by omega
  have m2 := pair_member (i := q.1) (j := c') (a := p.1) (b := c) (by rw [src] at eq; omega)
  rcases m2 with h|h
  · exact Or.inl (Prod.ext h src.symm)
  · exact Or.inr (Prod.ext h src.symm)

/-- Outside the phases at most two pairs of channels contribute. -/
lemma score_blank {K N d : ℕ} (fit : (N+1) * 4^K ≤ d) (W : ℕ → ℕ → ℕ → ℤ)
    {X : ℕ → ℤ → ℤ} {M : ℤ} (hM : 0 ≤ M)
    (mass : ∀ i j, i ≠ j → ∑ l ∈ lags N, max (W i j l) 0 ≤ M) (n : ℤ)
    (blank : ∀ i < K, ∀ t : ℤ, n ≠ t * mark K + mark i) :
    totalScore (numer K N d W) (window d (tape K X) n) ≤ 2 * M := by
  classical
  rw [total_numer fit W (tape_binary K X), taps, sum_product]
  let S := (range K ×ˢ range K).filter fun e => e.1 ≠ e.2
  let g (p : ℕ × ℕ) := ∑ l ∈ lags N, W p.1 p.2 l * tape K X (n - delay K (p, l))
  have bound (p : ℕ × ℕ) (hp : p.1 ≠ p.2) : g p ≤ M := by
    refine (sum_le_sum fun l _ => ?_).trans (mass p.1 p.2 hp)
    rcases tape_binary K X (n - delay K (p, l)) with h|h <;> simp [h]
  have dead (p : ℕ × ℕ) (hp : p ∈ S) (h : ¬ live K N X n p) : g p = 0 := by
    obtain ⟨hm, ne⟩ := mem_filter.mp hp
    obtain ⟨a, b⟩ := mem_product.mp hm
    refine sum_eq_zero fun l hl => ?_
    rcases tape_binary K X (n - delay K (p, l)) with u|u
    · rw [u, mul_zero]
    · exact absurd ⟨mem_range.mp a, mem_range.mp b, ne, l, hl, u⟩ h
  change ∑ p ∈ S, g p ≤ 2 * M
  by_cases ex : ∃ p ∈ S, live K N X n p
  · obtain ⟨p, hp, lp⟩ := ex
    obtain ⟨c, hc⟩ := live_pair blank lp
    rw [← sum_subset (filter_subset (fun q => live K N X n q) S)
      (fun q hq h => dead q hq fun u => h (mem_filter.mpr ⟨hq, u⟩))]
    have card : (S.filter fun q => live K N X n q).card ≤ 2 := by
      refine (card_le_card (t := {p, (c, p.2)}) fun q hq => ?_).trans card_le_two
      simpa using hc q (mem_filter.mp hq).2
    calc _ ≤ ∑ _q ∈ S.filter (fun q => live K N X n q), M :=
          sum_le_sum fun q hq => bound q (mem_filter.mp (mem_filter.mp hq).1).2
      _ ≤ 2 * M := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) hM
  · push Not at ex
    rw [sum_eq_zero fun p hp => dead p hp (ex p hp)]
    linarith

/-- One scalar rule runs all channels. The weights are multiples of `2^(-b)` in `[-1,1]`, and
every score keeps distance `2^(-b)` from the threshold. -/
theorem scalar_rule {K N d b : ℕ} (hd : 0 < d) (fit : (N+1) * 4^K ≤ d)
    (W : ℕ → ℕ → ℕ → ℤ) {M : ℤ} (hM : 0 ≤ M)
    (h2 : 2 * M < 2^b) (mass : ∀ i j, i ≠ j → ∑ l ∈ lags N, max (W i j l) 0 ≤ M)
    {X : ℕ → ℤ → ℤ} (hb : ∀ i < K, Binary (X i))
    (rule : ∀ i < K, ∀ t : ℤ, 0 ≤ t →
      (X i t = 1 ↔ 2^b < received K N W X i t) ∧ received K N W X i t ≠ 2^b)
    (u : ℤ) (hu : 0 ≤ u) (T : ℕ) :
    state (gridWeight b (numer K N d W)) (window d (tape K X) u) T =
        window d (tape K X) (u + T) ∧
      Stable b T (numer K N d W) (window d (tape K X) u) := by
  refine stable_playback hd b _ _ (tape_binary K X) (fun n hn => ?_) u hu T
  by_cases ph : ∃ i < K, ∃ t : ℤ, n = t * mark K + mark i
  · obtain ⟨i, hi, t, rfl⟩ := ph
    rw [score_phase fit W hb hi, at_mark hb hi]
    refine rule i hi t ?_
    have a := mark_gap hi
    have p := mark_pos i
    by_contra neg
    have : t * mark K ≤ (-1) * mark K := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · push Not at ph
    have s := score_blank (X := X) (d := d) fit W hM mass n ph
    have z : tape K X n ≠ 1 := fun h => by
      obtain ⟨i, hi, t, e, _⟩ := tape_one.mp h
      exact ph i hi t e
    exact ⟨⟨fun h => absurd h z, fun h => by omega⟩, by omega⟩

end Threshold.Lower
