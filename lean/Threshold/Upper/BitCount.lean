module

public import Threshold.Upper.Batches
public import Threshold.Upper.Sauer
public import Threshold.Upper.Elementary
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Threshold

open Finset Module

private lemma short_queries {m d T k : ℕ} (ht : 0 < T)
    (hm : m ≤ 64*d*T) (hkt : k ≤ T) :
    m*k*((6*k+2)*(6*k+2)) ≤ 2^(12+4*(Nat.log 2 T+1))*(d+1) := by
  let l := Nat.log 2 T+1
  have a : T ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide) T).le
  have g : 6*k+2 ≤ 2^3*2^l := by omega
  have v : m ≤ 2^6*(d+1)*2^l :=
    hm.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ d)) a)
  refine (Nat.mul_le_mul (Nat.mul_le_mul v (hkt.trans a)) (Nat.mul_le_mul g g)).trans_eq ?_
  change _ = 2^(12+4*l)*(d+1)
  rw [pow_add 2 12 (4*l), mul_comm 4 l, pow_mul 2 l 4]
  ring

private lemma short_signs {m d T k : ℕ} (hd : 0 < d) (ht : 0 < T)
    (hm : m ≤ 64*d*T) (hkt : k ≤ T) :
    SignCap ((Fin d → ℝ) × ℝ) (m*k*((6*k+2)*(6*k+2))) (2^(64*d*(Nat.log 2 T+1))) := by
  intro I J _ _ q p s hj
  have fit := hj.trans (short_queries ht hm hkt)
  have sz : Fintype.card J ≤ 2^(12+4*(Nat.log 2 T+1))*finrank ℝ ((Fin d → ℝ) × ℝ) := by
    simpa [finrank_prod,finrank_pi] using fit
  refine (normalized_signs q p s (by positivity) sz).trans ?_
  simp only [finrank_prod,finrank_pi,Fintype.card_fin,finrank_self]
  rw [show (4:ℕ)=2^2 by decide, ← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_right (Nat.log 2 T) hd]

/-- Count a normalized batch at each block, using the horizon to bound
the number of prompts per parameter. -/
theorem paired_bound {d m T k b : ℕ} (hd : 0 < d) (ht : 0 < T)
    (hk : 0 < k) (hkd : k ≤ d) (hkt : k ≤ T) (h : T ≤ b*k)
    (x : Fin m → Fin d → Bool) (hx : Shatters hd T x) :
    m ≤ 512*d*k*(Nat.log 2 d+1) + 64*d*b*(Nat.log 2 T+1) := by
  have hm := (elementary_bounds hd ht x hx).2
  have u := shattering_cap hd hk hkd h x hx (short_signs hd ht hm hkt)
  have r := header_bits hd hk hkd (Nat.succ_pos _) (Nat.lt_pow_succ_log_self (by decide) d).le
  have v := u.trans (Nat.mul_le_mul_right _ r)
  rw [← pow_mul, ← pow_add] at v
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v
  apply e.trans_eq
  rw [Nat.succ_eq_add_one]
  ring

end Threshold
