module

public import Threshold.Short.Shatter
import Threshold.Lower.Choice
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The choice of the parameters for short runs. -/

@[expose] public section

namespace Threshold.Short

open Lower

/-- The number of points for `n` digits of `B` bits in every slot. -/
private lemma points_at {B n e g M d T : ℕ} (hd : 0 < d) (hB : 1 ≤ B) (hn : 1 ≤ n)
    (ne : n ≤ 2^(B*e)) (hg : 1 ≤ g) (hM : 32 * M ≤ 2^(9*B))
    (fit : (g * 2^(4*B*n+1) + 2) * (n * 2^(18*B+82+e)) ≤ d) (long : n * 2^(18*B+82+e) ≤ T) :
    ∃ m, CanRead hd T m ∧ 2^(18*B) * (n * (g * 2^(4*B*n) * (M*n*B))) ≤ m := by
  classical
  obtain ⟨h, hh, hp, lo, hi⟩ := prime_between hB
  have : Fact (2*h+1).Prime := ⟨hp⟩
  have half1 : (2*h+1-1)/2 = h := by omega
  have half2 : (2*h+1+1)/2 = h+1 := by omega
  have ne' : n ≤ (2*h+1)^e := ne.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left lo e)
  obtain ⟨K, _, _, _, L, offsets⟩ := exists_plan (M := M) lo (by
    rw [half1, half2, Nat.add_sub_cancel]
    have h1 : 2^(9*B) ≤ (2*h+1)^9 := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left lo 9
    have := tests_fit hh
    omega)
  obtain ⟨W⟩ := exists_waves hp.pos ne'
  let F := GaloisField 2 (2*(B*n))
  let _ : Fintype F := Fintype.ofFinite F
  have cF : Fintype.card F = 2^(2*(B*n)) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by positivity)
  choose V hV using fun (r : Rows (2*h+1) × (Fin e → ZMod (2*h+1))) (i : Fin n) =>
    offsets r.1 (r.2 ⬝ᵥ W.ω i)
  have room (x : ℕ) (hx : 1 ≤ x) :
      (x * (2^19 * (2^e*n) * (2*h+1)^18) + 2) * 4^22 ≤ x * (n * 2^(18*B+82+e)) := by
    have h1 : (2*h+1)^18 ≤ 2^((B+1)*18) := by rw [pow_mul]; exact Nat.pow_le_pow_left hi 18
    have h2 : 2 ≤ x * (2^19 * (2^e*n) * 2^((B+1)*18)) := by
      have : 1 ≤ x * (2^18 * (2^e*n) * 2^((B+1)*18)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 2 = 2 * 1 := rfl
        _ ≤ 2 * (x * (2^18 * (2^e*n) * 2^((B+1)*18))) := Nat.mul_le_mul_left 2 this
        _ = _ := by ring
    calc _ ≤ (x * (2^19 * (2^e*n) * 2^((B+1)*18)) + x * (2^19 * (2^e*n) * 2^((B+1)*18))) * 4^22 := by
          gcongr
      _ = _ := by rw [show 18*B+82+e = (B+1)*18 + 64 + e by ring, pow_add, pow_add]; ring
  obtain ⟨k, many, read⟩ := shatter (F := F) (T := T)
    (α := fun r : Rows (2*h+1) × (Fin e → ZMod (2*h+1)) => Sum.elim (normal r.1) r.2)
    (fun r s eq => Prod.ext (normal_inj (funext fun i => congrFun eq (.inl i)))
      (funext fun i => congrFun eq (.inr i)))
    (fun r eq => normal_ne r.1 (funext fun i => congrFun eq (.inl i)))
    (Nat.mul_pos (Nat.two_pow_pos e) hn) hg L W V (fun r x i => by
      rw [point, sumElim_dotProduct_sumElim]
      exact hV r x.2 x.1 i) (by rw [cF, ← pow_mul]; exact (Nat.pow_le_pow_right (by norm_num)
        (by rw [mul_left_comm]))) hd (by
      rw [cF, ← pow_mul, show 2*(B*n)*2 = 4*B*n by ring, ← pow_succ']
      exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans ((room _ (by omega)).trans fit)) (by
      have := room 1 le_rfl
      rw [one_mul, one_mul] at this
      exact this.trans long)
  refine ⟨_, read, ?_⟩
  have rows : 2*h * ((h+1) * (2*h+1)^10) * n ≤ k := by
    rw [Fintype.card_prod, card_rows, Fintype.card_fun, ZMod.card, Fintype.card_fin, half2,
      Nat.add_sub_cancel] at many
    refine Nat.le_of_mul_le_mul_left (c := (2*h+1)^(12+e)) ?_ (by positivity)
    refine le_trans (le_of_eq ?_) many
    ring
  have low : 2^(18*B) ≤ (2*h+1)^18 := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left lo 18
  calc _ ≤ 2*h * ((h+1) * (2*h+1)^10) *
        (8*(2*h+1)^6 * (n * (g * 2^(4*B*n) * (M*n*B)))) := rows_fit hh low
    _ = 2*h * ((h+1) * (2*h+1)^10) * n * (8*(2*h+1)^6 * (g * Fintype.card F^2 * (M*n*B))) := by
        rw [cF, ← pow_mul, show 2*(B*n)*2 = 4*B*n by ring]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ rows

/-- The bound for runs that are longer than a power of `log d` and shorter than `√d`. -/
theorem short_runs {k d T : ℕ} (hd : 0 < d) (hT : T^2 ≤ d) (lo : (Nat.log 2 d + 1)^(k+1) ≤ T^k)
    (large : 2^((72*k+263)*(k+1)) ≤ T) :
    ∃ m, CanRead hd T m ∧ d^2 * (T * (Nat.log 2 d + 1) * (Nat.log 2 T + 1)) ≤
      2^(108*k+383) * (36^3 * (k+1)^2) * m^2 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Nat.log 2 d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.log 2 T := ⟨_, rfl⟩
  rw [← hδ] at lo ⊢
  rw [← ht]
  have T0 : 0 < T := (Nat.two_pow_pos _).trans_le large
  have δ1 : 2^δ ≤ d := hδ ▸ Nat.pow_log_le_self 2 hd.ne'
  have t1 : 2^t ≤ T := ht ▸ Nat.pow_log_le_self 2 T0.ne'
  have t2 : T < 2^(t+1) := ht ▸ Nat.lt_pow_succ_log_self (by norm_num) T
  have big : (72*k+263)*(k+1) ≤ t := ht ▸ Nat.le_log_of_pow_le (by norm_num) large
  have tδ : 2*t ≤ δ := hδ ▸ Nat.le_log_of_pow_le (by norm_num) (by
    rw [mul_comm, pow_mul]; exact (Nat.pow_le_pow_left t1 2).trans hT)
  have t3 : 263 ≤ t := le_trans (by nlinarith) big
  clear hδ ht large
  -- the number of digits per slot
  obtain ⟨n, hn⟩ : ∃ n, n = δ/(t+1) := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have nt : n*(t+1) ≤ δ := hn ▸ Nat.div_mul_le_self _ _
  have δn : δ < (n+1)*(t+1) := by rw [hn, mul_comm]; exact Nat.lt_mul_div_succ δ (by omega)
  clear hn
  have nδ : n ≤ δ + 1 := ((Nat.le_mul_of_pos_right n (by omega)).trans nt).trans (Nat.le_succ δ)
  have nT : n^(k+1) ≤ T^k := (Nat.pow_le_pow_left nδ _).trans lo
  have nT' : n ≤ T := (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero k)).mp
    (nT.trans (Nat.pow_le_pow_right T0 (Nat.le_succ k)))
  -- the logarithm of `T / n`
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.log 2 (T/n) := ⟨_, rfl⟩
  have s1 : n * 2^s ≤ T := by
    have h : 2^s ≤ T/n := hs ▸ Nat.pow_log_le_self 2 (Nat.div_pos nT' n1).ne'
    exact (Nat.mul_le_mul_left n h).trans (Nat.mul_div_le T n)
  have s2 : T < n * 2^(s+1) := by
    have h : T/n < 2^(s+1) := hs ▸ Nat.lt_pow_succ_log_self (by norm_num) _
    exact ((Nat.div_lt_iff_lt_mul n1).mp h).trans_eq (mul_comm _ _)
  clear hs
  have s3 : T < 2^((s+1)*(k+1)) := by
    refine Nat.lt_of_mul_lt_mul_left (a := T^k) ?_
    calc T^k * T = T^(k+1) := (pow_succ T k).symm
      _ < (n * 2^(s+1))^(k+1) := Nat.pow_lt_pow_left s2 (Nat.succ_ne_zero k)
      _ = n^(k+1) * 2^((s+1)*(k+1)) := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ nT
  have ts : t < (s+1)*(k+1) := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (t1.trans_lt s3)
  have s4 : 72*k+263 ≤ s := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (big.trans_lt ts))
  have st : s ≤ t := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by norm_num)).mp
    (((Nat.le_mul_of_pos_left (2^s) n1).trans s1).trans_lt t2))
  -- the number of bits per digit
  obtain ⟨B, hB⟩ : ∃ B, B = (s - (36*k+118))/18 := ⟨_, rfl⟩
  have B1 : 18*B + (36*k+118) ≤ s := by omega
  have B2 : s < 18*B + 18 + (36*k+118) := by omega
  have B3 : 2*k + 8 ≤ B := by omega
  clear hB
  have sB : (s+1)*(k+1) ≤ B*(36*(k+1)) := by
    calc _ ≤ (36*B)*(k+1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ne : n ≤ 2^(B*(36*(k+1))) :=
    nT'.trans (s3.le.trans (Nat.pow_le_pow_right (by norm_num) sB))
  obtain ⟨M, hM⟩ : ∃ M, M = 2^(9*B-5) := ⟨_, rfl⟩
  have e9 : 32 * M = 2^(9*B) := by
    rw [hM, show 9*B = (9*B-5) + 5 by omega, pow_add, Nat.add_sub_cancel]; ring
  clear hM
  -- the number of banks
  obtain ⟨H, hH⟩ : ∃ H, H = n * 2^(18*B+82+36*(k+1)) := ⟨_, rfl⟩
  have HT : H ≤ T := by
    rw [hH]
    exact (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by norm_num) (by omega))).trans s1
  have H0 : 0 < H := hH ▸ by positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2^(4*B*n+1) := ⟨_, rfl⟩
  have κ2 : 2 ≤ κ := hκ ▸ Nat.le_self_pow (by omega) 2
  have room : (κ+2)*H ≤ d := by
    have h1 : 18*(B*n) ≤ δ := by
      calc 18*(B*n) = n*(18*B) := by ring
        _ ≤ n*(t+1) := Nat.mul_le_mul_left n (by omega)
        _ ≤ δ := nt
    have h2 : 4*B*n = 4*(B*n) := by ring
    calc (κ+2)*H ≤ (2*κ)*2^(t+1) := Nat.mul_le_mul (by omega) (HT.trans t2.le)
      _ = 2^(4*B*n+t+3) := by rw [hκ]; ring
      _ ≤ 2^δ := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ d := δ1
  obtain ⟨g, hg⟩ : ∃ g, g = (d/H - 2)/κ := ⟨_, rfl⟩
  have dH : κ + 2 ≤ d/H := (Nat.le_div_iff_mul_le H0).mpr room
  have g1 : 1 ≤ g := hg ▸ (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have g2 : g*κ ≤ d/H - 2 := hg ▸ Nat.div_mul_le_self _ _
  have g3 : d/H - 2 < (g+1)*κ := by rw [hg, mul_comm]; exact Nat.lt_mul_div_succ _ (by omega)
  have fit : (g*κ+2)*H ≤ d := (Nat.mul_le_mul_right H (by omega)).trans (Nat.div_mul_le_self d H)
  have dg : d ≤ 3*(g*κ)*H := by
    have h1 : d < (d/H+1)*H := by rw [mul_comm]; exact Nat.lt_mul_div_succ d H0
    have h2 : κ ≤ g*κ := Nat.le_mul_of_pos_left κ g1
    have h3 : (g+1)*κ = g*κ + κ := by ring
    exact h1.le.trans (Nat.mul_le_mul_right H (by omega))
  rw [hκ, hH] at fit dg
  rw [hH] at HT
  obtain ⟨m, read, many⟩ := points_at hd (by omega) n1 ne g1 e9.le fit HT
  refine ⟨m, read, ?_⟩
  -- the size
  have c1 : d ≤ 3 * 2^(36*k+119) * (2^(18*B) * (n * (g * 2^(4*B*n)))) := dg.trans_eq (by
    rw [show 18*B+82+36*(k+1) = 18*B + (36*k+118) by ring, pow_add 2 (18*B), pow_succ 2 (4*B*n),
      pow_succ 2 (36*k+118)]
    ring)
  have c2 : T ≤ 2^(36*k+146) * (n * M^2) := by
    calc T ≤ n * 2^(s+1) := s2.le
      _ ≤ n * 2^(9*B + 9*B + (36*k+136)) :=
        Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = n * (32*M * (32*M) * 2^(36*k+136)) := by rw [e9, pow_add, pow_add]
      _ = _ := by rw [show 36*k+146 = (36*k+136) + 10 by ring, pow_add]; ring
  have c3 : δ + 1 ≤ 2*n*(t+1) := le_trans δn (Nat.mul_le_mul_right _ (by omega))
  have c4 : t + 1 ≤ B*(36*(k+1)) := le_trans ts sB
  calc d^2 * (T * (δ+1) * (t+1))
      ≤ (3 * 2^(36*k+119) * (2^(18*B) * (n * (g * 2^(4*B*n)))))^2 *
        (2^(36*k+146) * (n * M^2) * (2*n*(B*(36*(k+1)))) * (B*(36*(k+1)))) := by gcongr; exact c3.trans (by gcongr)
    _ = 2^(108*k+383) * (36^3 * (k+1)^2) *
        (2^(18*B) * (n * (g * 2^(4*B*n) * (M*n*B))))^2 := by
        rw [show 108*k+383 = (36*k+119) + (36*k+119) + (36*k+145) by ring,
          pow_add 2 (36*k+119+(36*k+119)), pow_add 2 (36*k+119), pow_succ 2 (36*k+145)]
        ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left many 2)

end Threshold.Short
