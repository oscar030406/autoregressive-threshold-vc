module

public import Threshold.Upper.Product
public import Threshold.Lower.Bound
public import Threshold.Short.Choice
public import Threshold.Short.Fast

/-! The theorems of the paper. The number of weights is `d`, the number of steps is `T`. -/

@[expose] public section

namespace Threshold

open Short

/-- The upper bounds hold for real weights as well. -/
theorem real_upper {d m T : ℕ} (hd : 0 < d) (hT : 0 < T) (x : Fin m → Fin d → Bool)
    (hx : Shatters hd T x) :
    m^2 ≤ (1024*d)^2 * T * (Nat.log 2 d + 1) * (Nat.log 2 T + 1) ∧ m ≤ (d+1)^2 :=
  ⟨real_product hd hT x hx, pow_two (d+1) ▸ (elementary_bounds hd hT x hx).1⟩

private lemma canRead_shatters {d m T : ℕ} {hd : 0 < d} (h : CanRead hd T m) :
    ∃ x : Fin m → Fin d → Bool, Shatters hd T x := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun y => ?_⟩
  obtain ⟨w, hw⟩ := hx y
  exact ⟨fun j => (w j : ℝ), hw⟩

lemma vc_bounded {d T : ℕ} (hd : 0 < d) (hT : 0 < T) : BddAbove {m | CanRead hd T m} := by
  refine ⟨(d+1)^2, fun m h => ?_⟩
  obtain ⟨x, hx⟩ := canRead_shatters h
  exact (real_upper hd hT x hx).2

lemma vc_attained {d T : ℕ} (hd : 0 < d) (hT : 0 < T) : CanRead hd T (vc hd T) := by
  have none : CanRead hd T 0 := ⟨Fin.elim0, fun _ => ⟨fun _ => 0, fun i => Fin.elim0 i⟩⟩
  exact Nat.sSup_mem ⟨0, none⟩ (vc_bounded hd hT)

private lemma le_vc {d m T : ℕ} {hd : 0 < d} (hT : 0 < T) (h : CanRead hd T m) : m ≤ vc hd T :=
  le_csSup (vc_bounded hd hT) h

/-- `VC(d,T)^2 ≤ (1024 d)^2 T (log d + 1) (log T + 1)` and `VC(d,T) ≤ (d + 1)^2`. -/
theorem vc_upper {d T : ℕ} (hd : 0 < d) (hT : 0 < T) :
    (vc hd T)^2 ≤ (1024*d)^2 * T * (Nat.log 2 d + 1) * (Nat.log 2 T + 1) ∧
      vc hd T ≤ (d+1)^2 := by
  obtain ⟨x, hx⟩ := canRead_shatters (vc_attained hd hT)
  exact real_upper hd hT x hx

/-- The dimension with weights in `[-1,1]` that are multiples of `2^-b`, with and without a margin
of `2^-b` in every comparison. -/
theorem grid_bounds :
    ∃ C : ℕ, 0 < C ∧ ∀ {d T b : ℕ} (hd : 0 < d), 2 ≤ d → 0 < T → 2 ≤ b →
      d * min (growth d T) (b+1) ≤ C * stableVC hd T b ∧
      stableVC hd T b ≤ gridVC hd T b ∧ gridVC hd T b ≤ min (vc hd T) ((b+2)*d) := by
  refine ⟨2^190, by positivity, fun {d T b} hd h2 hT hb => ⟨?_, ?_, le_min ?_ ?_⟩⟩
  · obtain ⟨m, hm, le⟩ := Lower.family hd h2 hT hb
    exact le.trans (Nat.mul_le_mul_left _ (le_csSup (stable_bounded hd T b) hm))
  · exact le_csSup (grid_bounded hd T b) (grid_inclusions.1 (stable_attained hd T b))
  · exact le_csSup (vc_bounded hd hT) (grid_inclusions.2 (grid_attained hd T b))
  · exact grid_upper (grid_attained hd T b)

private lemma one_lag {T : ℕ} (hT : 0 < T) : CanRead one_pos T 1 := by
  refine ⟨fun _ _ => true, fun y => ⟨fun _ => if y 0 then 1 else 0, fun i => ?_⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have step (x : Fin 1 → Bool) (hx : x 0 = true ∨ x 0 = y 0) :
      advance (fun _ => (((if y 0 then 1 else 0 : ℚ)) : ℝ)) x = fun _ => y 0 := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [advance, ite_eq_left (show ((0 : Fin 1) : ℕ) = 0 from rfl), score, Fintype.sum_unique]
    change decide ((1:ℝ) ≤ if x 0 = true then _ else 0) = y 0
    cases h : y 0
    · simp
    · rw [ite_eq_left (hx.elim id fun e => e.trans h)]
      simp
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T-1, by omega⟩
  suffices ∀ t, state (fun _ : Fin 1 => (((if y 0 then 1 else 0 : ℚ)) : ℝ)) (fun _ => true) (t+1) =
      fun _ => y 0 from congrFun (this t) 0
  intro t
  induction t with
  | zero => exact step (fun _ => true) (Or.inl rfl)
  | succ t ih =>
    rw [state, Function.iterate_succ_apply']
    rw [state] at ih
    rw [ih]
    exact step _ (Or.inr rfl)

/-- `VC(d,T) ≥ c d √τ (log min(τ, d²/τ) + 1)` for `τ = min(T, d²)`. -/
theorem vc_lower :
    ∃ C : ℕ, 0 < C ∧ ∀ {d T : ℕ} (hd : 0 < d), 0 < T → d * growth d T ≤ C * vc hd T := by
  obtain ⟨C, C0, h⟩ := grid_bounds
  refine ⟨C, C0, fun {d T} hd hT => ?_⟩
  by_cases h2 : 2 ≤ d
  · obtain ⟨h1, h2, h3⟩ := h hd h2 hT (b := growth d T + 2) (by omega)
    rw [min_eq_left (by omega)] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (h2.trans (h3.trans (min_le_left _ _))))
  · obtain rfl : d = 1 := by omega
    have one : 1 ≤ vc hd T := le_csSup (vc_bounded hd hT) (one_lag hT)
    have : growth 1 T = 1 := by
      rw [growth, one_pow, min_eq_right hT, Nat.div_one, min_self]
      norm_num
    rw [this]
    exact Nat.mul_le_mul C0 one

private lemma log_lt {d x k : ℕ} (hd : 0 < d) (h : d ≤ x^k) (k0 : 0 < k) :
    Nat.log 2 d + 1 ≤ k * (Nat.log 2 x + 1) := by
  refine Nat.log_lt_of_lt_pow hd.ne' (h.trans_lt ?_)
  rw [mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) x) k0.ne'

private lemma growth_pos {d T : ℕ} (hd : 0 < d) (hT : 0 < T) : 0 < growth d T :=
  Nat.mul_pos (Nat.sqrt_pos.mpr (lt_min hT (by positivity))) (Nat.succ_pos _)

private lemma vc_pos {d T : ℕ} (hd : 0 < d) (hT : 0 < T) : 0 < vc hd T := by
  obtain ⟨C, _, h⟩ := vc_lower
  exact Nat.pos_of_mul_pos_left ((Nat.mul_pos hd (growth_pos hd hT)).trans_le (h hd hT))

/-- For `d^(1/k) ≤ T ≤ d^(2-1/k)` both logarithms in the lower bound are of order `log d`. -/
private lemma long_runs {k : ℕ} (hk : 0 < k) :
    ∃ C : ℕ, ∀ {d T : ℕ} (hd : 0 < d), d ≤ T^k → T^k ≤ d^(2*k-1) → T ≤ d^2 →
      d * (T.sqrt * (Nat.log 2 d + 1)) ≤ C * vc hd T := by
  obtain ⟨C, _, h⟩ := vc_lower
  refine ⟨k * C, fun {d T} hd lo hi Td => ?_⟩
  have T0 : 0 < T := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_pow hk.ne'] at lo
    omega
  have h1 : Nat.log 2 d + 1 ≤ k * (Nat.log 2 (min T (d^2/T)) + 1) := by
    rcases min_choice T (d^2/T) with e | e
    · rw [e]; exact log_lt hd lo hk
    · rw [e]
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = d^2/T := ⟨_, rfl⟩
      rw [← hρ]
      have h2 : d^2 < (ρ+1) * T := by rw [hρ, mul_comm]; exact Nat.lt_mul_div_succ _ T0
      have h3 : d < (ρ+1)^k := by
        refine Nat.lt_of_mul_lt_mul_right (a := d^(2*k-1)) ?_
        calc d * d^(2*k-1) = (d^2)^k := by
              rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
          _ < ((ρ+1) * T)^k := Nat.pow_lt_pow_left h2 hk.ne'
          _ = (ρ+1)^k * T^k := mul_pow _ _ _
          _ ≤ _ := Nat.mul_le_mul_left _ hi
      refine Nat.log_lt_of_lt_pow hd.ne' (h3.trans_le ?_)
      rw [mul_comm k, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) ρ) k
  have h2 := h hd T0
  rw [growth, min_eq_left Td] at h2
  calc _ ≤ d * (T.sqrt * (k * (Nat.log 2 (min T (d^2/T)) + 1))) := by gcongr
    _ = k * (d * (T.sqrt * (Nat.log 2 (min T (d^2/T)) + 1))) := by ring
    _ ≤ k * (C * vc hd T) := Nat.mul_le_mul_left _ h2
    _ = _ := (mul_assoc _ _ _).symm

/-- The runs with `T ≤ √d` steps, except for a finite number of values of `T`. -/
private lemma middle_runs (k : ℕ) :
    ∃ S C : ℕ, ∀ {d T : ℕ} (hd : 0 < d), 0 < T → S ≤ T → T^2 ≤ d →
      (Nat.log 2 d + 1)^(k+1) ≤ T^k →
      d^2 * (T * (Nat.log 2 d + 1) * (Nat.log 2 T + 1)) ≤ C * (vc hd T)^2 := by
  refine ⟨2^((72*k+263)*(k+1)), 2^(108*k+383) * (36^3 * (k+1)^2),
    fun {d T} hd T0 large hT lo => ?_⟩
  obtain ⟨m, hm, h⟩ := short_runs hd hT lo large
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_vc T0 hm) 2))

/-- `VC(d,T)^2` has order `d^2 T log d log T` for `(log d)^(1+1/k) ≤ T ≤ d^(2-1/k)`. The constant
depends on `k`. -/
theorem vc_order {k : ℕ} (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ {d T : ℕ} (hd : 0 < d),
      (Nat.log 2 d + 1)^(k+1) ≤ T^k → T^k ≤ d^(2*k-1) →
      d^2 * (T * (Nat.log 2 d + 1) * (Nat.log 2 T + 1)) ≤ C * (vc hd T)^2 ∧
      (vc hd T)^2 ≤ C * (d^2 * (T * (Nat.log 2 d + 1) * (Nat.log 2 T + 1))) := by
  obtain ⟨C, h⟩ := long_runs (Nat.succ_pos k)
  obtain ⟨S, A, middle⟩ := middle_runs k
  refine ⟨8 * C^2 + A + (2^(S^k))^2 * (S * S^k * S) + 1024^2, by positivity,
    fun {d T} hd lo hi => ?_⟩
  have T0 : 0 < T := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_pow hk.ne'] at lo
    exact absurd lo (not_le.mpr (by positivity))
  have Td : T ≤ d^2 := by
    refine (Nat.pow_le_pow_iff_left hk.ne').mp (hi.trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hd (by omega)
  constructor
  · by_cases long : d < T^2
    · have h1 := h hd (long.le.trans (Nat.pow_le_pow_right T0 (by omega))) (by
        calc T^(k+1) ≤ d^(2*k-1) * d^2 := Nat.mul_le_mul hi Td
          _ = _ := by rw [← pow_add]; congr 1; omega) Td
      have h2 : Nat.log 2 T + 1 ≤ 2 * (Nat.log 2 d + 1) := log_lt T0 Td two_pos
      have h3 : T ≤ 4 * T.sqrt^2 := by
        have a := Nat.lt_succ_sqrt T
        have b : 1 ≤ T.sqrt := Nat.sqrt_pos.mpr T0
        nlinarith
      calc _ ≤ d^2 * (4 * T.sqrt^2 * (Nat.log 2 d + 1) * (2 * (Nat.log 2 d + 1))) := by gcongr
        _ = 8 * (d * (T.sqrt * (Nat.log 2 d + 1)))^2 := by ring
        _ ≤ 8 * (C * vc hd T)^2 := by gcongr
        _ = 8 * C^2 * (vc hd T)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · by_cases large : S ≤ T
      · exact (middle hd T0 large (not_lt.mp long) lo).trans (Nat.mul_le_mul_right _ (by omega))
      · have h1 : Nat.log 2 d + 1 ≤ S^k :=
          (Nat.le_self_pow (by omega) _).trans (lo.trans (Nat.pow_le_pow_left (by omega) k))
        have h2 : d ≤ 2^(S^k) := (Nat.lt_pow_of_log_lt (by norm_num) h1).le
        have h3 : Nat.log 2 T + 1 ≤ S := by
          have := Nat.log_lt_self 2 T0.ne'
          omega
        calc _ ≤ (2^(S^k))^2 * (S * S^k * S) := by gcongr; omega
          _ ≤ (2^(S^k))^2 * (S * S^k * S) * (vc hd T)^2 :=
            Nat.le_mul_of_pos_right _ (Nat.pow_pos (vc_pos hd T0))
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · calc _ ≤ (1024*d)^2 * T * (Nat.log 2 d + 1) * (Nat.log 2 T + 1) := (vc_upper hd T0).1
      _ = 1024^2 * (d^2 * (T * (Nat.log 2 d + 1) * (Nat.log 2 T + 1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- `VC(d,T)` has order `d T` for `T ≤ √(log d)`. -/
theorem vc_short :
    ∃ C : ℕ, 0 < C ∧ ∀ {d T : ℕ} (hd : 0 < d), 0 < T → T^2 ≤ Nat.log 2 d →
      d * T ≤ C * vc hd T ∧ vc hd T ≤ C * (d * T) := by
  obtain ⟨C, _, h⟩ := vc_lower
  refine ⟨8 * C + 1728, by omega, fun {d T} hd T0 small => ⟨?_, ?_⟩⟩
  · by_cases large : 8 ≤ T
    · obtain ⟨m, hm, h1⟩ := fast_runs hd large small
      exact h1.trans (Nat.mul_le_mul (by omega) (le_vc T0 hm))
    · calc d * T ≤ d * 8 := by gcongr; omega
        _ ≤ d * growth d T * 8 :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (growth_pos hd T0))
        _ ≤ C * vc hd T * 8 := Nat.mul_le_mul_right _ (h hd T0)
        _ = 8 * C * vc hd T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨x, hx⟩ := canRead_shatters (vc_attained hd T0)
    calc _ ≤ 64*d*T := (elementary_bounds hd T0 x hx).2
      _ = 64 * (d*T) := mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Threshold
