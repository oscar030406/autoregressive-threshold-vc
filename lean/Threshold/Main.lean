module

public import Threshold.Upper.Product
public import Threshold.Lower.Bound

/-! The theorems of the paper. The number of weights is `d`, the number of steps is `T`. -/

@[expose] public section

namespace Threshold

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

/-- `VC(d,T)` has order `d √T log d` for `d^(1/k) ≤ T ≤ d^(2-1/k)`. The constant depends on `k`. -/
theorem vc_order {k : ℕ} (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ {d T : ℕ} (hd : 0 < d), d ≤ T^k → T^k ≤ d^(2*k-1) →
      d * (T.sqrt * (Nat.log 2 d + 1)) ≤ C * vc hd T ∧
      vc hd T ≤ C * (d * (T.sqrt * (Nat.log 2 d + 1))) := by
  obtain ⟨C, C0, h⟩ := vc_lower
  refine ⟨k * C + 4096, by omega, fun {d T} hd lo hi => ?_⟩
  have T0 : 0 < T := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_pow hk.ne'] at lo
    omega
  have Td : T ≤ d^2 := by
    refine (Nat.pow_le_pow_iff_left hk.ne').mp (hi.trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hd (by omega)
  constructor
  · have h1 : Nat.log 2 d + 1 ≤ k * (Nat.log 2 (min T (d^2/T)) + 1) := by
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
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · have h1 := (vc_upper hd T0).1
    have h2 : Nat.log 2 T + 1 ≤ 2 * (Nat.log 2 d + 1) := log_lt T0 Td two_pos
    have h3 : T ≤ 4 * T.sqrt^2 := by
      have a := Nat.lt_succ_sqrt T
      have b : 1 ≤ T.sqrt := Nat.sqrt_pos.mpr T0
      nlinarith
    have h4 : (vc hd T)^2 ≤ (4096 * (d * (T.sqrt * (Nat.log 2 d + 1))))^2 := by
      refine h1.trans ?_
      calc _ ≤ (1024*d)^2 * (4 * T.sqrt^2) * (Nat.log 2 d + 1) * (2 * (Nat.log 2 d + 1)) := by
            gcongr
        _ = 2^23 * (d * (T.sqrt * (Nat.log 2 d + 1)))^2 := by ring
        _ ≤ 2^24 * (d * (T.sqrt * (Nat.log 2 d + 1)))^2 :=
          Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    exact ((Nat.pow_le_pow_iff_left (by norm_num)).mp h4).trans (Nat.mul_le_mul_right _ (by omega))

end Threshold
