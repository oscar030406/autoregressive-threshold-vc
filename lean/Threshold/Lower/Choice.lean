module

public import Threshold.Lower.Points
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The choice of the parameters. -/

@[expose] public section

namespace Threshold.Lower

/-- The number of tests that fit into the epochs of a prime `2 h + 1`. -/
private lemma tests_fit {h : ℕ} (hh : 1 ≤ h) :
    (2*h+1)^9 ≤ 18 * (((2*h+1) * (h * (2*h))) * (((2*h+1)^3 - 1) * ((2*h+1) * ((h+1) * (2*h+1))))) := by
  have h1 : (2*h+1)^2 ≤ 9 * h^2 := by nlinarith
  have h2 : 2*h+1 ≤ 2 * (h+1) := by omega
  have h3 : (2*h+1)^3 ≤ 2 * ((2*h+1)^3 - 1) := by
    have : 2^3 ≤ (2*h+1)^3 := Nat.pow_le_pow_left (by omega) 3
    omega
  calc (2*h+1)^9 = (2*h+1)^2 * (2*h+1) * ((2*h+1)^3 * (2*h+1)^3) := by ring
    _ ≤ (9 * h^2) * (2 * (h+1)) * ((2*h+1)^3 * (2 * ((2*h+1)^3 - 1))) := by gcongr
    _ = _ := by ring

private lemma rows_fit {h X Y : ℕ} (hh : 1 ≤ h) (le : Y ≤ (2*h+1)^18) :
    Y * X ≤ 2*h * ((h+1) * (2*h+1)^10) * (8*(2*h+1)^6 * X) := by
  have h1 : (2*h+1)^2 ≤ 16 * (h * (h+1)) := by nlinarith
  calc Y * X ≤ (2*h+1)^18 * X := Nat.mul_le_mul_right X le
    _ = (2*h+1)^2 * ((2*h+1)^16 * X) := by ring
    _ ≤ 16 * (h * (h+1)) * ((2*h+1)^16 * X) := Nat.mul_le_mul_right _ h1
    _ = _ := by ring

/-- The number of points for `J` passes and `B` bits per digit. -/
private lemma points_at {B J M g k d T b : ℕ} (hd : 0 < d) (hB : 1 ≤ B) (hJ : 1 ≤ J) (hg : 1 ≤ g)
    (hM : 32 * M ≤ 2^(9*B)) (fit : (g+1) * (J * 2^(18*B+82)) ≤ d)
    (long : ((J-1) * g + 1) * (J * 2^(18*B+82)) ≤ T) (hk : J ≤ 2^k)
    (size : B*(J*M) + 59*B + 2*k + 104 ≤ b) :
    ∃ m, StableRead hd T b m ∧ 2^(18*B) * (J*g) * (J*M*B) ≤ m := by
  obtain ⟨p, hp, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^B) (by positivity)
  have two : 2 ≤ 2^B := Nat.le_self_pow (by omega) 2
  obtain ⟨h, rfl⟩ := hp.odd_of_ne_two (two.trans_lt lo).ne'
  have : Fact (2*h+1).Prime := ⟨hp⟩
  have hh : 1 ≤ h := by omega
  have hi' : 2*h+1 ≤ 2^(B+1) := hi.trans_eq (pow_succ' 2 B).symm
  have up (k : ℕ) : (2*h+1)^k ≤ 2^((B+1)*k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hi' k
  have half1 : (2*h+1-1)/2 = h := by omega
  have half2 : (2*h+1+1)/2 = h+1 := by omega
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 3 := ⟨b-3, by omega⟩
  have room (n : ℕ) (hn : 1 ≤ n) :
      (n * (2^19 * J * (2*h+1)^18) + 1) * 4^22 ≤ n * (J * 2^(18*B+82)) := by
    have h1 := up 18
    have h2 : 1 ≤ n * (2^19 * J * 2^((B+1)*18)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc _ ≤ (n * (2^19 * J * 2^((B+1)*18)) + n * (2^19 * J * 2^((B+1)*18))) * 4^22 := by gcongr
      _ = _ := by rw [show 18*B+82 = (B+1)*18 + 64 by ring, pow_add]; ring
  refine ⟨_, points (p := 2*h+1) (M := M) hB hJ hg lo.le ?_ hd ((room _ (by omega)).trans fit)
    ((room _ (by omega)).trans long) ?_, ?_⟩
  · rw [half1, half2, Nat.add_sub_cancel]
    have h1 : 2^(9*B) ≤ (2*h+1)^9 := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left lo.le 9
    have := tests_fit hh
    omega
  · have e : 2^42 * (2^k)^2 * 2^((B+1)*59) * 2^(B*(J*M)) = 2^(42 + k*2 + (B+1)*59 + B*(J*M)) := by
      rw [pow_add, pow_add, pow_add, pow_mul 2 k 2]
    refine le_trans ?_ (e.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2))
      (up 59))
  · rw [half2, Nat.add_sub_cancel]
    refine Nat.mul_le_mul_right _ (rows_fit hh ?_)
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left lo.le 18

/-- The bound with one pass. -/
theorem one_pass {d T b : ℕ} (hd : 0 < d) (hd' : 2^101 ≤ d) (hT : 2^101 ≤ T) (hb : 328 ≤ b) :
    ∃ m, StableRead hd T b m ∧
      d * min ((min d T).sqrt * (Nat.log 2 (min d T) + 1)) (b+1) ≤ 2^147 * m := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min d T := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 τ := ⟨_, rfl⟩
  rw [← hτ, ← hl]
  have τ1 : 2^101 ≤ τ := hτ ▸ le_min hd' hT
  have l0 : 101 ≤ l := hl ▸ Nat.le_log_of_pow_le (by norm_num) τ1
  have l1 : 2^l ≤ τ := hl ▸ Nat.pow_log_le_self 2 (by omega)
  have l2 : τ < 2^(l+1) := hl ▸ Nat.lt_pow_succ_log_self (by norm_num) τ
  obtain ⟨B, hB⟩ : ∃ B, B = min ((l-83)/18) ((b-208)/120) := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by omega
  have Bl : 18*B + 83 ≤ l := by omega
  have Bb : 120*B + 208 ≤ b := by omega
  have τB : 2^(18*B+83) ≤ τ := (Nat.pow_le_pow_right (by norm_num) Bl).trans l1
  have dτ : τ ≤ d := hτ ▸ min_le_left _ _
  have Tτ : τ ≤ T := hτ ▸ min_le_right _ _
  obtain ⟨M, hM⟩ : ∃ M, M = min (2^(9*B-5)) ((b - 59*B - 104)/B) := ⟨_, rfl⟩
  have M5 : M ≤ 2^(9*B-5) := hM ▸ min_le_left _ _
  have Mb : M * B ≤ b - 59*B - 104 :=
    (Nat.mul_le_mul_right B (hM ▸ min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have e9 : 32 * 2^(9*B-5) = 2^(9*B) := by
    rw [show 9*B = (9*B-5) + 5 by omega, pow_add, Nat.add_sub_cancel]; ring
  obtain ⟨X, hX⟩ : ∃ X, X = 2^(18*B+82) := ⟨_, rfl⟩
  have pos : 0 < X := hX ▸ by positivity
  have two : 2 * X ≤ τ := by
    have : 2^(18*B+83) = 2 * X := by rw [hX, pow_succ]; ring
    omega
  obtain ⟨g, hg⟩ : ∃ g, d / X = g + 1 := by
    have : 2 ≤ d / X := (Nat.le_div_iff_mul_le pos).mpr (two.trans dτ)
    exact ⟨d / X - 1, by omega⟩
  have g1 : 1 ≤ g := by
    have : 2 ≤ d / X := (Nat.le_div_iff_mul_le pos).mpr (two.trans dτ)
    omega
  have fit : (g+1) * X ≤ d := hg ▸ Nat.div_mul_le_self _ _
  have dn : d ≤ 3 * g * X := by
    have h1 : d < (g+1+1) * X := by
      rw [← hg, mul_comm]; exact Nat.lt_mul_div_succ d pos
    have h2 : (g+1+1) * X ≤ 3 * g * X := Nat.mul_le_mul_right _ (by omega)
    omega
  have fit' : (g+1) * (1 * 2^(18*B+82)) ≤ d := by rw [one_mul, ← hX]; exact fit
  have long : ((1-1) * g + 1) * (1 * 2^(18*B+82)) ≤ T := by
    rw [Nat.sub_self, zero_mul, zero_add, one_mul, one_mul, ← hX]
    omega
  have size : B*(1*M) + 59*B + 2*0 + 104 ≤ b := by
    rw [one_mul, mul_comm B M]
    omega
  obtain ⟨m, hm, hm'⟩ :=
    points_at (M := M) (k := 0) hd B1 le_rfl g1 (by omega) fit' long le_rfl size
  refine ⟨m, hm, ?_⟩
  have key : min (τ.sqrt * (l+1)) (b+1) ≤ 2^63 * (M*B) := by
    rcases min_choice (2^(9*B-5)) ((b - 59*B - 104)/B) with c | c
    · rw [c] at hM
      have M1 : 1 ≤ M := hM ▸ Nat.one_le_two_pow
      rcases min_choice ((l-83)/18) ((b-208)/120) with c | c
      · rw [c] at hB
        have h1 : τ.sqrt < 2^(9*B+51) := by
          rw [Nat.sqrt_lt']
          refine l2.trans_le ?_
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : l + 1 ≤ 2^7 * B := by omega
        calc _ ≤ τ.sqrt * (l+1) := min_le_left _ _
          _ ≤ 2^(9*B+51) * (2^7 * B) := Nat.mul_le_mul h1.le h2
          _ = _ := by
            rw [hM, show 9*B+51 = (9*B-5) + 56 by omega, pow_add]; ring
      · rw [c] at hB
        have h1 : b + 1 ≤ 2^9 * B := by omega
        have h2 : B ≤ M * B := Nat.le_mul_of_pos_left B M1
        exact (min_le_right _ _).trans (by omega)
    · rw [c] at hM
      have h1 : b - 59*B - 104 < (M+1) * B := by
        rw [hM]; exact (Nat.lt_mul_div_succ _ B1).trans_eq (mul_comm _ _)
      rw [Nat.add_mul, one_mul] at h1
      exact (min_le_right _ _).trans (by omega)
  calc _ ≤ 3 * g * X * (2^63 * (M*B)) := Nat.mul_le_mul dn key
    _ = 3 * 2^145 * (2^(18*B) * (1 * g) * (1 * M * B)) := by rw [hX, pow_add]; ring
    _ ≤ 3 * 2^145 * m := Nat.mul_le_mul_left _ hm'
    _ ≤ _ := by omega

/-- The number of bits per digit for runs that are much longer than the memory. -/
private lemma bits_for {d τ : ℕ} (hd : 2^102 ≤ d) (dτ : 2^18 * d ≤ τ) (τd : τ ≤ d^2) :
    ∃ B, 1 ≤ B ∧ Nat.log 2 (d^2/τ) + 1 ≤ 18*B + 84 ∧ 2^(18*B) * τ ≤ 2^18 * d^2 ∧
      2^(18*B+84) ≤ d ∧ d^2 ≤ 2^(18*B+84) * τ := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = d^2 / τ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 ρ := ⟨_, rfl⟩
  rw [← hρ, ← hl]
  have d0 : 0 < d := (Nat.two_pow_pos 102).trans_le hd
  have τ0 : 0 < τ := (Nat.mul_pos (Nat.two_pow_pos 18) d0).trans_le dτ
  have ρ1 : 1 ≤ ρ := hρ ▸ (Nat.le_div_iff_mul_le τ0).mpr (by rwa [one_mul])
  have ρτ : ρ * τ ≤ d^2 := hρ ▸ Nat.div_mul_le_self _ _
  have τρ : d^2 < (ρ+1) * τ := by rw [hρ, mul_comm]; exact Nat.lt_mul_div_succ _ τ0
  have ρd : 2^18 * ρ ≤ d := by
    refine Nat.le_of_mul_le_mul_right (c := d) ?_ d0
    calc 2^18 * ρ * d = ρ * (2^18 * d) := by ring
      _ ≤ ρ * τ := Nat.mul_le_mul_left _ dτ
      _ ≤ d * d := ρτ.trans_eq (pow_two d)
  have l1 : 2^l ≤ ρ := hl ▸ Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp ρ1)
  have l2 : ρ < 2^(l+1) := hl ▸ Nat.lt_pow_succ_log_self (by norm_num) ρ
  clear hρ hl
  obtain ⟨B, hB⟩ : ∃ B, B = (l-84)/18 + 1 := ⟨_, rfl⟩
  have lB : l + 1 ≤ 18*B + 84 := by omega
  have Bl : B = 1 ∨ 18*B + 66 ≤ l := by omega
  refine ⟨B, hB ▸ Nat.le_add_left _ _, lB, ?_, ?_, ?_⟩
  · rcases Bl with rfl | one
    · exact Nat.mul_le_mul_left _ τd
    · have h1 : 2^(18*B) ≤ ρ := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans l1
      exact (Nat.mul_le_mul_right _ h1).trans (ρτ.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
  · rcases Bl with rfl | one
    · exact hd
    · calc 2^(18*B+84) ≤ 2^(18+l) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2^18 * 2^l := pow_add _ _ _
        _ ≤ 2^18 * ρ := Nat.mul_le_mul_left _ l1
        _ ≤ d := ρd
  · exact τρ.le.trans (Nat.mul_le_mul_right τ
      (l2.trans_le (Nat.pow_le_pow_right (by norm_num) lB)))

/-- The number of points for several passes and one bank per pass or more. -/
private lemma points_long {B d T b : ℕ} (hd : 0 < d) (hB : 1 ≤ B) (room : 2^(18*B+84) ≤ d)
    (long : d^2 ≤ 2^(18*B+84) * T) (hb : d.sqrt * (Nat.log 2 d + 1) ≤ b) :
    ∃ m J, StableRead hd T b m ∧ d * (J * 2^(9*B-5) * B) ≤ 3 * 2^82 * m ∧
      (d < 2 * J * 2^(18*B+84) ∨ b + 1 ≤ 4 * (J * 2^(9*B-5) * B)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.log 2 d := ⟨_, rfl⟩
  rw [← hn] at hb
  have nB : 18*B + 84 ≤ n := hn ▸ Nat.le_log_of_pow_le (by norm_num) room
  have dn : d < 2^(n+1) := hn ▸ Nat.lt_pow_succ_log_self (by norm_num) d
  have root : 2^(9*B+42) ≤ d.sqrt := Nat.le_sqrt'.mpr (by
    rw [← pow_mul, show (9*B+42)*2 = 18*B+84 by ring]; exact room)
  clear hn
  have large : 2^51 * (n+1) ≤ b := (Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans root)).trans hb
  obtain ⟨M, hM⟩ : ∃ M, M = 2^(9*B-5) := ⟨_, rfl⟩
  have e9 : 32 * M = 2^(9*B) := by
    rw [hM, show 9*B = (9*B-5) + 5 by omega, pow_add, Nat.add_sub_cancel]; ring
  have Mr : M ≤ d.sqrt := hM ▸ (Nat.pow_le_pow_right (by norm_num) (by omega)).trans root
  have MB0 : 0 < 2 * (M*B) := by rw [hM]; positivity
  rw [← hM]
  clear hM root
  have MBb : 2 * (M*B) ≤ b := by
    calc 2 * (M*B) = M * (2*B) := by ring
      _ ≤ d.sqrt * (n+1) := Nat.mul_le_mul Mr (by omega)
      _ ≤ b := hb
  clear Mr hb
  obtain ⟨X, hX⟩ : ∃ X, X = 2^(18*B+82) := ⟨_, rfl⟩
  have X4 : 2^(18*B+84) = 4 * X := by rw [hX, show 18*B+84 = (18*B+82) + 2 by ring, pow_add]; ring
  have X0 : 0 < X := hX ▸ by positivity
  rw [X4] at room long ⊢
  have X40 : 0 < 4 * X := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀, J₀ = d / (4*X) := ⟨_, rfl⟩
  have J1 : 1 ≤ J₀ := hJ₀ ▸ (Nat.le_div_iff_mul_le X40).mpr (by rwa [one_mul])
  have Jd : J₀ * (4*X) ≤ d := hJ₀ ▸ Nat.div_mul_le_self _ _
  have dJ : d < (J₀+1) * (4*X) := by rw [hJ₀, mul_comm]; exact Nat.lt_mul_div_succ d X40
  clear hJ₀
  obtain ⟨J, hJ⟩ : ∃ J, J = min J₀ (b / (2 * (M*B))) := ⟨_, rfl⟩
  have J1' : 1 ≤ J := hJ ▸ le_min J1 ((Nat.le_div_iff_mul_le MB0).mpr (by rwa [one_mul]))
  have JJ : J ≤ J₀ := hJ ▸ min_le_left _ _
  have Jb : J * (2 * (M*B)) ≤ b :=
    (Nat.mul_le_mul_right _ (hJ ▸ min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have JX : 4 * (J*X) ≤ d := by
    calc 4 * (J*X) = J * (4*X) := by ring
      _ ≤ J₀ * (4*X) := Nat.mul_le_mul_right _ JJ
      _ ≤ d := Jd
  have JX0 : 0 < J*X := Nat.mul_pos J1' X0
  have four : 4 ≤ d / (J*X) := (Nat.le_div_iff_mul_le JX0).mpr JX
  obtain ⟨g, hg⟩ : ∃ g, d / (J*X) = g + 1 := ⟨d / (J*X) - 1, by omega⟩
  have g1 : 1 ≤ g := by omega
  have fit : (g+1) * (J*X) ≤ d := hg ▸ Nat.div_mul_le_self _ _
  have dg : d < (g+1+1) * (J*X) := by rw [← hg, mul_comm]; exact Nat.lt_mul_div_succ d JX0
  have dg' : d ≤ 3 * g * (J*X) := dg.le.trans (Nat.mul_le_mul_right _ (by omega))
  have long' : ((J-1) * g + 1) * (J*X) ≤ T := by
    have h1 : (J-1) * g + 1 ≤ J * g := by
      obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J-1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.succ_mul]
      omega
    have h2 : J₀ * d ≤ T := by
      refine Nat.le_of_mul_le_mul_left (c := 4*X) ?_ X40
      calc 4*X * (J₀ * d) = J₀ * (4*X) * d := by ring
        _ ≤ d * d := Nat.mul_le_mul_right d Jd
        _ ≤ _ := pow_two d ▸ long
    calc _ ≤ J * g * (J*X) := Nat.mul_le_mul_right _ h1
      _ = J * (g * (J*X)) := mul_assoc _ _ _
      _ ≤ J₀ * d := Nat.mul_le_mul JJ ((Nat.mul_le_mul_right _ (Nat.le_succ g)).trans fit)
      _ ≤ T := h2
  have Jk : J ≤ 2^(n+1) := (JJ.trans ((Nat.le_mul_of_pos_right J₀ X40).trans Jd)).trans dn.le
  have size : B*(J*M) + 59*B + 2*(n+1) + 104 ≤ b := by
    have : J * (2 * (M*B)) = 2 * (B*(J*M)) := by ring
    clear dn Jk e9
    omega
  obtain ⟨m, hm, hm'⟩ := points_at (T := T) hd hB J1' g1 e9.le (hX ▸ fit) (hX ▸ long') Jk size
  refine ⟨m, J, hm, ?_, ?_⟩
  · calc _ ≤ 3 * g * (J*X) * (J*M*B) := Nat.mul_le_mul_right _ dg'
      _ = 3 * 2^82 * (2^(18*B) * (J*g) * (J*M*B)) := by rw [hX, pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hm'
  · rcases min_choice J₀ (b / (2 * (M*B))) with c | c
    · rw [c] at hJ
      rw [hJ]
      exact Or.inl (dJ.trans_le (Nat.mul_le_mul_right _ (by omega)))
    · rw [c] at hJ
      have h1 : b < 2 * (M*B) * (J+1) := by rw [hJ]; exact Nat.lt_mul_div_succ b MB0
      have h2 : 2 * (M*B) * (J+1) ≤ 2 * (M*B) * (2*J) := Nat.mul_le_mul_left _ (by omega)
      have h3 : 2 * (M*B) * (2*J) = 4 * (J*M*B) := by ring
      exact Or.inr (by omega)

/-- The bound with several passes, for runs that are much longer than the memory. -/
theorem passes {d T b : ℕ} (hd : 0 < d) (hd' : 2^102 ≤ d) (hT : 2^18 * d ≤ T)
    (hb : d.sqrt * (Nat.log 2 d + 1) ≤ b) :
    ∃ m, StableRead hd T b m ∧ d * min ((min T (d^2)).sqrt *
      (Nat.log 2 (d^2 / min T (d^2)) + 1)) (b+1) ≤ 2^190 * m := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min T (d^2) := ⟨_, rfl⟩
  rw [← hτ]
  have τT : τ ≤ T := hτ ▸ min_le_left _ _
  have dτ : 2^18 * d ≤ τ := hτ ▸ le_min hT (by
    rw [pow_two]
    exact Nat.mul_le_mul_right d ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hd'))
  obtain ⟨B, hB, lB, up, room, long⟩ := bits_for hd' dτ (hτ ▸ min_le_right _ _)
  obtain ⟨m, J, hm, hm', J2⟩ :=
    points_long hd hB room (long.trans (Nat.mul_le_mul_left _ τT)) hb
  refine ⟨m, hm, ?_⟩
  have key : min (τ.sqrt * (Nat.log 2 (d^2/τ) + 1)) (b+1) ≤ 2^106 * (J * 2^(9*B-5) * B) := by
    rcases J2 with h2 | h2
    · have h1 : τ.sqrt * 2^(9*B) ≤ 2^9 * d := by
        refine (Nat.pow_le_pow_iff_left (two_ne_zero)).mp ?_
        calc (τ.sqrt * 2^(9*B))^2 = 2^(18*B) * τ.sqrt^2 := by
              rw [mul_pow, ← pow_mul, show 9*B*2 = 18*B by ring, mul_comm]
          _ ≤ 2^(18*B) * τ := Nat.mul_le_mul_left _ (Nat.sqrt_le' τ)
          _ ≤ 2^18 * d^2 := up
          _ = _ := by ring
      have h3 : τ.sqrt ≤ 2^99 * (J * 2^(9*B-5)) := by
        refine Nat.le_of_mul_le_mul_right (c := 2^(9*B)) ?_ (by positivity)
        calc _ ≤ 2^9 * (2 * J * 2^(18*B+84)) := h1.trans (Nat.mul_le_mul_left _ h2.le)
          _ = _ := by
            rw [show 18*B+84 = (9*B-5) + 9*B + 89 by omega, pow_add, pow_add]; ring
      calc _ ≤ τ.sqrt * (Nat.log 2 (d^2/τ) + 1) := min_le_left _ _
        _ ≤ 2^99 * (J * 2^(9*B-5)) * (2^7 * B) := Nat.mul_le_mul h3 (by omega)
        _ = _ := by ring
    · refine (min_le_right _ _).trans (h2.trans (Nat.mul_le_mul_right _ ?_))
      norm_num
  calc _ ≤ d * (2^106 * (J * 2^(9*B-5) * B)) := Nat.mul_le_mul_left _ key
    _ = 2^106 * (d * (J * 2^(9*B-5) * B)) := by ring
    _ ≤ 2^106 * (3 * 2^82 * m) := Nat.mul_le_mul_left _ hm'
    _ = 3 * 2^188 * m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

end Threshold.Lower
