module

public import Threshold.Lower.Rules
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The numbers of the rows: the comparison of digits, and the data channel that selects a row. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

/-- The place value of digit `j` in a sequence of `n` digits. The first digit is the leading one. -/
def power (n q : ℕ) (j : Fin n) : ℤ := (q:ℤ)^(n-1-j)

private lemma tail_sum {M q : ℕ} (j : Fin M) {n : ℕ} (hn : n ≤ M) :
    ∑ h ∈ range n with j.val < h, ((q:ℤ)^(M-h) - (q:ℤ)^(M-1-h)) =
      if j.val < n then (q:ℤ)^(M-1-j) - (q:ℤ)^(M-n) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, filter_insert]
    split
    next h =>
      rw [sum_insert (by simp), ih (by omega), ite_eq_left h, ite_eq_left (by omega),
        show M - 1 - n = M - (n+1) by omega]
      ring
    next h =>
      rw [ih (by omega), ite_eq_right h]
      split
      next k =>
        have : n = j := by omega
        rw [show M - (n+1) = M - 1 - j by omega, sub_self]
      next => rfl

private lemma digit_le {M q : ℕ} {a : ℕ} (ha : a < q) (h : Fin M) :
    (a:ℤ) * power M q h ≤ (q:ℤ)^(M-h) - (q:ℤ)^(M-1-h) := by
  have : (a:ℤ) ≤ q - 1 := by omega
  have e : (q:ℤ)^(M-h) = q * power M q h := by
    rw [power, ← pow_succ']; congr 1; have := h.isLt; omega
  have w0 : 0 ≤ power M q h := pow_nonneg (Int.natCast_nonneg _) _
  rw [e]
  have := mul_le_mul_of_nonneg_right this w0
  unfold power at this ⊢
  linarith

/-- After the earlier digits are removed, comparisons with multiples of the place value give the
digit. -/
private lemma power_rule {M q : ℕ} {a : Fin M → ℕ} (ha : ∀ j, a j < q) (j : Fin M) (i : ℕ) :
    0 ≤ (∑ h, (a h:ℤ) * power M q h - ∑ h with h < j, (a h:ℤ) * power M q h) - i * power M q j ↔
      i ≤ a j := by
  have q0 : (0:ℤ) < q := by exact_mod_cast (Nat.zero_le _).trans_lt (ha j)
  have w0 (h : Fin M) : 0 < power M q h := pow_pos q0 _
  have split : ∑ h, (a h:ℤ) * power M q h - ∑ h with h < j, (a h:ℤ) * power M q h =
      a j * power M q j + ∑ h with j < h, (a h:ℤ) * power M q h := by
    rw [← sum_filter_add_sum_filter_not univ (fun h => h < j), add_sub_cancel_left,
      show ({h | ¬ h < j} : Finset (Fin M)) = insert j ({h | j < h} : Finset (Fin M)) by
        ext h; simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt]
        rw [le_iff_eq_or_lt, eq_comm],
      sum_insert (by simp)]
  have pos : 0 ≤ ∑ h with j < h, (a h:ℤ) * power M q h :=
    sum_nonneg fun h _ => mul_nonneg (Int.natCast_nonneg _) (w0 h).le
  have lt : ∑ h with j < h, (a h:ℤ) * power M q h < power M q j := by
    calc _ ≤ ∑ h : Fin M with j < h, ((q:ℤ)^(M-h) - (q:ℤ)^(M-1-h)) :=
          sum_le_sum fun h _ => digit_le (ha h) h
      _ = ∑ h ∈ range M with j.val < h, ((q:ℤ)^(M-h) - (q:ℤ)^(M-1-h)) := by
          rw [sum_filter, sum_filter, ← Fin.sum_univ_eq_sum_range
            (fun h => if j.val < h then ((q:ℤ)^(M-h) - (q:ℤ)^(M-1-h)) else 0)]
          rfl
      _ < _ := by
          rw [tail_sum j le_rfl, ite_eq_left j.isLt, Nat.sub_self, pow_zero, power]
          linarith
  rw [split]
  constructor
  · intro h
    by_contra k
    have : (a j:ℤ) + 1 ≤ i := by omega
    have := mul_le_mul_of_nonneg_right this (w0 j).le
    linarith
  · intro h
    have : (i:ℤ) ≤ a j := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right this (w0 j).le
    linarith

private lemma power_sum {M q : ℕ} {a : Fin M → ℕ} (ha : ∀ j, a j < q) :
    0 ≤ ∑ h, (a h:ℤ) * power M q h ∧ ∑ h, (a h:ℤ) * power M q h ≤ (q:ℤ)^M := by
  refine ⟨sum_nonneg fun h _ => mul_nonneg (Int.natCast_nonneg _)
    (pow_nonneg (Int.natCast_nonneg _) _), ?_⟩
  calc _ ≤ ∑ h : Fin M, ((q:ℤ)^(M-h) - (q:ℤ)^(M-1-h)) := sum_le_sum fun h _ => digit_le (ha h) h
    _ = ∑ h ∈ range M, ((q:ℤ)^(M-h) - (q:ℤ)^(M-(h+1))) := by
      rw [Fin.sum_univ_eq_sum_range (fun h => (q:ℤ)^(M-h) - (q:ℤ)^(M-1-h))]
      exact sum_congr rfl fun h _ => by rw [show M - (h+1) = M - 1 - h by omega]
    _ ≤ _ := by
      rw [sum_range_sub' (fun h => (q:ℤ)^(M-h))]
      simp

/-- The digits are ordered by their pass and then by their test. -/
def Earlier {J M : ℕ} (h f : Fin J × Fin M) : Prop := h.1 < f.1 ∨ h.1 = f.1 ∧ h.2 < f.2

private lemma earlier_iff {J M : ℕ} (h f : Fin J × Fin M) :
    Earlier h f ↔ finProdFinEquiv h < finProdFinEquiv f := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  obtain ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ := f
  change (i < i' ∨ (⟨i, hi⟩ : Fin J) = ⟨i', hi'⟩ ∧ j < j') ↔ j + M * i < j' + M * i'
  rw [Fin.mk.injEq]
  rcases lt_trichotomy i i' with h | rfl | h
  · have : M * (i+1) ≤ M * i' := Nat.mul_le_mul_left M h
    rw [Nat.mul_succ] at this
    constructor <;> intro <;> omega
  · omega
  · have : M * (i'+1) ≤ M * i := Nat.mul_le_mul_left M h
    rw [Nat.mul_succ] at this
    constructor <;> intro <;> omega

/-- The place value of the digit that pass `h.1` finds in test `h.2`. -/
def worth (J M q : ℕ) (h : Fin J × Fin M) : ℤ := power (J*M) q (finProdFinEquiv h)

section digits

variable {J M q : ℕ} {a : Fin J × Fin M → ℕ}

lemma worth_nonneg (h : Fin J × Fin M) : 0 ≤ worth J M q h := pow_nonneg (Int.natCast_nonneg _) _

/-- After the earlier digits are removed, comparisons with multiples of the place value give the
digit. -/
lemma digit_rule (ha : ∀ h, a h < q) (f : Fin J × Fin M) (i : ℕ) [DecidablePred (Earlier · f)] :
    0 ≤ (∑ h, (a h:ℤ) * worth J M q h - ∑ h with Earlier h f, (a h:ℤ) * worth J M q h) -
      i * worth J M q f ↔ i ≤ a f := by
  have := power_rule (a := fun k => a (finProdFinEquiv.symm k)) (fun k => ha _)
    (finProdFinEquiv f) i
  rw [Equiv.symm_apply_apply] at this
  rw [← this]
  have e1 : ∑ h, (a h:ℤ) * worth J M q h =
      ∑ k, (a (finProdFinEquiv.symm k):ℤ) * power (J*M) q k :=
    Fintype.sum_equiv finProdFinEquiv _ _ fun h => by rw [Equiv.symm_apply_apply]; rfl
  have e2 : ∑ h with Earlier h f, (a h:ℤ) * worth J M q h =
      ∑ k with k < finProdFinEquiv f, (a (finProdFinEquiv.symm k):ℤ) * power (J*M) q k :=
    sum_equiv finProdFinEquiv (fun h => by
      simp only [mem_filter, mem_univ, true_and, earlier_iff]) fun h _ => by
        rw [Equiv.symm_apply_apply]; rfl
  rw [e1, e2]
  rfl

lemma worth_sum (ha : ∀ h, a h < q) :
    0 ≤ ∑ h, (a h:ℤ) * worth J M q h ∧ ∑ h, (a h:ℤ) * worth J M q h ≤ (q:ℤ)^(J*M) := by
  have := power_sum (a := fun k => a (finProdFinEquiv.symm k)) (fun k => ha _)
  rwa [show ∑ h, (a h:ℤ) * worth J M q h =
      ∑ k, (a (finProdFinEquiv.symm k):ℤ) * power (J*M) q k from
    Fintype.sum_equiv finProdFinEquiv _ _ fun h => by rw [Equiv.symm_apply_apply]; rfl]

end digits

section data

variable {p : ℕ} [Fact p.Prime] {J g : ℕ}

/-- The position of a test: its offset, slope, intercept and epoch. -/
abbrev Pos (p : ℕ) := Fin 4 × Fin 3 → ZMod p

/-- The frame at a position, in the block `s`, the layer `l` and the bank `k`. -/
def place (a : Pos p) (s l k : ℤ) : Frame :=
  ⟨dig fun i => a (0,i), s, l, dig fun i => a (1,i), dig fun i => a (2,i), 0, dig fun i => a (3,i),
    k⟩

/-- A shift of a row by blocks, layers and banks. -/
abbrev Shift (p J g : ℕ) := Fin (8*p^6) × Fin J × Fin g

/-- The lags at which the tests read the data. -/
def dataLag (p J g : ℕ) [Fact p.Prime] (e : Pos p × Shift p J g) : ℤ :=
  (place e.1 e.2.1 e.2.2.1 (e.2.2.2+1)).time p J

lemma horizon_pos (hJ : 0 < J) : 0 < horizon p J := by
  have : 0 < (p:ℤ)^18 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 18
  have : (0:ℤ) < J := by exact_mod_cast hJ
  unfold horizon
  positivity

private lemma lag_proper (a : Pos p) (s : Fin (8*p^6)) (l : Fin J) (k : ℤ) :
    Proper p J (place a s l k) :=
  ⟨dig_range _, ⟨Int.natCast_nonneg _, by
      have : ((s:ℕ):ℤ) < ((8*p^6 : ℕ):ℤ) := Int.ofNat_lt.mpr s.isLt
      exact this.trans_eq (by push_cast; ring)⟩, Plan.pass_range l, dig_range _,
    dig_range _, Or.inl rfl, dig_range _⟩

private lemma test_place (hJ : 0 < J) (a : Pos p) (k : ℤ) : Proper p J (place a 0 0 k) :=
  ⟨dig_range _, ⟨le_rfl, mul_pos (by norm_num)
    (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 6)⟩, ⟨le_rfl, Int.natCast_pos.mpr hJ⟩,
    dig_range _, dig_range _, Or.inl rfl, dig_range _⟩

/-- The data channel for the plane `α` and the shift `r`. It repeats in every pass. -/
noncomputable def data (α : Pos p) (r : Shift p J g) : ℤ → ℤ :=
  cyclic (bits (fun e : Pos p × Pos p => α ⬝ᵥ (e.2 - e.1) = 1)
    fun e => (place e.1 0 0 0).time p J - dataLag p J g (e.2, r)) (period p J g)

lemma data_binary (α : Pos p) (r : Shift p J g) : Binary (data α r) := cyclic_binary _ _

open Classical in
/-- A test sees the data of its own row only. -/
lemma data_at (α a b : Pos p) (r r' : Shift p J g) (i : ℤ) :
    data α r ((place b 0 0 (g*i)).time p J - dataLag p J g (a, r')) =
      if r' = r ∧ α ⬝ᵥ (a - b) = 1 then 1 else 0 := by
  obtain ⟨s, l, k⟩ := r
  obtain ⟨s', l', k'⟩ := r'
  have hJ : 0 < J := (Nat.zero_le _).trans_lt l.isLt
  have bank : (place b 0 0 (g*i)).time p J = (place b 0 0 0).time p J + i * period p J g := by
    have : place b 0 0 (g*i) = (place b 0 0 0).shift 0 (g*i) := by simp [place, Frame.shift]
    rw [this, time_shift]
    unfold period
    ring
  split
  next h =>
    obtain ⟨e, h⟩ := h
    rw [Prod.mk.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    refine cyclic_one.mpr ⟨i, bits_one.mpr ⟨(b, a), h, ?_⟩⟩
    rw [bank]
    ring
  next h =>
    refine (cyclic_binary _ _ _).resolve_right fun on => h ?_
    obtain ⟨m, hm⟩ := cyclic_one.mp on
    obtain ⟨⟨b₁, a₁⟩, h1, h2⟩ := bits_one.mp hm
    have h2 : (place b₁ 0 0 0 - place a₁ s l (k+1)).time p J =
        ((place b 0 0 0 - place a s' l' (k'+1)).shift 0 (g*(i-m))).time p J := by
      rw [time_shift, time_sub, time_sub]
      rw [bank] at h2
      unfold dataLag period at h2
      linear_combination h2
    have c : Close p J (place b₁ 0 0 0 - place a₁ s l (k+1))
        ((place b 0 0 0 - place a s' l' (k'+1)).shift 0 (g*(i-m))) := by
      have c := ((test_place hJ b₁ 0).sub (lag_proper a₁ s l (k+1))).close
        ((test_place hJ b 0).sub (lag_proper a s' l' (k'+1)))
      refine ⟨c.u, c.s, ?_, c.x, c.y, c.r, c.c⟩
      have := c.l
      change |(0 - (l:ℤ)) - ((0 - (l':ℤ)) + 0)| < 2 * J
      rwa [add_zero]
    have e := time_inj c h2
    have es : 0 - (s:ℤ) = 0 - (s':ℤ) := congrArg Frame.s e
    have el : 0 - (l:ℤ) = 0 - (l':ℤ) + 0 := congrArg Frame.l e
    have ek : 0 - ((k:ℤ)+1) = 0 - ((k':ℤ)+1) + g*(i-m) := congrArg Frame.k e
    have im : i - m = 0 := by
      have h3 : (k:ℤ) < g := by exact_mod_cast k.isLt
      have h4 : (k':ℤ) < g := by exact_mod_cast k'.isLt
      have h5 : (0:ℤ) ≤ k := Int.natCast_nonneg _
      have h6 : (0:ℤ) ≤ k' := Int.natCast_nonneg _
      have h7 : |i - m| < 1 := by
        by_contra no
        have : (g:ℤ) * 1 ≤ g * |i - m| := mul_le_mul_of_nonneg_left (not_lt.mp no) (by omega)
        rw [← abs_of_nonneg (show (0:ℤ) ≤ g by omega), ← abs_mul,
          show (g:ℤ) * (i-m) = k' - k by linear_combination -ek, mul_one,
          abs_of_nonneg (show (0:ℤ) ≤ g by omega)] at this
        have : |(k':ℤ) - k| < g := abs_lt.mpr ⟨by omega, by omega⟩
        omega
      exact Int.abs_lt_one_iff.mp h7
    rw [im, mul_zero] at ek
    refine ⟨?_, ?_⟩
    · rw [Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    · have key (n : Fin 4) (v : Frame → Fin 3 → ℤ)
          (h1 : v (place b₁ 0 0 0 - place a₁ s l (k+1)) =
            fun i => dig (fun i => b₁ (n,i)) i - dig (fun i => a₁ (n,i)) i)
          (h2 : v ((place b 0 0 0 - place a s' l' (k'+1)).shift 0 (g*(i-m))) =
            fun i => dig (fun i => b (n,i)) i - dig (fun i => a (n,i)) i) :
          (fun i => b₁ (n,i)) - (fun i => a₁ (n,i)) = (fun i => b (n,i)) - (fun i => a (n,i)) := by
        rw [← res_sub, ← res_sub, ← h1, ← h2, e]
      have eq : a₁ - b₁ = a - b := by
        rw [← neg_sub b₁, ← neg_sub b, neg_inj]
        funext ⟨n, i⟩
        have : (fun i => b₁ (n,i)) - (fun i => a₁ (n,i)) =
            (fun i => b (n,i)) - (fun i => a (n,i)) := by
          fin_cases n
          · exact key 0 Frame.u rfl rfl
          · exact key 1 Frame.x rfl rfl
          · exact key 2 Frame.y rfl rfl
          · exact key 3 Frame.c rfl rfl
        exact congrFun this i
      rw [← eq]
      exact h1

lemma dataLag_inj : Function.Injective (dataLag p J g) := by
  rintro ⟨a, s, l, k⟩ ⟨a', s', l', k'⟩ h
  have e := time_inj ((lag_proper a s l (k+1)).small.close (lag_proper a' s' l' (k'+1)).small) h
  have hs : (s:ℤ) = s' := congrArg Frame.s e
  have hl : (l:ℤ) = l' := congrArg Frame.l e
  have hk : (k:ℤ) + 1 = k' + 1 := congrArg Frame.k e
  have ha : a = a' := by
    funext ⟨n, i⟩
    have : (fun i => a (n,i)) = (fun i => a' (n,i)) := by
      apply dig_inj
      fin_cases n
      · exact congrArg Frame.u e
      · exact congrArg Frame.x e
      · exact congrArg Frame.y e
      · exact congrArg Frame.c e
    exact congrFun this i
  rw [ha, Fin.ext (show s.val = s'.val by omega), Fin.ext (show l.val = l'.val by omega),
    Fin.ext (show k.val = k'.val by omega)]

lemma dataLag_range {N : ℕ} (hN : (g+1) * horizon p J ≤ N) (e : Pos p × Shift p J g) :
    1 ≤ dataLag p J g e ∧ dataLag p J g e ≤ N := by
  obtain ⟨a, s, l, k⟩ := e
  obtain ⟨h1, h2⟩ := (lag_proper a s l 0).time_range rfl
  have H := horizon_pos (p := p) ((Nat.zero_le _).trans_lt l.isLt)
  have hk : (k:ℤ) + 1 ≤ g := by exact_mod_cast k.isLt
  have hk0 : (0:ℤ) ≤ k := Int.natCast_nonneg _
  have e : dataLag p J g (a, s, l, k) = (place a s l 0).time p J + (k+1) * horizon p J := by
    have : place a s l (k+1) = (place a s l 0).shift 0 (k+1) := by simp [place, Frame.shift]
    rw [dataLag, this, time_shift]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_right hk H.le
  constructor <;> nlinarith

/-- The weights of the data channel in the tests. -/
noncomputable def dataWeight (ω : Pos p × Shift p J g → ℤ) : ℤ → ℤ := spread (dataLag p J g) ω

lemma dataWeight_le {ω : Pos p × Shift p J g → ℤ} (h : ∀ e, ω e ≤ 0) (l : ℤ) :
    dataWeight ω l ≤ 0 := by
  rcases spread_mem (dataLag p J g) ω l with z | ⟨e, z⟩
  · exact z.le
  · exact z.le.trans (h e)

/-- Outside its positions the data can only lower the sum of a test. -/
lemma data_le {ω : Pos p × Shift p J g → ℤ} (h : ∀ e, ω e ≤ 0) (α : Pos p) (r : Shift p J g)
    (N : ℕ) (t : ℤ) : ∑ l ∈ lags N, dataWeight ω l * data α r (t - l) ≤ 0 := by
  refine sum_nonpos fun l _ => mul_nonpos_of_nonpos_of_nonneg (dataWeight_le h l) ?_
  rcases data_binary α r (t-l) with z | z
  · exact z.ge
  · exact zero_le_one.trans z.ge

/-- A test receives the weights on the plane of its row. -/
lemma data_read (ω : Pos p × Shift p J g → ℤ) {N : ℕ} (hN : (g+1) * horizon p J ≤ N)
    (α b : Pos p) (hb : α ⬝ᵥ b = 0) (r : Shift p J g) (i : ℤ) :
    ∑ l ∈ lags N, dataWeight ω l * data α r ((place b 0 0 (g*i)).time p J - l) =
      ∑ a with α ⬝ᵥ a = 1, ω (a, r) := by
  classical
  rw [dataWeight, read_taps dataLag_inj (dataLag_range hN)]
  refine (sum_congr rfl fun e _ => by rw [data_at α e.1 b r e.2 i]).trans ?_
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · simp only [true_and, dotProduct_sub, hb, sub_zero]
    split <;> simp
  · intro r' _ ne
    rw [ite_eq_right fun h => ne h.1, mul_zero]

/-- The planes of the other rows cancel. -/
lemma rows_read {A : Type} [Fintype A] {α : A → Pos p} (inj : Function.Injective α)
    (ne : ∀ r, α r ≠ 0) (θ : A → ℤ) (D : ℤ) (r₀ : A) :
    ∑ x with α r₀ ⬝ᵥ x = 1, (∑ r, θ r * plane (α r) x - D) =
      (p:ℤ)^11 * θ r₀ - (p:ℤ)^11 * D := by
  classical
  have card : (#{x : Pos p | α r₀ ⬝ᵥ x = 1} : ℤ) = (p:ℤ)^11 := by
    have h := card_plane (ne r₀)
    have e : Fintype.card (Fin 4 × Fin 3) = 12 := rfl
    rw [e, pow_succ'] at h
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h
  rw [sum_sub_distrib, sum_comm, sum_const, nsmul_eq_mul, card]
  congr 1
  simp only [← mul_sum, plane_sum (ne _) (ne r₀), card]
  rw [sum_eq_single_of_mem r₀ (mem_univ _)]
  · rw [ite_eq_left rfl, mul_comm]
  · intro r _ h
    rw [ite_eq_right fun e => h (inj e), mul_zero]

end data

end Threshold.Lower
