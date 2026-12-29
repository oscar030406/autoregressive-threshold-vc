module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Frame numbers. Every coordinate ranges over less than half of its unit step, so that the
difference of two frame numbers determines the differences of all coordinates. -/

@[expose] public section

namespace Threshold.Lower

/-- Three coordinates below `p` in one number below `8 p^3`. -/
def tri (p : ℤ) (u : Fin 3 → ℤ) : ℤ := u 0 + 2*p * (u 1 + 2*p * u 2)

/-- The coordinates of a frame. -/
@[ext] structure Frame where
  /-- offset -/
  u : Fin 3 → ℤ
  /-- block -/
  s : ℤ
  /-- layer -/
  l : ℤ
  /-- slope of the line of a round -/
  x : Fin 3 → ℤ
  /-- intercept of the line of a round -/
  y : Fin 3 → ℤ
  /-- one in the second half of an epoch -/
  r : ℤ
  /-- epoch -/
  c : Fin 3 → ℤ
  /-- bank -/
  k : ℤ

/-- The number of frames in a layer of a round. -/
def layer (p : ℤ) : ℤ := 2^7 * p^9

/-- The number of frames in a bank with `J` layers per round. -/
def horizon (p J : ℤ) : ℤ := 2^19 * J * p^18

namespace Frame

/-- The number of the round. -/
def round (p : ℤ) (a : Frame) : ℤ :=
  tri p a.x + 8*p^3 * (tri p a.y + 8*p^3 * (a.r + 4 * (tri p a.c + 8*p^3 * a.k)))

/-- The number of the frame. -/
def time (p J : ℤ) (a : Frame) : ℤ :=
  tri p a.u + 8*p^3 * (a.s + 16*p^6 * (a.l + 2*J * a.round p))

instance : Sub Frame := ⟨fun a b => ⟨fun i => a.u i - b.u i, a.s - b.s, a.l - b.l,
  fun i => a.x i - b.x i, fun i => a.y i - b.y i, a.r - b.r, fun i => a.c i - b.c i, a.k - b.k⟩⟩

lemma time_sub (p J : ℤ) (a b : Frame) : (a - b).time p J = a.time p J - b.time p J := by
  change tri p (fun i => a.u i - b.u i) + 8*p^3 * ((a.s - b.s) + 16*p^6 * ((a.l - b.l) + 2*J *
    (tri p (fun i => a.x i - b.x i) + 8*p^3 * (tri p (fun i => a.y i - b.y i) + 8*p^3 *
      ((a.r - b.r) + 4 * (tri p (fun i => a.c i - b.c i) + 8*p^3 * (a.k - b.k))))))) = _
  unfold time round tri
  ring

/-- The same position `i` layers and `j` banks later. -/
def shift (a : Frame) (i j : ℤ) : Frame := { a with l := a.l + i, k := a.k + j }

lemma time_shift (p J : ℤ) (a : Frame) (i j : ℤ) :
    (a.shift i j).time p J = a.time p J + i * layer p + j * horizon p J := by
  unfold shift time round layer horizon
  ring

end Frame

private lemma carry {a b R : ℤ} (h : |a| < R) (z : a + R * b = 0) : a = 0 ∧ b = 0 := by
  have a0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-b, by linarith⟩ h
  refine ⟨a0, ?_⟩
  rw [a0, zero_add] at z
  exact (mul_eq_zero.mp z).resolve_left ((abs_nonneg _).trans_lt h).ne'

private lemma carry_abs {a b R S : ℤ} (h : |a| < R) (k : |b| < S) : |a + R * b| < R * S := by
  have r := (abs_nonneg _).trans_lt h
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  obtain ⟨k1, k2⟩ := abs_lt.mp k
  rw [abs_lt]
  constructor <;> nlinarith

private lemma tri_abs {p : ℤ} {u : Fin 3 → ℤ} (h : ∀ i, |u i| < 2*p) : |tri p u| < 8*p^3 := by
  have := carry_abs (h 0) (carry_abs (h 1) (h 2))
  calc _ < 2*p * (2*p * (2*p)) := this
    _ = _ := by ring

private lemma tri_zero {p : ℤ} {u : Fin 3 → ℤ} (h : ∀ i, |u i| < 2*p) (z : tri p u = 0) :
    ∀ i, u i = 0 := by
  obtain ⟨z0, z⟩ := carry (h 0) z
  obtain ⟨z1, z2⟩ := carry (h 1) z
  intro i
  fin_cases i
  · exact z0
  · exact z1
  · exact z2

lemma tri_range {p : ℤ} {u : Fin 3 → ℤ} (h : ∀ i, 0 ≤ u i ∧ u i < p) :
    0 ≤ tri p u ∧ tri p u < 8*p^3 := by
  have p0 : 0 < p := (h 0).1.trans_lt (h 0).2
  constructor
  · have := (h 0).1; have := (h 1).1; have := (h 2).1
    unfold tri; positivity
  · refine (le_abs_self _).trans_lt (tri_abs fun i => ?_)
    rw [abs_of_nonneg (h i).1]
    linarith [(h i).2]

namespace Frame

variable {p J : ℤ}

/-- Coordinates that differ by less than the unit steps. -/
structure Close (p J : ℤ) (a b : Frame) : Prop where
  u : ∀ i, |a.u i - b.u i| < 2*p
  s : |a.s - b.s| < 16*p^6
  l : |a.l - b.l| < 2*J
  x : ∀ i, |a.x i - b.x i| < 2*p
  y : ∀ i, |a.y i - b.y i| < 2*p
  r : |a.r - b.r| < 4
  c : ∀ i, |a.c i - b.c i| < 2*p

/-- There are no carries: close frames with the same number are equal. -/
theorem time_inj {a b : Frame} (h : Close p J a b) (e : a.time p J = b.time p J) : a = b := by
  have z : (a - b).time p J = 0 := by rw [time_sub, e, sub_self]
  obtain ⟨z1, z⟩ := carry (tri_abs h.u) z
  obtain ⟨z2, z⟩ := carry h.s z
  obtain ⟨z0, z⟩ := carry h.l z
  obtain ⟨z3, z⟩ := carry (tri_abs h.x) z
  obtain ⟨z4, z⟩ := carry (tri_abs h.y) z
  obtain ⟨z5, z⟩ := carry h.r z
  obtain ⟨z6, z7⟩ := carry (tri_abs h.c) z
  ext i
  · exact sub_eq_zero.mp (tri_zero h.u z1 i)
  · exact sub_eq_zero.mp z2
  · exact sub_eq_zero.mp z0
  · exact sub_eq_zero.mp (tri_zero h.x z3 i)
  · exact sub_eq_zero.mp (tri_zero h.y z4 i)
  · exact sub_eq_zero.mp z5
  · exact sub_eq_zero.mp (tri_zero h.c z6 i)
  · exact sub_eq_zero.mp z7

/-- The coordinates of the frames in which something happens. -/
structure Proper (p J : ℤ) (a : Frame) : Prop where
  u : ∀ i, 0 ≤ a.u i ∧ a.u i < p
  s : 0 ≤ a.s ∧ a.s < 8*p^6
  l : 0 ≤ a.l ∧ a.l < J
  x : ∀ i, 0 ≤ a.x i ∧ a.x i < p
  y : ∀ i, 0 ≤ a.y i ∧ a.y i < p
  r : a.r = 0 ∨ a.r = 1
  c : ∀ i, 0 ≤ a.c i ∧ a.c i < p

private lemma digit {a b R S : ℤ} (h : 0 ≤ a ∧ a < R) (k : 0 ≤ b ∧ b < S) :
    0 ≤ a + R * b ∧ a + R * b < R * S := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k1, k2⟩ := k
  constructor <;> nlinarith

private lemma digit_lt {a a' b b' R : ℤ} (h : 0 ≤ a ∧ a < R) (h' : 0 ≤ a') (k : b < b') :
    a + R * b < a' + R * b' := by
  have : R * (b + 1) ≤ R * b' := mul_le_mul_of_nonneg_left k (h.1.trans h.2.le)
  linarith [h.2]

variable {a b : Frame}

lemma Proper.pos (h : Proper p J a) : 0 < p := (h.u 0).1.trans_lt (h.u 0).2

private lemma Proper.block (h : Proper p J a) : 0 ≤ a.s ∧ a.s < 16*p^6 :=
  ⟨h.s.1, by have := h.s.2; have := pow_pos h.pos 6; omega⟩

private lemma Proper.level (h : Proper p J a) : 0 ≤ a.l ∧ a.l < 2*J :=
  ⟨h.l.1, by have := h.l.1; have := h.l.2; omega⟩

private lemma Proper.half (h : Proper p J a) : 0 ≤ a.r ∧ a.r < 4 := by
  rcases h.r with r | r <;> omega

lemma Proper.time_range (h : Proper p J a) (k : a.k = 0) :
    0 ≤ a.time p J ∧ a.time p J < horizon p J := by
  have := digit (tri_range h.u) (digit h.block (digit h.level (digit (tri_range h.x)
    (digit (tri_range h.y) (digit h.half (tri_range h.c))))))
  unfold time round horizon
  rw [k, mul_zero, add_zero]
  exact ⟨this.1, this.2.trans_eq (by ring)⟩

/-- In a later round every frame has a larger number. -/
lemma Proper.time_lt (h : Proper p J a) (k : Proper p J b) (l : a.round p < b.round p) :
    a.time p J < b.time p J :=
  digit_lt (tri_range h.u) (tri_range k.u).1 (digit_lt h.block k.s.1 (digit_lt h.level k.l.1 l))

/-- In one round the layer decides. -/
lemma Proper.time_lt_layer (h : Proper p J a) (k : Proper p J b) (e : a.round p = b.round p)
    (l : a.l < b.l) : a.time p J < b.time p J :=
  digit_lt (tri_range h.u) (tri_range k.u).1 (digit_lt h.block k.s.1 (by rw [e]; linarith))

/-- In one layer of a round the block decides. -/
lemma Proper.time_lt_block (h : Proper p J a) (k : Proper p J b) (e : a.round p = b.round p)
    (e' : a.l = b.l) (l : a.s < b.s) : a.time p J < b.time p J :=
  digit_lt (tri_range h.u) (tri_range k.u).1 (by rw [e, e']; linarith)

/-- Every round of a later epoch has a larger number. -/
lemma Proper.round_lt_epoch (h : Proper p J a) (k : Proper p J b) (e : a.k = b.k)
    (l : tri p a.c < tri p b.c) : a.round p < b.round p := by
  unfold round
  rw [e]
  exact digit_lt (tri_range h.x) (tri_range k.x).1 (digit_lt (tri_range h.y) (tri_range k.y).1
    (digit_lt h.half k.half.1 (by linarith)))

/-- The replays of an epoch come after its tests. -/
lemma Proper.round_lt_half (h : Proper p J a) (k : Proper p J b) (e : a.k = b.k)
    (e' : tri p a.c = tri p b.c) (l : a.r < b.r) : a.round p < b.round p := by
  unfold round
  rw [e, e']
  exact digit_lt (tri_range h.x) (tri_range k.x).1 (digit_lt (tri_range h.y) (tri_range k.y).1
    (by linarith))

/-- The first round does not belong to the second half of an epoch. -/
lemma Proper.round_pos (h : Proper p J a) (k : 0 ≤ a.k) (r : a.r = 1) : 1 ≤ a.round p := by
  have P3 : 0 < p^3 := pow_pos h.pos 3
  have P8 : 1 ≤ 8*p^3 := by omega
  have hc := (tri_range h.c).1
  have h0 : 1 ≤ a.r + 4 * (tri p a.c + 8*p^3 * a.k) := by
    have : 0 ≤ 8*p^3 * a.k := by positivity
    omega
  have h1 := le_mul_of_one_le_left (zero_le_one.trans h0) P8
  have h2 : 1 ≤ tri p a.y + 8*p^3 * (a.r + 4 * (tri p a.c + 8*p^3 * a.k)) := by
    have := (tri_range h.y).1
    omega
  have h3 := le_mul_of_one_le_left (zero_le_one.trans h2) P8
  have := (tri_range h.x).1
  unfold round
  omega

/-- After the first round there is room for a shift by less than `J` layers. -/
lemma time_late (u : ∀ i, 0 ≤ a.u i ∧ a.u i < p) (s : 0 ≤ a.s) (l : -J < a.l)
    (r : 1 ≤ a.round p) (hJ : 0 < J) : 0 < a.time p J := by
  have p0 : 0 < p := (u 0).1.trans_lt (u 0).2
  have h1 : 2*J ≤ 2*J * a.round p := le_mul_of_one_le_right (by omega) r
  have h2 : 0 < 16*p^6 * (a.l + 2*J * a.round p) := mul_pos (by positivity) (by omega)
  have h3 : 0 < 8*p^3 * (a.s + 16*p^6 * (a.l + 2*J * a.round p)) :=
    mul_pos (by positivity) (by omega)
  have := (tri_range u).1
  unfold time
  omega

/-- The coordinates of a difference of two proper frames. -/
structure Small (p J : ℤ) (v : Frame) : Prop where
  u : ∀ i, |v.u i| < p
  s : |v.s| < 8*p^6
  l : |v.l| < J
  x : ∀ i, |v.x i| < p
  y : ∀ i, |v.y i| < p
  r : |v.r| < 2
  c : ∀ i, |v.c i| < p

lemma Proper.sub (h : Proper p J a) (k : Proper p J b) : Small p J (a - b) := by
  have two {x y R : ℤ} (hx : 0 ≤ x ∧ x < R) (hy : 0 ≤ y ∧ y < R) : |x - y| < R :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨fun i => two (h.u i) (k.u i), two h.s k.s, two h.l k.l, fun i => two (h.x i) (k.x i),
    fun i => two (h.y i) (k.y i), ?_, fun i => two (h.c i) (k.c i)⟩
  change |a.r - b.r| < 2
  rcases h.r with e | e <;> rcases k.r with f | f <;> rw [e, f] <;> norm_num

lemma Proper.small (h : Proper p J a) : Small p J a := by
  have one {x R : ℤ} (hx : 0 ≤ x ∧ x < R) : |x| < R := abs_lt.mpr ⟨by linarith, hx.2⟩
  refine ⟨fun i => one (h.u i), one h.s, one h.l, fun i => one (h.x i), fun i => one (h.y i), ?_,
    fun i => one (h.c i)⟩
  rcases h.r with e | e <;> rw [e] <;> norm_num

lemma Small.close {v w : Frame} (h : Small p J v) (k : Small p J w) : Close p J v w := by
  have two {x y R S : ℤ} (hx : |x| < R) (hy : |y| < R) (e : S = 2 * R) : |x - y| < S := by
    obtain ⟨a, b⟩ := abs_lt.mp hx
    obtain ⟨c, d⟩ := abs_lt.mp hy
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨fun i => two (h.u i) (k.u i) rfl, two h.s k.s (by ring), two h.l k.l rfl,
    fun i => two (h.x i) (k.x i) rfl, fun i => two (h.y i) (k.y i) rfl, two h.r k.r (by norm_num),
    fun i => two (h.c i) (k.c i) rfl⟩

lemma Small.time_lt {v : Frame} (h : Small p J v) (k : v.k = 0) :
    |v.time p J| < horizon p J := by
  have p0 : 0 < p := (abs_nonneg _).trans_lt (h.u 0)
  have big {u : Fin 3 → ℤ} (h : ∀ i, |u i| < p) : |tri p u| < 8*p^3 :=
    tri_abs fun i => (h i).trans (by linarith)
  have hs : |v.s| < 16*p^6 := h.s.trans (by have := pow_pos p0 6; linarith)
  have hl : |v.l| < 2*J := h.l.trans (by have := (abs_nonneg _).trans_lt h.l; linarith)
  have := carry_abs (big h.u) (carry_abs hs (carry_abs hl (carry_abs (big h.x) (carry_abs (big h.y)
    (carry_abs (h.r.trans (by norm_num : (2:ℤ) < 4)) (big h.c))))))
  unfold time round horizon
  rw [k, mul_zero, add_zero]
  exact this.trans_eq (by ring)

end Frame

end Threshold.Lower
