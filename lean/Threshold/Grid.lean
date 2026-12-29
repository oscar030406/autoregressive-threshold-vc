module

public import Threshold.Model
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Weights of finite precision and comparisons with a margin. -/

@[expose] public section

namespace Threshold

open Finset

/-- Integer numerator score on a binary state. -/
def totalScore {d : ℕ} (a : Fin d → ℤ) (x : Fin d → Bool) : ℤ :=
  ∑ i, if x i then a i else 0

/-- Dyadic grid of mesh two to the negative b. -/
noncomputable def gridWeight {d : ℕ} (b : ℕ) (a : Fin d → ℤ) : Fin d → ℝ :=
  fun j => (a j : ℝ)/2^b

/-- The margin is required on every comparison of this trajectory. -/
def Stable {d : ℕ} (b T : ℕ) (a : Fin d → ℤ) (x : Fin d → Bool) : Prop :=
  ∀ t < T, (1:ℝ)/2^b ≤ |score (gridWeight b a) (state (gridWeight b a) x t) - 1|

/-- Last-bit shattering with all weights in the bounded grid. -/
def GridRead {d : ℕ} (hd : 0 < d) (T b m : ℕ) : Prop :=
  ∃ x : Fin m → Fin d → Bool, ∀ y : Fin m → Bool,
    ∃ a : Fin d → ℤ, (∀ j, |a j| ≤ 2^b) ∧
      ∀ i, state (gridWeight b a) (x i) T ⟨0,hd⟩ = y i

/-- Grid shattering with an additional one-mesh margin along each path. -/
def StableRead {d : ℕ} (hd : 0 < d) (T b m : ℕ) : Prop :=
  ∃ x : Fin m → Fin d → Bool, ∀ y : Fin m → Bool,
    ∃ a : Fin d → ℤ, (∀ j, |a j| ≤ 2^b) ∧
      ∀ i, state (gridWeight b a) (x i) T ⟨0,hd⟩ = y i ∧ Stable b T a (x i)

/-- One-mesh margins are stronger than grid shattering, which itself uses
only a subset of the allowed rational weights. -/
theorem grid_inclusions {d T b m : ℕ} {hd : 0 < d} :
    (StableRead hd T b m → GridRead hd T b m) ∧ (GridRead hd T b m → CanRead hd T m) := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,fun y => ?_⟩
    obtain ⟨a,ha,ans⟩ := hx y
    exact ⟨a,ha,fun i => (ans i).1⟩
  · rintro ⟨x,hx⟩
    refine ⟨x,fun y => ?_⟩
    obtain ⟨a,_,ans⟩ := hx y
    refine ⟨fun j => (a j : ℚ)/((2:ℕ)^b : ℕ), ?_⟩
    have eq : (fun j => (((a j:ℚ)/((2:ℕ)^b : ℕ) : ℚ) : ℝ)) = gridWeight b a := by
      funext j
      unfold gridWeight
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [eq]; exact ans

/-- Counting the grid vectors is enough for an upper bound at all times. -/
theorem grid_upper {d T b m : ℕ} {hd : 0 < d} (h : GridRead hd T b m) :
    m ≤ (b+2)*d := by
  classical
  obtain ⟨x,hx⟩ := h
  choose a ha ans using hx
  let S := Icc (-(2^b:ℤ)) (2^b)
  let f (y : Fin m → Bool) (j : Fin d) : ↥S :=
    ⟨a y j,mem_Icc.mpr (abs_le.mp (ha y j))⟩
  have inj : Function.Injective f := by
    intro y z e
    have eq : a y = a z := funext fun j => congrArg Subtype.val (congrFun e j)
    funext i
    rw [← ans y i, ← ans z i, eq]
  have sz : Fintype.card ↥S ≤ 2^(b+2) := by
    rw [Fintype.card_coe,Int.card_Icc, pow_add]
    have h : 0 < (2:ℤ)^b := by positivity
    have cast : (((2:ℕ)^b:ℕ):ℤ) = (2:ℤ)^b := by norm_cast
    omega
  have ub : 2^m ≤ (2^(b+2))^d := by
    have h' := Fintype.card_le_of_injective _ inj
    simpa using h'.trans (by
      rw [Fintype.card_fun,Fintype.card_fin]
      exact Nat.pow_le_pow_left sz d : Fintype.card (Fin d → ↥S) ≤ (2^(b+2))^d)
  rw [← pow_mul] at ub
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ub

/-- The VC dimension when all weights are in `[-1,1]` and are multiples of `2^-b`. -/
noncomputable def gridVC {d : ℕ} (hd : 0 < d) (T b : ℕ) : ℕ :=
  sSup {m | GridRead hd T b m}

/-- The same dimension when each comparison along each run has margin `2^-b`. -/
noncomputable def stableVC {d : ℕ} (hd : 0 < d) (T b : ℕ) : ℕ :=
  sSup {m | StableRead hd T b m}

lemma grid_bounded {d : ℕ} (hd : 0 < d) (T b : ℕ) : BddAbove {m | GridRead hd T b m} :=
  ⟨(b+2)*d, fun _ h => grid_upper h⟩

lemma stable_bounded {d : ℕ} (hd : 0 < d) (T b : ℕ) : BddAbove {m | StableRead hd T b m} :=
  ⟨(b+2)*d, fun _ h => grid_upper (grid_inclusions.1 h)⟩

lemma stable_attained {d : ℕ} (hd : 0 < d) (T b : ℕ) : StableRead hd T b (stableVC hd T b) := by
  have none : StableRead hd T b 0 :=
    ⟨Fin.elim0, fun _ => ⟨fun _ => 0, by simp, fun i => Fin.elim0 i⟩⟩
  exact Nat.sSup_mem ⟨0, none⟩ (stable_bounded hd T b)

lemma grid_attained {d : ℕ} (hd : 0 < d) (T b : ℕ) : GridRead hd T b (gridVC hd T b) := by
  have none : GridRead hd T b 0 :=
    ⟨Fin.elim0, fun _ => ⟨fun _ => 0, by simp, fun i => Fin.elim0 i⟩⟩
  exact Nat.sSup_mem ⟨0, none⟩ (grid_bounded hd T b)

end Threshold
