module

public import Threshold.Lower.Shatter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rows of the construction. -/

@[expose] public section

namespace Threshold.Lower

open Finset Circuit Frame

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The other coordinates of a row. -/
abbrev Rest := {e : Fin 4 × Fin 3 // e ≠ (0,1) ∧ e ≠ (0,2)}

/-- A row: two coordinates whose quotient is at least `(p-1)/2`, and ten free coordinates. -/
abbrev Rows (p : ℕ) := (ZMod p)ˣ × Fin ((p+1)/2) × (Rest → ZMod p)

/-- The upper half of the residues. -/
def upper (p k : ℕ) : ZMod p := ((p-1)/2 + k : ℕ)

lemma upper_ne {s k : ℕ} (hs : s < (p-1)/2) (hk : k < (p+1)/2) : upper p k ≠ s := by
  have P := (Fact.out : p.Prime).two_le
  intro h
  rw [upper, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  omega

lemma upper_inj {k l : ℕ} (hk : k < (p+1)/2) (hl : l < (p+1)/2) (h : upper p k = upper p l) :
    k = l := by
  have P := (Fact.out : p.Prime).two_le
  rw [upper, upper, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- The equation of a row. -/
def normal (r : Rows p) (e : Fin 4 × Fin 3) : ZMod p :=
  if h : e ≠ (0,1) ∧ e ≠ (0,2) then r.2.2 ⟨e, h⟩
  else if e = (0,1) then r.1 else upper p r.2.1 * r.1

lemma normal_one (r : Rows p) : normal r (0,1) = r.1 := by simp [normal]

lemma normal_two (r : Rows p) : normal r (0,2) = upper p r.2.1 * r.1 := by simp [normal]

lemma normal_ne (r : Rows p) : normal r ≠ 0 := fun h =>
  r.1.ne_zero (by rw [← normal_one, h]; rfl)

lemma normal_inj : Function.Injective (normal (p := p)) := by
  rintro ⟨a, k, f⟩ ⟨b, l, g⟩ h
  have h1 := congrFun h (0,1)
  rw [normal_one, normal_one] at h1
  have ab : a = b := Units.ext h1
  subst ab
  have h2 := congrFun h (0,2)
  rw [normal_two, normal_two] at h2
  have kl : k = l := Fin.ext (upper_inj k.isLt l.isLt (mul_right_cancel₀ a.ne_zero h2))
  subst kl
  have fg : f = g := by
    funext ⟨e, he⟩
    have := congrFun h e
    simpa only [normal, dite_eq_left he] using this
  rw [fg]

end Threshold.Lower
