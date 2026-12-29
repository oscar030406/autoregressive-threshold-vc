module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Lattice.Nat

/-! The model. The first coordinate of a state is the most recent bit. -/

@[expose] public section

namespace Threshold

open Finset

/-- The score of a binary state using lag weights indexed from zero. -/
noncomputable def score {d : ℕ} (w : Fin d → ℝ) (x : Fin d → Bool) : ℝ :=
  ∑ j, if x j then w j else 0

/-- Append the bit from the fixed threshold rule and drop the oldest bit. -/
noncomputable def advance {d : ℕ} (w : Fin d → ℝ) (x : Fin d → Bool) (i : Fin d) : Bool :=
  if i.val = 0 then decide (1 ≤ score w x)
  else x ⟨i.val - 1, by omega⟩

/-- The state after exactly n iterations using the same weights. -/
noncomputable def state {d : ℕ} (w : Fin d → ℝ) (x : Fin d → Bool) (n : ℕ) : Fin d → Bool :=
  (advance w)^[n] x

/-- One choice of weights per labeling, with only the final bit prescribed. -/
def Shatters {d m : ℕ} (hd : 0 < d) (T : ℕ) (x : Fin m → Fin d → Bool) : Prop :=
  ∀ y : Fin m → Bool, ∃ w : Fin d → ℝ, ∀ i, state w (x i) T ⟨0, hd⟩ = y i

/-- Some `m` prompts are shattered by rational weights. -/
def CanRead {d : ℕ} (hd : 0 < d) (T m : ℕ) : Prop :=
  ∃ x : Fin m → Fin d → Bool, ∀ y : Fin m → Bool,
    ∃ w : Fin d → ℚ, ∀ i, state (fun j => (w j : ℝ)) (x i) T ⟨0, hd⟩ = y i

/-- The VC dimension of the last bit after `T` steps, with `d` rational weights. -/
noncomputable def vc {d : ℕ} (hd : 0 < d) (T : ℕ) : ℕ :=
  sSup {m | CanRead hd T m}

end Threshold
