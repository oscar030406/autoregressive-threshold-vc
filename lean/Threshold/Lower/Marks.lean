module

public import Threshold.Lower.Window

@[expose] public section

namespace Threshold.Circuit

/-- An exponential layout keeps all sums of three distinct or repeated
positions unique up to order. -/
def mark (i : ℕ) : ℤ := 4^i

/-- Serialize the channels with indices below N. -/
noncomputable def tape (N : ℕ) (X : ℕ → ℤ → ℤ) (n : ℤ) : ℤ := by
  classical
  exact if ∃ i < N, ∃ t : ℤ, n = t * mark N + mark i ∧ X i t = 1 then 1 else 0

lemma mark_pos (i : ℕ) : 0 < mark i := by unfold mark; positivity

lemma mark_gap {i j : ℕ} (h : i < j) : 4 * mark i ≤ mark j := by
  unfold mark
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by decide) h

lemma mark_lt {i j : ℕ} (h : i < j) : mark i < mark j := by
  have := mark_pos i
  have := mark_gap h
  omega

lemma mark_inj {i j : ℕ} (h : mark i = mark j) : i = j := by
  rcases lt_trichotomy i j with h'|h'|h' <;> first | exact h' | have := mark_lt h'; omega

lemma mark_parts {p a b t s : ℤ} (ha : 0 ≤ a) (ha' : a < p) (hb : 0 ≤ b)
    (hb' : b < p) (eq : t*p+a = s*p+b) : t=s ∧ a=b := by
  have hp : 0 < p := by omega
  rcases lt_trichotomy t s with h|h|h
  · have := mul_le_mul_of_nonneg_right (show t+1 ≤ s by omega) hp.le
    rw [add_mul, one_mul] at this
    omega
  · subst s; omega
  · have := mul_le_mul_of_nonneg_right (show s+1 ≤ t by omega) hp.le
    rw [add_mul, one_mul] at this
    omega

private lemma le_one_of_three {i a b c : ℕ} (h : mark i ≤ mark a + mark b + mark c) :
    i ≤ a ∨ i ≤ b ∨ i ≤ c := by
  by_contra! hn
  have := mark_gap hn.1
  have := mark_gap hn.2.1
  have := mark_gap hn.2.2
  have := mark_pos i
  omega

lemma pair_member {i j a b : ℕ} (e : mark i + mark j = mark a + mark b) :
    i = a ∨ i = b := by
  have pi := mark_pos i
  have pj := mark_pos j
  have pa := mark_pos a
  have pb := mark_pos b
  have z := le_one_of_three (i := i) (a := a) (b := b) (c := b) (by omega)
  have x := le_one_of_three (i := a) (a := i) (b := j) (c := j) (by omega)
  have y := le_one_of_three (i := b) (a := i) (b := j) (c := j) (by omega)
  by_cases u : j = a
  · subst j; right; apply mark_inj; omega
  by_cases v : j = b
  · subst j; left; apply mark_inj; omega
  have w := le_one_of_three (i := j) (a := a) (b := b) (c := b) (by omega)
  omega

private lemma triple_max {i j k a b c : ℕ} (hb : b ≤ a) (hc : c ≤ a)
    (e : mark i + mark j + mark k = mark a + mark b + mark c) :
    i = a ∨ i = b ∨ i = c := by
  have pi := mark_pos i
  have pj := mark_pos j
  have pk := mark_pos k
  have pb := mark_pos b
  have pc := mark_pos c
  have iu := le_one_of_three (i := i) (a := a) (b := b) (c := c) (by omega)
  have hi : i ≤ a := by omega
  clear iu
  have ju := le_one_of_three (i := j) (a := a) (b := b) (c := c) (by omega)
  have hj : j ≤ a := by omega
  clear ju
  have ku := le_one_of_three (i := k) (a := a) (b := b) (c := c) (by omega)
  have hk : k ≤ a := by omega
  clear ku
  rcases le_one_of_three (i := a) (a := i) (b := j) (c := k) (by omega) with h|h|h
  · exact Or.inl (Nat.le_antisymm hi h)
  · rw [Nat.le_antisymm hj h] at e
    exact Or.inr (pair_member (j := k) (by omega))
  · rw [Nat.le_antisymm hk h] at e
    exact Or.inr (pair_member (j := j) (by omega))

lemma triple_member {i j k a b c : ℕ} (e : mark i + mark j + mark k =
    mark a + mark b + mark c) : i = a ∨ i = b ∨ i = c := by
  have h : (b ≤ a ∧ c ≤ a) ∨ (a ≤ b ∧ c ≤ b) ∨ (a ≤ c ∧ b ≤ c) := by omega
  rcases h with h|h|h
  · exact triple_max h.1 h.2 e
  · have := triple_max (i := i) (j := j) (k := k) h.1 h.2 (by omega)
    omega
  · have := triple_max (i := i) (j := j) (k := k) h.1 h.2 (by omega)
    omega

lemma tape_binary (N : ℕ) (X : ℕ → ℤ → ℤ) : Binary (tape N X) := by
  intro n
  unfold tape
  split <;> simp

lemma tape_one {N : ℕ} {X : ℕ → ℤ → ℤ} {n : ℤ} : tape N X n = 1 ↔
    ∃ i < N, ∃ t : ℤ, n = t * mark N + mark i ∧ X i t = 1 := by
  classical
  simp [tape]

lemma at_mark {N : ℕ} {X : ℕ → ℤ → ℤ} (hb : ∀ i < N, Binary (X i))
    {i : ℕ} (hi : i < N) (t : ℤ) :
    tape N X (t * mark N + mark i) = X i t := by
  rcases hb i hi t with h|h
  · rw [h]
    rcases tape_binary N X (t * mark N + mark i) with h'|h'
    · exact h'
    obtain ⟨j, hj, s, e, hj'⟩ := tape_one.mp h'
    obtain ⟨rfl, e'⟩ := mark_parts (mark_pos i).le (mark_lt hi) (mark_pos j).le (mark_lt hj) e
    have := mark_inj e'
    subst j
    omega
  · rw [h]; exact tape_one.mpr ⟨i, hi, t, rfl, h⟩

/-- The contribution of a wire at a marked position depends only on the
intended target. This also applies at negative frame numbers. -/
theorem read_wire {N : ℕ} {X : ℕ → ℤ → ℤ} (hb : ∀ i < N, Binary (X i))
    {i j k : ℕ} (hi : i < N) (hj : j < N) (hk : k < N) (hd : j ≠ k) (t l : ℤ) :
    tape N X (t * mark N + mark i - (l * mark N + mark j - mark k)) =
      if i = j then X k (t-l) else 0 := by
  split
  next e =>
    subst j
    rw [show t * mark N + mark i - (l * mark N + mark i - mark k) =
      (t-l)*mark N + mark k by ring, at_mark hb hk]
  next e =>
    rcases tape_binary N X (t * mark N + mark i - (l * mark N + mark j - mark k)) with u|u
    · exact u
    obtain ⟨v, hv, s, eq, _⟩ := tape_one.mp u
    have hi' := mark_gap hi
    have hj' := mark_gap hj
    have hk' := mark_gap hk
    have hv' := mark_gap hv
    have pi := mark_pos i
    have pj := mark_pos j
    have pk := mark_pos k
    have pv := mark_pos v
    have eq' : (t-l)*mark N + (mark i + mark k) = s*mark N + (mark j + mark v) := by
      rw [sub_mul]; omega
    have h := (mark_parts (by omega) (by omega) (by omega) (by omega) eq').2
    have := pair_member h.symm
    omega

end Threshold.Circuit
