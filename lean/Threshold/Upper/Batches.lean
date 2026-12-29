module

public import Threshold.Upper.Header

/-! Adaptive blocks of the exact shared binary recurrence. -/

@[expose] public section

namespace Threshold

open Finset Module

/-- Uniform sign count with a prescribed query budget. -/
def SignCap (E : Type) [AddCommGroup E] [Module ℝ E] (queries limit : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype J] [DecidableEq J]
    (q : J → Module.Dual ℝ E) (p : I → E) (s : Finset I),
    Fintype.card J ≤ queries → (s.image fun i => signs q (p i)).card ≤ limit

private lemma finite_batch {I J X E : Type} [Fintype J] [DecidableEq J]
    [DecidableEq X] [Nonempty X] [AddCommGroup E] [Module ℝ E] {limit : ℕ}
    (s : Finset I) (p : I → E) (q : J → X → Module.Dual ℝ E)
    (f : I → J → Finset X)
    (spec : ∀ i j x, x ∈ f i j ↔ 0 ≤ q j x (p i))
    (n : ℕ) (hn : ∀ j, (s.image fun i => f i j).card ≤ n)
    (cap : SignCap E (Fintype.card J * (n * n)) limit) :
    (s.image f).card ≤ limit := by
  classical
  have distinguish (a b : Finset X) : ∃ x, (x ∈ a ↔ x ∈ b) → a = b := by
    by_cases h : a = b
    · exact ⟨Classical.arbitrary X, fun _ => h⟩
    · have diff : ¬ ∀ x, x ∈ a ↔ x ∈ b := fun h' => h (Finset.ext h')
      obtain ⟨x, hx⟩ := not_forall.mp diff
      exact ⟨x, fun h' => (hx h').elim⟩
  choose separate sep using distinguish
  let P (j : J) := s.image fun i => f i j
  let TestSet := Σ j : J, P j × P j
  let query (z : TestSet) := q z.1 (separate z.2.1.val z.2.2.val)
  have size : Fintype.card TestSet ≤ Fintype.card J * (n * n) := by
    unfold TestSet
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun _ => n * n) ?_).trans_eq (by simp)
    intro j _
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul (hn j) (hn j)
  refine (image_bound s f (fun i => signs query (p i)) ?_).trans
    (cap query p s size)
  intro i hi i' hi' eq
  funext j
  let test : TestSet := ⟨j, ⟨f i j, mem_image_of_mem _ hi⟩, ⟨f i' j, mem_image_of_mem _ hi'⟩⟩
  apply sep
  rw [spec, spec]
  exact (mem_signs query (p i) test).symm.trans
    ((Finset.ext_iff.mp eq test).trans (mem_signs query (p i') test))

variable {d m k limit : ℕ}

private def old (x : Fin d → Bool) (n : ℕ) (i : Fin d) : Bool :=
  if i.val < n then false else x ⟨i.val - n, by omega⟩

private def recent (hkd : k ≤ d) (y : Fin d → Bool) (n : ℕ) (j : Fin k) : Bool :=
  if j.val < n then y (Fin.castLE hkd j) else false

private lemma survives (w : Fin d → ℝ) (x : Fin d → Bool) (n : ℕ)
    (i : Fin d) (h : n ≤ i.val) :
    state w x n i = x ⟨i.val - n, by omega⟩ := by
  induction n generalizing i with
  | zero => simp [state]
  | succ n ih =>
    rw [state, Function.iterate_succ_apply', advance, ite_eq_right (by omega)]
    simpa only [state, Nat.sub_sub, Nat.add_comm 1] using
      ih ⟨i.val - 1, by omega⟩ (by simp; omega)

private lemma split_score (hkd : k ≤ d) (w : Fin d → ℝ)
    (x : Fin d → Bool) {n : ℕ} (hn : n ≤ k) :
    score w (state w x n) = score w (old x n) +
      score (w ∘ Fin.castLE hkd) (recent hkd (state w x n) n) := by
  let g (i : Fin d) := if i.val < n then (if state w x n i then w i else 0) else 0
  have last : score (w ∘ Fin.castLE hkd) (recent hkd (state w x n) n) = ∑ i, g i := by
    unfold score
    refine Fintype.sum_of_injective _ (Fin.castLE_injective hkd) _ g ?_ ?_
    · intro i hi
      have h : ¬ i.val < n := fun lt => hi ⟨⟨i.val, lt.trans_le hn⟩, Fin.ext rfl⟩
      simp [g, h]
    · intro i
      by_cases a : i.val < n <;> simp [recent, g, a]
  rw [last]
  unfold score
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases h : i.val < n
  · simp [g, old, h]
  · simp [g, old, h, survives w x n i (le_of_not_gt h)]

private lemma matched_block (hkd : k ≤ d) (a b : Fin d → ℝ) (x : Fin d → Bool)
    (n : ℕ) (hn : n ≤ k)
    (he : ∀ r : Fin k,
      table (score (a ∘ Fin.castLE hkd)) (1 - score a (old x r.val)) =
      table (score (b ∘ Fin.castLE hkd)) (1 - score b (old x r.val))) :
    state a x n = state b x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq := ih (by omega)
    have compare : 1 ≤ score a (state a x n) ↔ 1 ≤ score b (state b x n) := by
      rw [split_score hkd _ _ (show n ≤ k by omega), split_score hkd b x (by omega), eq]
      have ans := Finset.ext_iff.mp (he ⟨n, hn⟩) (recent hkd (state b x n) n)
      simp only [table, mem_filter, mem_univ, true_and] at ans
      exact (sub_le_iff_le_add'.symm.trans ans).trans sub_le_iff_le_add'
    have step (w : Fin d → ℝ) : state w x (n + 1) = advance w (state w x n) :=
      Function.iterate_succ_apply' _ _ _
    rw [step, step]
    funext i
    by_cases hi : i.val = 0
    · simp only [advance, ite_eq_left hi, decide_eq_decide]
      exact compare
    · simp [advance, hi, eq]

private noncomputable def prefixMap (hkd : k ≤ d) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun w := w ∘ Fin.castLE hkd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def compareState (hkd : k ≤ d) (v : Fin d → Bool) (y : Fin k → Bool) :
    Module.Dual ℝ ((Fin d → ℝ) × ℝ) :=
  ((scoreForm y).comp (prefixMap hkd) + scoreForm v).comp (LinearMap.fst ℝ _ _) -
    LinearMap.snd ℝ _ _

private lemma count_one {I : Type} (hkd : k ≤ d) (s : Finset I)
    (w : I → Fin d → ℝ) (x : Fin m → Fin d → Bool) (n : ℕ) (hn : n ≤ k)
    (h : ∀ v : Fin d → Bool,
      (s.image fun i => table (score (w i ∘ Fin.castLE hkd)) (1 - score (w i) v)).card
      ≤ 6 * k + 2)
    (cap : SignCap ((Fin d → ℝ) × ℝ) (m * k * ((6*k + 2) * (6*k + 2))) limit) :
    (s.image fun i j => state (w i) (x j) n).card ≤ limit := by
  let v (a : Fin m × Fin k) := old (x a.1) a.2.val
  let f (i : I) (a : Fin m × Fin k) :=
    table (score (w i ∘ Fin.castLE hkd)) (1 - score (w i) (v a))
  refine (image_bound s _ f ?_).trans ?_
  · intro i _ i' _ e
    funext j
    apply matched_block hkd _ _ _ _ hn
    exact fun r => congrFun e (j, r)
  · have spec (i : I) (a : Fin m × Fin k) (y : Fin k → Bool) :
        y ∈ f i a ↔ 0 ≤ compareState hkd (v a) y (w i, 1) := by
      change y ∈ table _ _ ↔
        0 ≤ score (w i ∘ Fin.castLE hkd) y + score (w i) (v a) - 1
      simp only [table, mem_filter, mem_univ, true_and, sub_nonneg, sub_le_iff_le_add]
    have count := finite_batch (limit := limit) s (fun i => (w i, (1 : ℝ)))
      (fun a => compareState hkd (v a)) f spec (6*k+2) (fun a => h (v a))
    apply count
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact cap

private lemma count_many {I : Type} (hkd : k ≤ d) (s : Finset I)
    (w : I → Fin d → ℝ) (x : Fin m → Fin d → Bool) (b T : ℕ) (ht : T ≤ b * k)
    (h : ∀ t ⊆ s, ∀ v : Fin d → Bool,
      (t.image fun i => table (score (w i ∘ Fin.castLE hkd)) (1 - score (w i) v)).card
      ≤ 6 * k + 2)
    (cap : SignCap ((Fin d → ℝ) × ℝ) (m * k * ((6*k + 2) * (6*k + 2))) limit) :
    (s.image fun i j => state (w i) (x j) T).card ≤ limit ^ b := by
  classical
  induction b generalizing T with
  | zero =>
    simp only [zero_mul, Nat.le_zero] at ht
    subst T
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    rfl
  | succ b ih =>
    rw [Nat.succ_mul] at ht
    let n := min T (b * k)
    let r := T - n
    have nn : n ≤ b * k := min_le_right _ _
    have rn : r ≤ k := by unfold r n; omega
    let atStart (i : I) (j : Fin m) := state (w i) (x j) n
    rw [pow_succ]
    refine (split_image s _ atStart limit ?_).trans
      (Nat.mul_le_mul_right _ (ih n nn))
    intro t sub he
    by_cases ht' : t.Nonempty
    · obtain ⟨i₀, hi₀⟩ := ht'
      have eq (i : I) (hi : i ∈ t) :
          (fun j => state (w i) (x j) T) =
          fun j => state (w i) (atStart i₀ j) r := by
        funext j
        have e : T = r + n := by unfold r n; omega
        rw [e, ← he i hi i₀ hi₀]
        exact Function.iterate_add_apply _ _ _ _
      rw [image_congr (show Set.EqOn (fun i j => state (w i) (x j) T)
        (fun i j => state (w i) (atStart i₀ j) r) ↑t from eq)]
      exact count_one hkd t w (atStart i₀) r rn (h t sub) cap
    · rw [not_nonempty_iff_eq_empty.mp ht']
      simp

lemma shattering_cap {d m T k b limit : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hkd : k ≤ d) (ht : T ≤ b * k)
    (x : Fin m → Fin d → Bool) (hx : Shatters hd T x)
    (cap : SignCap ((Fin d → ℝ) × ℝ) (m * k * ((6*k + 2) * (6*k + 2))) limit) :
    2 ^ m ≤ headerCount d k * limit ^ b := by
  classical
  choose w hw using hx
  obtain ⟨code, hc⟩ := header_exists hk w (fun i => w i ∘ Fin.castLE hkd)
  let out (i : Fin m → Bool) (j : Fin m) := state (w i) (x j) T
  have inj : Function.Injective out := by
    intro i j e
    funext a
    rw [← hw i a, ← hw j a]
    exact congrFun (congrFun e a) ⟨0, hd⟩
  have count : (univ.image out).card = 2 ^ m := by
    rw [card_image_of_injective _ inj]
    simp
  rw [← count]
  refine (split_image univ out code (limit ^ b) ?_).trans
    (Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin _)))
  intro s _ same
  refine count_many hkd s w x b T ht ?_ cap
  exact fun t sub =>
    hc t (fun i hi j hj => same i (sub hi) j (sub hj))

end Threshold
