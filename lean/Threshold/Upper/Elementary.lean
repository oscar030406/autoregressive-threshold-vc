module

public import Threshold.Upper.Sauer

@[expose] public section

namespace Threshold

open Finset Module

variable {d m T : ℕ}

private noncomputable def test (v : Fin d → Bool) :
    Module.Dual ℝ ((Fin d → ℝ) × ℝ) where
  toFun p := score p.1 v - p.2
  map_add' x y := by
    have h : score (x.1+y.1) v = score x.1 v + score y.1 v := by
      simp only [score, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by split <;> simp)
    simp only [Prod.fst_add,Prod.snd_add,h]; ring
  map_smul' r x := by
    have h : score (r • x.1) v = r * score x.1 v := by
      simp only [score, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl (fun i _ => by split <;> simp)
    simp only [Prod.smul_fst, Prod.smul_snd, h, RingHom.id_apply,smul_eq_mul]; ring

private lemma covers {J : Type} [Fintype J] [DecidableEq J]
    (hd : 0 < d) (x : Fin m → Fin d → Bool) (hx : Shatters hd T x)
    (v : J → Fin d → Bool)
    (cover : ∀ w i t, t < T → ∃ j, v j = state w (x i) t) :
    ∃ p : (Fin m → Bool) → (Fin d → ℝ) × ℝ,
      (univ.image fun y => signs (test ∘ v) (p y)).card = 2^m := by
  choose w hw using hx
  let p (y : Fin m → Bool) := (w y, (1:ℝ))
  refine ⟨p, ?_⟩
  suffices inj : Function.Injective (fun y => signs (test ∘ v) (p y)) by
    rw [card_image_of_injective _ inj]; simp
  intro a b eq
  funext i
  have e (t : ℕ) (ht : t ≤ T) : state (w a) (x i) t = state (w b) (x i) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨j,hj⟩ := cover (w a) i t ht
      have hj' := hj.trans (ih (by omega))
      have rule : 1 ≤ score (w a) (v j) ↔ 1 ≤ score (w b) (v j) := by
        have s := (mem_signs (test ∘ v) (p a) j).symm.trans
          ((Finset.ext_iff.mp eq j).trans (mem_signs (test ∘ v) (p b) j))
        change 0 ≤ score (w a) (v j) - 1 ↔ 0 ≤ score (w b) (v j) - 1 at s
        simpa only [sub_nonneg] using s
      have adv (u : Fin d → ℝ) :
          state u (x i) (t+1) = advance u (state u (x i) t) :=
        Function.iterate_succ_apply' _ _ _
      rw [adv, adv, ← hj, ← hj']
      funext r
      by_cases hr : r.val = 0
      · simp only [advance,ite_eq_left hr,decide_eq_decide]; exact rule
      · simp [advance, hr]
  rw [← hw a i, ← hw b i, e T le_rfl]

private lemma prefix_cover (w : Fin d → ℝ) (x : Fin d → Bool) (t : ℕ)
    (i : Fin d) (h : t ≤ i.val) :
    state w x t i = x ⟨i.val - t, by omega⟩ := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    rw [state, Function.iterate_succ_apply', advance, ite_eq_right (by omega)]
    simpa only [state, Nat.sub_sub, Nat.add_comm 1] using
      ih ⟨i.val - 1, by omega⟩ (by simp; omega)

private lemma finite_prefix (hd : 0 < d) (x : Fin m → Fin d → Bool)
    (hx : Shatters hd T x) {A : ℕ} (ha : 0 < A) (hn : m*T*2^T ≤ A*(d+1)) :
    2^m ≤ (4*A)^(d+1) := by
  let J := (Fin m × Fin T) × (Fin T → Bool)
  let v (j : J) (i : Fin d) :=
    if h : i.val < j.1.2.val then j.2 ⟨i.val,h.trans j.1.2.isLt⟩
    else x j.1.1 ⟨i.val-j.1.2.val,by omega⟩
  have allstates (w : Fin d → ℝ) (i : Fin m) (t : ℕ) (h : t<T) :
      ∃ j, v j = state w (x i) t := by
    let z (a : Fin T) := if b : a.val < d then state w (x i) t ⟨a.val,b⟩ else false
    refine ⟨((i,⟨t,h⟩),z), ?_⟩
    funext a
    by_cases b : a.val < t
    · simp [v,b,z,a.isLt]
    · simp [v,b,prefix_cover _ _ _ a (le_of_not_gt b)]
  obtain ⟨w,e⟩ := covers hd x hx v allstates
  have hsize : Fintype.card J ≤ A * finrank ℝ ((Fin d → ℝ) × ℝ) := by
    simpa [J, finrank_prod,finrank_pi] using hn
  rw [← e]
  simpa [finrank_prod,finrank_pi] using normalized_signs (test ∘ v) w univ ha hsize

/-- Counting the full rule and counting the potential tests on all
length-T prefixes yield two complementary upper bounds. -/
theorem elementary_bounds {d T m : ℕ} (hd : 0 < d) (ht : 0 < T)
    (x : Fin m → Fin d → Bool) (hx : Shatters hd T x) :
    m ≤ (d+1)*(d+1) ∧ m ≤ 64*d*T := by
  classical
  constructor
  · obtain ⟨w,e⟩ := covers hd x hx id (fun a i t _ => ⟨state a (x i) t, rfl⟩)
    have h : 2^m ≤ (2^d+1)^(d+1) := by
      rw [← e]
      simpa [finrank_prod,finrank_pi] using signs_bound (test (d := d) ∘ id) w univ
    have up : 2^d+1 ≤ 2^(d+1) := by
      rw [pow_succ]
      have : 0 < 2^d := by positivity
      omega
    have e' := h.trans (Nat.pow_le_pow_left up (d+1))
    rw [← pow_mul] at e'
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e'
  · let n := 32*(d+1)*T
    by_cases hnm : n ≤ m
    · let f := Fin.castLE hnm
      have sub : Shatters hd T (x ∘ f) := by
        intro y
        obtain ⟨w, hw⟩ := hx (Function.extend f y (fun _ => false))
        exact ⟨w, fun i => (hw (f i)).trans ((Fin.castLE_injective hnm).extend_apply y
          (fun _ => false) i)⟩
      have size : n*T*2^T ≤ 2^(5+3*T)*(d+1) := by
        have a := Nat.mul_le_mul_right (2^T * (d+1))
          (Nat.mul_le_mul (show T ≤ 2^T from Nat.lt_two_pow_self.le)
            (show T ≤ 2^T from Nat.lt_two_pow_self.le))
        calc
          _ = (T*T)*(2^T*(d+1))*32 := by unfold n; ring
          _ ≤ (2^T*2^T)*(2^T*(d+1))*32 := Nat.mul_le_mul_right 32 a
          _ = _ := by rw [pow_add, Nat.mul_comm 3 T, pow_mul]; ring
      have b := finite_prefix hd _ sub (by positivity) size
      rw [show (4:ℕ)=2^2 by decide, ← pow_add, ← pow_mul] at b
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b
      unfold n at this
      nlinarith
    · exact (le_of_not_ge hnm).trans (by unfold n; nlinarith)

end Threshold
