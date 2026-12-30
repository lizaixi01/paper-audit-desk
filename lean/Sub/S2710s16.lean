import Mathlib
import Audit.A2710
import Audit.A2710s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s16

open Audit.A2710 Audit.A2710s16

variable {n : ℕ}

def min16 (p : Uot n) (v x : UotVec n) :=
  ∀ y, p.h x v ≤ p.h y v

def stat16 (p : Uot n) (v x : UotVec n) :=
  ∀ i, Real.exp (x i / p.e) * p.K v i = Real.exp (-x i / p.t) * p.a i

def step16 (p : Uot n) (u v x : UotVec n) :=
  ∀ i, Real.exp (x i / p.e) * p.marg u v i =
    Real.exp (u i / p.e) * Real.exp (-x i / p.t) * p.a i

theorem mass16 (hn : 2 ≤ n) (a : UotVec n) (ha : ∀ i, 0 < a i) :
    0 < ∑ i, a i := by
  let i : Fin n := ⟨0, by omega⟩
  exact (ha i).trans_le (Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i))

theorem fac16 (p : Uot n) (u v : UotVec n) (i : Fin n) :
    p.marg u v i = Real.exp (u i / p.e) * p.K v i := by
  unfold Uot.marg Uot.K Uot.B
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Real.exp_add]
  congr 1
  ring

theorem statStep16 (p : Uot n) (u v x : UotVec n) :
    stat16 p v x ↔ step16 p u v x := by
  unfold stat16 step16
  apply forall_congr'
  intro i
  rw [fac16, mul_left_comm, mul_assoc (Real.exp (u i / p.e)) (Real.exp (-x i / p.t))]
  constructor
  · intro h
    rw [h]
  · exact fun h => mul_left_cancel₀ (Real.exp_ne_zero _) h

theorem plan16 (p : Uot n) (u v : UotVec n) (i j : Fin n) :
    sinkhornPlan p.e p.c u v i j = p.B u v i j := by
  unfold sinkhornPlan Uot.B
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem row16 (p : Uot n) (u v : UotVec n) (i : Fin n) :
    rowMargin p.e p.c u v i = p.marg u v i :=
  Finset.sum_congr rfl fun j _ => plan16 p u v i j

theorem col16 (p : Uot n) (u v : UotVec n) (j : Fin n) :
    colMargin p.e p.c u v j = p.flip.marg v u j := by
  unfold colMargin Uot.marg
  apply Finset.sum_congr rfl
  intro i _
  rw [plan16]
  unfold Uot.B Uot.flip
  dsimp
  rw [add_comm (u i) (v j)]

theorem flip16 (p : Uot n) (u v : UotVec n) : p.flip.h v u = p.h u v := by
  have hs : (∑ j, p.flip.marg v u j) = ∑ i, p.marg u v i := by
    simp only [← col16 p, ← row16 p, colMargin, rowMargin]
    exact Finset.sum_comm
  unfold Uot.h
  rw [hs]
  dsimp [Uot.flip]
  ring

theorem minFlip16 (p : Uot n) (u v : UotVec n) :
    min16 p.flip u v ↔ ∀ y, p.h u v ≤ p.h u y := by
  unfold min16
  simp only [flip16]

theorem kPos16 (p : Uot n) (v : UotVec n) (i : Fin n) : 0 < p.K v i :=
  (Real.exp_pos ((v i - p.c i i) / p.e)).trans_le
    (Finset.single_le_sum (fun j _ => (Real.exp_pos ((v j - p.c i j) / p.e)).le)
      (Finset.mem_univ i))

theorem margPos16 (p : Uot n) (u v : UotVec n) (i : Fin n) : 0 < p.marg u v i := by
  rw [fac16]
  exact mul_pos (Real.exp_pos _) (kPos16 p v i)

set_option maxHeartbeats 1000000 in
theorem update16 (p : Uot n) (u v x : UotVec n) (hd : step16 p u v x) :
    x = p.up u v := by
  funext i
  have h := congrArg Real.log (hd i)
  rw [Real.log_mul (Real.exp_ne_zero _) (margPos16 p u v i).ne',
    Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)) (p.ha i).ne',
    Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _)] at h
  simp only [Real.log_exp] at h
  unfold Uot.up
  have he := p.he
  have ht := p.ht
  have het := add_pos he ht
  field_simp at h ⊢
  linarith only [h]

theorem linear16 {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (s : ℝ) :
    s * r ≤ q * (Real.exp (s / q) * r) := by
  have hs : s ≤ q * Real.exp (s / q) := by
    rw [mul_comm]
    apply (div_le_iff₀ hq).mp
    linarith only [Real.add_one_le_exp (s / q)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs hr.le

set_option maxHeartbeats 1000000 in
theorem bounds16 (p : Uot n) (v x : UotVec n) (i : Fin n) :
    -x i * p.a i ≤ p.h x v ∧ x i * p.K v i ≤ p.h x v := by
  have hm : p.e * p.marg x v i ≤ p.e * ∑ k, p.marg x v k :=
    mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ => (margPos16 p x v k).le) (Finset.mem_univ i)) p.he.le
  rw [fac16 p x v i] at hm
  have ha : p.t * (Real.exp (-x i / p.t) * p.a i) ≤
      p.t * ∑ k, Real.exp (-x k / p.t) * p.a k :=
    mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ =>
        (mul_pos (Real.exp_pos (-x k / p.t)) (p.ha k)).le) (Finset.mem_univ i)) p.ht.le
  have hb : 0 ≤ p.t * ∑ k, Real.exp (-v k / p.t) * p.b k :=
    mul_nonneg p.ht.le (Finset.sum_nonneg fun k _ =>
      (mul_pos (Real.exp_pos _) (p.hb k)).le)
  have he0 := mul_pos p.he (mul_pos (Real.exp_pos (x i / p.e)) (kPos16 p v i))
  have ht0 := mul_pos p.ht (mul_pos (Real.exp_pos (-x i / p.t)) (p.ha i))
  unfold Uot.h
  constructor
  · exact (linear16 p.ht (p.ha i) (-x i)).trans (by linarith only [hm, ha, hb, he0])
  · exact (linear16 p.he (kPos16 p v i) (x i)).trans (by linarith only [hm, ha, hb, ht0])

set_option maxHeartbeats 1000000 in
theorem attain16 (p : Uot n) (v : UotVec n) : ∃ x, min16 p v x := by
  let r := p.h 0 v
  let S := {x : UotVec n | p.h x v ≤ r}
  have hc : Continuous (fun x => p.h x v) := by
    unfold Uot.h Uot.marg Uot.B
    fun_prop
  have hs : IsCompact S := by
    have hb : IsCompact (Set.Icc (fun i => -(r / p.a i)) (fun i => r / p.K v i)) :=
      isCompact_Icc
    apply hb.of_isClosed_subset
    · exact isClosed_le hc continuous_const
    · intro x hx
      change p.h x v ≤ r at hx
      constructor
      · intro i
        have hi := (le_div_iff₀ (p.ha i)).mpr ((bounds16 p v x i).1.trans hx)
        change -(r / p.a i) ≤ x i
        linarith only [hi]
      · intro i
        exact (le_div_iff₀ (kPos16 p v i)).mpr ((bounds16 p v x i).2.trans hx)
  have hz : (0 : UotVec n) ∈ S := show p.h 0 v ≤ r from le_rfl
  obtain ⟨x, hx, hm⟩ := hs.exists_isMinOn ⟨0, hz⟩ hc.continuousOn
  refine ⟨x, fun y => ?_⟩
  rcases le_total (p.h y v) r with hy | hy
  · exact hm (show y ∈ S from hy)
  · exact le_trans (show p.h x v ≤ r from hx) hy

theorem tangent16 {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (z w : ℝ) (hne : w ≠ z) :
    q * (Real.exp (z / q) * c) + (w - z) * (Real.exp (z / q) * c) <
      q * (Real.exp (w / q) * c) := by
  have hn : (w - z) / q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hq.ne'
  have hr := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hn) hq
  rw [add_mul, div_mul_cancel₀ _ hq.ne', one_mul] at hr
  have hex : Real.exp (w / q) = Real.exp ((w - z) / q) * Real.exp (z / q) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (w - z + q) * (Real.exp (z / q) * c) := by ring
    _ < (Real.exp ((w - z) / q) * q) * (Real.exp (z / q) * c) :=
      mul_lt_mul_of_pos_right hr (mul_pos (Real.exp_pos _) hc)
    _ = _ := by rw [hex]; ring

noncomputable def energy16 (p : Uot n) (v x : UotVec n) (i : Fin n) :=
  p.e * (Real.exp (x i / p.e) * p.K v i) +
  p.t * (Real.exp (-x i / p.t) * p.a i)

theorem energySum16 (p : Uot n) (v x : UotVec n) :
    p.h x v = (∑ i, energy16 p v x i) + p.t * ∑ j, Real.exp (-v j / p.t) * p.b j := by
  unfold Uot.h energy16
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [fac16]

theorem strict16 (p : Uot n) (v y : UotVec n) (hy : stat16 p v y)
    (x : UotVec n) (i : Fin n) (hne : x i ≠ y i) :
    energy16 p v y i < energy16 p v x i := by
  have h₁ := tangent16 p.he (kPos16 p v i) (y i) (x i) hne
  have h₂ := tangent16 p.ht (p.ha i) (-y i) (-x i) (by
    intro he
    apply hne
    linarith only [he])
  unfold energy16
  rw [hy i] at h₁ ⊢
  linarith only [h₁, h₂]

theorem identify16 (p : Uot n) (v y : UotVec n) (hy : stat16 p v y)
    (x : UotVec n) (hx : min16 p v x) : x = y := by
  funext i
  by_contra hne
  have lt : (∑ j, energy16 p v y j) < ∑ j, energy16 p v x j := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : x j = y j
      · unfold energy16
        rw [hj]
      · exact (strict16 p v y hy x j hj).le
    · exact ⟨i, Finset.mem_univ i, strict16 p v y hy x i hne⟩
  have h := hx y
  rw [energySum16, energySum16] at h
  linarith only [lt, h]

theorem statLog16 (p : Uot n) (v x : UotVec n) :
    stat16 p v x ↔ ∀ i, x i * (p.e⁻¹ + p.t⁻¹) + Real.log (p.K v i) = Real.log (p.a i) := by
  unfold stat16
  apply forall_congr'
  intro i
  have h₁ := mul_pos (Real.exp_pos (x i / p.e)) (kPos16 p v i)
  have h₂ := mul_pos (Real.exp_pos (-x i / p.t)) (p.ha i)
  have inj (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a = b ↔ Real.log a = Real.log b := by
    constructor
    · exact congrArg Real.log
    · intro h
      exact (Real.exp_log ha).symm.trans ((congrArg Real.exp h).trans (Real.exp_log hb))
  rw [inj _ _ h₁ h₂, Real.log_mul (Real.exp_ne_zero _) (kPos16 p v i).ne',
    Real.log_mul (Real.exp_ne_zero _) (p.ha i).ne']
  simp only [Real.log_exp, div_eq_mul_inv]
  constructor <;> intro h <;> linarith only [h]

theorem transfer16 (p : Uot n) (r a : UotVec n) (hs : stat16 p r a)
    (v x : UotVec n) (hx : min16 p v x) : stat16 p v x := by
  let q := p.e⁻¹ + p.t⁻¹
  have hq : 0 < q := add_pos (inv_pos.mpr p.he) (inv_pos.mpr p.ht)
  let y : UotVec n := fun i => a i + (Real.log (p.K r i) - Real.log (p.K v i)) / q
  have hy : stat16 p v y := by
    apply (statLog16 p v y).mpr
    intro i
    have hi := (statLog16 p r a).mp hs i
    change a i * q + Real.log (p.K r i) = Real.log (p.a i) at hi
    change (a i + (Real.log (p.K r i) - Real.log (p.K v i)) / q) * q +
      Real.log (p.K v i) = Real.log (p.a i)
    rw [add_mul, div_mul_cancel₀ _ hq.ne']
    linarith only [hi]
  rw [identify16 p v y hy x hx]
  exact hy

set_option maxHeartbeats 2000000 in
theorem solution : Audit.A2710.claim_16 ↔ Audit.A2710s16.claim_1 := by
  constructor
  · intro H m hm a b C ha hb _ _ hc t e ht he u v k
    let p : Uot m := ⟨a, b, C, t, e, hm, ha, hb, hc, ht, he⟩
    have hk := H m p k
    constructor
    · intro hev hmin
      rw [if_pos (Nat.even_iff.mp hev)] at hk
      have hs := transfer16 p (p.v k) (p.u (k+1)) hk.2.1 (v k) (u (k+1)) hmin
      have hd := (statStep16 p (u k) (v k) (u (k+1))).mp hs
      intro i
      refine ⟨hs i, ?_⟩
      have hi := hd i
      rw [← row16] at hi
      exact hi
    · intro hod hmin
      rw [if_neg (by rw [Nat.odd_iff.mp hod]; decide)] at hk
      have hs := (statStep16 p.flip (p.v k) (p.u k) (p.v (k+1))).mpr hk.2
      have hs' := transfer16 p.flip (p.u k) (p.v (k+1)) hs (u k) (v (k+1))
        ((minFlip16 p (u k) (v (k+1))).mpr hmin)
      have hd := (statStep16 p.flip (v k) (u k) (v (k+1))).mp hs'
      intro j
      have hj := hd j
      rw [← col16] at hj
      exact hj
  · intro H m p k
    have hh := H m p.hn p.a p.b p.c p.ha p.hb (mass16 p.hn p.a p.ha)
      (mass16 p.hn p.b p.hb) p.hc p.t p.e p.ht p.he
    split
    · rename_i hev
      obtain ⟨x, hx⟩ := attain16 p (p.v k)
      let u : ℕ → UotVec m := fun l => if l = k+1 then x else p.u l
      have hu : u (k+1) = x := by simp [u]
      have h0 : u k = p.u k := by simp [u]
      have hr := (hh u p.v k).1 (Nat.even_iff.mpr hev)
      rw [hu, h0] at hr
      have hs : stat16 p (p.v k) x := fun i => (hr hx i).1
      have hd : step16 p (p.u k) (p.v k) x := by
        intro i
        rw [← row16]
        exact (hr hx i).2
      have hu' : p.u (k+1) = x := by
        change (p.nextPair k (p.iter k)).1 = x
        rw [Uot.nextPair, if_pos hev]
        exact (update16 p (p.u k) (p.v k) x hd).symm
      rw [hu']
      exact ⟨hx, hs, hd⟩
    · rename_i hod
      obtain ⟨x, hx⟩ := attain16 p.flip (p.u k)
      let v : ℕ → UotVec m := fun l => if l = k+1 then x else p.v l
      have hv : v (k+1) = x := by simp [v]
      have h0 : v k = p.v k := by simp [v]
      have hr := (hh p.u v k).2 (Nat.odd_iff.mpr (by omega))
      rw [hv, h0] at hr
      have hy := (minFlip16 p (p.u k) x).mp hx
      have hd : step16 p.flip (p.v k) (p.u k) x := by
        intro j
        rw [← col16]
        exact hr hy j
      have hv' : p.v (k+1) = x := by
        change (p.nextPair k (p.iter k)).2 = x
        rw [Uot.nextPair, if_neg hod]
        exact (update16 p.flip (p.v k) (p.u k) x hd).symm
      rw [hv']
      exact ⟨hy, hd⟩

end Sub.S2710s16
