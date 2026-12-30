import Mathlib
import Audit.A2710
import Audit.A2710s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s14

open Audit.A2710 Audit.A2710s14

variable {n : ℕ}

theorem massPos14 (hn : 2 ≤ n) (a : UVec n) (ha : ∀ i, 0 < a i) :
    0 < ∑ i, a i := by
  let i : Fin n := ⟨0, by omega⟩
  exact (ha i).trans_le (Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i))

theorem shift14 (P : UData n) (η : ℝ) (u v : UVec n) :
    (∀ w z, UD P η w z ≤ UD P η u v) ↔
      (∀ w z, UprintedDual P η w z ≤ UprintedDual P η u v) := by
  apply forall_congr'
  intro w
  apply forall_congr'
  intro z
  unfold UD Uconj UprintedDual
  constructor <;> intro hw <;> linarith only [hw]

noncomputable def lower14 (u : UVec n) (i : Fin n) : UVec n :=
  fun k => if k = i then u k - 1 else u k

noncomputable def part14 (τ : ℝ) (a u : UVec n) :=
  τ * ∑ i, Real.exp ((-u i) / τ) * a i

noncomputable def kernel14 (η : ℝ) (C : UPlan n) (u v : UVec n) :=
  η * ∑ i, ∑ j, Real.exp ((u i + v j - C i j) / η)

theorem rise14 {τ : ℝ} {a : UVec n} (ht : 0 < τ) (ha : ∀ i, 0 ≤ a i)
    (u : UVec n) (i : Fin n)
    (hr : part14 τ a u < part14 τ a (lower14 u i)) : 0 < a i := by
  refine lt_of_le_of_ne (ha i) ?_
  intro heq
  apply ne_of_lt hr
  unfold part14
  apply congrArg (fun x : ℝ => τ * x)
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = i
  · subst k
    rw [← heq, mul_zero, mul_zero]
  · simp [lower14, hk]

theorem lowerLe14 (u : UVec n) (i k : Fin n) : lower14 u i k ≤ u k := by
  unfold lower14
  split
  · exact sub_le_self _ zero_le_one
  · exact le_rfl

theorem kernelDrop14 {η : ℝ} (he : 0 < η) (C : UPlan n) (u v w z : UVec n)
    (hw : ∀ k, w k ≤ u k) (hz : ∀ l, z l ≤ v l) (i j : Fin n)
    (hlt : w i + z j < u i + v j) :
    kernel14 η C w z < kernel14 η C u v := by
  have hle (k l : Fin n) :
      Real.exp ((w k + z l - C k l) / η) ≤ Real.exp ((u k + v l - C k l) / η) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ he.le
    linarith only [hw k, hz l]
  unfold kernel14
  apply mul_lt_mul_of_pos_left _ he
  apply Finset.sum_lt_sum
  · intro k _
    exact Finset.sum_le_sum fun l _ => hle k l
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    apply Finset.sum_lt_sum (fun l _ => hle i l)
    refine ⟨j, Finset.mem_univ j, ?_⟩
    apply Real.exp_lt_exp.mpr
    apply div_lt_div_of_pos_right _ he
    linarith only [hlt]

theorem rowDrop14 {η : ℝ} (he : 0 < η) (C : UPlan n) (u v : UVec n) (i : Fin n) :
    kernel14 η C (lower14 u i) v < kernel14 η C u v := by
  apply kernelDrop14 he C u v (lower14 u i) v (lowerLe14 u i) (fun _ => le_rfl) i i
  simp only [lower14, if_true]
  linarith

theorem colDrop14 {η : ℝ} (he : 0 < η) (C : UPlan n) (u v : UVec n) (j : Fin n) :
    kernel14 η C u (lower14 v j) < kernel14 η C u v := by
  apply kernelDrop14 he C u v u (lower14 v j) (fun _ => le_rfl) (lowerLe14 v j) j j
  simp only [lower14, if_true]
  linarith

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A2710.claim_14 ↔ Audit.A2710s14.claim_1 := by
  constructor
  · intro H m hm a b C τ η ha hb _ _ hc ht he u v
    have transfer (ha' : ∀ i, 0 < a i) (hb' : ∀ j, 0 < b j) :
        (∀ w z, dualObjective m η τ a b C w z ≤ dualObjective m η τ a b C u v) ↔
          (∀ w z, h m η τ a b C u v ≤ h m η τ a b C w z) :=
      (H m ⟨a, b, C, τ, hm, ha', hb', hc, ht⟩ η he u v).1
    constructor
    · intro hmax
      have hd (w z : UVec m) :
          -(part14 τ a w - ∑ i, a i) - (part14 τ b z - ∑ j, b j) - kernel14 η C w z ≤
          -(part14 τ a u - ∑ i, a i) - (part14 τ b v - ∑ j, b j) - kernel14 η C u v :=
        hmax w z
      have ha' : ∀ i, 0 < a i := by
        intro i
        apply rise14 ht ha u i
        linarith only [hd (lower14 u i) v, rowDrop14 he C u v i]
      have hb' : ∀ j, 0 < b j := by
        intro j
        apply rise14 ht hb v j
        linarith only [hd u (lower14 v j), colDrop14 he C u v j]
      exact (transfer ha' hb').mp hmax
    · intro hmin
      have hh (w z : UVec m) :
          kernel14 η C u v + part14 τ a u + part14 τ b v ≤
          kernel14 η C w z + part14 τ a w + part14 τ b z :=
        hmin w z
      have ha' : ∀ i, 0 < a i := by
        intro i
        apply rise14 ht ha u i
        linarith only [hh (lower14 u i) v, rowDrop14 he C u v i]
      have hb' : ∀ j, 0 < b j := by
        intro j
        apply rise14 ht hb v j
        linarith only [hh u (lower14 v j), colDrop14 he C u v j]
      exact (transfer ha' hb').mpr hmin
  · intro H m P η he u v
    have hp : (∀ w z, UprintedDual P η w z ≤ UprintedDual P η u v) ↔
        (∀ w z, Uh P η u v ≤ Uh P η w z) :=
      H m P.size P.a P.b P.cost P.τ η (fun i => (P.pa i).le) (fun j => (P.pb j).le)
        (massPos14 P.size P.a P.pa) (massPos14 P.size P.b P.pb) P.pc P.pt he u v
    exact ⟨hp, (shift14 P η u v).trans hp⟩

end Sub.S2710s14
