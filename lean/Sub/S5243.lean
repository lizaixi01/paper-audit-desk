import Audit.A4401
import Audit.A4401s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5243

open Audit.A4401
open Audit.A4401s4
open Finset

theorem tailSeq {q : ℕ} (a : ℕ → ℝ) :
    (∑ i ∈ Icc 2 q, a i) =
      ∑ i ∈ univ.filter (fun i : Fin q => 0 < i.val), a (i.val+1) := by
  symm
  apply Finset.sum_bij (fun i _ => i.val + 1)
  · intro i hi
    have := (mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ e
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    refine ⟨⟨j-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;> simp <;> omega
  · intros
    rfl


theorem sumSeq {M : Type} [AddCommMonoid M] {q : ℕ} (a : ℕ → M) :
    (∑ i ∈ Icc 1 q, a i) = ∑ i : Fin q, a (i.val+1) := by
  symm
  apply Finset.sum_bij (fun i _ => i.val + 1)
  · intro i _
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ e
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    exact ⟨⟨j-1,by omega⟩,mem_univ _,by simp;omega⟩
  · intros
    rfl

def fromZero {M : Type} [Inhabited M] {q : ℕ} (a : Fin q → M) (i : ℕ) : M :=
  if h : 1 ≤ i ∧ i ≤ q then a ⟨i-1,by omega⟩ else default

theorem evalFromZero {M : Type} [Inhabited M] {q : ℕ} (a : Fin q → M) (i : Fin q) :
    fromZero a (i.val+1) = a i := by
  simp [fromZero,i.isLt]

theorem orderedFromZero {q : ℕ} {h : Fin q → ℕ} (hm : Monotone h)
    {i j : ℕ} (a : 1 ≤ i) (b : i ≤ j) (c : j ≤ q) : fromZero h i ≤ fromZero h j := by
  simp only [fromZero,dite_eq_left (show 1 ≤ i ∧ i ≤ q by omega),dite_eq_left (show 1 ≤ j ∧ j ≤ q by omega)]
  apply hm
  exact Nat.sub_le_sub_right b 1

theorem shiftFirst {q : ℕ} (h : Fin q → ℕ) (hq : 1 ≤ q) :
    fromZero h 1 = h ⟨0,by omega⟩ := evalFromZero h ⟨0,by omega⟩

theorem solution : Audit.A4401.claim_4 ↔ Audit.A4401s4.claim_1 := by
  constructor
  · intro p q k a h hq hlo hm ha hs
    have d := shiftFirst h (by omega)
    have h1 : 2 ≤ fromZero h 1 := d.symm ▸ hlo _
    have h2 : ∀ i, 1 ≤ i → i < q → fromZero h i ≤ fromZero h (i+1) :=
      fun i hi hi' => orderedFromZero hm hi (by omega) hi'
    have h3 : a ≤ fromZero h 1 - 1 := by rwa [d]
    have h4 : (∑ i ∈ Icc 1 q, (fromZero h i - 1)) ≤ k-1 := by
      simpa only [sumSeq,evalFromZero] using hs
    have z := p q k a (fromZero h) hq h1 h2 h3 h4
    simp only [Fval,Dval,tailSeq,sumSeq,d,evalFromZero] at z
    exact z
  intro p q k a h hq hlo hm ha hs
  let y : Fin q → ℕ := fun i => h (i.val+1)
  have hmo : Monotone y := by
    have step (i j : ℕ) (ha : 1 ≤ i) (hb : i ≤ j) (hc : j ≤ q) : h i ≤ h j := by
      induction j, hb using Nat.le_induction with
      | base => exact le_rfl
      | succ j hij ih => exact (ih (by omega)).trans (hm j (by omega) (by omega))
    intro i j hij
    exact step _ _ (by omega) (by omega) (by omega)
  have ylo (i : Fin q) : 2 ≤ y i := le_trans hlo (hmo (a := ⟨0,by omega⟩) (Nat.zero_le i.val))
  rw [sumSeq] at hs
  have z := p q k a y hq ylo hmo ha hs
  simp only [Fval,Dval,tailSeq,sumSeq]
  exact z

end Sub.S5243
