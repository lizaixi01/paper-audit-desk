import Mathlib
import Audit.A2861
import Audit.A2861s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2861s5

open Audit.A2861 Audit.A2861s5 Set

private def trN (r n : ℕ) : ℕ+ := (n+r).succPNat

private theorem trInj (r : ℕ) : Function.Injective (trN r) := by
  intro a b eq
  have t := congrArg PNat.val eq
  simp only [trN,Nat.succPNat_coe] at t
  omega

private def liftUS {n : ℕ} (U : Fin n → Ultrafilter ℕ) (i : Fin n) : Ultrafilter ℕ+ :=
  (U i).map Nat.succPNat

private theorem sumShift (k : ℕ) (U : Fin (k+1) → Ultrafilter ℕ) (s : Set ℕ+) :
    s ∈ uSum k (liftUS U) ↔ pseudoMem (k+1) U (trN k ⁻¹' s) := by
  induction k generalizing s with
  | zero =>
    rw [uSum,pseudoMem]
    change Nat.succPNat ⁻¹' s ∈ U 0 ↔ {n | pseudoMem 0 _ (leftShift (trN 0 ⁻¹' s) n)} ∈ U 0
    simp only [pseudoMem,leftShift,Set.mem_setOf_eq,zero_add]
    rfl
  | succ k ih =>
    rw [uSum,pseudoMem]
    change {x : ℕ | (fun m => m + x.succPNat) ⁻¹' s ∈
      uSum k (liftUS (fun i => U i.succ))} ∈ U 0 ↔
      {x | pseudoMem (k+1) (fun i => U i.succ) (leftShift (trN (k+1) ⁻¹' s) x)} ∈ U 0
    apply iff_of_eq
    apply congrArg (fun T : Set ℕ => T ∈ U 0)
    ext x
    simp only [Set.mem_setOf_eq,ih]
    have e : trN k ⁻¹' ((fun m => m + x.succPNat) ⁻¹' s) =
        leftShift (trN (k+1) ⁻¹' s) x := by
      ext y
      have z : trN k y + x.succPNat = trN (k+1) (y+x) := by
        apply PNat.eq
        simp only [PNat.add_coe,trN,Nat.succPNat_coe]
        omega
      change trN k y + x.succPNat ∈ s ↔ trN (k+1) (y+x) ∈ s
      rw [z]
    rw [e]

private def liftVec {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : ℕ+ := (x i).succPNat

private theorem tensorShift (k : ℕ) (U : Fin k → Ultrafilter ℕ) (T : Set (Fin k → ℕ+)) :
    T ∈ uTensor k (fun _ => ℕ+) (liftUS U) ↔ tensorMem k U (liftVec ⁻¹' T) := by
  induction k with
  | zero =>
    rw [uTensor,tensorMem]
    change (fun i : Fin 0 => Fin.elim0 i) ∈ T ↔ liftVec (fun _ : Fin 0 => 0) ∈ T
    rw [Subsingleton.elim (liftVec (fun _ : Fin 0 => 0)) (fun i : Fin 0 => Fin.elim0 i)]
  | succ k ih =>
    rw [uTensor,tensorMem]
    change {x : ℕ | (Fin.cons (α := fun _ => ℕ+) x.succPNat) ⁻¹' T ∈
        uTensor k (fun _ => ℕ+) (liftUS (fun i => U i.succ))} ∈ U 0 ↔
      {x | tensorMem k (fun i => U i.succ) {t | liftVec (Fin.cons (α := fun _ => ℕ) x t) ∈ T}} ∈ U 0
    apply iff_of_eq
    apply congrArg (fun S : Set ℕ => S ∈ U 0)
    ext x
    simp only [Set.mem_setOf_eq,ih]
    have e : liftVec ⁻¹' ((Fin.cons (α := fun _ => ℕ+) x.succPNat) ⁻¹' T) =
        {t | liftVec (Fin.cons (α := fun _ => ℕ) x t) ∈ T} := by
      ext t
      have z : Fin.cons (α := fun _ => ℕ+) x.succPNat (liftVec t) =
          liftVec (Fin.cons (α := fun _ => ℕ) x t) := by
        funext i
        cases i using Fin.cases <;> simp [liftVec]
      exact iff_of_eq (congrArg (fun y => y ∈ T) z)
    rw [e]

private theorem imageShift (k : ℕ) (U : Fin (k+1) → Ultrafilter ℕ) (s : Set ℕ+) :
    s ∈ (uTensor (k+1) (fun _ => ℕ+) (liftUS U)).map total ↔
      tensorMem (k+1) U (sumFun (k+1) ⁻¹' (trN k ⁻¹' s)) := by
  rw [Ultrafilter.mem_map,tensorShift]
  have e : liftVec ⁻¹' (total ⁻¹' s) = sumFun (k+1) ⁻¹' (trN k ⁻¹' s) := by
    ext t
    have z : total (liftVec t) = trN k (sumFun (k+1) t) := by
      apply PNat.eq
      change (∑ i, ((t i).succPNat : ℕ)) = ((∑ i, t i) + k).succ
      simp only [Nat.succPNat_coe,Nat.succ_eq_add_one,Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,mul_one]
      omega
    exact iff_of_eq (congrArg (fun y => y ∈ s) z)
  rw [e]

theorem solution : Audit.A2861.claim_5 ↔ Audit.A2861s5.claim_1 := by
  constructor
  · intro h k U A
    cases k with
    | zero =>
      simp [pseudoMem,tensorMem,sumFun]
    | succ k =>
      have a := sumShift k U (trN k '' A)
      rw [h k (liftUS U),imageShift,preimage_image_eq A (trInj k)] at a
      exact a.symm
  · intro h k V
    let U := fun i => (V i).map PNat.natPred
    have e : liftUS U = V := by
      funext i
      unfold liftUS U
      rw [Ultrafilter.map_map]
      have g : Nat.succPNat ∘ PNat.natPred = id := funext PNat.succPNat_natPred
      rw [g,Ultrafilter.map_id]
    rw [← e]
    apply Ultrafilter.ext
    intro s
    rw [sumShift,imageShift]
    exact h _ U _

end Sub.S2861s5
