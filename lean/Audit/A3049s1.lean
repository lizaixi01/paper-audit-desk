import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3049s1

open scoped BigOperators Matrix

def symmetrizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → ℕ) : Prop :=
  (∀ i, A i i=2) ∧ (∀ i j, i≠j → A i j≤0) ∧ (∀ i j, A i j=0 ↔ A j i=0) ∧
  (∀ i, 0<e i) ∧ Finset.univ.gcd e=1 ∧ (∀ i j, (e i:ℤ)*A i j=(e j:ℤ)*A j i)
noncomputable def rankA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ := (A.map (Int.cast : ℤ → ℂ)).rank
noncomputable def extended {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → ℕ) (B : Matrix (Fin r) (Fin n) ℂ) : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) ℂ :=
  Matrix.fromBlocks (A.map (Int.cast : ℤ → ℂ)) (Matrix.of (fun i j => B j i/(e i:ℂ))) B 0
def claim_1 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → ℕ), symmetrizable A e →
  ∀ (H : Type) [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
  (h : Fin n → H) (alpha : Fin n → Module.Dual ℂ H) (d : Fin (n-rankA A) → H)
  (form : H →ₗ[ℂ] Module.Dual ℂ H),
  Module.finrank ℂ H=2*n-rankA A → LinearIndependent ℂ h → LinearIndependent ℂ alpha →
  (∀ i j, alpha j (h i)=(A i j:ℂ)) → LinearIndependent ℂ (Sum.elim h d) →
  Submodule.span ℂ (Set.range (Sum.elim h d))=⊤ → (∀ i s, ∃ z : ℤ, alpha i (d s)=(z:ℂ)) →
  (∀ x y, form x y=form y x) → (bij : Function.Bijective form) →
  (∀ i x, form (h i) x=alpha i x/(e i:ℂ)) → (∀ s t, form (d s) (d t)=0) →
  let E := extended A e (Matrix.of (fun s j => alpha j (d s)))
  let corootLattice : Submodule ℤ H := Submodule.span ℤ (Set.range (Sum.elim h d))
  let P : Set (Module.Dual ℂ H) := {l | ∀ x ∈ corootLattice, ∃ z : ℤ, l x=(z:ℂ)}
  let beta := fun s => form (d s)
  let rootLattice : Submodule ℤ (Module.Dual ℂ H) := Submodule.span ℤ (Set.range (Sum.elim alpha beta))
  let Pv : Set H := {x | ∀ l ∈ rootLattice, ∃ z : ℤ, l x=(z:ℂ)}
  let inv := (Equiv.ofBijective form bij).symm
  (∀ l ∈ P, ∀ m ∈ P, ∃ z : ℤ, form (inv l) (inv m)=(z:ℂ)/E.det) ∧
  (∀ l ∈ P, ∀ x ∈ Pv, ∃ z : ℤ, l x=(z:ℂ)/E.det)

end Audit.A3049s1
