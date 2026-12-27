import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s12

structure MeshPattern where
  k : ℕ
  pi : Equiv.Perm (Fin k)
  R : Finset (Fin (k + 1) × Fin (k + 1))

def IsOccurrence (p : MeshPattern) {n : ℕ} (τ : Equiv.Perm (Fin n))
    (α β : Fin (p.k + 2) → Fin (n + 2)) : Prop :=
  α (0 : Fin (p.k + 2)) = (0 : Fin (n + 2)) ∧
  α (Fin.last (p.k + 1)) = Fin.last (n + 1) ∧
  β (0 : Fin (p.k + 2)) = (0 : Fin (n + 2)) ∧
  β (Fin.last (p.k + 1)) = Fin.last (n + 1) ∧
  StrictMono α ∧ StrictMono β ∧
  (∀ i : Fin p.k, ∃ q : Fin n,
    q.val + 1 = (α (Fin.succ (Fin.castSucc i))).val ∧
    (τ q).val + 1 = (β (Fin.succ (Fin.castSucc (p.pi i)))).val) ∧
  (∀ (i j : Fin (p.k + 1)), (i, j) ∈ p.R →
    ∀ q : Fin n,
      ¬ ((α (Fin.castSucc i)).val < q.val + 1 ∧
         q.val + 1 < (α (Fin.succ i)).val ∧
         (β (Fin.castSucc j)).val < (τ q).val + 1 ∧
         (τ q).val + 1 < (β (Fin.succ j)).val))

noncomputable def patternCount (p : MeshPattern) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card { ab : (Fin (p.k + 2) → Fin (n + 2)) ×
                  (Fin (p.k + 2) → Fin (n + 2)) //
      IsOccurrence p τ ab.1 ab.2 }

def S1 : MeshPattern where
  k := 2
  pi := Equiv.refl (Fin 2)
  R := {((1 : Fin 3), (2 : Fin 3))}

def T2 : MeshPattern where
  k := 3
  pi := (Equiv.swap (1 : Fin 3) (2 : Fin 3)).trans
          (Equiv.swap (0 : Fin 3) (1 : Fin 3))
  R := {((1 : Fin 4), (3 : Fin 4)), ((2 : Fin 4), (3 : Fin 4))}

noncomputable def mixPrime (n : ℕ) (τ : Equiv.Perm (Fin n)) : ℕ :=
  patternCount S1 n τ + patternCount T2 n τ

noncomputable def invCount {n : ℕ} (τ : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card { ij : Fin n × Fin n // ij.1 < ij.2 ∧ τ ij.2 < τ ij.1 }

noncomputable def Mahonian (f : (n : ℕ) → Equiv.Perm (Fin n) → ℕ) : Prop :=
  ∀ (n k : ℕ),
    Nat.card { τ : Equiv.Perm (Fin n) // f n τ = k } =
    Nat.card { τ : Equiv.Perm (Fin n) // invCount τ = k }

def claim_1 : Prop := Mahonian mixPrime

end Audit.A2947s12
