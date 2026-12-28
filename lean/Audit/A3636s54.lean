import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s54

abbrev SignedGraph (V : Type) := (V → V → Prop) × (V → V → ZMod 2)

def positiveSign : ZMod 2 := 0

def negativeSign : ZMod 2 := 1

def IsSignedGraph {V : Type} (S : SignedGraph V) : Prop :=
  Finite V ∧
  (∀ u : V, ¬ S.1 u u) ∧
  (∀ u v : V, S.1 u v → S.1 v u) ∧
  (∀ u v : V, S.1 u v → S.2 u v = S.2 v u)

def negateGraph {V : Type} (S : SignedGraph V) : SignedGraph V :=
  (S.1, fun u v => S.2 u v + negativeSign)

def negFactor (p : ℕ) : ZMod 2 :=
  (p : ZMod 2) * negativeSign

def negPowGraph {V : Type} (p : ℕ) (S : SignedGraph V) : SignedGraph V :=
  (S.1, fun u v => S.2 u v + negFactor p)

def SameSignedGraph {V : Type} (S T : SignedGraph V) : Prop :=
  (∀ u v : V, S.1 u v ↔ T.1 u v) ∧
  (∀ u v : V, S.1 u v → S.2 u v = T.2 u v)

def betaWeight {ν : ℕ} (β : Fin ν → Bool) : ℕ :=
  (Finset.univ : Finset (Fin ν)).sum (fun i => if β i then 1 else 0)

def Bp (ν p : ℕ) : Finset (Fin ν → Bool) :=
  (Finset.univ : Finset (Fin ν → Bool)).filter (fun β => betaWeight β = p)

def HasSupport {ν : ℕ} (B : Finset (Fin ν → Bool)) : Prop :=
  ∀ i : Fin ν, ∃ β, β ∈ B ∧ β i = true

def betaEdge {ν : ℕ} {V : Fin ν → Type}
    (S : (i : Fin ν) → SignedGraph (V i))
    (β : Fin ν → Bool) (u v : (i : Fin ν) → V i) : Prop :=
  ∀ i : Fin ν, if β i then (S i).1 (u i) (v i) else u i = v i

def betaSign {ν : ℕ} {V : Fin ν → Type}
    (S : (i : Fin ν) → SignedGraph (V i))
    (β : Fin ν → Bool) (u v : (i : Fin ν) → V i) : ZMod 2 :=
  (Finset.univ : Finset (Fin ν)).sum
    (fun i => if β i then (S i).2 (u i) (v i) else 0)

noncomputable def valueIf (p : Prop) (f : p → ZMod 2) : ZMod 2 :=
  @dite (ZMod 2) p (Classical.propDecidable p) f (fun _ => 0)

def nepsAdj {ν : ℕ} {V : Fin ν → Type}
    (S : (i : Fin ν) → SignedGraph (V i))
    (B : Finset (Fin ν → Bool)) (u v : (i : Fin ν) → V i) : Prop :=
  ∃ β, β ∈ B ∧ betaEdge S β u v

noncomputable def nepsSign {ν : ℕ} {V : Fin ν → Type}
    (S : (i : Fin ν) → SignedGraph (V i))
    (B : Finset (Fin ν → Bool)) (u v : (i : Fin ν) → V i) : ZMod 2 :=
  valueIf (∃ β, β ∈ B ∧ betaEdge S β u v)
    (fun h => betaSign S (Classical.choose h) u v)

noncomputable def neps {ν : ℕ} {V : Fin ν → Type}
    (S : (i : Fin ν) → SignedGraph (V i))
    (B : Finset (Fin ν → Bool)) : SignedGraph ((i : Fin ν) → V i) :=
  (nepsAdj S B, nepsSign S B)

noncomputable def cartesianProduct {ν : ℕ} {V : Fin ν → Type}
    (S : (i : Fin ν) → SignedGraph (V i)) : SignedGraph ((i : Fin ν) → V i) :=
  @neps ν V S (Bp ν 1)

def claim_1 : Prop :=
  (∀ (ν : ℕ) (V : Fin ν → Type),
    1 ≤ ν →
    ∀ (S : (i : Fin ν) → SignedGraph (V i)),
      (∀ i, IsSignedGraph (S i)) →
      ∀ (p : ℕ) (B : Finset (Fin ν → Bool)),
        1 ≤ p →
        p ≤ B.card →
        B ⊆ Bp ν p →
        HasSupport B →
        SameSignedGraph
          (@neps ν V (fun i => negateGraph (S i)) B)
          (negPowGraph p (@neps ν V S B))) ∧
  (∀ (ν : ℕ) (V : Fin ν → Type),
    1 ≤ ν →
    ∀ (S : (i : Fin ν) → SignedGraph (V i)),
      (∀ i, IsSignedGraph (S i)) →
      SameSignedGraph
        (@cartesianProduct ν V (fun i => negateGraph (S i)))
        (negateGraph (@cartesianProduct ν V S)))

end Audit.A3636s54
