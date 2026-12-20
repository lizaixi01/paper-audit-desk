import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1736s1

open scoped BigOperators
def degree {n m : ℕ} (owner : Fin (2*m) → Fin n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun a => owner a=u)).card
def leaves {n m : ℕ} (owner : Fin (2*m) → Fin n) : ℕ :=
  (Finset.univ.filter (fun u => degree owner u=1)).card
def allPairings (m : ℕ) : Finset (Fin (2*m) → Fin (2*m)) :=
  Finset.univ.filter (fun f => ∀ a,f (f a)=a ∧ f a≠a)
def components {n m : ℕ} (owner : Fin (2*m) → Fin n) (f : Fin (2*m) → Fin (2*m)) : ℕ :=
  (Finset.univ.filter (fun a => a<f a ∧ degree owner (owner a)=1 ∧ degree owner (owner (f a))=1)).card
def expectation {n m : ℕ} (owner : Fin (2*m) → Fin n) : ℚ :=
  ((∑ f∈allPairings m,components owner f:ℕ):ℚ)/((allPairings m).card:ℚ)
def realizable {n m : ℕ} (owner : Fin (2*m) → Fin n) : Prop :=
  ∃ adj : Fin n → Fin n → Bool,(∀ u,adj u u=false) ∧ (∀ u v,adj u v=adj v u) ∧
    ∀ u,(Finset.univ.filter (fun v => adj u v=true)).card=degree owner u
def claim_1 : Prop :=
  ∀ (n m : ℕ) (owner : Fin (2*m) → Fin n), 1 < m →
    (∀ u, 0 < degree owner u) → realizable owner →
    expectation owner=(((leaves owner).choose 2:ℕ):ℚ)/((m:ℚ)-1)

end Audit.A1736s1
