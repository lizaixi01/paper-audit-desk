import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4416s4

open Filter
open scoped Classical Topology

structure Market where
  n : ℕ
  pos : 0 < n
  ads : ℕ
  types : ℕ
  name : Fin n → Fin types
  edge : Finset (Fin ads × Fin types)

abbrev Ad (M : Market) := Fin M.ads
abbrev Ticket (M : Market) := Fin M.n

abbrev EdgeSet (M : Market) := Finset (Ad M × Ticket M)
abbrev Vertex (M : Market) := Ad M ⊕ Ticket M

def available (M : Market) (a : Ad M) (i : Ticket M) := (a,M.name i) ∈ M.edge

def boosted (M : Market) (F : EdgeSet M) : Prop :=
  (∀ e ∈ F, available M e.1 e.2) ∧
  (∀ a, (F.filter fun e => e.1 = a).card ≤ 2) ∧
  (∀ i, (F.filter fun e => e.2 = i).card ≤ 2)

def spans (M : Market) (e : Ad M × Ticket M) (x y : Vertex M) : Prop :=
  (x = .inl e.1 ∧ y = .inr e.2) ∨ (y = .inl e.1 ∧ x = .inr e.2)

def blueAt (M : Market) (v : ℕ → Vertex M) (k j : ℕ) : Prop :=
  if v k ≠ v 0 ∧ k % 2 = 0 ∧ (v 0).isRight then j = 0 ∨ j % 2 = 1 else j % 2 = 0

def component (M : Market) (F B : EdgeSet M) (v : ℕ → Vertex M) (k : ℕ) : Prop :=
  0 < k ∧ Set.InjOn v (Set.Iio k) ∧
  ((v k = v 0 ∧ 3 ≤ k) ∨ (∀ j < k, v j ≠ v k)) ∧
  (∀ j < k, ∃ e ∈ F, spans M e (v j) (v (j+1)) ∧ (e ∈ B ↔ blueAt M v k j)) ∧
  ∀ e ∈ F, (∃ j ≤ k, v j = .inl e.1 ∨ v j = .inr e.2) →
    ∃ j < k, spans M e (v j) (v (j+1))

def colored (M : Market) (F B : EdgeSet M) : Prop :=
  boosted M F ∧ (∀ G, boosted M G → G.card ≤ F.card) ∧ B ⊆ F ∧
  ∀ e ∈ F, ∃ v k, component M F B v k ∧ ∃ j < k, spans M e (v j) (v (j+1))

def reachClosed (M : Market) (F : EdgeSet M) (S : Set (Vertex M)) : Prop :=
  (∀ a, (F.filter fun e => e.1 = a).card < 2 → Sum.inl a ∈ S) ∧
  (∀ a i, Sum.inl a ∈ S → available M a i → (a,i) ∉ F → Sum.inr i ∈ S) ∧
  (∀ a i, Sum.inr i ∈ S → (a,i) ∈ F → Sum.inl a ∈ S)

def reach (M : Market) (F : EdgeSet M) (x : Vertex M) :=
  ∀ S, reachClosed M F S → x ∈ S

def moved (M : Market) (F : EdgeSet M) (i : Ticket M) : Prop :=
  reach M F (.inr i) ∨
    1 < (Finset.univ.filter fun a => reach M F (.inl a) ∧ available M a i).card

noncomputable def crossing (M : Market) (F : EdgeSet M) : EdgeSet M :=
  Finset.univ.filter fun e =>
    available M e.1 e.2 ∧ reach M F (.inl e.1) ∧ ¬moved M F e.2

def category (M : Market) (F B : EdgeSet M) (b r : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Ad M =>
    (B.filter fun e => e.1 = a).card = b ∧ ((F \ B).filter fun e => e.1 = a).card = r).card

def claim_1 : Prop :=
  ∀ (M : Market) (F B : EdgeSet M), colored M F B →
    3 * (crossing M F).card ≤
      2 * category M F B 1 1 + 4 * category M F B 2 0 +
      3 * category M F B 1 0 + category M F B 0 1

end Audit.A4416s4
