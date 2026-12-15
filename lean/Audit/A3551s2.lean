import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s2

def density (n r : ℕ) (G : Finset (Finset (Fin n))) : ℚ :=
  (G.card : ℚ) / (Nat.choose n r : ℚ)

def neighbourhood (n : ℕ) (G : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  Finset.filter (fun f => Disjoint f S ∧ f ∪ S ∈ G) Finset.univ.powerset

def isTypical (n r : ℕ) (G : Finset (Finset (Fin n))) (c h : ℚ) : Prop :=
  ∀ A : Finset (Finset (Fin n)),
    (∀ s ∈ A, s.card = r - 1) →
    (A.card : ℚ) ≤ h →
    let inter := Finset.filter
      (fun x => ∀ s ∈ A, x ∈ neighbourhood n G s) Finset.univ.powerset
    let d := density n r G
    let k := A.card
    ((inter.card : ℚ) ≥ (1 - (k : ℚ) * c) * d ^ k * (n : ℚ)) ∧
    ((inter.card : ℚ) ≤ (1 + (k : ℚ) * c) * d ^ k * (n : ℚ))

structure Extension (n r : ℕ) where
  V_H : Finset (Fin n)
  F : Finset (Fin n)
  H : Finset (Finset (Fin n))
  hF : F ⊆ V_H
  hV : ∀ e ∈ H, e ⊆ V_H
  hcard : ∀ e ∈ H, e.card = r
  phi : Fin n → Fin n
  hinj : ∀ x y, x ∈ F → y ∈ F → phi x = phi y → x = y

def induced (n r : ℕ) (E : Extension n r) : Finset (Finset (Fin n)) :=
  Finset.filter (fun e => e ⊆ E.F) E.H

def extensionRank (n r : ℕ) (E : Extension n r) : ℕ :=
  (E.H \ induced n r E).card

def extensionVertices (n r : ℕ) (E : Extension n r) : ℕ :=
  (E.V_H \ E.F).card

def embExt (n r : ℕ) (E : Extension n r)
    (ψ : {x // x ∈ E.V_H} → Fin n) : Fin n → Fin n :=
  fun v => if h : v ∈ E.V_H then ψ ⟨v, h⟩ else E.phi v

def X_E (n r : ℕ) (G : Finset (Finset (Fin n))) (E : Extension n r) : ℕ :=
  let candidates : Finset ({x // x ∈ E.V_H} → Fin n) :=
    Finset.filter (fun ψ =>
      Function.Injective ψ ∧
      (∀ x (hx : x ∈ E.F), ψ ⟨x, E.hF hx⟩ = E.phi x) ∧
      (∀ e ∈ E.H,
        e ⊆ E.F ∨ e.image (embExt n r E ψ) ∈ G)) Finset.univ
  candidates.card

def claim_1 : Prop :=
  ∀ (n r : ℕ) (h : ℕ) (c : ℚ)
    (G : Finset (Finset (Fin n))),
    (∀ e ∈ G, e.card = r) →
    c < ((h : ℚ) ^ 2)⁻¹ →
    isTypical n r G c (h : ℚ) →
    ∀ E : Extension n r,
      E.H.card ≤ h →
      let d := density n r G
      let e_E := extensionRank n r E
      let v_E := extensionVertices n r E
      let X := X_E n r G E
      ((X : ℚ) ≥ (1 - ((e_E + 1 : ℕ) : ℚ) * c) * d ^ e_E * (n : ℚ) ^ v_E) ∧
      ((X : ℚ) ≤ (1 + ((e_E + 1 : ℕ) : ℚ) * c) * d ^ e_E * (n : ℚ) ^ v_E)

end Audit.A3551s2
