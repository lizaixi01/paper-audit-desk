import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s7

open scoped BigOperators Classical
abbrev Dual (G : Type) [AddCommGroup G] := Additive (AddChar G Circle)
def fourier {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℂ) (c : Dual G) : ℂ :=
  ∑ x,f x*(Additive.toMul c x:ℂ)
noncomputable def lOne {G : Type} [Fintype G] (f : G → ℂ) : ℝ := ∑ x,‖f x‖
noncomputable def lP {G : Type} [Fintype G] (f : G → ℂ) (p : ℝ) : ℝ :=
  (∑ x,‖f x‖^p)^(1/p)
noncomputable def ind {G : Type} (B : Finset G) (x : G) : ℂ :=
  if x∈B then 1 else 0
noncomputable def ell (x : ℝ) : ℝ := 2+(Int.ceil (Real.log (1/x)):ℝ)
def symmetric {G : Type} [AddCommGroup G] (S : Finset G) : Prop := ∀ x∈S,-x∈S
def control {G : Type} [AddCommGroup G] (S : Finset G) (D : Finset (Dual G)) (ε : ℝ) : Prop :=
  ∀ x∈S,∀ c∈D,‖1-(Additive.toMul c x:ℂ)‖≤ε
noncomputable def addSets {G : Type} [AddCommGroup G] (B C : Finset G) : Finset G :=
  Finset.image₂ (· + ·) B C
noncomputable def extend {G : Type} (B : Finset G) (f : B → ℂ) (x : G) : ℂ :=
  if hx : x∈B then f ⟨x,hx⟩ else 0
def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [Fintype (Dual G)]
    (B B' A : Finset G),B.Nonempty → B'.Nonempty → A.Nonempty → A⊆B →
    ∀ f : B' → ℝ,(∀ x : B',-1≤f x ∧ f x≤1) → (∃ x : B',f x≠0) →
    ∀ ν : ℝ,0<ν →
    let α := (A.card:ℝ)/(B.card:ℝ)
    let fExt := extend B' (fun x => (f x:ℂ))
    let τ := lOne fExt/(B.card:ℝ)
    let balanced := fun x => ind A x-(α:ℂ)*ind B x
    (∑ c : Dual G,‖fourier fExt c‖*‖fourier balanced c‖^2)=
      ν*α*lOne fExt*(A.card:ℝ)*(Fintype.card G:ℝ) →
    ∃ D : Finset (Dual G),(D.card:ℝ)≤(2:ℝ)^16*ell τ*(ν*α)⁻¹ ∧
      ∀ C : Finset G,symmetric C → control C D ((4*(D.card:ℝ))⁻¹) →
        ((addSets (addSets C C) B \ B).card:ℝ)≤(2:ℝ)^(-17:ℤ)*ν*α*(B.card:ℝ) →
        ((addSets C B' \ B').card:ℝ)≤(2:ℝ)^(-4:ℤ)*Real.exp (-((2:ℝ)^4*ell τ*ell (ν*α)))*(B'.card:ℝ) →
        ∃ x : G,(((A.image (· - x)) ∩ C).card:ℝ)≥
          (1+(2:ℝ)^(-16:ℤ)*ν)*α*(C.card:ℝ)

end Audit.A3491s7
