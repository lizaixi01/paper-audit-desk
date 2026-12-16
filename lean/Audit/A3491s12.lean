import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s12

open Classical in
noncomputable def dualGroup (G : Type*) [AddCommGroup G] [Fintype G] : Type _ :=
  Additive (AddChar G ℂ)

open Classical in
noncomputable def dualFintype (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype (dualGroup G) :=
  Fintype.ofEquiv (AddChar G ℂ)
    { toFun := Additive.ofMul
      invFun := Additive.toMul
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open Classical in
noncomputable def dualAddCommGroup (G : Type*) [AddCommGroup G] [Fintype G] :
    AddCommGroup (dualGroup G) := Additive.addCommGroup

noncomputable def charApply (G : Type*) [AddCommGroup G] [Fintype G]
    (γ : dualGroup G) (x : G) : ℂ :=
  (Additive.toMul γ) x

noncomputable def l2norm (G : Type*) [Fintype G] (ω : G → ℝ) : ℝ :=
  Real.sqrt (∑ x, (ω x) ^ 2)

noncomputable def charFun (G : Type*) [Fintype G] [DecidableEq G]
    (Γ : Finset G) (x : G) : ℝ := if x ∈ Γ then 1 else 0

noncomputable def energy (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (ω : G → ℝ) (Γ : Finset G) : ℝ :=
  ∑ v : (Fin m → G) × (Fin m → G),
    (∏ i : Fin m, ω (v.1 i)) * (∏ j : Fin m, ω (v.2 j)) *
      charFun G Γ (∑ i : Fin m, v.1 i - ∑ j : Fin m, v.2 j)

noncomputable def restrictedEnergy (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t1 t2 : ℕ) (ω : G → ℝ) (Γ : Finset G) : ℝ :=
  ∑ p : Finset G × Finset G,
    if p.1.card = t1 ∧ p.2.card = t2 ∧ Disjoint p.1 p.2 then
      (∏ γ ∈ p.1 ∪ p.2, ω γ) *
        charFun G Γ (∑ γ ∈ p.1, γ - ∑ γ' ∈ p.2, γ')
    else 0

noncomputable def translateSet (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset G) (l : G) : Finset G := Γ.image (fun γ => γ + l)

noncomputable def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  letI : Fintype (dualGroup G) := dualFintype G
  letI : AddCommGroup (dualGroup G) := dualAddCommGroup G
  letI : DecidableEq (dualGroup G) := Classical.typeDecidableEq (dualGroup G)
  ∀ (Γ : Finset (dualGroup G)) (ω : dualGroup G → ℝ),
    (∀ γ, 0 ≤ ω γ) →
    ∀ (m : ℕ), 2 ≤ m →
      energy (dualGroup G) m ω Γ ≤
        (2 : ℝ) ^ (4 * m) * ((m.factorial : ℝ)) ^ 2 *
          (l2norm (dualGroup G) ω) ^ (2 * m) *
          ∑ t1 ∈ Finset.range (m + 1), ∑ t2 ∈ Finset.range (m + 1),
            (l2norm (dualGroup G) ω) ^ (-((t1 : ℝ) + (t2 : ℝ))) /
              Real.sqrt (((m - t1).factorial : ℝ) * ((m - t2).factorial : ℝ)) *
              ⨆ l : dualGroup G,
                restrictedEnergy (dualGroup G) t1 t2 ω (translateSet (dualGroup G) Γ l)

end Audit.A3491s12
