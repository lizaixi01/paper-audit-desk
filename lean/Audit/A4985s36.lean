import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s36

def Incomp {L : Type} [LE L] (a b : L) : Prop :=
  ¬(a ≤ b) ∧ ¬(b ≤ a)

def Comp {L : Type} [LE L] (a b : L) : Prop :=
  a ≤ b ∨ b ≤ a

def IsUninorm {L : Type} [Lattice L] [BoundedOrder L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
  (∀ x, U e x = x)

def IsSubUninorm {L : Type} [Lattice L] [BoundedOrder L] (ρ e : L) (Ustar : L → L → L) : Prop :=
  e ≤ ρ ∧
  (∀ x y, x ≤ ρ → y ≤ ρ → Ustar x y ≤ ρ) ∧
  (∀ x y, x ≤ ρ → y ≤ ρ → Ustar x y = Ustar y x) ∧
  (∀ x y z, x ≤ ρ → y ≤ ρ → z ≤ ρ → Ustar (Ustar x y) z = Ustar x (Ustar y z)) ∧
  (∀ x₁ x₂ y₁ y₂, x₁ ≤ ρ → x₂ ≤ ρ → y₁ ≤ ρ → y₂ ≤ ρ → x₁ ≤ x₂ → y₁ ≤ y₂ →
    Ustar x₁ y₁ ≤ Ustar x₂ y₂) ∧
  (∀ x, x ≤ ρ → Ustar e x = x)

def InUb {L : Type} [Lattice L] [BoundedOrder L] (e : L) (U : L → L → L) : Prop :=
  IsUninorm e U ∧ ∀ x y, U x y ≤ e → x ≤ e ∧ y ≤ e

def InUbSub {L : Type} [Lattice L] [BoundedOrder L] (ρ e : L) (Ustar : L → L → L) : Prop :=
  IsSubUninorm ρ e Ustar ∧ ∀ x y, x ≤ ρ → y ≤ ρ → Ustar x y ≤ e → x ≤ e ∧ y ≤ e

def InUmax {L : Type} [Lattice L] [BoundedOrder L] (e : L) (U : L → L → L) : Prop :=
  e ≠ ⊥ ∧ e ≠ ⊤ ∧ IsUninorm e U ∧ ∀ x y, x < e → ¬(y ≤ e) → U x y = y

def InUmaxSub {L : Type} [Lattice L] [BoundedOrder L] (ρ e : L) (Ustar : L → L → L) : Prop :=
  e ≠ ⊥ ∧ e ≠ ρ ∧ IsSubUninorm ρ e Ustar ∧
  ∀ x y, x < e → y ≤ ρ → ¬(y ≤ e) → Ustar x y = y

noncomputable def U2 {L : Type} [Lattice L] [BoundedOrder L] (ρ e q : L) (Ustar : L → L → L) :
    L → L → L :=
  fun x y => by
    classical
    exact
      if x ≤ ρ ∧ y ≤ ρ then Ustar x y
      else if ¬(x ≤ ρ) ∧ y ≤ e then x
      else if x ≤ e ∧ ¬(y ≤ ρ) then y
      else if (Incomp e x ∧ Incomp ρ x) ∧ (Incomp e y ∧ Incomp ρ y) then x ⊔ y ⊔ q
      else ⊤

def Thm33Geom {L : Type} [Lattice L] [BoundedOrder L] (ρ e q : L) : Prop :=
  ρ ≠ ⊥ ∧ ρ ≠ ⊤ ∧
  (Incomp ρ q ∧ Comp e q) ∧
  (∀ ι, Incomp e ι ∧ Incomp ρ ι ∧ Incomp q ι → ι ⊔ q = ⊤) ∧
  (∀ ι κ, (Incomp e ι ∧ Incomp ρ ι ∧ Comp q ι) → (Incomp e κ ∧ Comp ρ κ) → Incomp ι κ)

/-- 论文 2407.02051v1 Remark 3.8 的独立复核陈述 -/
def claim_1 : Prop :=
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (ρ e q : L) (Ustar : L → L → L),
    IsSubUninorm ρ e Ustar → ρ = ⊤ → ∀ x y, U2 ρ e q Ustar x y = Ustar x y) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (ρ e q : L) (Ustar : L → L → L),
    Thm33Geom ρ e q → IsSubUninorm ρ e Ustar →
    InUbSub ρ e Ustar → InUb e (U2 ρ e q Ustar)) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] (ρ e q : L) (Ustar : L → L → L),
    Thm33Geom ρ e q → IsSubUninorm ρ e Ustar →
    (InUmax e (U2 ρ e q Ustar) ↔ InUmaxSub ρ e Ustar))

end Audit.A4985s36
