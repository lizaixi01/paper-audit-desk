import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3263s3

/-- The commutator `g h g⁻¹ h⁻¹` of two elements of a free group, used for the
brackets `[x,y]` in the presentations of the paper. -/
def commG {n : ℕ} (g h : FreeGroup (Fin n)) : FreeGroup (Fin n) := g * h * g⁻¹ * h⁻¹

/-- The generator `x` of the free group used in the presentations. -/
def genX {n : ℕ} : FreeGroup (Fin (n+1)) := FreeGroup.of 0

/-- The generator `y` of the free group used in the presentations. -/
def genY {n : ℕ} : FreeGroup (Fin (n+2)) := FreeGroup.of 1

/-- The generator `z` of the free group used in the presentations. -/
def genZ : FreeGroup (Fin 3) := FreeGroup.of 2

/-- Relations of `D_4 = ⟨ x, y | x² = y⁴ = 1, y x = x y³ ⟩`. -/
def relD4 : Set (FreeGroup (Fin 2)) :=
  { w | w = genX ^ 2
      ∨ w = genY ^ 4
      ∨ w = genY * genX * (genX * genY ^ 3)⁻¹ }

/-- Relations of `Q = ⟨ x, y | x² = y², x⁴ = y⁴ = 1, y⁻¹ x y = x⁻¹ ⟩`. -/
def relQ : Set (FreeGroup (Fin 2)) :=
  { w | w = genX ^ 2 * (genY ^ 2)⁻¹
      ∨ w = genX ^ 4
      ∨ w = genY ^ 4
      ∨ w = genY ⁻¹ * genX * genY * genX }

/-- Relations of `M(p) = ⟨ x, y, z | xᵖ = yᵖ = zᵖ = 1, [x,z] = [x,y] = 1, [x,y] = z ⟩`,
printed in the paper with both `[x,y] = 1` and `[x,y] = z`. -/
def relMp (p : ℕ) : Set (FreeGroup (Fin 3)) :=
  { w | w = genX ^ p
      ∨ w = genY ^ p
      ∨ w = genZ ^ p
      ∨ w = commG genX genZ
      ∨ w = commG genX genY
      ∨ w = commG genX genY * genZ ⁻¹ }

/-- Relations of `M_3(p) = ⟨ x, y | x^{p²} = yᵖ = 1, y⁻¹ x y = x^{1+p} ⟩`. -/
def relM3p (p : ℕ) : Set (FreeGroup (Fin 2)) :=
  { w | w = genX ^ (p ^ 2)
      ∨ w = genY ^ p
      ∨ w = genY ⁻¹ * genX * genY * (genX ^ (1 + p))⁻¹ }

/-- The dihedral group `D_4` as presented in the paper. -/
abbrev D4 := PresentedGroup relD4

/-- The quaternion group `Q` as presented in the paper. -/
abbrev Q := PresentedGroup relQ

/-- The group `M(p)` as presented in the paper. -/
abbrev Mp (p : ℕ) := PresentedGroup (relMp p)

/-- The group `M_3(p)` as presented in the paper. -/
abbrev M3p (p : ℕ) := PresentedGroup (relM3p p)

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p) (G : Type) [Group G],
    (∃ a b : G, a * b ≠ b * a) →
    Nat.card G = p ^ 3 →
      (p = 2 →
        (Nonempty (G ≃* D4) ∨ Nonempty (G ≃* Q)))
      ∧ (p ≠ 2 →
        (Nonempty (G ≃* Mp p) ∨ Nonempty (G ≃* M3p p)))

end Audit.A3263s3
