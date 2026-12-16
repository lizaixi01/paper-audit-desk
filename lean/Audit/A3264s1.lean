import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3264s1

abbrev Evec (n : ℕ) : Type := Fin n → ℚ

abbrev Elat (n : ℕ) : Type := Fin n → ℤ

abbrev Ereal (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

abbrev EndEZ (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℤ

noncomputable def toRealMat (n : ℕ) (φ : EndEZ n) : Matrix (Fin n) (Fin n) ℝ :=
  φ.map (fun z => (z : ℝ))

noncomputable def opNormInf (n : ℕ) (φ : EndEZ n) : ℝ :=
  sSup ((fun v : Ereal n =>
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
      ((toRealMat n φ).mulVec (EuclideanSpace.equiv (Fin n) ℝ v))‖) ''
    {v : Ereal n | ‖v‖ ≤ 1})

noncomputable def Hheight (n : ℕ) (φ : EndEZ n) : ℝ :=
  max 1 (opNormInf n φ)

noncomputable def absNormInf (n : ℕ) (φ : EndEZ n) : ℝ :=
  sSup ((fun p : Fin n × Fin n => |(φ p.1 p.2 : ℝ)|) '' Set.univ)

noncomputable def Hclass (n : ℕ) (φ : EndEZ n) : ℝ :=
  absNormInf n φ

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 < C ∧
    ∀ φ : EndEZ n, (1 / C) * Hclass n φ ≤ Hheight n φ ∧ Hheight n φ ≤ C * Hclass n φ

end Audit.A3264s1
