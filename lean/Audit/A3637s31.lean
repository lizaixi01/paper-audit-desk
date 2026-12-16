import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s31

noncomputable def wreathShift {B : Type} [Group B] (b : B) : B ≃ B where
  toFun y := b * y
  invFun y := b⁻¹ * y
  left_inv y := inv_mul_cancel_left b y
  right_inv y := mul_inv_cancel_left b y

noncomputable def wreathAction (A B : Type) [AddCommGroup A] [Group B] :
    B →* MulAut (Multiplicative (B →₀ A)) where
  toFun b := (Finsupp.domCongr (wreathShift b)).toMultiplicative
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply Multiplicative.toAdd.injective
    ext x
    change f.toAdd ((1 : B)⁻¹ * x) = f.toAdd x
    simp
  map_mul' b₁ b₂ := by
    apply MulEquiv.ext
    intro f
    apply Multiplicative.toAdd.injective
    ext x
    change f.toAdd ((b₁ * b₂)⁻¹ * x) = f.toAdd (b₂⁻¹ * (b₁⁻¹ * x))
    simp [mul_assoc]

noncomputable def WreathProd (A B : Type) [AddCommGroup A] [Group B] : Type :=
  SemidirectProduct (Multiplicative (B →₀ A)) B (wreathAction A B)

noncomputable instance instGroupWreathProd (A B : Type) [AddCommGroup A] [Group B] :
    Group (WreathProd A B) :=
  SemidirectProduct.instGroup

def HasFiniteAsdim (X : Type) [MetricSpace X] : Prop :=
  ∃ d : ℕ, ∀ r : ℝ, 0 < r →
    ∃ U : Fin (d + 1) → Set (Set X),
      (∀ x : X, ∃ i, ∃ S ∈ U i, x ∈ S) ∧
      (∀ i, ∀ S₁ ∈ U i, ∀ S₂ ∈ U i, S₁ ≠ S₂ → ∀ x ∈ S₁, ∀ y ∈ S₂, r ≤ dist x y) ∧
      ∃ R : ℝ, ∀ i, ∀ S ∈ U i, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ R

def GroupHasFiniteAsdim (G : Type) [Group G] : Prop :=
  ∃ inst : MetricSpace G,
    (∀ g x y : G, @dist G inst.toDist (g * x) (g * y) = @dist G inst.toDist x y) ∧
    (∀ x : G, ∀ R : ℝ, Set.Finite { y : G | @dist G inst.toDist x y ≤ R }) ∧
    @HasFiniteAsdim G inst

def claim_1 : Prop :=
  (∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (LaurentPolynomial ℤ)),
    (H : Set (Matrix.SpecialLinearGroup (Fin 2) (LaurentPolynomial ℤ))) =
      { M | ∃ n : ℤ,
        M.1 0 0 = LaurentPolynomial.T n ∧
        M.1 0 1 ∈ Algebra.adjoin ℤ ({LaurentPolynomial.T 2, LaurentPolynomial.T (-2)} : Set (LaurentPolynomial ℤ)) ∧
        M.1 1 0 = 0 ∧
        M.1 1 1 = LaurentPolynomial.T (-n) } ∧
    Nonempty (WreathProd ℤ (Multiplicative ℤ) ≃* H)) ∧
  ¬ GroupHasFiniteAsdim (WreathProd ℤ (Multiplicative ℤ)) ∧
  (∃ f : Multiplicative (ℕ →₀ ℤ) →* WreathProd ℤ (Multiplicative ℤ), Function.Injective f) ∧
  (∀ p : ℕ, Nat.Prime p →
    (∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (LaurentPolynomial (ZMod p))),
      Nonempty (WreathProd (ZMod p) (Multiplicative ℤ) ≃* H)) ∧
    GroupHasFiniteAsdim (WreathProd (ZMod p) (Multiplicative ℤ)) ∧
    (∃ K : Subgroup (WreathProd (ZMod p) (Multiplicative ℤ)),
      ∃ _ : K.Normal,
      Nonempty (K ≃* Multiplicative (ℤ →₀ ZMod p)) ∧
      Nonempty ((WreathProd (ZMod p) (Multiplicative ℤ) ⧸ K) ≃* Multiplicative ℤ) ∧
      GroupHasFiniteAsdim K ∧
      GroupHasFiniteAsdim (WreathProd (ZMod p) (Multiplicative ℤ) ⧸ K)))

end Audit.A3637s31
