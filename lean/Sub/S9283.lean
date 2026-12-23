import Mathlib
import Audit.A7585

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9283

open Finset Polynomial Audit.A7585
theorem prove_claim_3 : claim_3 := by
  intro X _ r hr hbij
  set σ : X → X → X := fun a b => (r (a, b)).1 with hσdef
  set τ : X → X → X := fun b a => (r (a, b)).2 with hτdef
  have hr_pair : ∀ a b : X, r (a, b) = (σ a b, τ b a) := fun a b => rfl
  have hsigma : ∀ a : X, sigma r a = σ a := fun a => rfl
  have hR1 : ∀ a b : X, σ (σ a b) (τ b a) = a := by
    intro a b
    have h := hr (a, b)
    rw [hr_pair a b, hr_pair (σ a b) (τ b a)] at h
    exact congrArg Prod.fst h
  have hR2 : ∀ a b : X, τ (τ b a) (σ a b) = b := by
    intro a b
    have h := hr (a, b)
    rw [hr_pair a b, hr_pair (σ a b) (τ b a)] at h
    exact congrArg Prod.snd h
  have hσbij : ∀ a : X, Function.Bijective (σ a) := hbij
  have hS_of_prop : Prop31Cond r →
      ∀ a b z : X, σ (σ a b) (σ (τ b a) z) = σ a (σ b z) := by
    intro hprop a b z
    have h := congrFun (hprop (σ a b) a) z
    simp only [hsigma] at h
    have e1 : Function.invFun (σ (σ a b)) a = τ b a := by
      apply (hσbij (σ a b)).injective
      rw [Function.rightInverse_invFun (hσbij (σ a b)).surjective, hR1 a b]
    have e2 : Function.invFun (σ a) (σ a b) = b :=
      Function.leftInverse_invFun (hσbij a).injective b
    rw [e1, e2] at h
    exact h
  have hprop_of_S : (∀ a b z : X, σ (σ a b) (σ (τ b a) z) = σ a (σ b z)) →
      Prop31Cond r := by
    intro hS x y
    funext z
    simp only [hsigma]
    set y' := Function.invFun (σ x) y with hy'def
    have hy' : σ x y' = y :=
      Function.rightInverse_invFun (hσbij x).surjective y
    have e1 : τ y' x = Function.invFun (σ y) x := by
      apply (hσbij y).injective
      rw [Function.rightInverse_invFun (hσbij y).surjective, ← hy', hR1 x y']
    have h := hS x y' z
    rw [hy', e1] at h
    exact h.symm
  constructor
  · intro hyb
    apply hprop_of_S
    intro a b z
    have h := hyb (a, b, z)
    simp only [r1, r2] at h
    have h1 := congrArg Prod.fst h
    simp only [] at h1
    exact h1
  · intro hprop
    have hS := hS_of_prop hprop
    have heq2 : ∀ x y z : X, τ (σ (τ y x) z) (σ x y) = σ (τ (σ y z) x) (τ z y) := by
      intro x y z
      apply (hσbij (σ x (σ y z))).injective
      have hL : σ (σ x (σ y z)) (τ (σ (τ y x) z) (σ x y)) = σ x y := by
        rw [← hS x y z]
        exact hR1 (σ x y) (σ (τ y x) z)
      have hR : σ (σ x (σ y z)) (σ (τ (σ y z) x) (τ z y)) = σ x y := by
        rw [hS x (σ y z) (τ z y), hR1 y z]
      rw [hL, hR]
    have heq3 : ∀ x y z : X, τ z (τ y x) = τ (τ z y) (τ (σ y z) x) := by
      intro x y z
      set s := τ (σ (τ y x) z) (σ x y) with hsdef
      apply (hσbij s).injective
      have hL : σ s (τ z (τ y x)) = τ (σ y z) x := by
        have h := heq2 (σ x y) (τ y x) z
        rw [hR2 x y, hR1 x y] at h
        exact h.symm
      have hR : σ s (τ (τ z y) (τ (σ y z) x)) = τ (σ y z) x := by
        rw [hsdef, heq2 x y z]
        exact hR1 (τ (σ y z) x) (τ z y)
      rw [hL, hR]
    intro p
    obtain ⟨x, y, z⟩ := p
    simp only [r1, r2]
    apply Prod.ext
    · exact hS x y z
    · apply Prod.ext
      · exact heq2 x y z
      · exact heq3 x y z

end Sub.S9283
