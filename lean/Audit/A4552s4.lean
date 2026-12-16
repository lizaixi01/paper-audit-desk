import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4552s4

open Set Filter
open scoped Classical

variable (K : Type) [Field K] {F : Type} [Field F] [Algebra K F] {r e : ℕ}

def vars (x : F) (p : Fin r → F) (s : Fin e → F) : Unit ⊕ (Fin r ⊕ Fin e) → F :=
  Sum.elim (fun _ => x) (Sum.elim p s)

noncomputable def intermediateRing (x : F) (p : Fin r → F) (s : Fin e → F) (j : ℕ) : Subring F :=
  Subring.closure ((↑(IntermediateField.adjoin K {x}) : Set F) ∪ range p ∪
    range (fun i => (p i)⁻¹) ∪ s '' {i | i.val < j})

def tower (σ : RingAut F) (x : F) (p a : Fin r → F) (s f : Fin e → F) : Prop :=
  AlgebraicIndependent K (vars x p s) ∧ IntermediateField.adjoin K (range (vars x p s)) = ⊤ ∧
  {u | σ u = u} = range (algebraMap K F) ∧ σ x = x + 1 ∧
  (∀ i, a i ≠ 0 ∧ a i ∈ IntermediateField.adjoin K {x} ∧ σ (p i) = a i * p i) ∧
  (∀ j, f j ≠ 0 ∧ f j ∈ intermediateRing K x p s j.val ∧ σ (s j) = s j + f j)

def evaluates (σ : RingAut F) (R : Subring F) (ev : F → ℕ → K) : Prop :=
  (∀ c : K, ∀ n, ev (algebraMap K F c) n = c) ∧
  ∃ β : F → ℕ, (∀ z ∈ R, ∀ w ∈ R, ∀ n, max (β z) (β w) ≤ n →
    ev (z*w) n = ev z n * ev w n ∧ ev (z+w) n = ev z n + ev w n) ∧
  (∀ z ∈ R, ∀ j : ℤ, ∀ n : ℕ, β z + (-j).toNat ≤ n →
    ev ((σ^j) z) n = ev z ((n:ℤ)+j).toNat)

def constructed (x : F) (p a : Fin r → F) (s f : Fin e → F) (ev : F → ℕ → K) : Prop :=
  (∀ u v : Polynomial K, v ≠ 0 → IsCoprime u v → ∀ k : ℕ,
    ev (Polynomial.aeval x u / Polynomial.aeval x v) k = u.eval (k:K) / v.eval (k:K)) ∧
  (∀ i, ∃ (c : K) (l : ℕ), c ≠ 0 ∧ (∀ j ≥ l, ev (a i) j ≠ 0) ∧
    ∀ k, ev (p i) k = c * ∏ j ∈ Finset.Icc l k, ev (a i) (j-1)) ∧
  (∀ i, ∃ (c : K) (l : ℕ), ∀ k, ev (s i) k = (∑ j ∈ Finset.Icc l k, ev (f i) (j-1)) + c) ∧
  (∀ (m : ℕ) (b : Fin m → F) (u : Fin m → Fin r → ℤ) (v : Fin m → Fin e → ℕ),
    (∀ j, b j ∈ IntermediateField.adjoin K {x}) →
    Function.Injective (fun j => (u j,v j)) → ∀ k,
    ev (∑ j, b j * (∏ i, (p i)^(u j i)) * (∏ i, (s i)^(v j i))) k =
      ∑ j, ev (b j) k * (∏ i, (ev (p i) k)^(u j i)) * (∏ i, (ev (s i) k)^(v j i)))

def embeds (σ : RingAut F) (R : Subring F) (ev : F → ℕ → K) : Prop :=
  (∀ z ∈ R, ∀ w ∈ R, (ev z =ᶠ[atTop] ev w) → z = w) ∧
  (∀ z ∈ R, ∀ w ∈ R, (ev (z*w) =ᶠ[atTop] ev z * ev w) ∧
      (ev (z+w) =ᶠ[atTop] ev z + ev w)) ∧
  (∀ z ∈ R, ∀ j : ℤ, (σ^j) z ∈ R ∧
    ev ((σ^j) z) =ᶠ[atTop] (fun n => ev z ((n:ℤ)+j).toNat))

def claim_1 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (σ : RingAut F)
    (x : F) (r e : ℕ) (p a : Fin r → F) (s f : Fin e → F),
    tower K σ x p a s f →
      let R := intermediateRing K x p s e
      ∀ ev : F → ℕ → K, evaluates K σ R ev → constructed K x p a s f ev → embeds K σ R ev

end Audit.A4552s4
