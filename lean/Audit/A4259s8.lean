import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4259s8

def partiteChain {m r : ℕ} (part : Fin m → Fin r)
    (C : Finset (Finset (Fin m))) : Prop :=
  ∀ A ∈ C, (∀ a ∈ A, ∀ b ∈ A, part a = part b → a = b) ∧
    ∀ B : Finset (Fin m), B ⊆ A → B ∈ C

noncomputable def assignments {m n r : ℕ} (P : Fin m → Fin r) (X : Fin n → Fin r) :
    Finset (Fin m → Fin n) := by
  classical
  exact Finset.univ.filter (fun φ => ∀ i, X (φ i) = P i)

def supportedFactors {t n : ℕ} (J : Finset (Finset (Fin t)))
    (H : Finset (Finset (Fin n))) (T : Finset (Fin t → Fin n))
    (g : Finset (Fin t) → (Fin t → Fin n) → ℝ) : Prop :=
  ∀ A ∈ J, ∀ τ ∈ T,
    |g A τ| ≤ 1 ∧ (A.image τ ∉ H → g A τ = 0) ∧
    ∀ τ' ∈ T, A.image τ = A.image τ' → g A τ = g A τ'

def claim_1 : Prop :=
  ∀ (k r t n : ℕ) (hkr : k ≤ r), 0 < k → r ≤ t →
  ∀ (X : Fin n → Fin r) (E : Fin t → Fin r) (base : Fin r → Fin t),
    Function.Surjective X → (∀ i, E (base i) = i) →
  ∀ (H : Finset (Finset (Fin n))) (J : Finset (Finset (Fin t))),
    partiteChain X H → partiteChain E J →
    let S := (Finset.univ : Finset (Fin k)).image (fun i => base (Fin.castLE hkr i))
    S ∉ J → (∀ A : Finset (Fin t), A ⊆ S → A ≠ S → A ∈ J) →
    ∃ (m : ℕ) (π : Fin m → Fin t) (tag : Fin m → ℕ)
      (orig : Fin r → Fin m) (alt : Fin k → Fin m) (K : Finset (Finset (Fin m))),
      Function.Injective (fun z => (π z, tag z)) ∧
      (∀ i, π (orig i) = base i ∧ tag (orig i) = 0) ∧
      (∀ i, π (alt i) = base (Fin.castLE hkr i) ∧ tag (alt i) = 1) ∧
      partiteChain (E ∘ π) K ∧
      (∀ B ∈ K, B.card < k ∧ B.image π ∈ J) ∧
      (∀ A ∈ J, A.card < k → (K.filter (fun B => B.image π = A)).card = 2 ^ k) ∧
      let T := assignments E X
      let Ω := assignments (E ∘ π) X
      ∀ (f : (Fin r → Fin n) → ℝ) (g : Finset (Fin t) → (Fin t → Fin n) → ℝ),
        supportedFactors J H T g →
        ((∑ τ ∈ T, f (τ ∘ base) * ∏ A ∈ J, g A τ) / (T.card : ℝ)) ^ (2 ^ k : ℕ) ≤
          (∑ ω ∈ Ω,
            (∏ b : Fin k → Bool, f (fun i =>
              if hi : i.val < k then
                if b ⟨i.val, hi⟩ then ω (alt ⟨i.val, hi⟩) else ω (orig i)
              else ω (orig i))) *
            ∏ B ∈ K, (if B.image ω ∈ H then (1 : ℝ) else 0)) / (Ω.card : ℝ)

end Audit.A4259s8
