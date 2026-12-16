import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s26

noncomputable def densityOf (r n : ℕ) (L : Finset (Finset (Fin n))) : ℝ :=
  (L.card : ℝ) / (Nat.choose n r : ℝ)

def isThetaBounded (r : ℕ) (θ : ℝ) {n : ℕ} (J : Finset (Fin n) → ℤ) : Prop :=
  ∀ f : Finset (Fin n), f.card = r - 1 →
    (∑ e ∈ Finset.univ.filter (fun e : Finset (Fin n) => e.card = r ∧ f ⊆ e),
      |(J e : ℝ)|) < θ * (n : ℝ)

def isTypical (r : ℕ) (c : ℝ) (h : ℕ) {n : ℕ}
    (L : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ L, e.card = r) ∧
  ∀ A : Finset (Finset (Fin n)),
    (∀ S ∈ A, S.card = r - 1) → A.card ≤ h →
      ((1 - (A.card : ℝ) * c) * (densityOf r n L) ^ A.card * (n : ℝ) ≤
        ((Finset.univ.filter
          (fun f : Finset (Fin n) => f.card = r - (r - 1) ∧
            (∀ S ∈ A, Disjoint f S ∧ f ∪ S ∈ L))).card : ℝ)) ∧
      (((Finset.univ.filter
          (fun f : Finset (Fin n) => f.card = r - (r - 1) ∧
            (∀ S ∈ A, Disjoint f S ∧ f ∪ S ∈ L))).card : ℝ) ≤
        (1 + (A.card : ℝ) * c) * (densityOf r n L) ^ A.card * (n : ℝ))

noncomputable def embeddingFinset {n m : ℕ}
    (L : Finset (Finset (Fin n))) (H : Finset (Finset (Fin m)))
    (W F : Finset (Fin m)) (φ : Fin m → Fin n) :
    Finset (Fin m → Fin n) :=
  Finset.univ.filter (fun ψ =>
    (∀ a ∈ W, ∀ b ∈ W, ψ a = ψ b → a = b) ∧
    (∀ x ∈ F, ψ x = φ x) ∧
    (∀ x : Fin m, x ∉ W → ψ x = φ x) ∧
    (∀ f ∈ H, ¬ f ⊆ F → f.image ψ ∈ L))

def extensionEdges {m : ℕ} (H : Finset (Finset (Fin m)))
    (F : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  H.filter (fun f => ¬ f ⊆ F)

def isBoundedWrt (r : ℕ) (θ : ℝ) (s : ℕ) {n : ℕ}
    (L : Finset (Finset (Fin n))) (J : Finset (Fin n) → ℤ) : Prop :=
  ∀ (m : ℕ) (W : Finset (Fin m)) (H' : Finset (Finset (Fin m)))
    (F : Finset (Fin m)) (φ : Fin m → Fin n) (e : Finset (Fin m)),
    (∀ f ∈ H', f.card = r) →
    e.card = r →
    (∀ x ∈ W, ∃ f ∈ H', x ∈ f) →
    (∀ x ∈ e, x ∈ W) →
    e ∉ H' →
    F ⊆ W →
    (∀ x ∈ F, ∀ y ∈ F, φ x = φ y → x = y) →
    ¬ e ⊆ F →
    (insert e H').card ≤ s →
    (∑ ψ ∈ embeddingFinset L H' W F φ,
      |(J (e.image ψ) : ℝ)|) <
      θ * (densityOf r n L) ^ (extensionEdges H' F).card *
        (n : ℝ) ^ (W \ F).card

noncomputable def shadowOfCliqueFunction {n q : ℕ}
    (Φ : Finset (Fin n) → ℤ) (e : Finset (Fin n)) : ℤ :=
  ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin n) => Q.card = q ∧ e ⊆ Q), Φ Q

noncomputable def shadowPlus {n q : ℕ}
    (Φ : Finset (Fin n) → ℤ) (e : Finset (Fin n)) : ℤ :=
  ∑ Q ∈ Finset.univ.filter
    (fun Q : Finset (Fin n) => Q.card = q ∧ e ⊆ Q ∧ 0 < Φ Q), Φ Q

noncomputable def shadowMinus {n q : ℕ}
    (Φ : Finset (Fin n) → ℤ) (e : Finset (Fin n)) : ℤ :=
  ∑ Q ∈ Finset.univ.filter
    (fun Q : Finset (Fin n) => Q.card = q ∧ e ⊆ Q ∧ Φ Q < 0), -Φ Q

def claim_1 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q → ∃ n0 : ℕ, ∀ n : ℕ, n0 < n →
    ∀ (θ c : ℝ) (L : Finset (Finset (Fin n))) (J : Finset (Fin n) → ℤ),
      0 < θ →
      isThetaBounded r θ J →
      isTypical r c (Nat.choose q r) L →
      isBoundedWrt r θ (Nat.choose q r) L J →
      ∃ (J' : Finset (Fin n) → ℤ) (Φ : Finset (Fin n) → ℤ),
        (∀ e : Finset (Fin n), e.card = r → e ∉ L → J' e = 0) ∧
        (∀ e : Finset (Fin n), e.card = r →
          shadowOfCliqueFunction (q := q) Φ e = J e - J' e) ∧
        isThetaBounded r ((q : ℝ) ^ q * θ) J' ∧
        isThetaBounded r ((q : ℝ) ^ q * θ)
          (shadowPlus (q := q) Φ) ∧
        isThetaBounded r ((q : ℝ) ^ q * θ)
          (shadowMinus (q := q) Φ)

end Audit.A3551s26
