import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s2

def IsRGraph (n r : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ G, e.card = r

noncomputable def densityR (n r : ℕ) (G : Finset (Finset (Fin n))) : ℝ :=
  (G.card : ℝ) / ((Nat.choose n r : ℕ) : ℝ)

noncomputable def interCountR (n r : ℕ) (G : Finset (Finset (Fin n))) (A : Finset (Finset (Fin n))) : ℕ :=
  (Finset.univ.filter (fun v => ∀ S ∈ A, v ∉ S ∧ insert v S ∈ G)).card

noncomputable def TypicalR (n r h : ℕ) (c : ℝ) (G : Finset (Finset (Fin n))) : Prop :=
  IsRGraph n r G ∧
    ∀ A : Finset (Finset (Fin n)),
      (∀ S ∈ A, S.card = r - 1) → A.card ≤ h →
        (1 - (A.card : ℝ) * c) * (densityR n r G) ^ A.card * (n : ℝ) ≤
          (interCountR n r G A : ℝ) ∧
        (interCountR n r G A : ℝ) ≤
          (1 + (A.card : ℝ) * c) * (densityR n r G) ^ A.card * (n : ℝ)

def vertexSetR {m : ℕ} (H : Finset (Finset (Fin m))) : Finset (Fin m) :=
  H.biUnion id

def rankExt {m : ℕ} (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) : ℕ :=
  (H.filter (fun e => ¬ e ⊆ F)).card

def vExt {m : ℕ} (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) : ℕ :=
  (vertexSetR H \ F).card

noncomputable def extCountR {m : ℕ} (n : ℕ)
    (G : Finset (Finset (Fin n))) (H : Finset (Finset (Fin m))) (F : Finset (Fin m))
    (φ : {x : Fin m // x ∈ F} → Fin n) : ℕ :=
  (Finset.univ.filter (fun ψ : {x : Fin m // x ∈ vertexSetR H} → Fin n =>
    Function.Injective ψ ∧
      (∀ y : {x : Fin m // x ∈ vertexSetR H}, ∀ hy : y.1 ∈ F, ψ y = φ ⟨y.1, hy⟩) ∧
      ∀ e ∈ H, ¬ e ⊆ F → (e.subtype (fun x => x ∈ vertexSetR H)).image ψ ∈ G)).card

noncomputable def claim_1 : Prop :=
  ∀ (n r h : ℕ) (c : ℝ) (G : Finset (Finset (Fin n))),
    1 ≤ r →
    TypicalR n r h c G →
    c < (h : ℝ) ^ (-2 : ℤ) →
    ∀ (m : ℕ) (H : Finset (Finset (Fin m))) (F : Finset (Fin m))
      (φ : {x : Fin m // x ∈ F} → Fin n),
      IsRGraph n r G →
      (∀ e ∈ H, e.card = r) →
      F ⊆ vertexSetR H →
      Function.Injective φ →
      H.card ≤ h →
      (1 - ((rankExt H F : ℝ) + 1) * c) *
          (densityR n r G) ^ (rankExt H F) * (n : ℝ) ^ (vExt H F) ≤
        (extCountR n G H F φ : ℝ) ∧
      (extCountR n G H F φ : ℝ) ≤
        (1 + ((rankExt H F : ℝ) + 1) * c) *
          (densityR n r G) ^ (rankExt H F) * (n : ℝ) ^ (vExt H F)

end Audit.A3551s2
