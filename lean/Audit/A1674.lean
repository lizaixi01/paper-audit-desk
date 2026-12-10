import Mathlib

set_option autoImplicit false

namespace Audit.A1674

structure ColoredGraph (D : ℕ) (W B : Type) where
  edge : Fin (D + 1) → W ≃ B
  conn : (SimpleGraph.fromRel (fun (x y : W ⊕ B) =>
    match x, y with
    | Sum.inl w, Sum.inr b => ∃ c : Fin (D + 1), edge c w = b
    | Sum.inr b, Sum.inl w => ∃ c : Fin (D + 1), edge c w = b
    | _, _ => False)).Connected
  rootColor : Fin (D + 1)
  rootVertex : W

def cgGraph {D : ℕ} {W B : Type} (G : ColoredGraph D W B) : SimpleGraph (W ⊕ B) :=
  SimpleGraph.fromRel (fun (x y : W ⊕ B) =>
    match x, y with
    | Sum.inl w, Sum.inr b => ∃ c : Fin (D + 1), G.edge c w = b
    | Sum.inr b, Sum.inl w => ∃ c : Fin (D + 1), G.edge c w = b
    | _, _ => False)

def isBicoloredFace {D : ℕ} {W B : Type} [DecidableEq W]
    (G : ColoredGraph D W B) (c₁ c₂ : Fin (D + 1)) (p : ℕ)
    (S : Finset W) : Prop :=
  let σ : Equiv.Perm W := (G.edge c₁).trans (G.edge c₂).symm
  S.Nonempty ∧
  S.card = p ∧
  (∀ w ∈ S, σ w ∈ S) ∧
  (∀ u ∈ S, ∀ v ∈ S, ∃ m : ℕ, (σ ^ m) u = v)

noncomputable def faceCountLenPair {D : ℕ} {W B : Type} [DecidableEq W]
    (G : ColoredGraph D W B) (c₁ c₂ : Fin (D + 1)) (p : ℕ) : ℕ :=
  Nat.card {S : Finset W | isBicoloredFace G c₁ c₂ p S}

noncomputable def faceCountLen {D : ℕ} {W B : Type} [DecidableEq W]
    (G : ColoredGraph D W B) (p : ℕ) : ℕ :=
  ∑ c₁ : Fin (D + 1), ∑ c₂ ∈ Finset.univ.filter (fun c => c₁ < c),
    faceCountLenPair G c₁ c₂ p

noncomputable def faceCountTotal {D : ℕ} {W B : Type} [Fintype W] [DecidableEq W]
    (G : ColoredGraph D W B) : ℕ :=
  ∑ p ∈ Finset.Icc 1 (Fintype.card W), faceCountLen G p

noncomputable def cgDelta {D : ℕ} {W B : Type} [Fintype W] [DecidableEq W]
    (G : ColoredGraph D W B) : ℤ :=
  ((D * (D - 1) / 2 : ℕ) : ℤ) * (Fintype.card W : ℤ) + (D : ℤ) - (faceCountTotal G : ℤ)

def claim_1 : Prop :=
  ∀ (D : ℕ), 3 ≤ D →
  ∀ (B : ℕ → ℤ),
    (∀ δ : ℕ, 1 ≤ δ →
      IsGreatest
        {b : ℤ | ∃ c q : ℕ, (D - 2) * c + D * q ≤ δ ∧ b = 2 * (c : ℤ) + 3 * (q : ℤ) - 1}
        (B δ)) →
    ((3 ≤ D ∧ D ≤ 5 →
      IsGreatest {r : ℚ | ∃ δ : ℕ, 1 ≤ δ ∧ r = (B δ : ℚ) / (δ : ℚ)} (2 / ((D : ℚ) - 2)) ∧
      ∀ δ : ℕ, 1 ≤ δ → ((B δ : ℚ) / (δ : ℚ) = 2 / ((D : ℚ) - 2) ↔ (D - 2) ∣ δ)) ∧
     (D = 6 →
      IsGreatest {r : ℚ | ∃ δ : ℕ, 1 ≤ δ ∧ r = (B δ : ℚ) / (δ : ℚ)} (2 / ((D : ℚ) - 2)) ∧
      ∀ δ : ℕ, 1 ≤ δ → (B δ : ℚ) / (δ : ℚ) = 2 / ((D : ℚ) - 2)) ∧
     (7 ≤ D →
      IsGreatest {r : ℚ | ∃ δ : ℕ, 1 ≤ δ ∧ r = (B δ : ℚ) / (δ : ℚ)} (3 / (D : ℚ)) ∧
      ∀ δ : ℕ, 1 ≤ δ → ((B δ : ℚ) / (δ : ℚ) = 3 / (D : ℚ) ↔ D ∣ δ)))

def claim_2 : Prop :=
  ∀ (D : ℕ), 3 ≤ D →
  ∀ (W B : Type) [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B] [Nonempty W]
    (G : ColoredGraph D W B),
    0 ≤ cgDelta G

def claim_3 : Prop :=
  ∀ (D : ℕ), 3 ≤ D →
  ∀ (W B : Type) [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B] [Nonempty W]
    (G : ColoredGraph D W B),
    D * (D + 1) * Fintype.card W =
      2 * ∑ p ∈ Finset.Icc 1 (Fintype.card W), p * faceCountLen G p ∧
    (D * (D - 1) * Fintype.card W : ℤ) =
      2 * (faceCountTotal G : ℤ) + 2 * cgDelta G - 2 * (D : ℤ) ∧
    ((D : ℤ) + 1) * cgDelta G + 2 * (faceCountLen G 1 : ℤ) =
      ((D * (D + 1) : ℕ) : ℤ) +
        ∑ p ∈ Finset.Icc 2 (Fintype.card W),
          (((D : ℤ) - 1) * (p : ℤ) - (D : ℤ) - 1) * (faceCountLen G p : ℤ)

def claim_4 : Prop :=
  ∀ (D : ℕ), 3 ≤ D →
  ∀ (W B : Type) [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B] [Nonempty W]
    (G : ColoredGraph D W B) (v : W ⊕ B),
    ((cgGraph G).induce {x : W ⊕ B | x ≠ v}).Connected

end Audit.A1674
