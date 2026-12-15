import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s9

noncomputable def spoInner {d : ℕ} (c w : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, c j * w j

noncomputable def spoTrace {d p : ℕ} (B C : Matrix (Fin d) (Fin p) ℝ) : ℝ :=
  ∑ j : Fin d, ∑ k : Fin p, B j k * C j k

noncomputable def spoOptimalValue {d : ℕ} (S : Set (Fin d → ℝ))
    (c : Fin d → ℝ) : ℝ :=
  sInf ((fun w : Fin d → ℝ => spoInner c w) '' S)

noncomputable def spoOptimalSet {d : ℕ} (S : Set (Fin d → ℝ))
    (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | w ∈ S ∧ ∀ v ∈ S, spoInner c w ≤ spoInner c v}

noncomputable def spoSupport {d : ℕ} (S : Set (Fin d → ℝ))
    (c : Fin d → ℝ) : ℝ :=
  sSup ((fun w : Fin d → ℝ => spoInner c w) '' S)

noncomputable def spoPlusLoss {d : ℕ} (S : Set (Fin d → ℝ))
    (wstar : (Fin d → ℝ) → (Fin d → ℝ))
    (chat c : Fin d → ℝ) : ℝ :=
  spoSupport S (c - 2 • chat) + 2 * spoInner chat (wstar c) -
    spoOptimalValue S c

noncomputable def spoSubgradient {d p : ℕ}
    (F : Matrix (Fin d) (Fin p) ℝ → ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (G : Matrix (Fin d) (Fin p) ℝ) : Prop :=
  ∀ B' : Matrix (Fin d) (Fin p) ℝ,
    F B + spoTrace G (B' - B) ≤ F B'

def claim_1 : Prop :=
  ∀ (d p n : ℕ)
    (S : Set (Fin d → ℝ)) (_hSne : S.Nonempty)
    (_hScompact : IsCompact S) (_hSconvex : Convex ℝ S)
    (wstar : (Fin d → ℝ) → (Fin d → ℝ))
    (_horacle : ∀ c : Fin d → ℝ, wstar c ∈ spoOptimalSet S c)
    (x : Fin n → (Fin p → ℝ)) (c : Fin n → (Fin d → ℝ))
    (Omega : Matrix (Fin d) (Fin p) ℝ → ℝ)
    (_hOmega : ConvexOn ℝ Set.univ Omega)
    (lam : ℝ) (_hlam : 0 ≤ lam)
    (B : Matrix (Fin d) (Fin p) ℝ)
    (Psi : Matrix (Fin d) (Fin p) ℝ)
    (_hPsi : spoSubgradient Omega B Psi)
    (i : Fin n),
    spoSubgradient
      (fun B' : Matrix (Fin d) (Fin p) ℝ =>
        spoPlusLoss S wstar (B'.mulVec (x i)) (c i) + lam * Omega B')
      B
      (Matrix.of fun a b =>
        2 * (wstar (c i) a - wstar (2 • B.mulVec (x i) - c i) a) * x i b
          + lam * Psi a b)

end Audit.A3540s9
