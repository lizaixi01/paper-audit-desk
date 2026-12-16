import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s3

def dotProd {d : Nat} (a b : Fin d → ℝ) : ℝ :=
  ∑ i, a i * b i

noncomputable def zStarFun {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sInf ((fun w => dotProd c w) '' S)

def WStarFun {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | w ∈ S ∧ dotProd c w = zStarFun S c}

noncomputable def suppFun {d : Nat} (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) : ℝ :=
  sSup ((fun w => dotProd v w) '' S)

noncomputable def ellSPOFun {d : Nat} (S : Set (Fin d → ℝ)) (chat c : Fin d → ℝ) : ℝ :=
  sSup ((fun w => dotProd c w) '' WStarFun S chat) - zStarFun S c

noncomputable def ellSPOPlusFun {d : Nat} (S : Set (Fin d → ℝ))
    (wStar : (Fin d → ℝ) → (Fin d → ℝ)) (chat c : Fin d → ℝ) : ℝ :=
  suppFun S (c - 2 • chat) + 2 * dotProd chat (wStar c) - zStarFun S c

def isSubgradAt {d : Nat} (S : Set (Fin d → ℝ))
    (wStar : (Fin d → ℝ) → (Fin d → ℝ)) (c chat g : Fin d → ℝ) : Prop :=
  ∀ cprime : Fin d → ℝ,
    ellSPOPlusFun S wStar chat c + dotProd g (cprime - chat) ≤
      ellSPOPlusFun S wStar cprime c

def claim_1 : Prop :=
  ∀ (d : Nat) (S : Set (Fin d → ℝ))
    (wStar : (Fin d → ℝ) → (Fin d → ℝ)) (c : Fin d → ℝ),
    S.Nonempty → IsCompact S → Convex ℝ S →
    (∀ cc : Fin d → ℝ, wStar cc ∈ WStarFun S cc) →
    (∀ chat : Fin d → ℝ,
      ellSPOFun S chat c ≤ ellSPOPlusFun S wStar chat c) ∧
    ConvexOn ℝ Set.univ (fun chat : Fin d → ℝ => ellSPOPlusFun S wStar chat c) ∧
    ∀ chat : Fin d → ℝ,
      isSubgradAt S wStar c chat (2 • (wStar c - wStar (2 • chat - c)))

end Audit.A3540s3
