import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s2

def dotVec {d : Nat} (a b : Fin d → ℝ) : ℝ :=
  ∑ i, a i * b i

noncomputable def zStar {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sInf ((fun w => dotVec c w) '' S)

noncomputable def wOptSet {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | w ∈ S ∧ dotVec c w = zStar S c}

noncomputable def ellSPO {d : Nat} (S : Set (Fin d → ℝ)) (chat c : Fin d → ℝ) : ℝ :=
  sSup ((fun w => dotVec c w) '' wOptSet S chat) - zStar S c

noncomputable def qFun {d : Nat} (S : Set (Fin d → ℝ)) (chat c : Fin d → ℝ) (α : ℝ) : ℝ :=
  sSup ((fun w => dotVec c w - α * dotVec chat w) '' S) + α * zStar S chat

def claim_1 : Prop :=
  ∀ (d : Nat) (S : Set (Fin d → ℝ)),
    S.Nonempty → IsCompact S → Convex ℝ S →
    ∀ (chat c : Fin d → ℝ),
      Antitone (fun α : ℝ => qFun S chat c α) ∧
      Filter.Tendsto (fun α : ℝ => qFun S chat c α - zStar S c) Filter.atTop (nhds (ellSPO S chat c))

end Audit.A3540s2
