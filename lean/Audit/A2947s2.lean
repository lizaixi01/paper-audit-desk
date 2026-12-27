import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s2

open scoped Classical

abbrev PermData := Σ n : ℕ, Equiv.Perm (Fin n)

def permSize (π : PermData) : ℕ := π.1

noncomputable def patternCount (π σ : PermData) : ℕ :=
  Fintype.card { ab : (Fin (permSize π) → Fin (permSize σ)) × (Fin (permSize π) → Fin (permSize σ)) //
    StrictMono ab.1 ∧ StrictMono ab.2 ∧
      ∀ i : Fin (permSize π), ab.2 (π.2 i) = σ.2 (ab.1 i) }

def lePattern (π σ : PermData) : Prop :=
  0 < patternCount π σ

noncomputable def patternsUpTo (n : ℕ) : Finset PermData :=
  (Finset.range (n + 1)).sigma
    (fun k => (Finset.univ : Finset (Equiv.Perm (Fin k))))

noncomputable def belowFinset (π : PermData) : Finset PermData :=
  (patternsUpTo (permSize π)).filter (fun σ => lePattern σ π)

noncomputable def conv (F G : PermData → PermData → ℂ) (x z : PermData) : ℂ :=
  ∑ y ∈ (patternsUpTo (permSize z)).filter
      (fun y => lePattern x y ∧ lePattern y z),
    F x y * G y z

noncomputable def idInc (x z : PermData) : ℂ :=
  if x = z then 1 else 0

noncomputable def Pfun (x z : PermData) : ℂ :=
  (patternCount x z : ℂ)

noncomputable def PinvFun (x z : PermData) : ℂ :=
  if lePattern x z then
    (-1 : ℂ) ^ (permSize z - permSize x) * (patternCount x z : ℂ)
  else
    0

def isInverseP : Prop :=
  (∀ x z : PermData, lePattern x z → conv Pfun PinvFun x z = idInc x z) ∧
  (∀ x z : PermData, lePattern x z → conv PinvFun Pfun x z = idInc x z)

noncomputable def statSum (g : PermData → ℂ) (π : PermData) : ℂ :=
  ∑ σ ∈ belowFinset π, g σ * (patternCount σ π : ℂ)

noncomputable def inverseStatSum (f : PermData → ℂ) (π : PermData) : ℂ :=
  ∑ σ ∈ belowFinset π,
    f σ * ((-1 : ℂ) ^ (permSize π - permSize σ) * (patternCount σ π : ℂ))

def claim_1 : Prop :=
  isInverseP ∧
    (∀ f g : PermData → ℂ,
      (∀ π : PermData, f π = statSum g π) ↔
        (∀ π : PermData, g π = inverseStatSum f π))

end Audit.A2947s2
