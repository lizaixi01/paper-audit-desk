import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s6

open NumberField

noncomputable def sUnitSet (K : Type) [Field K] [NumberField K]
    (S : Finset (Ideal (𝓞 K))) : Set Kˣ :=
  {u : Kˣ | ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
    v.asIdeal ∉ S → v.valuation K (u : K) = 1}

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (S : Finset (Ideal (𝓞 K))),
    (∀ p ∈ S, p.IsPrime) →
    ∃ s : Finset Kˣ, sUnitSet K S = (Subgroup.closure (s : Set Kˣ) : Set Kˣ)

end Audit.A3458s6
