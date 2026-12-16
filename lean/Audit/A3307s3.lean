import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s3

open Filter Topology

noncomputable def upperDensityAlong (G : Type*) [Group G] (Φ : ℕ → Finset G) (A : Set G) : ℝ :=
  atTop.limsup (fun N => ((A ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ))

noncomputable def IsTwoSidedFolnerSeq (G : Type*) [Group G] (Φ : ℕ → Finset G) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  (∀ g : G, Tendsto
      (fun N => (((((Φ N : Set G).image (fun x => x * g)) \ (Φ N : Set G)) ∪
          ((Φ N : Set G) \ ((Φ N : Set G).image (fun x => x * g)))).ncard : ℝ) /
        ((Φ N).card : ℝ)) atTop (nhds 0)) ∧
  (∀ g : G, Tendsto
      (fun N => ((((Φ N : Set G) \ ((Φ N : Set G).image (fun x => g * x))) ∪
          (((Φ N : Set G).image (fun x => g * x)) \ (Φ N : Set G))).ncard : ℝ) /
        ((Φ N).card : ℝ)) atTop (nhds 0))

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] [Countable G] (Φ : ℕ → Finset G) (A : Set G),
    IsTwoSidedFolnerSeq G Φ →
    upperDensityAlong G Φ A > 0 →
    ∃ B C : Set G, B.Infinite ∧ C.Infinite ∧ {x : G | ∃ b ∈ B, ∃ c ∈ C, x = b * c} ⊆ A

end Audit.A3307s3
