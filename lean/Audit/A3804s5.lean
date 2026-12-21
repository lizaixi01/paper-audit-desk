import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s5

def gaussianBinomial (q n k : ℕ) : ℕ :=
  if k ≤ n then
    ((Finset.range k).prod (fun i => q ^ (n - i) - 1)) /
      ((Finset.range k).prod (fun i => q ^ (k - i) - 1))
  else 0

noncomputable def subspaceDistance
    (𝔽 : Type) (W : Type) [Field 𝔽] [AddCommGroup W] [Module 𝔽 W]
    [FiniteDimensional 𝔽 W] (A B : Submodule 𝔽 W) : ℕ :=
  Module.finrank 𝔽 (A ⊔ B : Submodule 𝔽 W) -
    Module.finrank 𝔽 (A ⊓ B : Submodule 𝔽 W)

noncomputable def claim_1 : Prop :=
  ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽]
    (W : Type) [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    (N ell t : ℕ) (V : Submodule 𝔽 W),
    Module.finrank 𝔽 W = N →
    Module.finrank 𝔽 V = ell →
    t ≤ ell →
    Nat.card
      { U : Submodule 𝔽 W //
        Module.finrank 𝔽 U = ell ∧
          subspaceDistance 𝔽 W U V ≤ 2 * t } =
      (Finset.range (t + 1)).sum (fun i =>
        (Fintype.card 𝔽) ^ (i ^ 2) *
          gaussianBinomial (Fintype.card 𝔽) ell i *
          gaussianBinomial (Fintype.card 𝔽) (N - ell) i)

end Audit.A3804s5
