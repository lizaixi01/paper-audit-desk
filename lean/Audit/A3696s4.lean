import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s4

noncomputable def L1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, |x i|

noncomputable def SupportCard {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

def RestrictedIsometry {p m : ℕ}
    (F : Matrix (Fin p) (Fin m) ℝ) (δ : ℝ) (S : ℕ) : Prop :=
  ∀ (T : Finset (Fin m)) (hk : T.card ≤ S) (c : Fin m → ℝ),
    (1 - δ) * ∑ i, (c i) ^ 2 ≤
        ∑ i, (∑ j ∈ T, F i j * c j) ^ 2 ∧
      ∑ i, (∑ j ∈ T, F i j * c j) ^ 2 ≤
        (1 + δ) * ∑ i, (c i) ^ 2

def RestrictedOrthogonality {p m : ℕ}
    (F : Matrix (Fin p) (Fin m) ℝ) (θ : ℝ) (S S' : ℕ) : Prop :=
  ∀ (T T' : Finset (Fin m)) (_ : Disjoint T T')
    (_ : T.card ≤ S) (_ : T'.card ≤ S') (c c' : Fin m → ℝ),
    |∑ i, (∑ j ∈ T, F i j * c j) * (∑ j ∈ T', F i j * c' j)| ≤
      θ * Real.sqrt (∑ i, (c i) ^ 2) * Real.sqrt (∑ i, (c' i) ^ 2)

def claim_1 : Prop :=
  ∀ (n m p S : ℕ) (_ : n < m)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin p) (Fin m) ℝ)
    (δS θS θS2S : ℝ)
    (_ : Function.Injective A.mulVec)
    (_ : F.mulVec ∘ A.mulVec = 0)
    (_ : RestrictedIsometry F δS S)
    (_ : RestrictedOrthogonality F θS S S)
    (_ : RestrictedOrthogonality F θS2S S (2 * S))
    (_hS : 1 ≤ S)
    (_hcond : δS + θS + θS2S < 1)
    (f : Fin n → ℝ) (e : Fin m → ℝ),
    SupportCard e ≤ S →
    L1Norm ((A.mulVec f) + e - A.mulVec f) = L1Norm e ∧
    ∀ g : Fin n → ℝ,
      L1Norm ((A.mulVec f) + e - A.mulVec g) ≤ L1Norm e → g = f

end Audit.A3696s4
