import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s8

def inSetPow {G : Type} [Group G] (S : Set G) : ℕ → G → Prop
  | 0, g => g = 1
  | n + 1, g => ∃ s ∈ S, ∃ x, inSetPow S n x ∧ g = s * x

noncomputable def wordNorm {G : Type} [Group G] (S : Set G) (g : G) : ℕ :=
  sInf { n : ℕ | inSetPow S n g }

def wordBall {G : Type} [Group G] (S : Set G) (R : ℝ) : Set G :=
  { g : G | (wordNorm S g : ℝ) ≤ R }

def IsFGGroup (G : Type) [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure S = ⊤

def IsGrowthGroup (G : Type) [Group G] (S : Set G) (R₀ d : ℝ) : Prop :=
  IsFGGroup G S ∧ (Set.ncard (wordBall S R₀) : ℝ) ≤ R₀ ^ d

def claim_1 : Prop :=
  ∃ C C' : ℝ, C > 0 ∧ C' > 0 ∧
    ∀ (R₀ d : ℝ), R₀ ≥ 1 → d ≥ 1 → R₀ ≥ C ^ d →
      ∀ (H G A : Type) [Group H] [Group G] [Group A] [IsCyclic A]
        (ι : H →* G) (π : G →* A),
        Function.Injective ι →
        Function.Surjective π →
        MonoidHom.ker π = MonoidHom.range ι →
        ∀ (S : Set G) (S_H : Set H) (e : G),
          IsGrowthGroup G S R₀ d →
          S = (ι '' S_H) ∪ {e, e⁻¹} →
          Subgroup.closure S_H = ⊤ →
          Subgroup.zpowers (π e) = ⊤ →
          ∃ S_tilde : Set H,
            (∀ s ∈ S_tilde, s⁻¹ ∈ S_tilde) ∧
            Subgroup.closure S_tilde = ⊤ ∧
            (∀ s ∈ S_tilde, ι s ∈ wordBall S (R₀ ^ (1 / 10 : ℝ))) ∧
            ∀ (T : MulAut H),
              (∀ h : H, ι (T h) = e * ι h * e⁻¹) →
              ∀ (n : ℤ) (h : H),
                (wordNorm S_tilde ((T ^ n) h) : ℝ) ≤
                  C' * Real.exp (|(n : ℝ)| / R₀ ^ (0.01 : ℝ)) * (wordNorm S_tilde h : ℝ)

end Audit.A2948s8
