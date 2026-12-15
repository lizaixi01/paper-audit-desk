import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s10

noncomputable def sumsetPow {G : Type} [AddCommGroup G] (S : Set G) : ℕ → Set G
  | 0 => {0}
  | (n + 1) => {x | ∃ a ∈ S, ∃ b ∈ sumsetPow S n, x = a + b}

noncomputable def wordNorm {G : Type} [AddCommGroup G] (S : Set G) (g : G) : ℕ :=
  sInf {n : ℕ | g ∈ sumsetPow S n}

noncomputable def ball {G : Type} [AddCommGroup G] (S : Set G) (R : ℝ) : Set G :=
  {g | (wordNorm S g : ℝ) ≤ R}

def finGenGroup {G : Type} [AddCommGroup G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ {x | -x ∈ S} = S ∧ AddSubgroup.closure S = ⊤

def sumSet {G : Type} [AddCommGroup G] (E F : Set G) : Set G :=
  {x | ∃ a ∈ E, ∃ b ∈ F, x = a + b}

def isKRSubgroup {G : Type} [AddCommGroup G] (S : Set G) (G' : AddSubgroup G)
    (S' : Set G) (K R : ℝ) : Prop :=
  S' ⊆ ball S R ∧ ball S (K + 1) ⊆ sumSet (ball S K) (ball S' K)

def plusMinus {G : Type} [AddCommGroup G] {D : ℕ} (e : Fin D → G) : Set G :=
  {x | ∃ i, e i = x ∨ -e i = x}

def mTorsionFree {G : Type} [AddCommGroup G] {D : ℕ} (e : Fin D → G) (M : ℝ) : Prop :=
  Set.InjOn (fun n : Fin D → ℤ => ∑ i, n i • e i)
    {n : Fin D → ℤ | ((∑ i, |n i| : ℤ) : ℝ) ≤ M}

def claim_1 : Prop :=
  ∀ (D : ℕ) (F : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}), ∃ C : ℝ,
    ∀ (G : Type) [AddCommGroup G] (S : Set G) (e : Fin D → G),
      finGenGroup S → S = plusMinus e →
      ∃ (M : ℕ) (hM : 0 < M) (G' : AddSubgroup G) (S' : Set G) (D' : ℕ) (f : Fin D' → G),
        1 ≤ M ∧ (M : ℝ) ≤ C ∧ 1 ≤ D' ∧ D' ≤ D ∧
        isKRSubgroup S G' S' (M : ℝ) 1 ∧
        S' = plusMinus f ∧ AddSubgroup.closure S' = G' ∧
        mTorsionFree f ((F ⟨(M : ℝ), Nat.cast_pos.mpr hM⟩ : {x : ℝ // 0 < x}) : ℝ)

end Audit.A2948s10
