import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s9

abbrev UI := Set.Icc (0 : ℝ) 1

def ui0 : UI := ⟨0, ⟨le_refl 0, zero_le_one⟩⟩

def ui1 : UI := ⟨1, ⟨zero_le_one, le_refl 1⟩⟩

def IsContinuousBin (G : UI → UI → UI) : Prop :=
  Continuous (fun p : UI × UI => G p.1 p.2)

def IsConvex (f : UI → UI) : Prop :=
  ∀ x y z : UI, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y

def InZk (F : UI → UI → UI) (k : UI) : Prop :=
  (∀ x₁ x₂ y, x₁ ≤ x₂ → F x₁ y ≤ F x₂ y) ∧
  (∀ x y₁ y₂, y₁ ≤ y₂ → F x y₁ ≤ F x y₂) ∧
  (∀ x, x ≤ k → F ui0 x = x ∧ F x ui0 = x) ∧
  (∀ x, k ≤ x → F ui1 x = x ∧ F x ui1 = x) ∧
  (∀ x, F k x = k ∧ F x k = k)

def IsTConorm (S : UI → UI → UI) : Prop :=
  (∀ x y, S x y = S y x) ∧
  (∀ x y z, S (S x y) z = S x (S y z)) ∧
  (∀ x₁ x₂ y, x₁ ≤ x₂ → S x₁ y ≤ S x₂ y) ∧
  (∀ x y₁ y₂, y₁ ≤ y₂ → S x y₁ ≤ S x y₂) ∧
  (∀ x, S x ui0 = x)

def IsCDr (F U : UI → UI → UI) : Prop :=
  ∀ x y z : UI, U x y < ui1 → F (U x y) z = U (F x z) (F y z)

noncomputable def extOp (G : UI → UI → UI) (f g : UI → UI) : UI → UI :=
  fun z =>
    let S : Set ℝ := {v | ∃ x y : UI, G x y = z ∧ v = min (f x).val (g y).val}
    have hbdd : BddAbove S := ⟨1, by
      rintro _ ⟨x, y, -, rfl⟩
      exact le_trans (min_le_left _ _) (f x).property.2⟩
    ⟨sSup S,
      ⟨by
        by_cases hne : S.Nonempty
        · obtain ⟨v, hv⟩ := hne
          refine le_trans ?_ (le_csSup hbdd hv)
          rcases hv with ⟨x, y, -, rfl⟩
          exact le_min (f x).property.1 (g y).property.1
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty],
       by
        by_cases hne : S.Nonempty
        · refine csSup_le hne ?_
          rintro _ ⟨x, y, -, rfl⟩
          exact le_trans (min_le_left _ _) (f x).property.2
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
          exact zero_le_one⟩⟩

/-- Theorem 4.4 of arXiv:1911.05074v1 (as printed verbatim):
Let F in Z_k be a continuous operator and S a continuous t-conorm satisfying (CDr).
If h in F is convex, then for all f, g in F,
(f otimes_F g) otimes_S h = (f otimes_F h) otimes_S (g otimes_F h).
Note: the printed equation literally has F and S swapped on the left-hand side
compared to right distributivity (f otimes_S g) otimes_F h. -/
def claim_1 : Prop :=
  ∀ (k : UI) (F S : UI → UI → UI),
    InZk F k →
    IsContinuousBin F →
    IsTConorm S →
    IsContinuousBin S →
    IsCDr F S →
    ∀ (h : UI → UI), IsConvex h →
    ∀ (f g : UI → UI),
      extOp S (extOp F f g) h = extOp S (extOp F f h) (extOp F g h)

end Audit.A5075s9
