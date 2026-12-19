import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s7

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

def IsUninormWith (U : UI → UI → UI) (e : UI) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x₁ x₂ y, x₁ ≤ x₂ → U x₁ y ≤ U x₂ y) ∧
  (∀ x y₁ y₂, y₁ ≤ y₂ → U x y₁ ≤ U x y₂) ∧
  (∀ x, U x e = x)

def IsUMax (U : UI → UI → UI) (e : UI) : Prop :=
  ∀ x y : UI, ¬(x ≤ e ∧ y ≤ e) → ¬(e ≤ x ∧ e ≤ y) → U x y = max x y

noncomputable def underlyingTNorm (U : UI → UI → UI) (e : UI) (x y : UI) : ℝ :=
  (U ⟨e.val * x.val, ⟨mul_nonneg e.property.1 x.property.1,
        le_trans (mul_le_of_le_one_right e.property.1 x.property.2) e.property.2⟩⟩
     ⟨e.val * y.val, ⟨mul_nonneg e.property.1 y.property.1,
        le_trans (mul_le_of_le_one_right e.property.1 y.property.2) e.property.2⟩⟩).val / e.val

noncomputable def underlyingTConorm (U : UI → UI → UI) (e : UI) (x y : UI) : ℝ :=
  ((U ⟨e.val + (1 - e.val) * x.val,
        ⟨by nlinarith [e.property.1, e.property.2, x.property.1],
         by nlinarith [e.property.2, x.property.2]⟩⟩
      ⟨e.val + (1 - e.val) * y.val,
        ⟨by nlinarith [e.property.1, e.property.2, y.property.1],
         by nlinarith [e.property.2, y.property.2]⟩⟩).val - e.val) / (1 - e.val)

def IsWCU (U : UI → UI → UI) (e : UI) : Prop :=
  ui0 < e ∧ e < ui1 ∧
  Continuous (fun p : UI × UI => underlyingTNorm U e p.1 p.2) ∧
  Continuous (fun p : UI × UI => underlyingTConorm U e p.1 p.2)

def IsCDl (F U : UI → UI → UI) : Prop :=
  ∀ x y z : UI, U y z < ui1 → F x (U y z) = U (F x y) (F x z)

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

/-- Theorem 4.2 of arXiv:1911.05074v1:
Let F in Z_k be a continuous operator and U in U_max cap WCU a uninorm with
neutral element e (in (0, 1)) satisfying (CDl). If f in F is convex, then for
all g, h in F, f otimes_F (g otimes_U h) = (f otimes_F g) otimes_U (f otimes_F h). -/
def claim_1 : Prop :=
  ∀ (k e : UI) (F U : UI → UI → UI),
    InZk F k →
    IsContinuousBin F →
    IsUninormWith U e →
    IsUMax U e →
    IsWCU U e →
    IsCDl F U →
    ∀ (f : UI → UI), IsConvex f →
    ∀ (g h : UI → UI),
      extOp F f (extOp U g h) = extOp U (extOp F f g) (extOp F f h)

end Audit.A5075s7
