import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5039s2

abbrev UnitI := Set.Icc (0 : ℝ) 1

def zeroI : UnitI := ⟨0, by norm_num, by norm_num⟩
def oneI : UnitI := ⟨1, by norm_num, by norm_num⟩

lemma sSup_mem_unitI {S : Set ℝ} (hne : S.Nonempty) (hsub : ∀ r ∈ S, 0 ≤ r ∧ r ≤ 1) :
    sSup S ∈ Set.Icc (0 : ℝ) 1 := by
  have hbdd : BddAbove S := ⟨1, fun r hr => (hsub r hr).2⟩
  refine ⟨?_, csSup_le hne (fun r hr => (hsub r hr).2)⟩
  rcases hne with ⟨r, hr⟩
  exact le_trans (hsub r hr).1 (le_csSup hbdd hr)

noncomputable def supRange (f : UnitI → UnitI) : ℝ :=
  sSup {r : ℝ | ∃ x : UnitI, r = (f x : ℝ)}

def IsNormal (f : UnitI → UnitI) : Prop :=
  supRange f = 1

def IsConvex (f : UnitI → UnitI) : Prop :=
  ∀ x y z : UnitI, x ≤ y → y ≤ z → min (f x : ℝ) (f z : ℝ) ≤ (f y : ℝ)

def InL (f : UnitI → UnitI) : Prop :=
  IsNormal f ∧ IsConvex f

noncomputable def fL (f : UnitI → UnitI) (x : UnitI) : UnitI :=
  ⟨sSup {r : ℝ | ∃ y : UnitI, y ≤ x ∧ r = (f y : ℝ)},
    sSup_mem_unitI ⟨(f x : ℝ), x, le_rfl, rfl⟩ (by
      rintro r ⟨y, _, rfl⟩
      exact (f y).2)⟩

noncomputable def fR (f : UnitI → UnitI) (x : UnitI) : UnitI :=
  ⟨sSup {r : ℝ | ∃ y : UnitI, x ≤ y ∧ r = (f y : ℝ)},
    sSup_mem_unitI ⟨(f x : ℝ), x, le_rfl, rfl⟩ (by
      rintro r ⟨y, _, rfl⟩
      exact (f y).2)⟩

noncomputable def fuzzyMeet (f g : UnitI → UnitI) (x : UnitI) : UnitI :=
  ⟨sSup {r : ℝ | ∃ y z : UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)},
    sSup_mem_unitI ⟨min (f x : ℝ) (g x : ℝ), x, x, min_self x, rfl⟩ (by
      rintro r ⟨y, z, _, rfl⟩
      exact ⟨le_min (f y).2.1 (g z).2.1, le_trans (min_le_left _ _) (f y).2.2⟩)⟩

noncomputable def fuzzyJoin (f g : UnitI → UnitI) (x : UnitI) : UnitI :=
  ⟨sSup {r : ℝ | ∃ y z : UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)},
    sSup_mem_unitI ⟨min (f x : ℝ) (g x : ℝ), x, x, max_self x, rfl⟩ (by
      rintro r ⟨y, z, _, rfl⟩
      exact ⟨le_min (f y).2.1 (g z).2.1, le_trans (min_le_left _ _) (f y).2.2⟩)⟩

/-- Lemma 1 of 2004.03593v1. -/
def claim_1 : Prop :=
  ∀ f g : UnitI → UnitI, InL f → InL g →
    (∀ x : UnitI, (fL (fuzzyMeet f g) x : ℝ) = max (fL f x : ℝ) (fL g x : ℝ)) ∧
    (∀ x : UnitI, (fR (fuzzyMeet f g) x : ℝ) = min (fR f x : ℝ) (fR g x : ℝ)) ∧
    (∀ x : UnitI, (fL (fuzzyJoin f g) x : ℝ) = min (fL f x : ℝ) (fL g x : ℝ)) ∧
    (∀ x : UnitI, (fR (fuzzyJoin f g) x : ℝ) = max (fR f x : ℝ) (fR g x : ℝ))

end Audit.A5039s2
