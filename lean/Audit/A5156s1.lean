import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5156s1

abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

abbrev FuzzyM : Type := UnitI → UnitI

noncomputable def supI (s : Set UnitI) : UnitI :=
  ⟨sSup (Subtype.val '' s), by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hbdd : BddAbove (Subtype.val '' s) :=
        ⟨1, by rintro _ ⟨y, _, rfl⟩; exact y.2.2⟩
      exact ⟨le_trans x.2.1 (le_csSup hbdd ⟨x, hx, rfl⟩),
        csSup_le ⟨x.1, ⟨x, hx, rfl⟩⟩ (by rintro _ ⟨y, _, rfl⟩; exact y.2.2)⟩⟩

noncomputable def fJoin (f g : FuzzyM) : FuzzyM :=
  fun x => supI { r : UnitI | ∃ y z : UnitI, max y z = x ∧ r = min (f y) (g z) }

noncomputable def fMeet (f g : FuzzyM) : FuzzyM :=
  fun x => supI { r : UnitI | ∃ y z : UnitI, min y z = x ∧ r = min (f y) (g z) }

def fSqLe (f g : FuzzyM) : Prop :=
  fMeet f g = f

def fPrec (f g : FuzzyM) : Prop :=
  fJoin f g = g

noncomputable def fL (f : FuzzyM) : FuzzyM :=
  fun x => supI { r : UnitI | ∃ y : UnitI, y ≤ x ∧ r = f y }

noncomputable def fR (f : FuzzyM) : FuzzyM :=
  fun x => supI { r : UnitI | ∃ y : UnitI, x ≤ y ∧ r = f y }

noncomputable def fSup (f : FuzzyM) : UnitI :=
  supI (Set.range f)

-- Proposition 9 (1)-(5), p. 4 (arXiv:1907.12394v2)
def claim_1 : Prop :=
  ∀ f g : FuzzyM,
    (fSqLe f g ↔ (fun x => min (fR f x) (g x)) ≤ f ∧ f ≤ fR g) ∧
    (fPrec f g ↔ (fun x => min (f x) (fL g x)) ≤ g ∧ g ≤ fL f) ∧
    (f ≤ fL f ∧ f ≤ fR f) ∧
    (fL (fL f) = fL f ∧ fR (fR f) = fR f) ∧
    (fR (fL f) = (fun _ => fSup f) ∧ fL (fR f) = (fun _ => fSup f))

end Audit.A5156s1
