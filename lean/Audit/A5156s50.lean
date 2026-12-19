import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5156s50

abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

abbrev FuzzyM : Type := UnitI → UnitI

def oneI : UnitI := ⟨1, zero_le_one, le_rfl⟩

noncomputable def supI (s : Set UnitI) : UnitI :=
  ⟨sSup (Subtype.val '' s), by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hbdd : BddAbove (Subtype.val '' s) :=
        ⟨1, by rintro _ ⟨y, _, rfl⟩; exact y.2.2⟩
      exact ⟨le_trans x.2.1 (le_csSup hbdd ⟨x, hx, rfl⟩),
        csSup_le ⟨x.1, ⟨x, hx, rfl⟩⟩ (by rintro _ ⟨y, _, rfl⟩; exact y.2.2)⟩⟩

noncomputable def fSup (f : FuzzyM) : UnitI :=
  supI (Set.range f)

def IsNormal (f : FuzzyM) : Prop :=
  fSup f = oneI

def IsConvex (f : FuzzyM) : Prop :=
  ∀ x y z : UnitI, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y

def InL (f : FuzzyM) : Prop :=
  IsNormal f ∧ IsConvex f

def IsTNorm (op : UnitI → UnitI → UnitI) : Prop :=
  (∀ x y : UnitI, op x y = op y x) ∧
  (∀ x y z : UnitI, op (op x y) z = op x (op y z)) ∧
  (∀ x₁ x₂ y : UnitI, x₁ ≤ x₂ → op x₁ y ≤ op x₂ y) ∧
  (∀ x y₁ y₂ : UnitI, y₁ ≤ y₂ → op x y₁ ≤ op x y₂) ∧
  (∀ x : UnitI, op oneI x = x ∧ op x oneI = x)

noncomputable def convWedge (star tri : UnitI → UnitI → UnitI) (f g : FuzzyM) : FuzzyM :=
  fun x => supI { r : UnitI | ∃ y z : UnitI, tri y z = x ∧ r = star (f y) (g z) }

-- Lemma 27, proof of (2), displayed identity as printed, p. 11 (arXiv:1907.12394v2)
def claim_1 : Prop :=
  ∀ star tri : UnitI → UnitI → UnitI,
    IsTNorm star →
    Continuous (fun p : UnitI × UnitI => star p.1 p.2) →
    (∀ f g h : FuzzyM, InL f → InL g → InL h →
      convWedge star tri (convWedge star tri f g) h =
      convWedge star tri f (convWedge star tri g h)) →
    ∀ x y z : UnitI, tri (tri x y) x = tri x (tri y z)

end Audit.A5156s50
