import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5156s36

abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

abbrev FuzzyM : Type := UnitI → UnitI

def zeroI : UnitI := ⟨0, le_rfl, zero_le_one⟩

def oneI : UnitI := ⟨1, zero_le_one, le_rfl⟩

noncomputable def supI (s : Set UnitI) : UnitI :=
  ⟨sSup (Subtype.val '' s), by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hbdd : BddAbove (Subtype.val '' s) :=
        ⟨1, by rintro _ ⟨y, _, rfl⟩; exact y.2.2⟩
      exact ⟨le_trans x.2.1 (le_csSup hbdd ⟨x, hx, rfl⟩),
        csSup_le ⟨x.1, ⟨x, hx, rfl⟩⟩ (by rintro _ ⟨y, _, rfl⟩; exact y.2.2)⟩⟩

noncomputable def fMeet (f g : FuzzyM) : FuzzyM :=
  fun x => supI { r : UnitI | ∃ y z : UnitI, min y z = x ∧ r = min (f y) (g z) }

def fSqLe (f g : FuzzyM) : Prop :=
  fMeet f g = f

noncomputable def fSup (f : FuzzyM) : UnitI :=
  supI (Set.range f)

def IsNormal (f : FuzzyM) : Prop :=
  fSup f = oneI

def IsConvex (f : FuzzyM) : Prop :=
  ∀ x y z : UnitI, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y

def InL (f : FuzzyM) : Prop :=
  IsNormal f ∧ IsConvex f

noncomputable def chi (B : Set UnitI) : FuzzyM := by
  classical
  exact fun x => if x ∈ B then oneI else zeroI

def InJ (f : FuzzyM) : Prop :=
  ∃ x : UnitI, f = chi {x}

def InK (f : FuzzyM) : Prop :=
  ∃ a b : UnitI, a ≤ b ∧ f = chi (Set.Icc a b)

def IsTNorm (op : UnitI → UnitI → UnitI) : Prop :=
  (∀ x y : UnitI, op x y = op y x) ∧
  (∀ x y z : UnitI, op (op x y) z = op x (op y z)) ∧
  (∀ x₁ x₂ y : UnitI, x₁ ≤ x₂ → op x₁ y ≤ op x₂ y) ∧
  (∀ x y₁ y₂ : UnitI, y₁ ≤ y₂ → op x y₁ ≤ op x y₂) ∧
  (∀ x : UnitI, op oneI x = x ∧ op x oneI = x)

def IsTConorm (op : UnitI → UnitI → UnitI) : Prop :=
  (∀ x y : UnitI, op x y = op y x) ∧
  (∀ x y z : UnitI, op (op x y) z = op x (op y z)) ∧
  (∀ x₁ x₂ y : UnitI, x₁ ≤ x₂ → op x₁ y ≤ op x₂ y) ∧
  (∀ x y₁ y₂ : UnitI, y₁ ≤ y₂ → op x y₁ ≤ op x y₂) ∧
  (∀ x : UnitI, op zeroI x = x ∧ op x zeroI = x)

noncomputable def convWedge (star tri : UnitI → UnitI → UnitI) (f g : FuzzyM) : FuzzyM :=
  fun x => supI { r : UnitI | ∃ y z : UnitI, tri y z = x ∧ r = star (f y) (g z) }

noncomputable def convVee (star trid : UnitI → UnitI → UnitI) (f g : FuzzyM) : FuzzyM :=
  fun x => supI { r : UnitI | ∃ y z : UnitI, trid y z = x ∧ r = star (f y) (g z) }

def IsTrNorm (T : FuzzyM → FuzzyM → FuzzyM) : Prop :=
  (∀ f g : FuzzyM, InL f → InL g → InL (T f g)) ∧
  (∀ f g : FuzzyM, InL f → InL g → T f g = T g f) ∧
  (∀ f g h : FuzzyM, InL f → InL g → InL h → T (T f g) h = T f (T g h)) ∧
  (∀ f : FuzzyM, InL f → T f (chi {oneI}) = f) ∧
  (∀ f g h : FuzzyM, InL f → InL g → InL h → fSqLe g h → fSqLe (T f g) (T f h)) ∧
  (∀ a b : UnitI, a ≤ b → T (chi (Set.Icc zeroI oneI)) (chi (Set.Icc a b)) = chi (Set.Icc zeroI b)) ∧
  (∀ f g : FuzzyM, InJ f → InJ g → InJ (T f g)) ∧
  (∀ f g : FuzzyM, InK f → InK g → InK (T f g))

def IsTrConorm (S : FuzzyM → FuzzyM → FuzzyM) : Prop :=
  (∀ f g : FuzzyM, InL f → InL g → InL (S f g)) ∧
  (∀ f g : FuzzyM, InL f → InL g → S f g = S g f) ∧
  (∀ f g h : FuzzyM, InL f → InL g → InL h → S (S f g) h = S f (S g h)) ∧
  (∀ f : FuzzyM, InL f → S f (chi {zeroI}) = f) ∧
  (∀ f g h : FuzzyM, InL f → InL g → InL h → fSqLe g h → fSqLe (S f g) (S f h)) ∧
  (∀ a b : UnitI, a ≤ b → S (chi (Set.Icc zeroI oneI)) (chi (Set.Icc a b)) = chi (Set.Icc a oneI)) ∧
  (∀ f g : FuzzyM, InJ f → InJ g → InJ (S f g)) ∧
  (∀ f g : FuzzyM, InK f → InK g → InK (S f g))

-- Introduction, convolution assertion under Definition 3 alone, pp. 2-3 (arXiv:1907.12394v2)
def claim_1 : Prop :=
  ∀ star tri trid : UnitI → UnitI → UnitI,
    IsTNorm tri → IsTConorm trid →
    IsTrNorm (convWedge star tri) ∧ IsTrConorm (convVee star trid)

end Audit.A5156s36
