import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5156s35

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

noncomputable def conv (idxOp valOp : UnitI → UnitI → UnitI) (f g : FuzzyM) : FuzzyM :=
  fun x => supI { r : UnitI | ∃ y z : UnitI, idxOp y z = x ∧ r = valOp (f y) (g z) }

def IsClosedOnL (op : FuzzyM → FuzzyM → FuzzyM) : Prop :=
  ∀ f g : FuzzyM, InL f → InL g → InL (op f g)

def IsTNormOnL (op : FuzzyM → FuzzyM → FuzzyM) : Prop :=
  IsClosedOnL op ∧
  (∀ f g : FuzzyM, InL f → InL g → op f g = op g f) ∧
  (∀ f g h : FuzzyM, InL f → InL g → InL h → op (op f g) h = op f (op g h)) ∧
  (∀ f : FuzzyM, InL f → op f (chi {oneI}) = f) ∧
  (∀ f g h : FuzzyM, InL f → InL g → InL h → fSqLe g h → fSqLe (op f g) (op f h))

def IsTrNormOnL (op : FuzzyM → FuzzyM → FuzzyM) : Prop :=
  IsTNormOnL op ∧
  (∀ a b : UnitI, a ≤ b → op (chi Set.univ) (chi (Set.Icc a b)) = chi (Set.Icc zeroI b)) ∧
  (∀ f g : FuzzyM, InJ f → InJ g → InJ (op f g)) ∧
  (∀ f g : FuzzyM, InK f → InK g → InK (op f g))

def IsTConormOnL (op : FuzzyM → FuzzyM → FuzzyM) : Prop :=
  IsClosedOnL op ∧
  (∀ f g : FuzzyM, InL f → InL g → op f g = op g f) ∧
  (∀ f g h : FuzzyM, InL f → InL g → InL h → op (op f g) h = op f (op g h)) ∧
  (∀ f : FuzzyM, InL f → op f (chi {zeroI}) = f) ∧
  (∀ f g h : FuzzyM, InL f → InL g → InL h → fSqLe g h → fSqLe (op f g) (op f h))

def IsTrConormOnL (op : FuzzyM → FuzzyM → FuzzyM) : Prop :=
  IsTConormOnL op ∧
  (∀ a b : UnitI, a ≤ b → op (chi Set.univ) (chi (Set.Icc a b)) = chi (Set.Icc a oneI)) ∧
  (∀ f g : FuzzyM, InJ f → InJ g → InJ (op f g)) ∧
  (∀ f g : FuzzyM, InK f → InK g → InK (op f g))

/-- Introduction, five-way equivalence summary (p. 3) of arXiv:1907.12394v2,
without assuming continuity of the value operation star. -/
def claim_1 : Prop :=
  ∀ (tri triV star : UnitI → UnitI → UnitI),
    IsTNorm tri → Continuous (Function.uncurry tri) →
    IsTConorm triV → Continuous (Function.uncurry triV) →
    let p1 := IsTNorm star
    let p2 := IsTrNormOnL (conv tri star)
    let p3 := IsTNormOnL (conv tri star)
    let p4 := IsTrConormOnL (conv triV star)
    let p5 := IsTConormOnL (conv triV star)
    (p1 ↔ p2) ∧ (p2 ↔ p3) ∧ (p3 ↔ p4) ∧ (p4 ↔ p5)

end Audit.A5156s35
