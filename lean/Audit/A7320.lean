import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7320

def IsNumericalSemigroup (H : Set ℕ) : Prop :=
  0 ∈ H ∧ (∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) ∧ (Set.univ \ H).Finite

def Gaps (H : Set ℕ) : Set ℕ := {x | x ∉ H}

noncomputable def Genus (H : Set ℕ) : ℕ := Nat.card (Gaps H)

noncomputable def Frobenius (H : Set ℕ) : ℕ := sSup (Gaps H)

def InH (H : Set ℕ) (z : ℤ) : Prop := ∃ h : ℕ, h ∈ H ∧ (h : ℤ) = z

def PF (H : Set ℕ) : Set ℤ :=
  {x | ¬ InH H x ∧ ∀ h : ℕ, h ∈ H → h ≠ 0 → InH H (x + h)}

noncomputable def TypeH (H : Set ℕ) : ℕ := Nat.card (PF H)

def Ap (H : Set ℕ) (n : ℕ) : Set ℕ := {h | h ∈ H ∧ ¬ InH H ((h : ℤ) - n)}

noncomputable def Mult (H : Set ℕ) : ℕ := sInf (H \ {0})

def MinGens (H : Set ℕ) : Set ℕ :=
  {h | h ∈ H ∧ h ≠ 0 ∧ ∀ a ∈ H, ∀ b ∈ H, a + b = h → a = 0 ∨ b = 0}

noncomputable def EmbDim (H : Set ℕ) : ℕ := Nat.card (MinGens H)

def IsSymmetric (H : Set ℕ) : Prop := ∀ z : ℤ, InH H z ∨ InH H ((Frobenius H : ℤ) - z)

def IsPseudoSymmetric (H : Set ℕ) : Prop :=
  2 * (Genus H : ℤ) = (Frobenius H : ℤ) + 2

def IsAlmostSymmetric (H : Set ℕ) : Prop :=
  2 * (Genus H : ℤ) = (Frobenius H : ℤ) + (TypeH H : ℤ)

def MaxIdeal (H : Set ℕ) : Set ℤ := {z | InH H z ∧ z ≠ 0}

def MMinusM (H : Set ℕ) : Set ℤ := {z | ∀ y : ℤ, y ∈ MaxIdeal H → z + y ∈ MaxIdeal H}

def HStar (H : Set ℕ) : Set ℕ := {n | (n : ℤ) ∈ MMinusM H}

def KH (H : Set ℕ) : Set ℤ := {x | ∃ z : ℤ, ¬ InH H z ∧ x = (Frobenius H : ℤ) - z}

def LSet (H : Set ℕ) : Set ℕ := {a | a ∈ H ∧ (a : ℤ) - (Mult H : ℤ) ∉ MMinusM H}

noncomputable def ApMax (H : Set ℕ) (n : ℕ) : ℕ := sSup (Ap H n)

def ApAlpha (H : Set ℕ) (n : ℕ) : Set ℕ :=
  {a | a ∈ Ap H n ∧ a ≠ 0 ∧ a ≠ ApMax H n ∧ (a : ℤ) - n ∉ PF H}

def ApBeta (H : Set ℕ) (n : ℕ) : Set ℕ :=
  {b | b ∈ Ap H n ∧ b ≠ ApMax H n ∧ (b : ℤ) - n ∈ PF H}

def Gluing (H H1 H2 : Set ℕ) (x y : ℕ) : Prop :=
  IsNumericalSemigroup H1 ∧ IsNumericalSemigroup H2 ∧
  x ∈ H2 ∧ y ∈ H1 ∧ Nat.Coprime x y ∧
  (∀ g ∈ MinGens H2, g ≠ x) ∧ (∀ g ∈ MinGens H1, g ≠ y) ∧
  H = {n | ∃ a ∈ H1, ∃ b ∈ H2, n = x * a + y * b}

def SReal (I : Set ℝ) : Set ℕ := {n | (n : ℝ) ∈ AddSubmonoid.closure I}

def HalfLine (m : ℕ) : Set ℕ := {n | n = 0 ∨ m ≤ n}-- Proposition 2.2
def claim_1 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ →
    2 * Genus H ≥ Frobenius H + TypeH H

-- Proposition-Definition 2.3
def claim_2 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ → HStar H ≠ Set.univ →
    ((KH H ⊂ MMinusM H) ↔
      (∀ z : ℤ, ¬ InH H z → InH H ((Frobenius H : ℤ) - z) ∨ z ∈ PF H)) ∧
    ((∀ z : ℤ, ¬ InH H z → InH H ((Frobenius H : ℤ) - z) ∨ z ∈ PF H) ↔
      (2 * (Genus H : ℤ) = (Frobenius H : ℤ) + (TypeH H : ℤ))) ∧
    ((2 * (Genus H : ℤ) = (Frobenius H : ℤ) + (TypeH H : ℤ)) ↔
      KH (HStar H) = {x : ℤ | x + (Mult H : ℤ) ∈ MaxIdeal H})

-- Theorem 2.4
def claim_3 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ → ∀ n : ℕ, n ∈ H → n ≠ 0 →
    (IsAlmostSymmetric H ↔
      ((∀ a ∈ ApAlpha H n, ApMax H n - a ∈ ApAlpha H n) ∧
       (∀ b ∈ ApBeta H n, ApMax H n + n - b ∈ ApBeta H n))) ∧
    (((∀ a ∈ ApAlpha H n, ApMax H n - a ∈ ApAlpha H n) ∧
       (∀ b ∈ ApBeta H n, ApMax H n + n - b ∈ ApBeta H n)) ↔
      (∀ f ∈ PF H, f ≠ (Frobenius H : ℤ) → (Frobenius H : ℤ) - f ∈ PF H))

-- Corollary 2.7
def claim_4 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ →
    (IsAlmostSymmetric H ∧ TypeH H = 2 ↔ IsPseudoSymmetric H)

-- Lemma 3.3
def claim_5 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ →
    Ap (HStar H) (Mult H) = {n : ℕ | (n : ℤ) ∈ PF H} ∪ LSet H

-- Proposition 3.5
def claim_6 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ →
    ∃ T : Set ℕ, IsNumericalSemigroup T ∧ T ⊂ H ∧ HStar T = H

-- Theorem 3.7
def claim_7 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ →
    (IsAlmostSymmetric H → (IsAlmostSymmetric (HStar H) ↔ Mult H = TypeH H + TypeH (HStar H))) ∧
    (IsAlmostSymmetric (HStar H) → (IsAlmostSymmetric H ↔ Mult H = TypeH H + TypeH (HStar H)))

-- Lemma 3.8
def claim_8 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ →
    EmbDim H < Mult H → IsAlmostSymmetric H → sSup (Ap H (Mult H)) ≠ sSup (MinGens H)

-- Proposition 3.9
def claim_9 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ →
    IsAlmostSymmetric H → EmbDim H < Mult H →
      (EmbDim H + 1 ≤ TypeH H + TypeH (HStar H) ∧ TypeH H + TypeH (HStar H) ≤ Mult H) ∧
      TypeH (HStar H) ≤ EmbDim H

-- Corollary 3.10
def claim_10 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ →
    IsAlmostSymmetric H → EmbDim H = Mult H - 1 →
      IsAlmostSymmetric (HStar H) ∧ 2 ≤ TypeH (HStar H)

-- Corollary 3.11
def claim_11 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ →
    IsSymmetric H → EmbDim H < Mult H →
      (EmbDim H = Mult H - 1 ↔ IsAlmostSymmetric (HStar H) ∧ 2 ≤ TypeH (HStar H))

-- Corollary 4.9 (task list: Corollary 4.5)
def claim_12 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b →
    HStar (SReal (Set.Ioo ((b : ℝ) / a) ((b : ℝ) / (a - 1)))) =
      SReal (Set.Icc ((b : ℝ) / a) ((b : ℝ) / (a - 1)))

-- Corollary 4.13 (task list: Corollary 4.9)
def claim_14 : Prop :=
  (∀ m : ℕ, 2 ≤ m → IsAlmostSymmetric (HalfLine m)) ∧
  (∀ a b : ℕ, 2 ≤ a → a ≤ b →
    IsAlmostSymmetric (SReal (Set.Ioo ((b : ℝ) / a) ((b : ℝ) / (a - 1)))))

-- Lemma 6.4 (task list: Lemma 6.3)
def claim_17 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ →
    (Frobenius H : ℤ) - sInf (PF H) ≤ sSup (PF H \ {(Frobenius H : ℤ)})

-- Lemma 6.5 (task list: Lemma 6.4)
def claim_18 : Prop :=
  ∀ (H H1 H2 : Set ℕ) (x y : ℕ), 0 < x → 0 < y → Gluing H H1 H2 x y →
    Ap H (x * y) = {n | ∃ s ∈ Ap H1 y, ∃ t ∈ Ap H2 x, n = x * s + y * t}

-- Proposition 6.6 (task list: Proposition 6.5)
def claim_19 : Prop :=
  ∀ (H H1 H2 : Set ℕ) (x y : ℕ), 0 < x → 0 < y → Gluing H H1 H2 x y →
    PF H = {f | ∃ f1 ∈ PF H1, ∃ f2 ∈ PF H2, f = (x : ℤ) * f1 + (y : ℤ) * f2 + (x : ℤ) * (y : ℤ)} ∧
    TypeH H = TypeH H1 * TypeH H2

-- Theorem 6.7 (task list: Theorem 6.6)
def claim_20 : Prop :=
  ∀ (H H1 H2 : Set ℕ) (x y : ℕ), 0 < x → 0 < y → Gluing H H1 H2 x y →
    (¬ IsSymmetric H1 ∨ ¬ IsSymmetric H2) → ¬ IsAlmostSymmetric H

end Audit.A7320
