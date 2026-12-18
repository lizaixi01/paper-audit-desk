import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6861

open MvPolynomial

/- 论文 1008.4431 的证明步骤：定理 1.1 的证明里，Hilbert 函数元组的可数性论证。
   模型：W = (P^{2n+1})^ρ 由仿射锥 ((C^{2n+2})^ρ, 每个因子非零) 模去 (C^*)^ρ 表示。 -/

abbrev ConeIdx (n ρ : ℕ) : Type := Fin ρ × Fin (2 * n + 2)

abbrev ConePoint (n ρ : ℕ) : Type := ConeIdx n ρ → ℂ

abbrev ConePoly (n ρ : ℕ) : Type := MvPolynomial (ConeIdx n ρ) ℂ

abbrev Patch (n ρ : ℕ) : Type := Fin ρ → Fin (2 * n + 2)

def admissiblePoint {n ρ : ℕ} (x : ConePoint n ρ) : Prop :=
  ∀ i, ∃ j, x (i, j) ≠ 0

noncomputable def rescale {n ρ : ℕ} (t : Fin ρ → ℂˣ) (x : ConePoint n ρ) : ConePoint n ρ :=
  fun j => (t j.1 : ℂ) * x j

noncomputable def vanishingIdeal {n ρ : ℕ} (X : Set (ConePoint n ρ)) : Ideal (ConePoly n ρ) :=
  ⨅ x : X, RingHom.ker (eval x.val)

noncomputable def tangentDim {n ρ : ℕ} (X : Set (ConePoint n ρ)) (x : ConePoint n ρ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {v : ConePoint n ρ |
    ∀ p ∈ vanishingIdeal X, ∑ i, eval x (pderiv i p) * v i = 0})

/- 光滑、不可约、维数 k 的射影子簇（锥的维数是 k + ρ），并且是 (C^*)^ρ 不变的。 -/
def SmoothClosed {n ρ : ℕ} (X : Set (ConePoint n ρ)) (k : ℕ) : Prop :=
  X.Nonempty ∧ (vanishingIdeal X).IsPrime ∧
  (∀ x, x ∈ X ↔ admissiblePoint x ∧ ∀ p ∈ vanishingIdeal X, eval x p = 0) ∧
  (∀ (t : Fin ρ → ℂˣ) (x : ConePoint n ρ), x ∈ X → rescale t x ∈ X) ∧
  ∀ x ∈ X, tangentDim X x = k + ρ

/- admissible flag：Y 0 ⊇ Y 1 ⊇ … ⊇ Y n，Y i 光滑不可约、射影维数 n - i。 -/
def Flagged {n ρ : ℕ} (Y : Fin (n + 1) → Set (ConePoint n ρ)) : Prop :=
  Antitone Y ∧ ∀ i, SmoothClosed (Y i) (n - i.val)

def onPatch {n ρ : ℕ} (x : ConePoint n ρ) (b : Patch n ρ) : Prop :=
  ∀ i, x (i, b i) ≠ 0

def domainOf {n ρ : ℕ} {m : ℕ} (X : Set (ConePoint n ρ)) (b : Fin m → Patch n ρ) : Set (ConePoint n ρ) :=
  {x | x ∈ X ∧ ∀ j, onPatch x (b j)}

/- O(w) 在开集 U 上的截面：支撑在 U 内，按权 w 齐次，局部为多项式商。 -/
def isSection {n ρ : ℕ} (U : Set (ConePoint n ρ)) (w : Fin ρ → ℤ) (s : ConePoint n ρ → ℂ) : Prop :=
  (∀ x, x ∉ U → s x = 0) ∧
  (∀ x ∈ U, ∀ t : Fin ρ → ℂˣ, s (rescale t x) = (∏ i, (t i : ℂ) ^ (w i)) * s x) ∧
  ∀ x ∈ U, ∃ f g : ConePoly n ρ, eval x g ≠ 0 ∧
    ∀ y ∈ U, eval y g ≠ 0 → eval y g * s y = eval y f

abbrev Cochain (n ρ k : ℕ) : Type := (Fin (k + 1) → Patch n ρ) → ConePoint n ρ → ℂ

def isCechCochain {n ρ k : ℕ} (X : Set (ConePoint n ρ)) (w : Fin ρ → ℤ) (u : Cochain n ρ k) : Prop :=
  ∀ b, isSection (domainOf X b) w (u b)

/- Čech 微分，按标准交替和。 -/
noncomputable def cechDelta {n ρ k : ℕ} (X : Set (ConePoint n ρ)) (u : Cochain n ρ k) : Cochain n ρ (k + 1) := by
  classical
  exact fun b x => if x ∈ domainOf X b then
    ∑ j : Fin (k + 2), (-1 : ℂ) ^ j.val * u (b ∘ Fin.succAbove j) x
  else 0

noncomputable def cechZ {n ρ : ℕ} (X : Set (ConePoint n ρ)) (w : Fin ρ → ℤ) (k : ℕ) : Submodule ℂ (Cochain n ρ k) :=
  Submodule.span ℂ {v : Cochain n ρ k | isCechCochain X w v ∧ cechDelta X v = 0}

noncomputable def cechB {n ρ : ℕ} (X : Set (ConePoint n ρ)) (w : Fin ρ → ℤ) (k : ℕ) : Submodule ℂ (Cochain n ρ k) :=
  match k with
  | 0 => ⊥
  | k + 1 => Submodule.span ℂ {v : Cochain n ρ (k + 1) |
      ∃ u : Cochain n ρ k, isCechCochain X w u ∧ v = cechDelta X u}

abbrev cechH {n ρ : ℕ} (X : Set (ConePoint n ρ)) (w : Fin ρ → ℤ) (k : ℕ) : Type :=
  (cechZ X w k) ⧸ (cechB X w k).comap (cechZ X w k).subtype

noncomputable def cechHdim {n ρ : ℕ} (X : Set (ConePoint n ρ)) (w : Fin ρ → ℤ) (k : ℕ) : ℕ :=
  Module.finrank ℂ (cechH X w k)

/- 多分次 Hilbert 函数 P_X(w) = χ(X, O_W(w)|_X) = Σ (-1)^k h^k。 -/
noncomputable def multigradedHilbertFn {n ρ : ℕ} (X : Set (ConePoint n ρ)) (w : Fin ρ → ℤ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((cechHdim X w k : ℕ) : ℤ)

noncomputable def hilbertTupleSet (n ρ : ℕ) : Set (Fin (n + 1) → (Fin ρ → ℤ) → ℤ) :=
  {g | ∃ Y : Fin (n + 1) → Set (ConePoint n ρ), Flagged Y ∧ g = fun i => multigradedHilbertFn (Y i)}

def claim_7 : Prop :=
  ∀ n ρ : ℕ,
    (∀ g ∈ hilbertTupleSet n ρ, ∀ i : Fin (n + 1),
      ∃ p : MvPolynomial (Fin ρ) ℚ,
        ∀ w : Fin ρ → ℤ, (g i w : ℚ) = eval (fun j => (w j : ℚ)) p) ∧
    (hilbertTupleSet n ρ).Countable

end Audit.A6861
