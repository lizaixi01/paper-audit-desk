import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s35

open Classical

noncomputable def l1Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, |v i|

noncomputable def l2Sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, (v i) ^ 2

noncomputable def linfNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  sSup (Set.range (fun i : ι => |v i|))

noncomputable def innerProd {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i, u i * v i

noncomputable def mulVec {n p : ℕ} (X : Fin n → Fin p → ℝ) (v : Fin p → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, X i j * v j

noncomputable def mulStarVec {n p : ℕ} (X : Fin n → Fin p → ℝ) (w : Fin n → ℝ) : Fin p → ℝ :=
  fun j => ∑ i, X i j * w i

def UnitColumns {n p : ℕ} (X : Fin n → Fin p → ℝ) : Prop :=
  ∀ j : Fin p, l2Sq (fun i : Fin n => X i j) = 1

def IsSparse {p : ℕ} (β : Fin p → ℝ) (S : ℕ) : Prop :=
  (Finset.univ.filter (fun i : Fin p => β i ≠ 0)).card ≤ S

def IsRestrictedIsometry {n p : ℕ} (X : Fin n → Fin p → ℝ) (k : ℕ) (d : ℝ) : Prop :=
  ∀ (T : Finset (Fin p)), T.card ≤ k →
    ∀ (v : Fin p → ℝ), (∀ i : Fin p, i ∉ T → v i = 0) →
      (1 - d) * l2Sq v ≤ l2Sq (mulVec X v) ∧
      l2Sq (mulVec X v) ≤ (1 + d) * l2Sq v

noncomputable def restrictedIsometryConstant {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (k : ℕ) : ℝ :=
  sInf { d : ℝ | 0 ≤ d ∧ IsRestrictedIsometry X k d }

def IsRestrictedOrthogonality {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (k l : ℕ) (d : ℝ) : Prop :=
  ∀ (T T' : Finset (Fin p)), Disjoint T T' → T.card ≤ k → T'.card ≤ l →
    ∀ (v w : Fin p → ℝ),
      (∀ i : Fin p, i ∉ T → v i = 0) →
      (∀ i : Fin p, i ∉ T' → w i = 0) →
      |innerProd (mulVec X v) (mulVec X w)|
        ≤ d * Real.sqrt (l2Sq v) * Real.sqrt (l2Sq w)

noncomputable def restrictedOrthogonalityConstant {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (k l : ℕ) : ℝ :=
  sInf { d : ℝ | 0 ≤ d ∧ IsRestrictedOrthogonality X k l d }

noncomputable def starResidual {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (y : Fin n → ℝ) (b : Fin p → ℝ) : Fin p → ℝ :=
  mulStarVec X (fun i : Fin n => y i - mulVec X b i)

noncomputable def IsFeasible {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (y : Fin n → ℝ) (lam sig : ℝ) (b : Fin p → ℝ) : Prop :=
  linfNorm (starResidual X y b) ≤ lam * sig

noncomputable def IsDantzigSelector {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (y : Fin n → ℝ) (lam sig : ℝ) (bhat : Fin p → ℝ) : Prop :=
  IsFeasible X y lam sig bhat ∧
    ∀ b : Fin p → ℝ, IsFeasible X y lam sig b → l1Norm bhat ≤ l1Norm b

noncomputable def significantSupport {p : ℕ} (β : Fin p → ℝ) (sig : ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun i : Fin p => |β i| > sig)

noncomputable def truncateByFinset {p : ℕ} (β : Fin p → ℝ)
    (T : Finset (Fin p)) : Fin p → ℝ :=
  fun i => if i ∈ T then β i else 0

noncomputable def truncatedSignificant {p : ℕ} (β : Fin p → ℝ) (sig : ℝ) : Fin p → ℝ :=
  truncateByFinset β (significantSupport β sig)

def claim_1 : Prop :=
  ∀ (n p S : ℕ) (t : ℝ) (X : Fin n → Fin p → ℝ),
    0 < n →
    0 < p →
    0 < S →
    3 * S ≤ p →
    0 < t →
    UnitColumns X →
    restrictedIsometryConstant X (2 * S) +
        restrictedOrthogonalityConstant X S (2 * S) < 1 - t →
    ∃ C : ℝ,
      0 < C ∧
        ∀ (σ : ℝ) (β : Fin p → ℝ) (y z : Fin n → ℝ) (βhat : Fin p → ℝ),
          0 < σ →
          IsSparse β S →
          (∀ i : Fin n, y i = mulVec X β i + z i) →
          IsDantzigSelector X y
            ((1 + t⁻¹) * Real.sqrt (2 * Real.log (p : ℝ))) σ βhat →
          IsFeasible X y
            ((1 + t⁻¹) * Real.sqrt (2 * Real.log (p : ℝ))) σ
            (truncatedSignificant β σ) →
          l1Norm βhat ≤ l1Norm (truncatedSignificant β σ) ∧
          l2Sq (fun i : Fin p => βhat i - (truncatedSignificant β σ) i) ≤
            C * Real.log (p : ℝ) * ((significantSupport β σ).card : ℝ) * σ ^ 2 ∧
          l2Sq (fun i : Fin p => βhat i - β i) ≤
            C * Real.log (p : ℝ) * ((significantSupport β σ).card : ℝ) * σ ^ 2 +
              2 * ∑ i ∈ Finset.univ.filter (fun i : Fin p => |β i| < σ), (β i) ^ 2

end Audit.A10232s35
