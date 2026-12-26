import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9799

open Set
universe u

def distributesSuprema (Q : Type u) [CompleteLattice Q] [Monoid Q] : Prop :=
  (∀ (x : Q) (S : Set Q), x * sSup S = sSup ((x * ·) '' S)) ∧
  (∀ (x : Q) (S : Set Q), sSup S * x = sSup ((· * x) '' S))

variable {Q : Type u} [CompleteLattice Q] [Monoid Q]

noncomputable def leftResidual (y x : Q) := sSup {z | z * x ≤ y}
noncomputable def rightResidual (x y : Q) := sSup {z | x * z ≤ y}

omit [Monoid Q] in
theorem adjunctionOfSuprema (f : Q → Q)
    (hd : ∀ S : Set Q, f (sSup S) = sSup (f '' S)) (a b : Q) :
    f a ≤ b ↔ a ≤ sSup {z | f z ≤ b} := by
  constructor
  · exact fun h => le_sSup h
  intro h
  have mono : Monotone f := by
    intro r s hrs
    have bound : sSup ({r,s} : Set Q) = s := by simp [sup_eq_right.mpr hrs]
    have p := hd {r,s}
    rw [bound] at p
    exact (le_sSup (mem_image_of_mem f (by simp : r ∈ ({r,s} : Set Q)))).trans_eq p.symm
  refine (mono h).trans ?_
  rw [hd]
  apply sSup_le
  rintro _ ⟨z,hz,rfl⟩
  exact hz

-- The symbol 1 below is the multiplicative unit k, not necessarily the top.
-- [REPAIR] SAFE_GENERALIZATION: the standing assumption after Proposition 2.1
-- requests at least two elements. All six formulas hold for arbitrary unital
-- quantales, hence in particular in the stated nontrivial case.
def claim_1 : Prop :=
  ∀ (R : Type u) [CompleteLattice R] [Monoid R], distributesSuprema R → ∀ (x y z : R),
    ((1 ≤ leftResidual y x ↔ x ≤ y) ∧ (x ≤ y ↔ 1 ≤ rightResidual x y)) ∧
    (leftResidual x 1 = x ∧ rightResidual 1 x = x) ∧
    leftResidual (rightResidual y z) x = rightResidual y (leftResidual z x) ∧
    (leftResidual y x * x ≤ y ∧ x * rightResidual x y ≤ y) ∧
    (leftResidual (leftResidual z y) x = leftResidual z (x*y) ∧
      rightResidual x (rightResidual y z) = rightResidual (y*x) z) ∧
    (leftResidual z y * leftResidual y x ≤ leftResidual z x ∧
      rightResidual x y * rightResidual y z ≤ rightResidual x z)

theorem prove_claim_1 : claim_1.{u} := by
  intro Q _ _ d x y z
  have l (r s t : Q) : r * s ≤ t ↔ r ≤ leftResidual t s :=
    adjunctionOfSuprema (· * s) (d.2 s) r t
  have g (r s t : Q) : r * s ≤ t ↔ s ≤ rightResidual r t :=
    adjunctionOfSuprema (r * ·) (d.1 r) s t
  have ll (r s : Q) : leftResidual r s * s ≤ r := (l ..).mpr le_rfl
  have gg (r s : Q) : r * rightResidual r s ≤ s := (g ..).mpr le_rfl
  refine ⟨⟨by rw [← l,one_mul],by rw [← g,mul_one]⟩,⟨?_,?_⟩,?_,⟨ll ..,gg ..⟩,⟨?_,?_⟩,?_,?_⟩
  · apply eq_of_forall_le_iff
    intro q
    rw [← l,mul_one]
  · apply eq_of_forall_le_iff
    intro q
    rw [← g,one_mul]
  · apply eq_of_forall_le_iff
    intro q
    rw [← l,← g,← g,← l,mul_assoc]
  · apply eq_of_forall_le_iff
    intro q
    rw [← l,← l,← l,mul_assoc]
  · apply eq_of_forall_le_iff
    intro q
    rw [← g,← g,← g,mul_assoc]
  · rw [← l,mul_assoc]
    have gc : GaloisConnection (leftResidual z y * ·) (rightResidual (leftResidual z y)) :=
      fun _ _ => g ..
    exact (gc.monotone_l (ll ..)).trans (ll ..)
  rw [← g,← mul_assoc]
  have gc : GaloisConnection (· * rightResidual y z) (fun t => leftResidual t (rightResidual y z)) :=
    fun _ _ => l ..
  exact (gc.monotone_l (gg ..)).trans (gg ..)

end Audit.A9799
