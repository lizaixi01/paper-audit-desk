import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s2

noncomputable def colLen (d : ℕ) (lam : ℕ → ℕ) (c : ℕ) : ℕ :=
  ((Finset.range d).filter (fun r => c < lam r)).card

noncomputable def boxIndex (lam : ℕ → ℕ) (r c : ℕ) : ℕ :=
  (Finset.range r).sum lam + c

noncomputable def colSubgroup (d n : ℕ) (lam : ℕ → ℕ) : Finset (Equiv.Perm (Fin n)) :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun tau =>
    ∀ r < d, ∀ c < lam r, ∃ r' < d, c < lam r' ∧
      ∃ h : boxIndex lam r c < n, (tau ⟨boxIndex lam r c, h⟩).1 = boxIndex lam r' c)

noncomputable def basisVec {d n : ℕ} (a : Fin n → Fin d) : EuclideanSpace ℂ (Fin n → Fin d) :=
  (WithLp.equiv 2 ((Fin n → Fin d) → ℂ)).symm (fun x => if x = a then 1 else 0)

noncomputable def tensorPow {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (v : EuclideanSpace ℂ (Fin n → Fin d)) : EuclideanSpace ℂ (Fin n → Fin d) :=
  (WithLp.equiv 2 ((Fin n → Fin d) → ℂ)).symm
    (fun x => ∑ y : Fin n → Fin d, (∏ k : Fin n, U (x k) (y k)) * v y)

noncomputable def qAction {d n : ℕ} (lam : ℕ → ℕ)
    (v : EuclideanSpace ℂ (Fin n → Fin d)) : EuclideanSpace ℂ (Fin n → Fin d) :=
  (WithLp.equiv 2 ((Fin n → Fin d) → ℂ)).symm
    (fun x => ∑ tau ∈ colSubgroup d n lam, ((Equiv.Perm.sign tau : ℤ) : ℂ) * v (fun k => x (tau k)))

noncomputable def colMinor {d n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (lam : ℕ → ℕ)
    (a b : Fin n → Fin d) (c : ℕ) :
    Matrix (Fin (colLen d lam c)) (Fin (colLen d lam c)) ℂ :=
  fun i j =>
    if hi : boxIndex lam i.1 c < n then
      if hj : boxIndex lam j.1 c < n then
        U (a ⟨boxIndex lam i.1 c, hi⟩) (b ⟨boxIndex lam j.1 c, hj⟩)
      else 0
    else 0

def claim_1 : Prop :=
  ∀ (d n : ℕ) (lam : ℕ → ℕ),
    Antitone lam →
    (∀ r ≥ d, lam r = 0) →
    (Finset.range d).sum lam = n →
    ∀ (U : Matrix (Fin d) (Fin d) ℂ),
      U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      ∀ (a b : Fin n → Fin d),
        @inner ℂ (EuclideanSpace ℂ (Fin n → Fin d)) _
          (basisVec a) (qAction lam (tensorPow U n (basisVec b))) =
        ∏ c ∈ Finset.range (lam 0), (colMinor U lam a b c).det

end Audit.A2887s2
