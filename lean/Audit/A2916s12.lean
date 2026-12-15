import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s12

noncomputable def degreeAt {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card

noncomputable def adjEntry (m n : ℕ) (E : Finset (Finset (Fin n))) (f : Fin (m + 1) → Fin n) : ℝ :=
  if Finset.univ.image f ∈ E then 1 / ((Nat.factorial m : ℝ)) else 0

noncomputable def diagEntry (m n : ℕ) (E : Finset (Finset (Fin n))) (f : Fin (m + 1) → Fin n) : ℝ :=
  ∑ i : Fin n, if ∀ j : Fin (m + 1), f j = i then (degreeAt E i : ℝ) else 0

noncomputable def lapEntry (m n : ℕ) (E : Finset (Finset (Fin n))) (f : Fin (m + 1) → Fin n) : ℝ :=
  diagEntry m n E f - adjEntry m n E f

noncomputable def tensorAct (m n : ℕ) (T : (Fin (m + 1) → Fin n) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ g : Fin m → Fin n, T (Fin.cons i g) * ∏ j : Fin m, x (g j)

def IsHEigenvalueLap (m n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i : Fin n, lam * x i ^ m = tensorAct m n (lapEntry m n E) x i

def LargestHEigenvalueLap (m n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  IsHEigenvalueLap m n E lam ∧ ∀ mu : ℝ, IsHEigenvalueLap m n E mu → mu ≤ lam

def hyperEdge (m r : ℕ) (s : Fin r) : Finset (Fin (r * m + 1)) :=
  Finset.univ.filter fun v => s.val * m ≤ v.val ∧ v.val < s.val * m + (m + 1)

def hyperEdges (m r : ℕ) : Finset (Finset (Fin (r * m + 1))) :=
  Finset.univ.image (hyperEdge m r)

def IsHyperpath {n : ℕ} (m r : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ e : Fin n ≃ Fin (r * m + 1),
    E.image (fun edge => edge.image (fun v => e v)) = hyperEdges m r

noncomputable def claim_1 : Prop :=
  ∀ m r n : ℕ, ∀ E : Finset (Finset (Fin n)),
    2 ≤ m →
    Odd (m + 1) →
    3 ≤ r →
    m + 1 ≤ n →
    2 ≤ n →
    E.Nonempty →
    (∀ e ∈ E, e.card = m + 1) →
    IsHyperpath m r E →
    LargestHEigenvalueLap m n E 2

end Audit.A2916s12
