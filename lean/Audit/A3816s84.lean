import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s84

open scoped BigOperators

def stable {v : ℕ} (E : Finset (Fin v × Fin v)) (S : Finset (Fin v)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (i,j) ∉ E ∧ (j,i) ∉ E

def pairIndex {v : ℕ} (a b : Fin v) : ℕ :=
  a.val*v-(a.val+1)*a.val/2+b.val-a.val

abbrev triplePermutation (i j k a b c : ℕ) : Prop :=
  (i=a ∧ j=b ∧ k=c) ∨ (i=a ∧ j=c ∧ k=b) ∨ (i=b ∧ j=a ∧ k=c) ∨
    (i=b ∧ j=c ∧ k=a) ∨ (i=c ∧ j=a ∧ k=b) ∨ (i=c ∧ j=b ∧ k=a)

abbrev Index (v : ℕ) := Fin (v+v*(v-1)/2)

def tensor {v : ℕ} (E : Finset (Fin v × Fin v)) (i j k : Index v) : ℚ :=
  if ∃ a b : Fin v, a<b ∧ (a,b)∉E ∧
    triplePermutation i.val j.val k.val a.val b.val (v+pairIndex a b-1)
  then 1 else 0

noncomputable def trial (l : ℕ) : ℝ :=
  2*Real.sqrt ((2/3:ℝ)*(1-1/(l:ℝ)))

def isEigen {v : ℕ} (E : Finset (Fin v × Fin v)) (t : ℝ) : Prop :=
  ∃ z : Index v → ℝ, z ≠ 0 ∧
    ∀ k, (∑ i, ∑ j, (tensor E i j k : ℝ)*z i*z j) = t*z k

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (v : ℕ) (E : Finset (Fin v × Fin v)) (a : ℕ), 0 < v →
    (∀ e ∈ E, e.1 < e.2) →
    (∃ S, stable E S ∧ S.card = a) → (∀ S, stable E S → S.card ≤ a) →
    0 < a ∧ a ≤ v ∧ isEigen E (trial a) ∧
    ∀ l, 0 < l → l ≤ v → isEigen E (trial l) → l ≤ a

end Audit.A3816s84
