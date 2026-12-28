import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s11

open scoped BigOperators

def RealRootedDegreePositive (n : ℕ) (p : Polynomial ℝ) : Prop :=
  ∃ (c : ℝ) (r : Fin n → ℝ),
    0 < c ∧ p = Polynomial.C c * ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))

def Interlaces (n : ℕ) (g f : Polynomial ℝ) : Prop :=
  ∃ (cg cf : ℝ) (α : Fin n → ℝ) (β : Fin (n + 1) → ℝ),
    cg ≠ 0 ∧ cf ≠ 0 ∧
    g = Polynomial.C cg * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) ∧
    f = Polynomial.C cf * ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (β i)) ∧
    ∀ i : Fin n,
      β (Fin.castSucc i) ≤ α i ∧ α i ≤ β (Fin.succ i)

def CommonInterlaces (n : ℕ) {ι : Type*} (F : ι → Polynomial ℝ) : Prop :=
  Nonempty ι ∧ ∃ g : Polynomial ℝ, ∀ i : ι, Interlaces n g (F i)

noncomputable def SumAfterPrefix {m : ℕ} (S : Fin m → Type)
    [∀ i, Fintype (S i)] (f : ((i : Fin m) → S i) → Polynomial ℝ)
    (k : ℕ) (hk : k < m)
    (s : (i : Fin k) → S (Fin.castLE (Nat.le_of_lt hk) i))
    (t : S ⟨k, hk⟩) : Polynomial ℝ :=
  letI := Classical.propDecidable
  ∑ a : ((i : Fin m) → S i),
    if ((∀ i : Fin k, a (Fin.castLE (Nat.le_of_lt hk) i) = s i) ∧ a ⟨k, hk⟩ = t)
    then f a else 0

def IsInterlacingFamily {m : ℕ} (S : Fin m → Type) [∀ i, Fintype (S i)]
    (f : ((i : Fin m) → S i) → Polynomial ℝ) : Prop :=
  ∃ n : ℕ,
    (∀ a : ((i : Fin m) → S i), RealRootedDegreePositive (n + 1) (f a)) ∧
    ∀ (k : ℕ) (hk : k < m)
      (s : (i : Fin k) → S (Fin.castLE (Nat.le_of_lt hk) i)),
      CommonInterlaces n (fun t : S ⟨k, hk⟩ => SumAfterPrefix S f k hk s t)

def IsLargestRoot (p : Polynomial ℝ) (r : ℝ) : Prop :=
  Polynomial.IsRoot p r ∧ ∀ x : ℝ, Polynomial.IsRoot p x → x ≤ r

def MaxRootLE (p q : Polynomial ℝ) : Prop :=
  ∃ r s : ℝ, IsLargestRoot p r ∧ IsLargestRoot q s ∧ r ≤ s

def claim_1 : Prop :=
  ∀ (m : ℕ) (S : Fin m → Type) [∀ i, Fintype (S i)]
    (f : ((i : Fin m) → S i) → Polynomial ℝ),
    IsInterlacingFamily S f →
      ∃ s : ((i : Fin m) → S i),
        MaxRootLE (f s)
          (∑ a : ((i : Fin m) → S i), f a)

end Audit.A2678s11
