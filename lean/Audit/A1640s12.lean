import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s12

noncomputable def descentNumber (m : ℕ) (σ : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter (fun i : Fin m =>
    if h : i.val + 1 < m then σ i > σ ⟨i.val + 1, h⟩ else False)).card

noncomputable def eulerianA (m k : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => descentNumber m σ = k - 1)).card

noncomputable def catalanSet (a b n : ℕ) : Finset (Fin (n * (a + b))) :=
  Finset.univ.filter (fun i => a ≤ i.val % (a + b))

noncomputable def catalanPolytope (a b n : ℕ) : Set (Fin (n * (a + b)) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i = (n * b : ℝ)) ∧
    ∀ s ∈ catalanSet a b n,
      ((Finset.univ.filter (fun i : Fin (n * (a + b)) => i ≤ s)).sum x)
        ≥ (((catalanSet a b n).filter (fun i => i ≤ s)).card : ℝ)}

noncomputable def relVolume (N : ℕ) (S : Set (Fin N → ℝ)) : ℝ :=
  ((MeasureTheory.volume : MeasureTheory.Measure (Fin (N - 1) → ℝ))
    ((fun x : Fin N → ℝ => fun i : Fin (N - 1) => x (Fin.castLE (Nat.sub_le N 1) i)) '' S)).toReal

def claim_1 : Prop :=
  ∀ (a b n : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ n →
    relVolume (n * (a + b)) (catalanPolytope a b n)
      = (1 : ℝ) / ((n : ℝ) * ((Nat.factorial (2 * n - 1) : ℕ) : ℝ))
        * ((eulerianA (n * (a + b) - 1) (n * b) : ℕ) : ℝ)

end Audit.A1640s12
