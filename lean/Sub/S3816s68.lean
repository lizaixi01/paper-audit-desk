import Mathlib
import Audit.A3816
import Audit.A3816s68

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s68

theorem solution : Audit.A3816.claim_68 ↔ Audit.A3816s68.claim_1 := by
  unfold Audit.A3816.claim_68 Audit.A3816.hlPrintedQuarticIsSymmetric
    Audit.A3816.hlQuarticSymmetric Audit.A3816s68.claim_1
  constructor
  · intro h n A hA
    obtain ⟨h1, h2, h3⟩ := h n A hA
    have e1 : ∀ i j k l, Audit.A3816s68.tensorOf A i j k l =
        Audit.A3816s68.tensorOf A j i k l := fun i j k l => h1 i j k l
    have e2 : ∀ i j k l, Audit.A3816s68.tensorOf A i j k l =
        Audit.A3816s68.tensorOf A i k j l := fun i j k l => h2 i j k l
    have e3 : ∀ i j k l, Audit.A3816s68.tensorOf A i j k l =
        Audit.A3816s68.tensorOf A i j l k := fun i j k l => h3 i j k l
    have hsum : ∀ x : Fin n → ℝ,
        (∑ i, ∑ j, ∑ k, ∑ l, Audit.A3816s68.tensorOf A i j k l *
          x i * x j * x k * x l) =
          ∑ i, ∑ j, A i j * (x i) ^ 2 * (x j) ^ 2 := by
      intro x
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have heq : ∀ k l, Audit.A3816s68.tensorOf A i j k l *
          x i * x j * x k * x l =
          if i = k ∧ j = l then A i j * (x i) ^ 2 * (x j) ^ 2 else 0 := by
        intro k l
        by_cases hk : i = k ∧ j = l <;>
          simp [Audit.A3816s68.tensorOf, hk] <;> ring
      calc (∑ k, ∑ l, Audit.A3816s68.tensorOf A i j k l *
              x i * x j * x k * x l)
          = ∑ k, ∑ l, (if i = k ∧ j = l then
              A i j * (x i) ^ 2 * (x j) ^ 2 else 0) :=
            Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => heq k l
        _ = A i j * (x i) ^ 2 * (x j) ^ 2 := by
            simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
    show (∀ i j k l, Audit.A3816s68.tensorOf A i j k l =
        if i = k ∧ j = l then A i j else 0) ∧
      Audit.A3816s68.symm4 (Audit.A3816s68.tensorOf A) ∧
      (Audit.A3816s68.nonnegDef4 (Audit.A3816s68.tensorOf A) ↔
        ∀ x : Fin n → ℝ,
          0 ≤ ∑ i, ∑ j, A i j * (x i) ^ 2 * (x j) ^ 2)
    refine ⟨?_, ?_, ?_⟩
    · intro i j k l
      rfl
    · unfold Audit.A3816s68.symm4
      intro i j k l
      refine ⟨e1 i j k l, e2 i j k l, e3 i j k l, ?_, ?_, ?_, ?_, ?_⟩
      · exact (e2 i j k l).trans ((e1 i k j l).trans (e2 k i j l))
      · exact (e3 i j k l).trans ((e2 i j l k).trans (e3 i l j k))
      · exact (e3 i j k l).trans ((e2 i j l k).trans ((e3 i l j k).trans
          ((e1 i l k j).trans ((e2 l i k j).trans (e3 l k i j)))))
      · exact (e2 i j k l).trans (e1 i k j l)
      · exact (e1 i j k l).trans ((e2 j i k l).trans (e3 j k i l))
    · unfold Audit.A3816s68.nonnegDef4
      constructor
      · intro hh x
        rw [← hsum x]
        exact hh x
      · intro hh x
        rw [hsum x]
        exact hh x
  · intro h n A hA
    have hh := h n A hA
    obtain ⟨_hdef, hsym, _hnn⟩ := hh
    unfold Audit.A3816s68.symm4 at hsym
    refine ⟨?_, ?_, ?_⟩
    · intro i j k l
      show Audit.A3816s68.tensorOf A i j k l =
        Audit.A3816s68.tensorOf A j i k l
      exact (hsym i j k l).1
    · intro i j k l
      show Audit.A3816s68.tensorOf A i j k l =
        Audit.A3816s68.tensorOf A i k j l
      exact (hsym i j k l).2.1
    · intro i j k l
      show Audit.A3816s68.tensorOf A i j k l =
        Audit.A3816s68.tensorOf A i j l k
      exact (hsym i j k l).2.2.1

end Sub.S3816s68
