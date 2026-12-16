import Audit.A5111
import Audit.A5111s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5196

open Audit.A5111

theorem bidual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ontoBidual E ↔ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  constructor
  · intro h L
    obtain ⟨x,u⟩ := h L
    exact ⟨x,ContinuousLinearMap.ext fun g => (u g).symm⟩
  intro h L
  obtain ⟨x,u⟩ := h L
  exact ⟨x,fun g => (congrArg (fun Z : StrongDual ℝ (StrongDual ℝ E) => Z g) u).symm⟩

theorem bounded_sums {n : ℕ} {E : Fin n → Type} [∀ i, NormedAddCommGroup (E i)]
    (X : Set (∀ i, E i)) (p : (∀ i, E i) → Prop) :
    Bornology.IsBounded {q | q ∈ X ∧ p q} ↔
      ∃ R : ℝ, ∀ q ∈ X, p q → Real.sqrt (∑ i, ‖q i‖ ^ 2) ≤ R := by
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C,h⟩
    refine ⟨Real.sqrt (∑ _i : Fin n, C ^ 2),fun q hq k =>
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm q i).trans (h q ⟨hq,k⟩)) 2
  rintro ⟨C,h⟩
  refine ⟨max C 0,fun q hq => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i => ?_⟩
  have b : ‖q i‖ ^ 2 ≤ ∑ j, ‖q j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖q j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have a := Real.sqrt_le_sqrt b
  rw [Real.sqrt_sq (norm_nonneg _)] at a
  exact (a.trans (h q hq.1 hq.2)).trans (le_max_left _ _)

theorem eqProfile {n : ℕ} {E : Fin n → Type} (K : ∀ i, Set (E i)) :
    {q : (∀ i, E i) | ∀ i, q i ∈ K i} = Set.pi Set.univ K :=
  Set.ext fun _ => Set.mem_univ_pi.symm

theorem solution : Audit.A5111.claim_3 ↔ Audit.A5111s3.claim_1 := by
  constructor
  · intro h n hn E _ _ _ b K f k
    have e := h n hn E (fun i => (bidual _).mpr (b i)) K k f
    dsimp only at e ⊢
    rw [eqProfile K] at e
    intro u v w
    obtain ⟨a,r,s⟩ := w
    apply e u v
    refine ⟨a,r,?_⟩
    exact (bounded_sums (Set.pi Set.univ K)
      (fun q => (∑ i, (f i q - f i (Function.update q i (a i)))) ≤ 0)).mpr s
  intro h n hn E _ _ _ b K k f
  have e := h n hn E (fun i => (bidual _).mp (b i)) K f k
  dsimp only at e ⊢
  rw [eqProfile K]
  intro u v w
  obtain ⟨a,r,s⟩ := w
  apply e u v
  refine ⟨a,r,?_⟩
  exact (bounded_sums (Set.pi Set.univ K)
    (fun q => (∑ i, (f i q - f i (Function.update q i (a i)))) ≤ 0)).mp s

end Sub.S5196
