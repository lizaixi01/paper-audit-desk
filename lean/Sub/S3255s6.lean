import Mathlib
import Audit.A3255
import Audit.A3255s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3255s6

set_option maxHeartbeats 100000 in
theorem deg_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) :
    Audit.A3255.degIn G v S = Audit.A3255s6.degIn G v S := by
  unfold Audit.A3255.degIn Audit.A3255s6.degIn
  apply congrArg Finset.card
  ext u
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_comm]

set_option maxHeartbeats 100000 in
theorem deg_univ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Audit.A3255s6.degIn G v Finset.univ = G.degree v := by
  rw [← deg_eq]
  unfold Audit.A3255.degIn SimpleGraph.degree
  rw [G.neighborFinset_eq_filter]

set_option maxHeartbeats 100000 in
theorem cross_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A B U : Finset V) :
    Audit.A3255.crossEdges G (A \ U) (B \ U) = Audit.A3255s6.crossCard G A B U := by
  unfold Audit.A3255.crossEdges Audit.A3255s6.crossCard
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3255.claim_6 ↔ Audit.A3255s6.claim_1 := by
  unfold Audit.A3255.claim_6 Audit.A3255s6.claim_1
  constructor
  · intro h V _ _ n D G A B hn hD hreg hab hcov hA hB ha hb U hU
    classical
    have hreg' : G.IsRegularOfDegree D := fun v => (deg_univ G v).symm.trans (hreg v)
    have hA' := (Rat.cast_le (K := ℝ)).mpr hA
    have hB' := (Rat.cast_le (K := ℝ)).mpr hB
    push_cast at hA' hB'
    have ha' : ∀ v ∈ A, (Audit.A3255.degIn G v B : ℝ) ≤ (D : ℝ)/2 := by
      intro v hv
      rw [deg_eq]
      have hh := (Rat.cast_le (K := ℝ)).mpr (ha v hv)
      push_cast at hh
      exact hh
    have hb' : ∀ v ∈ B, (Audit.A3255.degIn G v A : ℝ) ≤ (D : ℝ)/2 := by
      intro v hv
      rw [deg_eq]
      have hh := (Rat.cast_le (K := ℝ)).mpr (hb v hv)
      push_cast at hh
      exact hh
    obtain ⟨ht,hs⟩ := h V G D hreg' (hn.symm ▸ hD) A B hab hcov hA' hB' ha' hb' U hU
    rw [cross_eq,hn] at ht hs
    constructor
    · intro hh
      have hhR := (Rat.cast_le (K := ℝ)).mpr hh
      push_cast at hhR
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact ht hhR
    · intro hh
      have hhR := congrArg (fun x : ℚ => (x : ℝ)) hh
      push_cast at hhR
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact hs hhR
  · intro h V _ _ G _ D hreg hD A B hab hcov hA hB ha hb U hU
    have hreg' : ∀ v, Audit.A3255s6.degIn G v Finset.univ = D := fun v => (deg_univ G v).trans (hreg v)
    have hA' : (D : ℚ)/2 ≤ (A.card : ℚ) := by
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact hA
    have hB' : (D : ℚ)/2 ≤ (B.card : ℚ) := by
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact hB
    have ha' : ∀ v ∈ A, (Audit.A3255s6.degIn G v B : ℚ) ≤ (D : ℚ)/2 := by
      intro v hv
      rw [← deg_eq]
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact ha v hv
    have hb' : ∀ v ∈ B, (Audit.A3255s6.degIn G v A : ℚ) ≤ (D : ℚ)/2 := by
      intro v hv
      rw [← deg_eq]
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact hb v hv
    obtain ⟨ht,hs⟩ := h V (Fintype.card V) D G A B rfl hD hreg' hab hcov hA' hB' ha' hb' U hU
    rw [cross_eq]
    constructor
    · intro hh
      have hhQ : (Fintype.card V : ℚ)/2 ≤ (D : ℚ) := by
        apply (Rat.cast_le (K := ℝ)).mp
        push_cast
        exact hh
      have hresult := (Rat.cast_le (K := ℝ)).mpr (ht hhQ)
      push_cast at hresult
      exact hresult
    · intro hh
      have hhQ : (D : ℚ) = ((Fintype.card V : ℚ)-1)/2 := by
        apply Rat.cast_injective (α := ℝ)
        push_cast
        exact hh
      have hresult := (Rat.cast_le (K := ℝ)).mpr (hs hhQ)
      push_cast at hresult
      exact hresult

end Sub.S3255s6
