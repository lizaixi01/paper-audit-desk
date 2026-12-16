import Mathlib
import Audit.A3806
import Audit.A3806s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3806s26

theorem solution : Audit.A3806.claim_26 ↔ Audit.A3806s26.claim_1 := by
  constructor
  · intro hA k h q Γ cvec J μ I hμ hI
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hg : Audit.A3806.graphGP (K := ZMod 2) (ι := Fin h) (k := k) (fun _ _ => (0 : ZMod 2)) := by
      intro I J hperf
      obtain ⟨⟨f, _, hf⟩, hcard⟩ := hperf
      have hI : ∀ x : Fin k, x ∉ I := by
        intro x hx
        have hx0 := (hf ⟨x, hx⟩).2
        simp at hx0
      have hI0 : I.card = 0 := by
        rw [Finset.card_eq_zero]
        ext x
        simp [hI x]
      have hJ0 : J.card = 0 := by omega
      have hJ : ∀ y : Fin h, y ∉ J := by
        have hJeq : J = ∅ := Finset.card_eq_zero.mp hJ0
        intro y hy
        rw [hJeq] at hy
        simp at hy
      constructor
      · intro a b hab
        funext j
        exact absurd j.2 (hJ j.1)
      · intro b
        refine ⟨0, ?_⟩
        funext i
        exact absurd i.2 (hI i.1)
    have he : Audit.A3806.eliminated (K := ZMod 2) (ι := Fin h) (k := k) (fun _ _ => (0 : ZMod 2)) ∅ ∅ := by
      refine ⟨0, ?_, ?_⟩
      · ext x
        simp [Audit.A3806.nz]
      · ext x
        simp [Audit.A3806.unionN, Audit.A3806.nz, Audit.A3806.combine]
    have hcontra := hA (ZMod 2) (Fin h) k (fun _ _ => (0 : ZMod 2)) hg ∅ ∅ he
    simp only [Finset.card_empty] at hcontra
    omega
  · intro hB K _ _ ι _ _ k C hGP I J helim
    have hcontra := hB k (Fintype.card ι) 2 (fun _ => (∅ : Finset (Fin k))) (fun _ _ => (0 : ZMod 2)) ∅ 0 ∅ (by simp) (by ext x; simp [Audit.A3806s26.suppVec])
    simp only [Finset.card_empty] at hcontra
    omega

end Sub.S3806s26
