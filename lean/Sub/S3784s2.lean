import Audit.A3784
import Audit.A3784s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3784s2

theorem code_iff {F : Type} [Field F] {n : ℕ} (k t h : ℕ) (α v z : Fin n → F) (η : F) :
    z ∈ Audit.A3784.tgrsCode k α v t h η ↔ z ∈ Audit.A3784s2.evaluatedCode k t h α v η := by
  unfold Audit.A3784.tgrsCode Audit.A3784s2.evaluatedCode
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun j => (congrFun ha j).symm⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,funext fun j => (ha j).symm⟩

theorem self_dual_iff {F : Type} [Field F] {n : ℕ} (k t h : ℕ) (α v : Fin n → F) (η : F) :
    let C := Audit.A3784.tgrsCode k α v t h η
    C = Audit.A3784.dualCode C ↔ Audit.A3784s2.selfDual (Audit.A3784s2.evaluatedCode k t h α v η) := by
  intro C
  constructor
  · intro hC
    unfold Audit.A3784s2.selfDual
    intro z
    constructor
    · intro hz w hw
      have hzC : z ∈ C := (code_iff k t h α v z η).mpr hz
      have hzD : z ∈ Audit.A3784.dualCode C := hC ▸ hzC
      exact hzD w ((code_iff k t h α v w η).mpr hw)
    · intro hz
      have hzD : z ∈ Audit.A3784.dualCode C := fun w hw => hz w ((code_iff k t h α v w η).mp hw)
      rw [← hC] at hzD
      exact (code_iff k t h α v z η).mp hzD
  · intro hs
    apply Submodule.ext
    intro z
    constructor
    · intro hz w hw
      exact (hs z).mp ((code_iff k t h α v z η).mp hz) w ((code_iff k t h α v w η).mp hw)
    · intro hz
      exact (code_iff k t h α v z η).mpr ((hs z).mpr fun w hw => hz w ((code_iff k t h α v w η).mpr hw))

theorem weights_iff {F : Type} [Field F] {n : ℕ} (α v : Fin (n-1) → F) :
    (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ hi : i-1 < n-1, v ⟨i-1,hi⟩ ^ 2 = (α ⟨i-1,hi⟩)⁻¹) ↔
      ∀ i, v i ^ 2 = (α i)⁻¹ := by
  constructor
  · intro h i
    have hi : i.val < n := lt_of_lt_of_le i.isLt (Nat.sub_le n 1)
    have hr : i.val+1-1 < n-1 := by rw [Nat.add_sub_cancel]; exact i.isLt
    have he := h (i.val+1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_of_lt hi) hr
    have hv : (⟨i.val+1-1,hr⟩ : Fin (n-1)) = i := Fin.ext (Nat.add_sub_cancel _ _)
    rw [hv] at he
    exact he
  · intro h i hi hn hr
    exact h ⟨i-1,hr⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3784.claim_2 ↔ Audit.A3784s2.claim_1 := by
  unfold Audit.A3784.claim_2 Audit.A3784s2.claim_1
  constructor
  · intro H p t s m hp hpo ht hs hm hsm F _ _ hF K hK β hβ hβK α hα hr v hv
    exact (self_dual_iff _ 1 _ α v (-2*β⁻¹)).mp
      (H p t s m hp hpo ht hs hm hsm F hF K hK β hβ hβK (-2*β⁻¹) rfl α hα hr v
        ((weights_iff α v).mpr hv))
  · intro H p t s m hp hpo ht hs hm hsm F _ _ hF K hK β hβ hβK η hη α hα hr v hv
    subst η
    exact (self_dual_iff _ 1 _ α v (-2*β⁻¹)).mpr
      (H p t s m hp hpo ht hs hm hsm F hF K hK β hβ hβK α hα hr v
        ((weights_iff α v).mp hv))

end Sub.S3784s2
