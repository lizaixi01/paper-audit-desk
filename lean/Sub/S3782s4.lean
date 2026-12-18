import Audit.A3782
import Audit.A3782s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3782s4

theorem membership_iff {F : Type} [Field F] {n : ℕ} (k t h : ℕ)
    (α v c : Fin n → F) (η : F) :
    c ∈ Audit.A3782.tgrsCode k α v t h η ↔ c ∈ Audit.A3782s4.codeWords k t h α v η := by
  unfold Audit.A3782.tgrsCode Audit.A3782s4.codeWords
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun j => (congrFun ha j).symm⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,funext fun j => (ha j).symm⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3782.claim_4 ↔ Audit.A3782s4.claim_1 := by
  unfold Audit.A3782.claim_4 Audit.A3782s4.claim_1
  constructor
  · intro H F _ _ n k t h ht hk hh hkt hkq α v hα hv η hη c
    have he := H F n k t h ht hk hh hkt hkq α v hα hv η hη c
    constructor
    · intro hc i
      exact congrFun (he.mp ((membership_iff k t h α v c η).mpr hc)) i
    · intro hc
      exact (membership_iff k t h α v c η).mp (he.mpr (funext hc))
  · intro H F _ _ n k t h ht hk hh hkt hkq α v hα hv η hη c
    have he := H F n k t h ht hk hh hkt hkq α v hα hv η hη c
    constructor
    · intro hc
      exact funext (he.mp ((membership_iff k t h α v c η).mp hc))
    · intro hc
      exact (membership_iff k t h α v c η).mpr (he.mpr (fun i => congrFun hc i))

end Sub.S3782s4
