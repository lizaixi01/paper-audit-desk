import Mathlib
import Audit.A2947
import Audit.A2947s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s9

open Audit.A2947 Audit.A2947s9

private theorem ciBridge {n : ℕ} (π : Equiv.Perm (Fin n)) (y : Fin n) :
    ci π y = ciVal π y := by
  unfold ci ciVal IplusSet
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Iplus, isInIPlus]
  exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm

private theorem caBridge {n : ℕ} (π : Equiv.Perm (Fin n)) (y : Fin n) :
    ca π y = caVal π y := by
  unfold ca caVal AplusSet
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Aplus, isInAPlus]
  exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm

private theorem ici {n : ℕ} (M : Finset (Fin n)) (π σ : Equiv.Perm (Fin n)) :
    ciOn M π = ciOn M σ ↔ (∀ y, y ∉ M → ciVal π y = ciVal σ y) := by
  simp only [funext_iff, ciOn, ciBridge, Subtype.forall]

private theorem ica {n : ℕ} (M : Finset (Fin n)) (π σ : Equiv.Perm (Fin n)) :
    caOn M π = caOn M σ ↔ (∀ y, y ∉ M → caVal π y = caVal σ y) := by
  simp only [funext_iff, caOn, caBridge, Subtype.forall]

private theorem rep {n : ℕ} (M I : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    inSymMI M I π ↔ inSnMI M I π := by
  change rlmPos π = I ∧ rlmVal π = M ↔ rlmVal π = M ∧ rlmPos π = I
  exact and_comm

theorem solution : Audit.A2947.claim_9 ↔ Audit.A2947s9.claim_1 := by
  constructor
  · intro h m M I hcard hM hI π σ hπ hσ
    rw [ici, ica]
    exact h (m+1) (Nat.succ_pos _) M I hcard hM hI π σ ((rep M I π).mp hπ) ((rep M I σ).mp hσ)
  · intro h n hn M I hcard hM hI π σ hπ hσ
    cases n with
    | zero => omega
    | succ m =>
      have z := h m M I hcard hM hI π σ ((rep M I π).mpr hπ) ((rep M I σ).mpr hσ)
      rwa [ici, ica] at z

end Sub.S2947s9
