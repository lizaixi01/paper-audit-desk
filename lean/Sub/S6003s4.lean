import Mathlib
import Audit.A6003
import Audit.A6003s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6003s4

private theorem sameBrace {B : Type} [AddCommGroup B] (dot : B → B → B) :
    Audit.A6003.isBraceMul dot ↔ Audit.A6003s4.leftBraceProduct dot := by
  constructor
  · intro h
    exact ⟨h.2.2.2.2, h.2.1, h.1, h.2.2.1, h.2.2.2.1⟩
  · intro h
    exact ⟨h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2, h.1⟩

private theorem samePower {B : Type} [Zero B] (dot : B → B → B) (x : B) (n : ℕ) :
    Audit.A6003s4.dotPower dot x n = Audit.A6003.mulPowB dot x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change dot x (Audit.A6003s4.dotPower dot x n) = dot x (Audit.A6003.mulPowB dot x n)
    rw [ih]

private theorem orderAsLeast {B : Type} [Zero B] (dot : B → B → B) (x : B)
    (p : ℕ) (hp : 0 < p) :
    Audit.A6003.mulOrderB dot x = p ↔
      IsLeast {n : ℕ | 0 < n ∧ Audit.A6003s4.dotPower dot x n = 0} p := by
  let P (n : ℕ) : Prop := 0 < n ∧ Audit.A6003.mulPowB dot x n = 0
  have hpowers : {n : ℕ | 0 < n ∧ Audit.A6003s4.dotPower dot x n = 0} = {n | P n} := by
    ext n
    change (0 < n ∧ Audit.A6003s4.dotPower dot x n = 0) ↔ P n
    rw [samePower]
  rw [hpowers]
  let decP (n : ℕ) : Decidable (P n) := Classical.propDecidable _
  have computes (he : ∃ n, P n) : Audit.A6003.mulOrderB dot x = @Nat.find P decP he := by
    unfold Audit.A6003.mulOrderB
    rw [dite_eq_left he]
  constructor
  · intro h
    have he : ∃ n, P n := by
      by_contra hn
      unfold Audit.A6003.mulOrderB at h
      rw [dite_eq_right hn] at h
      exact (Nat.ne_of_gt hp) h.symm
    rw [← (computes he).symm.trans h]
    exact ⟨@Nat.find_spec P decP he, fun n hn => @Nat.find_min' P decP he n hn⟩
  · intro h
    have he : ∃ n, P n := ⟨p, h.1⟩
    rw [computes he]
    exact le_antisymm (@Nat.find_min' P decP he p h.1) (h.2 (@Nat.find_spec P decP he))

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A6003.claim_4 ↔ Audit.A6003s4.claim_1 := by
  constructor
  · intro h p m pp pm B _ _ dot he hb x
    obtain ⟨hm, ha⟩ := h p pp B dot ((sameBrace dot).mpr hb) m he pm x
    exact ⟨(orderAsLeast dot x p pp.pos).mp hm, ha⟩
  · intro h p pp B _ _ dot hb m he pm x
    obtain ⟨hm, ha⟩ := h p m pp pm B dot he ((sameBrace dot).mp hb) x
    exact ⟨(orderAsLeast dot x p pp.pos).mpr hm, ha⟩

end Sub.S6003s4
