import Audit.A3262
import Audit.A3262s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3262s10

open Audit.A3262 Audit.A3262s10

private def newQuiver (Q : QuiverData) : QuiverInfo := ⟨Q.V,Q.A,Q.s,Q.e⟩
private def oldQuiver (Q : QuiverInfo) : QuiverData := ⟨Q.V,Q.A,Q.src,Q.dst⟩

private theorem walk_iff (Q : QuiverData) (x y : Q.V) (p : List (Q.A × Bool)) :
    IsWalk Q x y p ↔ Audit.A3262s10.walk (newQuiver Q) x y p := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    change (stepStart Q a=x ∧ IsWalk Q (stepEnd Q a) y p) ↔
      (stepStart Q a=x ∧ Audit.A3262s10.walk (newQuiver Q) (stepEnd Q a) y p)
    rw [ih]

private theorem path_iff (Q : QuiverData) (x y : Q.V) (p : List Q.A) :
    IsDPath Q x y p ↔ directedPath (newQuiver Q) x y p := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    change (Q.s a=x ∧ IsDPath Q (Q.e a) y p) ↔
      (Q.s a=x ∧ directedPath (newQuiver Q) (Q.e a) y p)
    rw [ih]

private theorem compatible_iff (Q : QuiverData) (C D : Set Q.A) :
    Compatible Q C D ↔ compatible (newQuiver Q) C D := by
  constructor
  · intro h x p hp
    exact h x p ((walk_iff Q x x p).mpr hp)
  · intro h x p hp
    exact h x p ((walk_iff Q x x p).mp hp)

private theorem enough_iff (Q : QuiverData) (C : Set Q.A) :
    HasEnoughCompatibles Q C ↔ enough (newQuiver Q) C := by
  constructor
  · intro h a
    obtain ⟨D,hd,ha⟩ := h a
    exact ⟨D,(compatible_iff Q D C).mp hd,ha⟩
  · intro h a
    obtain ⟨D,hd,ha⟩ := h a
    exact ⟨D,(compatible_iff Q D C).mpr hd,ha⟩

private theorem cyclic_iff (Q : QuiverData) (C : Set Q.A) :
    SufficientlyCyclic Q C ↔ sufficientlyCyclic (newQuiver Q) C := by
  constructor
  · intro h a
    obtain ⟨x,p,hl,hp,ha,hg⟩ := h a
    exact ⟨x,p,hl,(path_iff Q x x p).mp hp,ha,hg⟩
  · intro h a
    obtain ⟨x,p,hl,hp,ha,hg⟩ := h a
    exact ⟨x,p,hl,(path_iff Q x x p).mpr hp,ha,hg⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3262.claim_10 ↔ Audit.A3262s10.claim_1 := by
  unfold Audit.A3262.claim_10 Audit.A3262s10.claim_1
  constructor
  · intro h Q C hc he
    let P := oldQuiver Q
    obtain ⟨hcut,hslice⟩ := h P C ((enough_iff P C).mpr he) ((cyclic_iff P C).mpr hc)
    exact ⟨hslice,fun D E hD hE =>
      hcut D E ((compatible_iff P D C).mpr hD) ((compatible_iff P E C).mpr hE)⟩
  · intro h Q C he hc
    let P := newQuiver Q
    obtain ⟨hslice,hcut⟩ := h P C ((cyclic_iff Q C).mp hc) ((enough_iff Q C).mp he)
    exact ⟨(fun D E hD hE =>
      hcut D E ((compatible_iff Q D C).mp hD) ((compatible_iff Q E C).mp hE)),hslice⟩

end Sub.S3262s10
