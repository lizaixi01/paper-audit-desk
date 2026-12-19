import Mathlib
import Audit.A3759
import Audit.A3759s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3759s41

open Finset
open scoped Classical

private theorem outside_agrees {F J : Type} [Field F] [Fintype J] [DecidableEq J]
    (L : Submodule F (J → F)) (S : Finset J) :
    Audit.A3759.printCore L S ↔ Audit.A3759s41.hasOutsideSupport L S := by
  constructor
  · intro h v hv
    obtain ⟨j,hj⟩ := not_forall.mp (h v hv)
    rw [not_imp] at hj
    exact ⟨j,hj.2,(Finset.mem_filter.mp hj.1).2⟩
  · intro h v hv hsupport
    obtain ⟨j,hj,hv⟩ := h v hv
    exact hj (hsupport (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hv⟩))

private theorem evaluates_agrees {F J : Type} [Field F] [Fintype J] [DecidableEq J] {m : ℕ}
    (G : J → Fin m → F) (L : Submodule F (J → F)) :
    Set.range (Audit.A3759.enc G) = (Audit.A3759.orth L : Set _) ↔ Audit.A3759s41.evaluatesDual G L := by
  constructor
  · intro h y
    constructor
    · intro hy
      change y ∈ (Audit.A3759.orth L : Set _) at hy
      rw [← h] at hy
      obtain ⟨x,hx⟩ := hy
      exact ⟨x,congrFun hx⟩
    · intro ⟨x,hx⟩
      change y ∈ (Audit.A3759.orth L : Set _)
      rw [← h]
      exact ⟨x,funext hx⟩
  · intro h
    ext y
    exact ⟨fun ⟨x,hx⟩ => (h y).mpr ⟨x,congrFun hx⟩,fun hy => by
      obtain ⟨x,hx⟩ := (h y).mp hy
      exact ⟨x,funext hx⟩⟩

private theorem rank_agrees {F J : Type} [Field F] {m : ℕ}
    (G : J → Fin m → F) (S : Finset J) :
    Audit.A3759.rk G S = Audit.A3759s41.rankOn G S := by
  have himg : G '' (↑S : Set J) = Set.range (fun i : S => G i.val) := by
    ext y
    exact ⟨fun ⟨x,hx,hy⟩ => ⟨⟨x,hx⟩,hy⟩,fun ⟨x,hy⟩ => ⟨x.val,x.property,hy⟩⟩
  unfold Audit.A3759.rk Audit.A3759.space Audit.A3759s41.rankOn
  rw [himg]

private theorem extension_agrees {F J : Type} [Field F] {m : ℕ}
    (G : J → Fin m → F) (S : Finset J) :
    (∃ T : Finset J, S ⊆ T ∧ T.card = m ∧ Audit.A3759.rk G T = m) ↔
      ∃ T : Finset J, S ⊆ T ∧ Audit.A3759s41.rankOn G T = m ∧ T.card = m := by
  constructor
  · intro ⟨T,hST,hsize,hrank⟩
    rw [rank_agrees] at hrank
    exact ⟨T,hST,hrank,hsize⟩
  · intro ⟨T,hST,hrank,hsize⟩
    rw [← rank_agrees] at hrank
    exact ⟨T,hST,hsize,hrank⟩

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3759.claim_41 ↔ Audit.A3759s41.claim_1 := by
  unfold Audit.A3759.claim_41 Audit.A3759s41.claim_1
  constructor
  · intro first F _ _ J _ _ m k G L S hs he hr
    rw [← rank_agrees] at hr
    obtain ⟨hi,hext⟩ := first F J L m G ((evaluates_agrees G L).mpr he) hr k S hs
    exact ⟨(outside_agrees L S).symm.trans (hext.trans (extension_agrees G S)),
      (outside_agrees L S).symm.trans hi⟩
  · intro second F _ _ J _ _ L m G he hr k S hs
    rw [rank_agrees] at hr
    obtain ⟨hext,hi⟩ := second F J m k G L S hs ((evaluates_agrees G L).mp he) hr
    exact ⟨(outside_agrees L S).trans hi,
      (outside_agrees L S).trans (hext.trans (extension_agrees G S).symm)⟩

end Sub.S3759s41
