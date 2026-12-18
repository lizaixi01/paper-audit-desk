import Audit.A4346
import Audit.A4346s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6608

open Audit.A4346

theorem solution : Audit.A4346.claim_8 ↔ Audit.A4346s8.claim_1 := by
  have bridge : ∀ (n : ℕ) (G : Fam n), SimplyRooted Gᶜ ↔
      (∀ A : Cube n, A ∉ G → ∃ i ∈ A, ∀ B : Cube n, i ∈ B → B ⊆ A → B ∉ G) := by
    intro n G
    simp only [SimplyRooted, RootedIn, Finset.mem_compl]
    exact ⟨fun h A ha => by
      obtain ⟨i,hi,hr⟩ := h A ha
      exact ⟨i,hi,fun B hb hs => hr B hs hb⟩, fun h A ha => by
      obtain ⟨i,hi,hr⟩ := h A ha
      exact ⟨i,hi,fun B hs hb => hr B hb hs⟩⟩
  constructor
  · intro h n G
    refine Iff.trans ?_ (bridge n G)
    cases n with
    | succ n => exact h _ (Nat.succ_pos n) G
    | zero =>
      let H : Fam 1 := Finset.univ.filter fun A => 0 ∈ A ∨ (∅ : Cube 0) ∈ G
      have empty : ∀ A : Cube 0, A = ∅ := fun A => by ext i; exact Fin.elim0 i
      have liftUC : UC G ↔ UC H := by
        constructor
        · intro _ A ha B _
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
          exact ha.imp_left Or.inl
        · intro _ A ha B _
          rwa [empty A, empty B, Finset.union_idempotent, ← empty A]
      have liftRoot : SimplyRooted Gᶜ ↔ SimplyRooted Hᶜ := by
        constructor
        · intro hg A ha
          have ha' := Finset.mem_compl.mp ha
          have h0 : (∅ : Cube 0) ∉ G := fun e => ha' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr e⟩)
          obtain ⟨i,_⟩ := hg ∅ (Finset.mem_compl.mpr h0)
          exact Fin.elim0 i
        · intro hh A ha
          rw [empty A] at ha ⊢
          have h0 : (∅ : Cube 1) ∈ Hᶜ := by
            simpa [H] using ha
          obtain ⟨i,hi,_⟩ := hh ∅ h0
          exact (Finset.notMem_empty i hi).elim
      exact liftUC.trans ((h 1 le_rfl H).trans liftRoot.symm)
  · intro h n _ G
    exact (h n G).trans (bridge n G).symm

end Sub.S6608
