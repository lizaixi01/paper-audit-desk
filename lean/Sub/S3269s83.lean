import Mathlib
import Audit.A3269
import Audit.A3269s83

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3269s83

open Finset Polynomial

private theorem decode_agrees {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (w : D → F) : Audit.A3269s83.interpolated D w = Audit.A3269.polyRS D w := by
  unfold Audit.A3269s83.interpolated Audit.A3269.polyRS
  rfl

private theorem count_agrees {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (w : D → F) (p : F[X]) :
    Audit.A3269s83.disagreements D w p = Audit.A3269.hamRS D w (Audit.A3269.evalRS D p) := by
  classical
  let e : D ↪ F := ⟨Subtype.val,Subtype.val_injective⟩
  have he : ((univ : Finset D).filter (fun x : D => w x ≠ p.eval x.val)).map e =
      D.filter (fun x => Audit.A3269.extRS D w x ≠ Audit.A3269.extRS D (Audit.A3269.evalRS D p) x) := by
    ext x
    rw [mem_map,mem_filter]
    constructor
    · intro ⟨a,ha,heq⟩
      subst x
      change a.val ∈ D ∧ _
      refine ⟨a.property,?_⟩
      unfold Audit.A3269.extRS
      change (if h : a.val ∈ D then w ⟨a.val,h⟩ else 0) ≠
        (if h : a.val ∈ D then Audit.A3269.evalRS D p ⟨a.val,h⟩ else 0)
      rw [dite_eq_left a.property,dite_eq_left a.property]
      exact (mem_filter.mp ha).2
    · intro ⟨hx,hne⟩
      refine ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      unfold Audit.A3269.extRS at hne
      rw [dite_eq_left hx,dite_eq_left hx] at hne
      exact hne
  unfold Audit.A3269s83.disagreements Audit.A3269.hamRS
  rw [← he,card_map]

set_option maxHeartbeats 100000 in
private theorem radius_agrees {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (w : D → F) :
    Audit.A3269.deepRS D k w ↔ Audit.A3269s83.atRadius D k w := by
  unfold Audit.A3269.deepRS Audit.A3269.distRS Audit.A3269s83.atRadius
  let S : Set ℕ := {m | ∃ u : D → F, Audit.A3269.inRS D k u ∧ Audit.A3269.hamRS D w u = m}
  have hz : (0 : F[X]).degree < (k : WithBot ℕ) := by
    rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe k
  have hS : S.Nonempty := ⟨_, Audit.A3269.evalRS D 0, ⟨0,hz,rfl⟩, rfl⟩
  change sInf S = D.card-k ↔ _
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      rw [count_agrees,← h]
      exact Nat.sInf_le (show Audit.A3269.hamRS D w (Audit.A3269.evalRS D p) ∈ S from
        ⟨Audit.A3269.evalRS D p,⟨p,hp,rfl⟩,rfl⟩)
    · have hm : D.card-k ∈ S := h ▸ Nat.sInf_mem hS
      obtain ⟨_,⟨p,hp,rfl⟩,hcount⟩ := hm
      exact ⟨p,hp,(count_agrees D w p).trans hcount⟩
  · intro ⟨hl,p,hp,hd⟩
    apply le_antisymm
    · apply Nat.sInf_le
      exact ⟨Audit.A3269.evalRS D p,⟨p,hp,rfl⟩,(count_agrees D w p).symm.trans hd⟩
    · apply le_csInf hS
      intro m hm
      obtain ⟨_,⟨q,hq,rfl⟩,hcount⟩ := hm
      exact (hl q hq).trans_eq ((count_agrees D w q).trans hcount)

private theorem core_agrees {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    Audit.A3269.cmRS F k ↔ Audit.A3269s83.holeSpec (Audit.A3269s83.punctured (F := F)) k := by
  unfold Audit.A3269.cmRS Audit.A3269s83.holeSpec Audit.A3269s83.punctured
  rw [Finset.filter_ne']
  change (∀ w : (↥(Audit.A3269.nzS F) → F), Audit.A3269.deepRS (Audit.A3269.nzS F) k w ↔
      (Audit.A3269.polyRS (Audit.A3269.nzS F) w).degree = (k : WithBot ℕ)) ↔
    (∀ w : (↥(Audit.A3269.nzS F) → F), Audit.A3269s83.atRadius (Audit.A3269.nzS F) k w ↔
      (Audit.A3269s83.interpolated (Audit.A3269.nzS F) w).degree = (k : WithBot ℕ))
  constructor
  · intro h w
    rw [decode_agrees,← radius_agrees]
    exact h w
  · intro h w
    rw [radius_agrees,← decode_agrees]
    exact h w

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3269.claim_83 ↔ Audit.A3269s83.claim_1 := by
  unfold Audit.A3269.claim_83 Audit.A3269s83.claim_1
  constructor
  · intro first F _ _ _ p _ hp k hk hlt
    exact (core_agrees k).mp (first F p hp k hk hlt)
  · intro second F _ _ _ p _ hp k hk hlt
    exact (core_agrees k).mpr (second F p hp k hk hlt)

end Sub.S3269s83
