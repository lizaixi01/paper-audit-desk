import Mathlib
import Audit.A2878
import Audit.A2878s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2878s13

open Audit.A2878 SimpleGraph
open scoped Classical
universe u v
variable {V W : Type*}

private theorem mapCount (e : W ≃ V) (S : Set (Sym2 V)) :
    (Sym2.map e ⁻¹' S).ncard = S.ncard := by
  apply Set.ncard_preimage_of_injective_subset_range (Sym2.map.injective e.injective)
  intro z _
  refine ⟨Sym2.map e.symm z,?_⟩
  induction z using Sym2.inductionOn with
  | _ x y => simp [Sym2.map_mk]

private theorem cEq (e : W ≃ V) (G : SimpleGraph V) :
    ecount (G.comap e) = ecount G := by
  unfold ecount
  rw [edgeSet_comap]
  exact mapCount e _

private theorem dEq (e : W ≃ V) (G H : SimpleGraph V) :
    editCard (G.comap e) (H.comap e) = editCard G H := by
  unfold editCard
  rw [edgeSet_comap,edgeSet_comap]
  exact mapCount e ((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet))

private theorem transport : Audit.A2878.claim_13.{u} → Audit.A2878.claim_13.{v} := by
  intro h X _ _ G H K
  let e : ULift.{u} (Fin (Fintype.card X)) ≃ X := Equiv.ulift.trans (Fintype.equivFin X).symm
  have t := h (G.comap e) (H.comap e) (K.comap e)
  simp only [dEq,cEq] at t
  exact ⟨t.1,fun a => t.2 (fun i j => a (e i) (e j))⟩

private theorem flip (G H : SimpleGraph V) :
    editCard Gᶜ Hᶜ = editCard G H := by
  unfold editCard
  congr 1
  ext z
  induction z using Sym2.inductionOn with
  | _ i j =>
    simp only [Set.mem_union,Set.mem_diff,mem_edgeSet,compl_adj]
    by_cases h : i = j
    · subst j
      simp
    · tauto

private theorem restricted (h : Audit.A2878s13.claim_1)
    {X : Type} [Fintype X] [DecidableEq X] (G H K : SimpleGraph X) (le : H ≤ G) :
    editCard K G ≤ editCard K H + editCard H G ∧
    editCard H G + ecount H = ecount G := by
  cases isEmpty_or_nonempty X with
  | inl emp =>
    have zero : ∀ A : SimpleGraph X, A.edgeSet = ∅ := by
      intro A
      ext z
      induction z using Sym2.inductionOn with
      | _ x y => exact isEmptyElim x
    simp [editCard,ecount,zero]
  | inr ne =>
    let a := (ecount G : ℝ) + (editCard K H : ℝ) + 1
    let b := (Fintype.card X : ℝ) ^ 2
    have bp : 0 < b := by
      have nx := Fintype.card_pos_iff.mpr ne
      unfold b
      positivity
    have ap : 0 < a := by unfold a; positivity
    have t : a / b * (Fintype.card X : ℝ)^2 = a := div_mul_cancel₀ a bp.ne'
    have m : (ecount G : ℝ) - a / b * (Fintype.card X : ℝ)^2 < (ecount H : ℝ) := by
      rw [t]
      unfold a
      linarith [Nat.cast_nonneg (α := ℝ) (ecount H),Nat.cast_nonneg (α := ℝ) (editCard K H)]
    have k : (editCard K H : ℝ) < 6 * (a / b) * (Fintype.card X : ℝ)^2 := by
      rw [mul_assoc,t]
      unfold a
      linarith [Nat.cast_nonneg (α := ℝ) (ecount G),Nat.cast_nonneg (α := ℝ) (editCard K H)]
    have p := h (a/b) _ G H K (div_pos ap bp) rfl le m k
    have l : ecount H ≤ ecount G := Set.ncard_le_ncard (edgeSet_mono le)
    have t2 : editCard H G = ecount G - ecount H := p.2.1
    exact ⟨p.1,by rw [t2,Nat.sub_add_cancel l]⟩

private theorem viaUnion [Fintype V] (A B : SimpleGraph V) :
    editCard A (B ⊔ A) + editCard (B ⊔ A) B = editCard A B := by
  have eq1 : editCard A (B ⊔ A) = (B.edgeSet \ A.edgeSet).ncard := by
    unfold editCard
    rw [edgeSet_sup]
    congr 1
    ext z
    simp only [Set.mem_union,Set.mem_diff]
    tauto
  have eq2 : editCard (B ⊔ A) B = (A.edgeSet \ B.edgeSet).ncard := by
    unfold editCard
    rw [edgeSet_sup]
    congr 1
    ext z
    simp only [Set.mem_union,Set.mem_diff]
    tauto
  rw [eq1,eq2,add_comm,editCard,Set.ncard_union_eq]
  exact Set.disjoint_left.mpr fun _ p q => p.2 q.1

private theorem zeroCase : Audit.A2878.claim_13.{0} ↔ Audit.A2878s13.claim_1 := by
  constructor
  · intro h X _ _ a n G H K _ _ le m k
    change (ecount G : ℝ) - a * (n : ℝ)^2 < (ecount H : ℝ) at m
    change (editCard K H : ℝ) < 6 * a * (n : ℝ)^2 at k
    have tri := (h K H G).1
    have num := (h G H K).2 (fun _ _ h => le h)
    refine ⟨tri, Nat.eq_sub_of_add_eq num,?_⟩
    change (editCard K G : ℝ) ≤ 7 * a * (n : ℝ)^2
    have e : (editCard H G : ℝ) + (ecount H : ℝ) = ecount G := by exact_mod_cast num
    have t : (editCard K G : ℝ) ≤ (editCard K H : ℝ) + editCard H G := by exact_mod_cast tri
    linarith
  · intro h X _ _ G H K
    have t := (restricted h (K ⊔ H) H G le_sup_right).1
    have m := (restricted h Kᶜ (K ⊔ H)ᶜ Gᶜ (compl_le_compl le_sup_left)).1
    rw [flip,flip,flip] at m
    have j := viaUnion H K
    exact ⟨by omega,fun a => (restricted h G H K (fun {i j} => a i j)).2⟩

theorem solution : Audit.A2878.claim_13.{u} ↔ Audit.A2878s13.claim_1 :=
  (Iff.intro transport.{u,0} transport.{0,u}).trans zeroCase

end Sub.S2878s13
