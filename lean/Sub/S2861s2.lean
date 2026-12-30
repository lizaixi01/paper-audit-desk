import Mathlib
import Audit.A2861
import Audit.A2861s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2861s2

open Audit.A2861 Audit.A2861s2
universe u v w z

private theorem memTensor (k : ℕ) (I : Fin k → Type) (U : ∀ i, Ultrafilter (I i))
    (X : Set (∀ i, I i)) :
    tensorMemPred k (fun i A => A ∈ U i) X ↔ X ∈ uTensor k I U := by
  induction k with
  | zero =>
    rw [tensorMemPred,uTensor,Ultrafilter.mem_pure]
    exact ⟨fun ⟨x,hx⟩ => (Subsingleton.elim x (fun i => Fin.elim0 i)) ▸ hx,
      fun hx => ⟨_,hx⟩⟩
  | succ k ih =>
    rw [tensorMemPred,uTensor]
    change _ ↔ {x | (Fin.cons (α := I) x) ⁻¹' X ∈ uTensor k (fun i => I i.succ)
        (fun i => U i.succ)} ∈ U 0
    apply Iff.of_eq
    congr 1
    ext x
    exact ih (fun i => I i.succ) (fun i => U i.succ) ((Fin.cons (α := I) x) ⁻¹' X)

private theorem relabel (k : ℕ) {I : Fin k → Type u} {L : Fin k → Type w}
    (U : ∀ i, Ultrafilter (I i)) (e : ∀ i, I i ≃ L i) (X : Set (∀ i, L i)) :
    X ∈ uTensor k L (fun i => (U i).map (e i)) ↔
      (Equiv.piCongrRight e) ⁻¹' X ∈ uTensor k I U := by
  induction k with
  | zero =>
    rw [uTensor,uTensor,Ultrafilter.mem_pure,Ultrafilter.mem_pure,Set.mem_preimage]
    rw [Subsingleton.elim ((Equiv.piCongrRight e) _) (fun i => Fin.elim0 i)]
  | succ k ih =>
    rw [uTensor,uTensor]
    let et := fun i : Fin k => e i.succ
    let It := fun i : Fin k => I i.succ
    let Lt := fun i : Fin k => L i.succ
    let Ut := fun i : Fin k => U i.succ
    change {x | (Fin.cons (α := L) (e 0 x)) ⁻¹' X ∈
        uTensor k Lt (fun i => (Ut i).map (et i))} ∈ U 0 ↔
      {x | (Fin.cons (α := I) x) ⁻¹' ((Equiv.piCongrRight e) ⁻¹' X) ∈
        uTensor k It Ut} ∈ U 0
    apply Iff.of_eq
    congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    rw [ih Ut et]
    apply Iff.of_eq
    congr 1
    ext y
    simp only [Set.mem_preimage]
    have he : Fin.cons (α := L) (e 0 x) (Equiv.piCongrRight et y) =
        Equiv.piCongrRight e (Fin.cons (α := I) x y) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [he]
private def Maps {k : ℕ} (I : Fin k → Type u) (J : Fin k → Type v) : Prop :=
  ∀ (U : ∀ i, Ultrafilter (I i)) (f : ∀ i, I i → J i),
    uTensor k J (fun i => (U i).map (f i)) = (uTensor k I U).map (coordMap f)

private theorem recode {k : ℕ} {I : Fin k → Type u} {J : Fin k → Type v}
    {L : Fin k → Type w} {M : Fin k → Type z}
    (e : ∀ i, I i ≃ L i) (g : ∀ i, J i ≃ M i) (h : Maps L M) :
    Maps I J := by
  intro U f
  let V := fun i => (U i).map (e i)
  let t := fun i (x : L i) => g i (f i ((e i).symm x))
  have hc : (fun i => (V i).map (t i)) =
      fun i => ((U i).map (f i)).map (g i) := by
    funext i
    dsimp [V]
    rw [Ultrafilter.map_map,Ultrafilter.map_map]
    congr 1
    ext x
    simp [Function.comp_def,t]
  apply Ultrafilter.ext
  intro X
  let Y := (Equiv.piCongrRight g).symm ⁻¹' X
  have hX : (Equiv.piCongrRight g) ⁻¹' Y = X := by
    ext x
    simp [Y]
  have hp : Equiv.piCongrRight e ⁻¹' ((coordMap t) ⁻¹' Y) =
      coordMap f ⁻¹' X := by
    ext x
    have hx : coordMap t (Equiv.piCongrRight e x) =
        Equiv.piCongrRight g (coordMap f x) := by
      funext i
      change g i (f i ((e i).symm (e i (x i)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    simp only [Set.mem_preimage,hx]
    exact congrArg (fun S => coordMap f x ∈ S) hX |> Iff.of_eq
  have r := congrArg (fun F => Y ∈ F) (h V t)
  rw [hc] at r
  have s : Y ∈ uTensor k M (fun i => ((U i).map (f i)).map (g i)) ↔
      coordMap t ⁻¹' Y ∈ uTensor k L V := Iff.of_eq r
  rw [relabel k _ g, hX, show V = _ from rfl, relabel k U e, hp] at s
  exact s
private theorem smallForm : Audit.A2861s2.claim_1 ↔
    ∀ (k : ℕ) (I J : Fin k → Type), Maps I J := by
  constructor
  · intro h k I J U f
    apply Ultrafilter.ext
    intro X
    rw [Ultrafilter.mem_map, ← memTensor, ← memTensor]
    exact h k I J U f X
  · intro h k I J U f X
    change tensorMemPred k (fun i A => A ∈ (U i).map (f i)) X ↔
      tensorMemPred k (fun i A => A ∈ U i) (coordMap f ⁻¹' X)
    rw [memTensor,memTensor,h k I J U f,Ultrafilter.mem_map]

private theorem addHead {k : ℕ} {I : Fin (k+1) → Type u} {J : Fin (k+1) → Type v}
    (h : Maps (fun i : Fin k => I i.succ) (fun i => J i.succ)) : Maps I J := by
  intro U f
  let It := fun i : Fin k => I i.succ
  let Jt := fun i : Fin k => J i.succ
  let Ut := fun i : Fin k => U i.succ
  let ft := fun i : Fin k => f i.succ
  apply Ultrafilter.ext
  intro X
  rw [uTensor,uTensor]
  change {x | (Fin.cons (α := J) (f 0 x)) ⁻¹' X ∈
    uTensor k Jt (fun i => (Ut i).map (ft i))} ∈ U 0 ↔
    {x | (Fin.cons (α := I) x) ⁻¹' (coordMap f ⁻¹' X) ∈ uTensor k It Ut} ∈ U 0
  apply Iff.of_eq
  congr 1
  ext x
  simp only [Set.mem_setOf_eq]
  rw [h Ut ft,Ultrafilter.mem_map]
  apply Iff.of_eq
  congr 1
  ext y
  simp only [Set.mem_preimage]
  have he : Fin.cons (α := J) (f 0 x) (coordMap ft y) =
      coordMap f (Fin.cons (α := I) x y) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [he]

private theorem extendUniverses
    (h : ∀ (k : ℕ) (I J : Fin k → Type), Maps I J)
    (k : ℕ) (I : Fin k → Type u) (J : Fin k → Type v) : Maps I J := by
  induction k with
  | zero =>
    exact recode (L := fun _ => PUnit.{1}) (M := fun _ => PUnit.{1})
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (h 0 _ _)
  | succ k ih =>
    by_cases hs : (∀ i, Small.{0} (I i)) ∧ (∀ i, Small.{0} (J i))
    · letI : ∀ i, Small.{0} (I i) := hs.1
      letI : ∀ i, Small.{0} (J i) := hs.2
      exact recode (fun i => equivShrink.{0} (I i))
        (fun i => equivShrink.{0} (J i)) (h (k+1) _ _)
    · exact addHead (ih _ _)
private theorem originalForm : Audit.A2861.claim_2.{u,v} ↔
    ∀ (k : ℕ) (I J : Fin k → Type), Maps I J := by
  constructor
  · intro h k I J
    cases k with
    | zero =>
      intro U f
      rw [uTensor,uTensor,Ultrafilter.map_pure]
      congr 1
      exact Subsingleton.elim _ _
    | succ k =>
      exact recode (L := fun i => ULift.{u} (I i)) (M := fun i => ULift.{v} (J i))
        (fun _ => Equiv.ulift.symm) (fun _ => Equiv.ulift.symm) (h _ (Nat.succ_pos k) _ _)
  · intro h k _ I J
    exact extendUniverses h k I J

theorem solution : Audit.A2861.claim_2 ↔ Audit.A2861s2.claim_1 :=
  originalForm.trans smallForm.symm

end Sub.S2861s2
