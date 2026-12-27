import Audit.A3766
import Audit.A3766s3
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9972

open Audit.A3766 Audit.A3766s3 Finset

theorem nhoodBridge {X Y : Type} [DecidableEq X] [DecidableEq Y] {n : ℕ}
    (z z' : Fin n → X × Y) : Neighbors z z' ↔ plNeighbor z z' := by
  unfold Neighbors plNeighbor
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i,h⟩
    have eq : ∀ j, z j ≠ z' j ↔ j = i := by
      intro j
      simpa using (show j ∈ (univ.filter fun i => z i ≠ z' i) ↔ j ∈ ({i} : Finset (Fin n)) by rw [h])
    exact ⟨i,(eq i).mpr rfl,fun j hj => by_contra fun hn => hj ((eq j).mp hn)⟩
  · rintro ⟨i,hi,h⟩
    refine ⟨i,?_⟩
    ext j
    by_cases e : j = i
    · subst j; simp [hi]
    · simp [e,h j e]

theorem bridgeScore {X Y : Type} [DecidableEq Y] {n : ℕ}
    (z : Fin n → X × Y) (f : X → Y) : plEmpiricalScore z f = QScore z f := by
  classical
  unfold plEmpiricalScore QScore
  congr 1
  have h : ∀ i, plLoss f (z i) = if (z i).2 ≠ f (z i).1 then (1:ℝ) else 0 := by
    intro i
    unfold plLoss
    by_cases eq : f (z i).1 = (z i).2
    · simp [eq]
    · simp [eq,Ne.symm eq]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp

theorem eventBridge {X Y H : Type} [DecidableEq Y] [Fintype H]
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {n : ℕ} (z : Fin n → X × Y) (w : Fin n → A × B)
    (p : H → X → Y) (g : H → A → B) (hg : Function.Injective g)
    (hs : ∀ h, QScore w (g h) = plEmpiricalScore z (p h))
    (F S : Finset (A → B)) (T : Finset H) (hf : F = univ.image g)
    (ht : F.filter (fun x => x ∈ S) = T.image g) (eps : ℝ) :
    AEventProb F eps w S = ∑ h ∈ T, plExpProbability p eps z h := by
  unfold AEventProb
  rw [ht, Finset.sum_image hg.injOn]
  apply Finset.sum_congr rfl
  intro h _
  unfold AProb plExpProbability plExpWeight
  rw [hf, Finset.sum_image hg.injOn]
  simp only [hs]

def markX {X Y H : Type} [DecidableEq Y] {n : ℕ}
    (z z' : Fin n → X × Y) (p : H → X → Y)
    (h : H) : Option (Fin n × Bool) → Option H
  | none => some h
  | some (i,b) =>
    let t := if b then z' i else z i
    if p h t.1 ≠ t.2 then some h else none

def packData {n : ℕ} (H : Type) (sel : Fin n → Bool) (i : Fin n) :
    Option (Fin n × Bool) × Option H := (some (i,sel i),none)

theorem codedScore {X Y H : Type} [DecidableEq H] [DecidableEq Y] {n : ℕ}
    (z z' : Fin n → X × Y) (p : H → X → Y)
    (sel : Fin n → Bool) (u : Fin n → X × Y)
    (hu : ∀ i, (if sel i then z' i else z i) = u i) (h : H) :
    QScore (packData H sel) (markX z z' p h) = plEmpiricalScore u (p h) := by
  rw [← bridgeScore]
  unfold plEmpiricalScore
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [plLoss,packData,markX,hu]
  by_cases he : p h (u i).1 = (u i).2 <;> simp [he]
theorem solution : Audit.A3766.claim_3 ↔ Audit.A3766s3.claim_1 := by
  classical
  constructor
  · intro old X Y fx dx fy dy n F hF eps he z z' hn S
    let g : (↥F) → X → Y := fun h => h.val
    let T := univ.filter (fun t : ↥F => t.val ∈ S)
    have hg : Function.Injective g := Subtype.val_injective
    have hf : F = univ.image g := by
      ext u
      constructor
      · exact fun h => Finset.mem_image.mpr ⟨⟨u,h⟩,Finset.mem_univ _,rfl⟩
      · intro h
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
        exact v.property
    have ht : F.filter (fun x => x ∈ S) = T.image g := by
      ext u
      constructor
      · intro h
        obtain ⟨hv,hS⟩ := Finset.mem_filter.mp h
        exact Finset.mem_image.mpr ⟨⟨u,hv⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩,rfl⟩
      · intro h
        obtain ⟨v,hm,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨v.property,(Finset.mem_filter.mp hm).2⟩
    have eq (u : Fin n → X × Y) := eventBridge u u g g hg
      (fun h => (bridgeScore u (g h)).symm) F S T hf ht eps
    rw [eq z,eq z']
    have : Nonempty (↥F) := by obtain ⟨x,hx⟩ := hF; exact ⟨⟨x,hx⟩⟩
    exact old X Y (↥F) n g eps he z z' ((nhoodBridge z z').mp hn) T
  · intro alt X Y H dy fh nh n p eps he z z' hn T
    obtain ⟨k,hk,hSame⟩ := hn
    let u : Fin n → Bool := fun _ => false
    let v : Fin n → Bool := fun i => decide (i=k)
    let g := markX z z' p
    have hg : Function.Injective g := by
      intro i j h
      exact Option.some.inj (congrFun h none)
    let F := univ.image g
    let S := T.image g
    have hF : F.Nonempty := Finset.univ_nonempty.image _
    have ht : F.filter (fun x => x ∈ S) = T.image g := by
      ext f
      rw [Finset.mem_filter]
      exact and_iff_right_of_imp (fun h => Finset.image_mono g (Finset.subset_univ T) h)
    have hn : Neighbors (packData H u) (packData H v) := by
      apply (nhoodBridge _ _).mpr
      exact ⟨k,by simp [packData,u,v],fun j hj => by simp [packData,u,v,hj]⟩
    have hs : ∀ i, (if v i then z' i else z i) = z' i := by
      intro i
      by_cases e : i=k
      · simp [v,e]
      · simp [v,e,hSame i e]
    have hv := alt _ _ n F hF eps he _ _ hn S
    rw [eventBridge z _ p g hg (codedScore z z' p u z (fun i => rfl)) F S T rfl ht eps,
        eventBridge z' _ p g hg (codedScore z z' p v z' hs) F S T rfl ht eps] at hv
    exact hv

end Sub.S9972
