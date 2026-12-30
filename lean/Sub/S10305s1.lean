import Mathlib
import Audit.A10305
import Audit.A10305s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10305s1

open Audit.A10305 Audit.A10305s1 Finset

private def shift (i : ℕ) : ℤ := i + 1
private abbrev idx (n : ℕ) := {x : ℤ // x ∈ intervalN n}
private abbrev signs := {z : ℤ // z ∈ pmOneSet}
private def shifted (S : Finset ℕ) : Set ℤ := {x | ∃ i ∈ S, shift i = x}
private def align {n : ℕ} (f : SeqZ) (g : idx n → signs) :=
  ∀ (i : ℕ) (x : idx n), shift i = x.val → f i = (g x).val
private theorem shift_mem {n : ℕ} {S : Finset ℕ} (hs : S ⊆ range n) :
    shifted S ⊆ intervalN n := by
  rintro _ ⟨i,hi,rfl⟩
  have hh := mem_range.mp (hs hi)
  unfold shift
  exact ⟨by omega,by omega⟩

private theorem weights {n : ℕ} {f : SeqZ} {g : idx n → signs} (hg : align f g)
    {S : Finset ℕ} (hs : S ⊆ range n) (w : ℤ) :
    hasSubsetWeight (intervalN n) (fun i => (g i).val) (shifted S) w ↔
      ∑ i ∈ S, f i = w := by
  classical
  have hit := shift_mem hs
  have sum_eq (F : Finset (idx n)) (hf : ∀ x : idx n, x ∈ F ↔ x.val ∈ shifted S) :
      ∑ i ∈ S, f i = ∑ x ∈ F, (g x).val := by
    let emb (i : ℕ) (hi : i ∈ S) : idx n := ⟨shift i,hit ⟨i,hi,rfl⟩⟩
    refine sum_bij emb ?_ ?_ ?_ (fun i hi => hg i (emb i hi) rfl)
    · exact fun i hi => (hf _).mpr ⟨i,hi,rfl⟩
    · intro i hi j hj he
      have h : shift i = shift j := congrArg Subtype.val he
      unfold shift at h
      omega
    · intro x hx
      obtain ⟨i,hi,he⟩ := (hf x).mp hx
      exact ⟨i,hi,Subtype.ext he⟩
  constructor
  · rintro ⟨_,F,hf,h⟩
    exact (sum_eq F hf).trans h
  · intro h
    let F := (S.image shift).subtype (· ∈ intervalN (n : ℤ))
    have hf : ∀ x : idx n, x ∈ F ↔ x.val ∈ shifted S := by
      intro x
      exact mem_subtype.trans mem_image
    exact ⟨hit,F,hf,(sum_eq F hf).symm.trans h⟩

private theorem up {n k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    {S : Finset ℕ} (hb : gBlock n k d S) : isBoundedGapBlock k d (shifted S) := by
  obtain ⟨hs,hc,hi⟩ := hb
  let a := S.orderEmbOfFin hc
  have image (x : ℕ) (hx : x ∈ S) : ∃ i, a i = x := by
    change x ∈ Set.range (S.orderEmbOfFin hc)
    rw [range_orderEmbOfFin]
    exact hx
  have mem (i) : a i ∈ S := S.orderEmbOfFin_mem hc i
  refine ⟨by omega,by omega,d,fun i => shift (a i),rfl,?_,?_,?_⟩
  · intro i j hij
    have h := a.strictMono (show i < j from hij)
    dsimp only [shift]
    omega
  · intro i j hij
    have h := a.strictMono (show i < j from Fin.lt_def.mpr (by omega))
    have step : a j ≤ a i + k := by
      apply hi _ (mem i) _ (mem j) h
      intro z hz hlt
      obtain ⟨l,rfl⟩ := image z hz
      have hil : i < l := a.lt_iff_lt.mp hlt
      apply a.monotone
      exact Fin.le_def.mpr (by omega)
    dsimp only [shift]
    omega
  · intro x
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨i,rfl⟩ := image j hj
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨a i,mem i,rfl⟩

private theorem down {n k d : ℕ} {Y : Set ℤ} (hb : isBoundedGapBlock k d Y)
    (hy : Y ⊆ intervalN n) : ∃ S, gBlock n k d S ∧ Y = shifted S := by
  obtain ⟨_,_,m,a,hm,inc,gap,hY⟩ := hb
  let b (i : Fin m) := (a i - 1).toNat
  have bounds (i) : 1 ≤ a i ∧ a i ≤ n := hy ((hY _).mpr ⟨i,rfl⟩)
  have liftb (i) : shift (b i) = a i := by
    have hx := bounds i
    unfold shift b
    omega
  have mono : StrictMono b := by
    intro i j hij
    have h := inc i j hij
    have u := liftb i
    have v := liftb j
    unfold shift at *
    omega
  let S := univ.image b
  have mem (i) : b i ∈ S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  refine ⟨S,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have h := bounds i
    rw [mem_range]
    unfold b
    omega
  · change (univ.image b).card = d
    rw [card_image_of_injective _ mono.injective,card_univ,Fintype.card_fin]
    omega
  · intro x hx y hy hxy hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hij := mono.lt_iff_lt.mp hxy
    let l : Fin m := ⟨i.val + 1,by omega⟩
    have h := hz _ (mem l) (mono (show i < l from Nat.lt_succ_self _))
    have w := gap i l rfl
    have p := liftb i
    have q := liftb l
    unfold shift at p q
    omega
  · ext x
    rw [hY]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨b i,mem i,liftb i⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact ⟨i,(liftb i).symm⟩

theorem solution : Audit.A10305.claim_1 ↔ Audit.A10305s1.claim_1 := by
  classical
  constructor
  · intro h k d n hk hd hn hd' g hnz
    lift k to ℕ using hk.le
    lift d to ℕ using hd.le
    lift n to ℕ using hn.le
    let f : SeqZ := fun i => if hi : shift i ∈ intervalN n then (g ⟨shift i,hi⟩).val else 1
    have hf : signSeq f n := by
      intro i hi
      have j : shift i ∈ intervalN n := by unfold shift; exact ⟨by omega,by omega⟩
      unfold f
      rw [dite_eq_left j]
      exact (g ⟨_,j⟩).property
    have map : align f g := by
      rintro i ⟨x,hx⟩ hi
      change shift i = x at hi
      subst x
      exact dite_eq_left hx
    obtain ⟨Y,Z,hy,hs,hz,ht,⟨v,hv,hneg⟩,w,hw,hpos⟩ := hnz
    obtain ⟨S,hS,rfl⟩ := down hy hs
    obtain ⟨T,hT,rfl⟩ := down hz ht
    obtain ⟨B,hB,h0⟩ := h k d n (by omega) (by omega) (by omega) f hf S T hS hT
      (lt_of_eq_of_lt ((weights map hS.1 v).mp hv) hneg)
      (lt_of_lt_of_eq hpos ((weights map hT.1 w).mp hw).symm)
    exact ⟨_,up (by omega) (by omega) hB,(weights map hB.1 0).mpr h0⟩
  · intro h k d n hk hd hn f hf S T hs ht hneg hpos
    let g : idx n → signs := fun x => ⟨f (x.val-1).toNat,by
      have hbound : 1 ≤ x.val ∧ x.val ≤ n := x.property
      exact hf _ (by omega)⟩
    have map : align f g := by
      intro i x he
      change f i = f (x.val-1).toNat
      unfold shift at he
      congr 1
      omega
    obtain ⟨Y,hY,hw⟩ := h k d n (by omega) (by omega) (by omega) (by omega) g
      ⟨_,_,up hk hd hs,shift_mem hs.1,up hk hd ht,shift_mem ht.1,
       ⟨_,(weights map hs.1 _).mpr rfl,hneg⟩,⟨_,(weights map ht.1 _).mpr rfl,hpos⟩⟩
    obtain ⟨B,hB,rfl⟩ := down hY hw.1
    exact ⟨B,hB,(weights map hB.1 0).mp hw⟩

end Sub.S10305s1
