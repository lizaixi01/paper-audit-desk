import Audit.A9797
import Audit.A9797s1
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10063

open Set Audit.A9797 Audit.A9797s1
variable {A B L : Type} [CompleteLattice A] [CompleteLattice B] [CompleteLattice L]

theorem toTri {T : Bin L} : tnorm T ↔ tri T := by
  constructor
  · rintro ⟨u,m,c,a⟩
    exact ⟨u,fun x _ _ h => m x h,c,a⟩
  · rintro ⟨u,m,c,a⟩
    exact ⟨u,fun x _ _ h => m x _ _ h,c,a⟩

noncomputable def liftOp (e : A ≃o B) (T : Bin A) : Bin B :=
  fun x y => e (T (e.symm x) (e.symm y))

theorem liftOn (e : A ≃o B) (T : Bin A) (x y : A) :
    liftOp e T (e x) (e y) = e (T x y) := by
  simp only [liftOp,OrderIso.symm_apply_apply]

theorem liftT (e : A ≃o B) {T : Bin A} (h : tri T) : tri (liftOp e T) := by
  obtain ⟨u,m,c,a⟩ := h
  refine ⟨fun x => ?_,fun x y z h => ?_,fun x y => ?_,fun x y z => ?_⟩
  · simp only [liftOp, e.symm.map_top,u,e.apply_symm_apply]
  · exact e.monotone (m _ _ _ (e.symm.monotone h))
  · exact congrArg e (c _ _)
  · simp only [liftOp,e.symm_apply_apply,a]

theorem liftL (e : A ≃o B) {T : Bin A} (h : leftLaw T) : leftLaw (liftOp e T) := by
  intro x S hS
  have hm (f : A ≃o B) (R : Set A) : f (sSup R) = sSup (f '' R) := by
    rw [f.map_sSup, sSup_image]
  have hn : e.symm (sSup S) = sSup (e.symm '' S) := by
    rw [e.symm.map_sSup, sSup_image]
  change e (T _ (e.symm (sSup S))) = _
  rw [hn,h _ _ (hS.image _),hm,image_image,image_image]
  rfl

theorem liftIff (e : A ≃o B) (T : Bin A) : leftLaw (liftOp e T) ↔ leftLaw T := by
  refine ⟨fun h => ?_,liftL e⟩
  have ht : liftOp e.symm (liftOp e T) = T := by
    funext x y
    simp only [liftOp,OrderIso.symm_symm,e.symm_apply_apply]
  rw [← ht]
  exact liftL e.symm h

theorem glueInfo {i : A → L} {j : B → L} (g : isGlued i j) :
    (∀ x, x ∈ range i ↔ x ≤ i ⊤) ∧ (∀ x, x ∈ range j ↔ i ⊤ ≤ x) ∧ seam (i ⊤) := by
  obtain ⟨⟨hi,hj,cov⟩,e⟩ := g
  have ri : ∀ x, x ∈ range i → x ≤ i ⊤ := by
    rintro _ ⟨a,rfl⟩
    exact (hi a ⊤).mpr le_top
  have rj : ∀ x, x ∈ range j → i ⊤ ≤ x := by
    rintro _ ⟨b,rfl⟩
    rw [e]
    exact (hj ⊥ b).mpr bot_le
  refine ⟨fun x => ⟨ri x,fun h => ?_⟩,fun x => ⟨rj x,fun h => ?_⟩,
    fun x => (cov x).imp (ri x) (rj x)⟩
  · exact (cov x).elim id fun v => ⟨⊤,le_antisymm (rj x v) h⟩
  · exact (cov x).elim (fun v => ⟨⊥,e.symm.trans (le_antisymm h (ri x v))⟩) id

theorem embedInj {i : A → L} (hi : ∀ a b, i a ≤ i b ↔ a ≤ b) :
    Function.Injective i := fun a b h =>
  le_antisymm ((hi a b).mp h.le) ((hi b a).mp h.ge)

theorem glueStrict [Nontrivial A] [Nontrivial B] {i : A → L} {j : B → L}
    (g : isGlued i j) : ⊥ < i ⊤ ∧ i ⊤ < ⊤ := by
  obtain ⟨⟨hi,hj,_⟩,e⟩ := g
  constructor
  · exact lt_of_le_of_ne bot_le fun hb => bot_ne_top
      ((hi ⊤ ⊥).mp (hb ▸ bot_le : i ⊤ ≤ i ⊥) |>.antisymm le_top).symm
  · rw [e]
    apply lt_of_le_of_ne le_top
    intro ht
    exact top_ne_bot (le_antisymm ((hj ⊤ ⊥).mp (by rw [ht]; exact le_top)) bot_le)

theorem glueIso {i : A → L} {j : B → L} (g : isGlued i j) :
    (∃ e : A ≃o Iic (i ⊤), ∀ a, (e a).val = i a) ∧
    (∃ f : B ≃o Ici (i ⊤), ∀ b, (f b).val = j b) := by
  obtain ⟨ri,rj,_⟩ := glueInfo g
  obtain ⟨⟨hi,hj,_⟩,_⟩ := g
  let u : A → Iic (i ⊤) := fun a => ⟨i a,(ri _).mp ⟨a,rfl⟩⟩
  let v : B → Ici (i ⊤) := fun b => ⟨j b,(rj _).mp ⟨b,rfl⟩⟩
  have bu : Function.Bijective u := by
    refine ⟨fun _ _ h => embedInj hi (congrArg Subtype.val h),fun x => ?_⟩
    obtain ⟨a,ha⟩ := (ri x.val).mpr x.property
    exact ⟨a,Subtype.ext ha⟩
  have bv : Function.Bijective v := by
    refine ⟨fun _ _ h => embedInj hj (congrArg Subtype.val h),fun x => ?_⟩
    obtain ⟨a,ha⟩ := (rj x.val).mpr x.property
    exact ⟨a,Subtype.ext ha⟩
  exact ⟨⟨⟨Equiv.ofBijective u bu,fun {a b} => hi a b⟩,fun _ => rfl⟩,
    ⟨⟨Equiv.ofBijective v bv,fun {a b} => hj a b⟩,fun _ => rfl⟩⟩

theorem glueVal {b : L} (s : seam b) :
    isGlued (fun x : Iic b => x.val) (fun y : Ici b => y.val) := by
  refine ⟨⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun x => ?_⟩,rfl⟩
  exact (s x).imp (fun h => ⟨⟨x,h⟩,rfl⟩) fun h => ⟨⟨x,h⟩,rfl⟩

theorem nontrivDn {b : L} (h : ⊥ < b) : Nontrivial (Iic b) :=
  ⟨⟨⟨⊥,bot_le⟩,⟨b,le_rfl⟩,fun e => h.ne (congrArg Subtype.val e)⟩⟩

theorem nontrivUp {b : L} (h : b < ⊤) : Nontrivial (Ici b) :=
  ⟨⟨⟨b,le_rfl⟩,⟨⊤,le_top⟩,fun e => h.ne (congrArg Subtype.val e)⟩⟩

theorem uniq {i : A → L} {j : B → L} 
    {D : Bin A} {U : Bin B} {T T' : Bin L} (e : eqThree i j D U T)
    (e' : eqThree i j D U T') : T = T' := by
  funext x y
  by_cases h : x ∈ range i ∧ y ∈ range i
  · obtain ⟨⟨a,rfl⟩,⟨a',rfl⟩⟩ := h
    exact (e.1 a a').trans (e'.1 a a').symm
  by_cases k : x ∈ range j ∧ y ∈ range j
  · obtain ⟨⟨b,rfl⟩,⟨b',rfl⟩⟩ := k
    exact (e.2.1 b b').trans (e'.2.1 b b').symm
  exact (e.2.2 x y h k).trans (e'.2.2 x y h k).symm

theorem crossLaw {b : L} {T : Bin L} {D : Bin (Iic b)} (ht : tri T) (hd : tri D)
    (lo : ∀ x y : Iic b, T x.val y.val = (D x y).val)
    (x : Iic b) (y : Ici b) : T x.val y.val = x.val ⊓ y.val := by
  rw [inf_eq_left.mpr (x.property.trans y.property)]
  have e : T x.val b = x.val := by
    rw [ht.2.2.1]
    exact (lo ⊤ x).trans (congrArg Subtype.val (hd.1 x))
  apply le_antisymm
  · exact (ht.2.1 _ _ _ le_top).trans (by rw [ht.2.2.1,ht.1])
  · exact e.ge.trans (ht.2.1 _ _ _ y.property)

theorem recov {b : L} (s : seam b) {D : Bin (Iic b)} {U : Bin (Ici b)} {T : Bin L}
    (ht : tri T) (hd : tri D)
    (lo : ∀ x y : Iic b, T x.val y.val = (D x y).val)
    (hi : ∀ x y : Ici b, T x.val y.val = (U x y).val) :
    T = combine D U := by
  have low : ∀ x, x ≤ b → (dn b x).val = x := fun x h => inf_eq_left.mpr h
  have upv : ∀ x, b ≤ x → (up b x).val = x := fun x h => sup_eq_left.mpr h
  have peak : ∀ x, b ≤ x → dn b x = ⊤ := fun x h => Subtype.ext (inf_eq_right.mpr h)
  funext x y
  unfold combine
  split
  next h =>
    have r := hi (up b x) (up b y)
    rwa [upv x h.1, upv y h.2] at r
  next h =>
    rcases s x with hx|hx <;> rcases s y with hy|hy
    · have r := lo (dn b x) (dn b y)
      rwa [low x hx, low y hy] at r
    · have r := crossLaw ht hd lo ⟨x,hx⟩ ⟨y,hy⟩
      rw [peak y hy,hd.2.2.1,hd.1,low x hx]
      exact r.trans (inf_eq_left.mpr (hx.trans hy))
    · have r := crossLaw ht hd lo ⟨y,hy⟩ ⟨x,hx⟩
      rw [peak x hx,hd.1,low y hy,ht.2.2.1]
      exact r.trans (inf_eq_left.mpr (hy.trans hx))
    · exact (h ⟨hx,hy⟩).elim

theorem solution : Audit.A9797.claim_1 ↔ Audit.A9797s1.claim_1 := by
  constructor
  · intro h A B latA latB ntA ntB L latL i j g U V hu hv
    obtain ⟨⟨e,he⟩,⟨f,hf⟩⟩ := glueIso g
    obtain ⟨lt,gt⟩ := glueStrict g
    letI : Nontrivial L := ⟨⊥,i ⊤,lt.ne⟩
    obtain ⟨ht,lo,hi,cross,cl⟩ := h L (i ⊤) lt gt (glueInfo g).2.2
      (liftOp e U) (liftOp f V) (toTri.mpr (liftT e hu)) (toTri.mpr (liftT f hv))
    let T := combine (liftOp e U) (liftOp f V)
    have spec : eqThree i j U V T := by
      refine ⟨fun x y => ?_, fun x y => ?_, fun x y nn mm => ?_⟩
      · have r := lo (e x) (e y)
        rwa [he,he,liftOn,he] at r
      · have r := hi (f x) (f y)
        rwa [hf,hf,liftOn,hf] at r
      · rcases g.1.2.2 x with hx|hx <;> rcases g.1.2.2 y with hy|hy
        · exact (nn ⟨hx,hy⟩).elim
        · exact cross ⟨x,((glueInfo g).1 x).mp hx⟩ ⟨y,((glueInfo g).2.1 y).mp hy⟩
        · rw [show T x y = T y x from (toTri.mp ht).2.2.1 x y,inf_comm]
          exact cross ⟨y,((glueInfo g).1 y).mp hy⟩ ⟨x,((glueInfo g).2.1 x).mp hx⟩
        · exact (mm ⟨hx,hy⟩).elim
    refine ⟨⟨T,spec⟩,fun R r => ?_⟩
    rw [uniq r spec]
    exact ⟨toTri.mp ht, cl.trans (and_congr (liftIff e U) (liftIff f V))⟩
  · intro h X lat nt b lt gt s D U d u
    letI : Nontrivial (Iic b) := nontrivDn lt
    letI : Nontrivial (Ici b) := nontrivUp gt
    obtain ⟨⟨T,spec⟩,law⟩ := h (Iic b) (Ici b) X _ _ (glueVal s) D U (toTri.mp d) (toTri.mp u)
    obtain ⟨ht,cl⟩ := law T spec
    rw [← recov s ht (toTri.mp d) spec.1 spec.2.1]
    exact ⟨toTri.mpr ht, spec.1, spec.2.1, crossLaw ht (toTri.mp d) spec.1, cl⟩

end Sub.S10063
