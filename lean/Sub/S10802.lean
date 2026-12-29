import Audit.A9822
import Audit.A9822s1
import Mathlib.Order.Cover
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.LatticeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Interval.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10802

open Audit.A9822 Audit.A9822s1 Set
variable {L : Type} [Lattice L] 

private theorem edge {a b : L} : link univ a b ↔ a ⋖ b :=
  ⟨fun h => ⟨h.2.2.1, fun z hz => h.2.2.2 z (mem_univ _) hz⟩,
   fun h => ⟨mem_univ _,mem_univ _, h.1, fun _ _ hz => h.2 hz⟩⟩

private def interiorPt (P : L → ℝ × ℝ) (a b : L) (z : ℝ × ℝ) :=
  link univ a b ∧ ∃ t : ℝ, 0<t ∧ t<1 ∧ betweenPt (P a) (P b) t = z

private theorem cutPt {P : L → ℝ × ℝ} {a b : L} {t u : ℝ}
    (h : segment ⟨fun x => (P x).1, fun x => (P x).2⟩ a b t u) :
    P a = (u,t) ∨ P b = (u,t) ∨ interiorPt P a b (u,t) := by
  obtain ⟨ab,s,⟨hs,hs'⟩,ty,ux⟩ := h
  change t = (P a).2 + s * ((P b).2 - (P a).2) at ty
  change u = (P a).1 + s * ((P b).1 - (P a).1) at ux
  rcases ab with rfl | h
  · left
    exact Prod.ext (by linarith) (by linarith)
  rcases hs.eq_or_lt with rfl | g
  · left
    exact Prod.ext (by linarith) (by linarith)
  rcases hs'.eq_or_lt with rfl | g'
  · right; left
    exact Prod.ext (by linarith) (by linarith)
  refine Or.inr (Or.inr ⟨edge.mpr h,s,g,g',?_⟩)
  exact Prod.ext (by simp only [betweenPt]; linarith) (by simp only [betweenPt]; linarith)

private theorem oldPlan [Finite L] (h : flat (univ : Set L)) : planar L := by
  classical
  let _ := Fintype.ofFinite L
  let _ : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
  obtain ⟨P,inj,inc,nop,noc⟩ := h
  have pi {a b : L} (he : P a = P b) := inj (mem_univ _) (mem_univ _) he
  have en {a b c : L} {z} (he : P a = z) (hi : interiorPt P b c z) : False := by
    obtain ⟨bc,s,hs,hs',es⟩ := hi
    exact nop _ _ bc a (mem_univ _) s hs hs' (es.trans he.symm)
  refine ⟨⟨fun x => (P x).1,fun x => (P x).2⟩,
    (strictMono_iff_forall_covBy _).mpr (fun a b hab => inc _ _ (edge.mpr hab)), ?_⟩
  intro a b c d t u h₁ h₂
  rcases cutPt (P:=P) h₁ with ea | eb | i
  · rcases cutPt (P:=P) h₂ with ec | ed | j
    · exact Or.inl (pi (ea.trans ec.symm))
    · exact Or.inr (Or.inl (pi (ea.trans ed.symm)))
    · exact (en ea j).elim
  · rcases cutPt (P:=P) h₂ with ec | ed | j
    · exact Or.inr (Or.inr (Or.inl (pi (eb.trans ec.symm))))
    · exact Or.inr (Or.inr (Or.inr (pi (eb.trans ed.symm))))
    · exact (en eb j).elim
  · rcases cutPt (P:=P) h₂ with ec | ed | j
    · exact (en ec i).elim
    · exact (en ed i).elim
    · obtain ⟨ab,s,hs,hs',es⟩ := i
      obtain ⟨cd,r,hr,hr',er⟩ := j
      have he : (a,b) = (c,d) := by
        by_contra hn
        exact noc _ _ _ _ ab cd hn s r hs hs' hr hr' (es.trans er.symm)
      exact Or.inl (congrArg Prod.fst he)

private theorem backwards (p q : ℝ × ℝ) (s : ℝ) :
    betweenPt q p (1-s) = betweenPt p q s := by
  ext <;> simp only [betweenPt] <;> ring

private theorem commonRay (A B C : ℝ × ℝ) {s t : ℝ}
    (hs : 0<s) (ht : 0<t) (h : betweenPt A B s = betweenPt A C t)
    (hb : ∀ u : ℝ, 0<u → u<1 → betweenPt A B u ≠ C)
    (hc : ∀ u : ℝ, 0<u → u<1 → betweenPt A C u ≠ B) : B=C := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [betweenPt] at hx hy
  rcases lt_trichotomy s t with st | st | st
  · exfalso
    apply hb (s/t) (div_pos hs ht) ((div_lt_one ht).mpr st)
    refine Prod.ext ?_ ?_ <;> simp only [betweenPt] <;> field_simp <;> linarith
  · subst t
    exact Prod.ext (mul_left_cancel₀ hs.ne' (by linarith)) (mul_left_cancel₀ hs.ne' (by linarith))
  · exfalso
    apply hc (t/s) (div_pos ht hs) ((div_lt_one hs).mpr st)
    refine Prod.ext ?_ ?_ <;> simp only [betweenPt] <;> field_simp <;> linarith

private theorem newPlan (h : planar L) : flat (univ : Set L) := by
  obtain ⟨p,hp,cp⟩ := h
  let P : L → ℝ × ℝ := fun a => (p.hor a,p.ht a)
  have seg {a b : L} {s : ℝ} {z : ℝ × ℝ} (hab : a = b ∨ a ⋖ b)
      (hs : 0 ≤ s) (ht : s ≤ 1) (e : betweenPt (P a) (P b) s = z) :
      segment p a b z.2 z.1 := by
    subst z
    exact ⟨hab,s,⟨hs,ht⟩,by simp only [P,betweenPt];ring,by simp only [P,betweenPt];ring⟩
  have point (a : L) : segment p a a (P a).2 (P a).1 :=
    ⟨Or.inl rfl,0,⟨le_rfl,zero_le_one⟩, by simp [P],by simp [P]⟩
  have inj : Function.Injective P := by
    intro a b e
    have hb := point b
    rw [← e] at hb
    rcases cp _ _ _ _ _ _ (point a) hb with he|he|he|he <;> exact he
  have ht {a b : L} (ab : link univ a b) (s : ℝ) (hs : 0<s) (hs' : s<1) :
      p.ht a < (betweenPt (P a) (P b) s).2 ∧
        (betweenPt (P a) (P b) s).2 < p.ht b := by
    have HH := hp ab.2.2.1
    simp only [P,betweenPt]
    constructor <;> nlinarith
  have nop (a b : L) (ab : link univ a b) (x : L)
      (s : ℝ) (hs : 0<s) (hs' : s<1) : betweenPt (P a) (P b) s ≠ P x := by
    intro hx
    have H := ht ab s hs hs'
    rw [hx] at H
    have H₁ := seg (Or.inr (edge.mp ab)) hs.le hs'.le hx
    rcases cp _ _ _ _ _ _ H₁ (point x) with e|e|e|e
    · exact H.1.ne (congrArg p.ht e)
    · exact H.1.ne (congrArg p.ht e)
    · exact H.2.ne (congrArg p.ht e.symm)
    · exact H.2.ne (congrArg p.ht e.symm)
  refine ⟨P,inj.injOn,fun _ _ ab => hp ab.2.2.1,fun a b ab x _ => nop a b ab x,?_⟩
  intro a b c d ab cd ne s t hs hs' ht₀ ht' e
  have ha := seg (Or.inr (edge.mp ab)) hs.le hs'.le e
  have hb := seg (Or.inr (edge.mp cd)) ht₀.le ht'.le (z:=betweenPt (P c) (P d) t) rfl
  have xa := ht ab s hs hs'
  have xb := ht cd t ht₀ ht'
  rw [e] at xa
  rcases cp _ _ _ _ _ _ ha hb with rfl | rfl | rfl | rfl
  · exact ne (Prod.ext rfl (inj (commonRay _ _ _ hs ht₀ e (nop _ _ ab _) (nop _ _ cd _))))
  · exact xa.1.not_ge xb.2.le
  · exact xa.2.not_ge xb.1.le
  · apply ne
    refine Prod.ext (inj (commonRay (P b) (P a) (P c)
      (sub_pos.mpr hs') (sub_pos.mpr ht') ?_ ?_ ?_)) rfl
    · rwa [backwards, backwards]
    · intro u hu hu'
      rw [← backwards]
      exact nop _ _ ab _ _ (by linarith) (by linarith)
    · intro u hu hu'
      rw [← backwards]
      exact nop _ _ cd _ _ (by linarith) (by linarith)

private theorem sameIrr (q : L) : bi univ q ↔ doubleIrr q := by
  constructor
  · intro h
    constructor
    · intro x y e
      exact (h.2 x (mem_univ _) y (mem_univ _) (Or.inl e.symm)).imp Eq.symm Eq.symm
    · intro x y e
      exact (h.2 x (mem_univ _) y (mem_univ _) (Or.inr e.symm)).imp Eq.symm Eq.symm
  · intro h
    refine ⟨mem_univ _, fun x _ y _ e => ?_⟩
    rcases e with e|e
    · exact (h.1 x y e.symm).imp Eq.symm Eq.symm
    · exact (h.2 x y e.symm).imp Eq.symm Eq.symm

private theorem partFlat (h : flat (univ : Set L)) {S : Set L} (hS : S.OrdConnected) :
    flat S := by
  have tr {a b : L} (e : link S a b) : link univ a b := by
    refine edge.mpr ⟨e.2.2.1, ?_⟩
    intro z hz hz'
    exact e.2.2.2 z (hS.out e.1 e.2.1 ⟨hz.le,hz'.le⟩) hz hz'
  obtain ⟨P,inj,hi,hn,hc⟩ := h
  exact ⟨P,inj.mono (subset_univ _), fun a b e => hi a b (tr e),
    fun a b e x _ => hn a b (tr e) x (mem_univ _),
    fun a b c d e e' => hc a b c d (tr e) (tr e')⟩

private theorem partPlan {T : Type} [Lattice T] (h : planar L) (e : T ↪o L)
    (hr : (range e).OrdConnected) : planar T := by
  obtain ⟨p,hp,cp⟩ := h
  let q : Positions T := ⟨fun x => p.hor (e x), fun x => p.ht (e x)⟩
  have tr {a b : T} {t u : ℝ} (r : segment q a b t u) : segment p (e a) (e b) t u :=
    ⟨r.1.imp (congrArg e) (hr.apply_covBy_apply_iff e).mpr, r.2⟩
  refine ⟨q,hp.comp e.strictMono, ?_⟩
  intro a b c d t u h₁ h₂
  exact (cp _ _ _ _ _ _ (tr h₁) (tr h₂)).imp (fun he => e.injective he)
    (Or.imp (fun he => e.injective he) (Or.imp (fun he => e.injective he) (fun he => e.injective he)))

variable [BoundedOrder L]
private def middle (L : Type) [Lattice L] [BoundedOrder L] :=
  ∃ x : L, ⊥ < x ∧ x < ⊤

private theorem middleOld (h : isPaperSum L) : middle L := by
  obtain ⟨P,Q,p,q,pp,qq,fp,fq,np,nq,i,j,⟨ii,jj,ij,_⟩,_⟩ := h
  have hi : i ⊥ < i ⊤ := lt_of_le_not_ge ((ii.1 _ _).mpr bot_le)
    (fun e => bot_lt_top.not_ge ((ii.1 _ _).mp e))
  have hj : j ⊥ < j ⊤ := lt_of_le_not_ge ((jj.1 _ _).mpr bot_le)
    (fun e => bot_lt_top.not_ge ((jj.1 _ _).mp e))
  exact ⟨i ⊤,lt_of_le_of_lt bot_le hi, lt_of_lt_of_le (lt_of_le_of_lt (ij _ _) hj) le_top⟩

private theorem middleNew {low : Bool} (h : asSum low L) : middle L := by
  obtain ⟨C,S,⟨x,hx⟩,⟨y,hy,z,hz,yz⟩,_,_,_,_,ord⟩ := h
  have a := ord x hx y hy
  have b := ord x hx z hz
  cases low
  · change y < x at a
    change z < x at b
    by_cases e : y=⊥
    · exact ⟨z,bot_lt_iff_ne_bot.mpr (fun g => yz (e.trans g.symm)),lt_of_lt_of_le b le_top⟩
    · exact ⟨y,bot_lt_iff_ne_bot.mpr e,lt_of_lt_of_le a le_top⟩
  · change x < y at a
    change x < z at b
    by_cases e : y=⊤
    · exact ⟨z,lt_of_le_of_lt bot_le b,lt_top_iff_ne_top.mpr (fun g => yz (e.trans g.symm))⟩
    · exact ⟨y,lt_of_le_of_lt bot_le a,lt_top_iff_ne_top.mpr e⟩
variable [Finite L]

private theorem pivotLow (m : middle L) (hi : doubleIrr (⊥ : L)) :
    ∃ a : L, ⊥ < a ∧ a < ⊤ ∧ (∀ x, x=⊥ ∨ a ≤ x) ∧ IsAtom a := by
  obtain ⟨x,hx,hx'⟩ := m
  obtain ⟨a,ha,ax⟩ := (eq_bot_or_exists_atom_le x).resolve_left hx.ne'
  refine ⟨a,ha.bot_lt,lt_of_le_of_lt ax hx',fun z => ?_,ha⟩
  by_cases e : a ⊓ z = ⊥
  · exact Or.inl ((hi.2 a z e).resolve_left ha.1)
  · exact Or.inr ((inf_eq_left.mp ((ha.le_iff_eq e).mp inf_le_left)))

private theorem pivotHigh (m : middle L) (hi : doubleIrr (⊤ : L)) :
    ∃ a : L, ⊥ < a ∧ a < ⊤ ∧ (∀ x, x=⊤ ∨ x ≤ a) ∧ IsCoatom a := by
  obtain ⟨x,hx,hx'⟩ := m
  obtain ⟨a,ha,xa⟩ := (eq_top_or_exists_le_coatom x).resolve_left hx'.ne
  refine ⟨a,lt_of_lt_of_le hx xa,ha.lt_top,fun z => ?_,ha⟩
  by_cases e : a ⊔ z = ⊤
  · exact Or.inl ((hi.1 a z e).resolve_left ha.1)
  · exact Or.inr (sup_eq_left.mp ((ha.le_iff_eq e).mp le_sup_left))

private theorem newLow (m : middle L) (p : flat (univ : Set L))
    (h : doubleIrr (⊥ : L)) : asSum true L := by
  obtain ⟨a,ha,ha',sp,_⟩ := pivotLow m h
  refine ⟨{⊥},Ici a,singleton_nonempty _,⟨a,le_rfl,⊤,le_top,ha'.ne⟩,
    ?_,?_,?_,partFlat p ordConnected_Ici,?_⟩
  · exact eq_univ_of_forall fun x => (sp x).imp mem_singleton_iff.mpr id
  · intro x hx y hy
    simp only [mem_singleton_iff] at hx hy
    exact Or.inl (le_of_eq (hx.trans hy.symm))
  · exact fun _ hx _ hy => ⟨le_trans hx le_sup_left,le_inf hx hy⟩
  · intro x hx y hy
    rw [mem_singleton_iff.mp hx]
    exact lt_of_lt_of_le ha hy

private theorem newHigh (m : middle L) (p : flat (univ : Set L))
    (h : doubleIrr (⊤ : L)) : asSum false L := by
  obtain ⟨a,ha,ha',sp,_⟩ := pivotHigh m h
  refine ⟨{⊤},Iic a,singleton_nonempty _,⟨⊥,bot_le,a,le_rfl,ha.ne⟩,
    ?_,?_,?_,partFlat p ordConnected_Iic,?_⟩
  · exact eq_univ_of_forall fun x => (sp x).imp mem_singleton_iff.mpr id
  · intro x hx y hy
    simp only [mem_singleton_iff] at hx hy
    exact Or.inl (le_of_eq (hx.trans hy.symm))
  · exact fun _ hx _ hy => ⟨sup_le hx hy,le_trans inf_le_left hx⟩
  · intro x hx y hy
    rw [mem_singleton_iff.mp hx]
    exact lt_of_le_of_lt hy ha'

private theorem glueAt {a : L} (ha : ⊥ < a) (ha' : a < ⊤) (p : planar L)
    (sp : ∀ x, x ≤ a ∨ a ≤ x) (atEnd : IsAtom a ∨ IsCoatom a) :
    isPaperSum L := by
  let i : Iic a ↪o L := OrderEmbedding.subtype (· ≤ a)
  let j : Ici a ↪o L := OrderEmbedding.subtype (a ≤ ·)
  have ri : range i = Iic a := Subtype.range_val
  have rj : range j = Ici a := Subtype.range_val
  have lo : Nontrivial (Iic a) :=
    ⟨⟨⟨⊥,bot_le⟩,⟨a,le_rfl⟩,fun h => ha.ne (congrArg Subtype.val h)⟩⟩
  have up : Nontrivial (Ici a) :=
    ⟨⟨⟨a,le_rfl⟩,⟨⊤,le_top⟩,fun h => ha'.ne (congrArg Subtype.val h)⟩⟩
  have sep (x : Iic a) (y : Ici a) : i x ≤ j y := le_trans x.property y.property
  refine ⟨Iic a,Ici a,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,lo,up,i,j,⟨?_,?_,sep,(sep _ _).lt_or_eq,?_⟩,?_⟩
  · exact ⟨fun _ _ => i.le_iff_le,fun _ _ => rfl,fun _ _ => rfl⟩
  · exact ⟨fun _ _ => j.le_iff_le,fun _ _ => rfl,fun _ _ => rfl⟩
  · rw [ri,rj]
    exact sp
  · rcases atEnd with h|h
    · refine Or.inl ⟨?_,partPlan p j (by rw [rj]; exact ordConnected_Ici)⟩
      intro x y
      by_cases e : x.val = ⊥
      · exact Or.inl (show x.val ≤ y.val by rw [e]; exact bot_le)
      · have ex := (h.le_iff_eq e).mp x.property
        exact Or.inr (show y.val ≤ x.val by rw [ex]; exact y.property)
    · refine Or.inr ⟨partPlan p i (by rw [ri]; exact ordConnected_Iic),?_⟩
      intro x y
      by_cases e : x.val = ⊤
      · exact Or.inr (show y.val ≤ x.val by rw [e]; exact le_top)
      · have ex := (h.le_iff_eq e).mp x.property
        exact Or.inl (show x.val ≤ y.val by rw [ex]; exact y.property)

theorem solution : Audit.A9822.claim_1 ↔ Audit.A9822s1.claim_1 := by
  constructor
  · intro h K l b f t p
    obtain ⟨hb,ht⟩ := h K (oldPlan p)
    exact ⟨fun e => newLow (middleOld (hb ((sameIrr _).mp e))) p ((sameIrr _).mp e),
      fun e => newHigh (middleOld (ht ((sameIrr _).mp e))) p ((sameIrr _).mp e)⟩
  · intro h K l b f t p
    obtain ⟨hb,ht⟩ := h K (newPlan p)
    constructor
    · intro e
      obtain ⟨a,ha,ha',sp,u⟩ := pivotLow (middleNew (hb ((sameIrr _).mpr e))) e
      exact glueAt ha ha' p (fun x => (sp x).imp (fun g => g.le.trans bot_le) id) (Or.inl u)
    · intro e
      obtain ⟨a,ha,ha',sp,u⟩ := pivotHigh (middleNew (ht ((sameIrr _).mpr e))) e
      exact glueAt ha ha' p (fun x => ((sp x).imp (fun g => le_top.trans g.ge) id).symm)
        (Or.inr u)

end Sub.S10802
