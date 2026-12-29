import Audit.A9820
import Audit.A9820s1
import Mathlib.Order.Cover
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10721

open Audit.A9820 Audit.A9820s1 Set

abbrev S := Dot fig4
variable {n : ℕ} {C : Chart n}

abbrev tab {r : ℕ} := Fin r → Fin r → Fin r
abbrev arc (n : ℕ) := Finset (Fin n × Fin n)

structure Match (C : Chart n) (f : Fin n → Dot C) (m j : tab (r:=n)) : Prop where
  inj : Function.Injective f
  onto : Function.Surjective f
  mt : ∀ i k, f (m i k) = f i ⊓ f k
  jn : ∀ i k, f (j i k) = f i ⊔ f k

def vs (i : Fin 10) : S := ⟨i⟩

theorem exactS : Match fig4 vs meetF joinF := by
  have a : ∀ i j, meetF i j = fig4.m i j ∧ joinF i j = fig4.j i j := by decide +kernel
  exact ⟨fun i j h => congrArg Dot.id h, fun v => ⟨v.id,rfl⟩,
    fun i j => dot_inj (a i j).1, fun i j => dot_inj (a i j).2⟩

variable {f : Fin n → Dot C} {m j : tab (r:=n)} {e : arc n}

theorem leChart (h : Match C f m j) (x y : Fin n) : below m x y ↔ f x ≤ f y := by
  rw [below,←h.inj.eq_iff,h.mt,inf_eq_left]

theorem ccChart (h : Match C f m j) (x y : Fin n) :
  f x ⋖ f y ↔ below m x y ∧ x ≠ y ∧ ∀ z, below m x z → below m z y → z=x ∨ z=y := by
  simp only [covBy_iff_lt_and_eq_or_eq,lt_iff_le_and_ne,leChart h,ne_eq,h.inj.eq_iff]
  constructor
  · rintro ⟨⟨p,q⟩,a⟩
    exact ⟨p,q,fun z b c => (a (f z) b c).imp (fun u => h.inj u) (fun u => h.inj u)⟩
  rintro ⟨p,q,a⟩
  refine ⟨⟨p,q⟩,?_⟩
  intro z
  obtain ⟨u,rfl⟩ := h.onto z
  exact fun b c => (a u b c).imp (congrArg f) (congrArg f)

theorem graphMatch (h : Match C f m j) :
    orderData m j e ↔ ∀ x y, f x ⋖ f y ↔ (x,y) ∈ e := by
  constructor
  · intro w x y
    exact (ccChart h x y).trans (w.2.2.2.2 x y).symm
  intro b
  refine ⟨fun x => (leChart h _ _).mpr le_rfl,
    fun x y p q => h.inj (le_antisymm ((leChart h _ _).mp p) ((leChart h _ _).mp q)),
    fun x y z p q => (leChart h _ _).mpr (((leChart h _ _).mp p).trans ((leChart h _ _).mp q)),?_,
    fun x y => (b x y).symm.trans (ccChart h x y)⟩
  intro x y z
  simp only [leChart h,h.mt,h.jn,le_inf_iff,sup_le_iff,and_self]

theorem linkS (x y : Fin 10) : (x,y) ∈ edgesF ↔ ((vs x).id,(vs y).id) ∈ arcs4 := by
  have k : ∀ i j, (i,j) ∈ edgesF ↔ (i,j) ∈ arcs4 := by decide +kernel
  exact k x y
theorem chartEncoding (h : Match C f m j) (A : List (Fin n × Fin n))
    (w : ∀ x y, (x,y) ∈ e ↔ ((f x).id,(f y).id) ∈ A) :
    (∀ x y : Dot C, x ⋖ y ↔ (x.id,y.id) ∈ A) ↔ orderData m j e := by
  rw [graphMatch h]
  constructor
  · intro k x y
    exact (k _ _).trans (w _ _).symm
  intro k x y
  obtain ⟨a,rfl⟩ := h.onto x
  obtain ⟨b,rfl⟩ := h.onto y
  exact (k a b).trans (w _ _)

theorem modMatch (h : Match C f m j) :
    modularLaw (Dot C) ↔ modular m j := by
  constructor
  · intro k x y z xz
    apply h.inj
    rw [h.jn,h.mt,h.mt,h.jn,inf_comm (f y),inf_comm _ (f z)]
    exact (k (f z) (f x) (f y) ((leChart h _ _).mp xz)).symm
  intro k a b c ab
  obtain ⟨x,rfl⟩ := h.onto b
  obtain ⟨y,rfl⟩ := h.onto c
  obtain ⟨z,rfl⟩ := h.onto a
  have u := congrArg f (k x y z ((leChart h _ _).mpr ab))
  rw [h.jn,h.mt,h.mt,h.jn,inf_comm (f y),inf_comm _ (f z)] at u
  exact u.symm

abbrev xy (X H : Fin n → ℤ) : Fin n → ℝ × ℝ := fun a => ((X a:ℝ),(H a:ℝ))
abbrev side (X : Fin n → ℤ) (a b c d : Fin n) :=
   (X a < X c ∧ X b ≤ X d) ∨ (X a ≤ X c ∧ X b < X d)
abbrev clean (E : arc n) (X H : Fin n → ℤ) :=
  (∀ i j, X i = X j → H i = H j → i=j) ∧
  (∀ i j, (i,j) ∈ E → H j = H i + 1) ∧
  ∀ i j, (i,j) ∈ E → ∀ k l, (k,l) ∈ E → (i,j) ≠ (k,l) → H i = H k →
    side X i j k l ∨ side X k l i j

theorem checkS : clean edgesF fig4U fig4H := by
  unfold clean side
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
theorem picS : picture = xy fig4U fig4H := by
  funext i
  fin_cases i <;> norm_num [picture,xy,fig4U,fig4H]
theorem sideLine (X H : Fin n → ℤ) {a b c d : Fin n}
    (h : side X a b c d) (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    (linearPt (xy X H a) (xy X H b) s).1 < (linearPt (xy X H c) (xy X H d) s).1 := by
  have hn := sub_pos.mpr hu
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (Int.cast_lt.mpr h1) hn)
      (mul_le_mul_of_nonneg_left (Int.cast_le.mpr h2) hs.le)
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.cast_le.mpr h1) hn.le)
    (mul_lt_mul_of_pos_left (Int.cast_lt.mpr h2) hs)

theorem chartDraw (X H : Fin n → ℤ) (h : clean e X H) : drawing e (xy X H) := by
  obtain ⟨inj,step,ord⟩ := h
  have val {i j : Fin n} (ij : (i,j) ∈ e) (s : ℝ) :
      (linearPt (xy X H i) (xy X H j) s).2 = (H i:ℝ) + s := by
    simp only [linearPt,step _ _ ij,Int.cast_add,Int.cast_one]
    ring
  have dif {i j : Fin n} (p : H i < H j) : (H i:ℝ)+1 ≤ (H j:ℝ) := by
    exact_mod_cast (show H i + 1 ≤ H j by omega)
  refine ⟨fun i j hij => inj i j (Int.cast_injective (α:=ℝ) (congrArg Prod.fst hij))
    (Int.cast_injective (α:=ℝ) (congrArg Prod.snd hij)),?_,?_,?_⟩
  · intro i j ij
    change (H i:ℝ) < (H j:ℝ)
    exact Int.cast_lt.mpr (by rw [step _ _ ij]; omega)
  · intro i j ij k t ht ht' h0
    have eq := congrArg Prod.snd h0
    rw [val ij] at eq
    change (H i:ℝ)+t = (H k:ℝ) at eq
    rcases lt_or_ge (H i) (H k) with p|p
    · linarith [dif p]
    linarith [show (H k:ℝ) ≤ H i from Int.cast_le.mpr p]
  intro i j k l ij kl ne s t hs hs' ht ht' w
  have eq := congrArg Prod.snd w
  rw [val ij,val kl] at eq
  have g : H i = H k := by
    rcases lt_trichotomy (H i) (H k) with p|p|p
    · linarith [dif p]
    · exact p
    linarith [dif p]
  rw [g] at eq
  have q : s=t := add_left_cancel eq
  subst t
  have a := congrArg Prod.fst w
  rcases ord i j ij k l kl ne g with v|v
  · exact (sideLine X H v _ hs hs').ne a
  exact (sideLine X H v _ hs hs').ne a.symm

def interiorEdge (G : arc n) (Q : Fin n → ℝ × ℝ) (x y : Fin n) (z : ℝ × ℝ) : Prop :=
  (x,y) ∈ G ∧ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ linearPt (Q x) (Q y) s = z

def onArc (G : arc n) (Q : Fin n → ℝ × ℝ) (x y : Fin n) (z : ℝ × ℝ) : Prop :=
  z = Q x ∨ z = Q y ∨ interiorEdge G Q x y z

theorem commonPoint {Q : Fin n → ℝ × ℝ} (dr : drawing e Q)
    {x y a b : Fin n} {z : ℝ × ℝ} (h : onArc e Q x y z) (k : onArc e Q a b z) :
    x=a ∨ x=b ∨ y=a ∨ y=b := by
  obtain ⟨inj,_,nv,ne⟩ := dr
  have ep (i j l : Fin n) (t : interiorEdge e Q i j z) (hl : z = Q l) : False := by
    obtain ⟨ij,s,hs,hs',u⟩ := t
    exact nv _ _ ij _ _ hs hs' (u.trans hl)
  rcases h with h|h|h <;> rcases k with k|k|k
  · exact .inl (inj (h.symm.trans k))
  · exact .inr (.inl (inj (h.symm.trans k)))
  · exact (ep _ _ _ k h).elim
  · exact .inr (.inr (.inl (inj (h.symm.trans k))))
  · exact .inr (.inr (.inr (inj (h.symm.trans k))))
  · exact (ep _ _ _ k h).elim
  · exact (ep _ _ _ h k).elim
  · exact (ep _ _ _ h k).elim
  obtain ⟨xy,s,hs,hs',v⟩ := h
  obtain ⟨ab,t,ht,ht',w⟩ := k
  by_cases d : (x,y) = (a,b)
  · exact .inl (congrArg Prod.fst d)
  exact (ne _ _ _ _ xy ab d s t hs hs' ht ht' (v.trans w.symm)).elim

noncomputable def pos := placed fig4 fig4H fig4U
theorem isStraight (o : orderData meetF joinF edgesF)
    (hd : drawing edgesF picture) : straight pos := by
  classical
  rw [picS] at hd
  let Q := xy fig4U fig4H
  have draw : drawing edgesF Q := hd
  let E : Fin 10 ≃ S := ⟨vs, Dot.id, fun _ => rfl,fun _ => rfl⟩
  let W : Positions S :=
    ⟨fun v => (Q (E.symm v)).1,fun v => (Q (E.symm v)).2⟩
  have link (a b : S) : a ⋖ b ↔ (E.symm a,E.symm b) ∈ edgesF :=
    (graphMatch exactS).mp o a.id b.id
  change straight W
  refine ⟨?_,?_⟩
  · let : Fintype S := Fintype.ofFinite _
    let : LocallyFiniteOrder S := Fintype.toLocallyFiniteOrder
    exact (strictMono_iff_forall_covBy _).mpr fun a b ab => draw.2.1 _ _ ((link a b).mp ab)
  have seg {a b : S} {t u : ℝ} (h1 : segment W a b t u) :
      onArc edgesF Q (E.symm a) (E.symm b) (u,t) := by
    obtain ⟨q,r,⟨rr,rr'⟩,rfl,rfl⟩ := h1
    have lin : linearPt (Q (E.symm a)) (Q (E.symm b)) r =
        (W.hor a + r*(W.hor b-W.hor a), W.ht a + r*(W.ht b-W.ht a)) := by
      ext <;> simp only [linearPt,W] <;> ring
    rcases q with rfl|q
    · left; simp [W]
    rcases rr.eq_or_lt with v|v
    · subst r; left; simp [W]
    rcases rr'.eq_or_lt with w|w
    · subst r; right; left; simp [W]
    exact .inr (.inr ⟨(link _ _).mp q,r,v,w,lin⟩)
  intro a b c d t u ab cd
  simpa only [E.symm.injective.eq_iff] using commonPoint draw (seg ab) (seg cd)

abbrev ltF (i k : Fin 10) := fig4.le i k ∧ ¬ fig4.le k i
abbrev scF (v : Fin 10 → Bool) :=
  v 0 ∧ v 9 ∧ (∀ i, v i → ∀ j, v j → fig4.le i j ∨ fig4.le j i) ∧
  ∀ i, v i → ∀ j, v j → ltF i j →
    (∀ k, v k → ltF i k → ¬ltF k j) → (i,j) ∈ edgesF

theorem scL : scF fig4L := by
  unfold scF ltF
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
theorem scR : scF fig4R := by
  unfold scF ltF
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
theorem satF (v : Fin 10 → Bool) (s : scF v) (o : orderData meetF joinF edgesF) :
    satChain (rail fig4 v) := by
  refine ⟨s.1,s.2.1,fun x hx y hy => s.2.2.1 x.id hx y.id hy,?_⟩
  intro x hx y hy hxy blank
  apply ((graphMatch exactS).mp o x.id y.id).mpr
  apply s.2.2.2 x.id hx y.id hy (lt_iff_le_not_ge.mp hxy)
  intro z hz xz zy
  exact blank (vs z) hz (lt_iff_le_not_ge.mpr xz) (lt_iff_le_not_ge.mpr zy)

theorem segRow (o : orderData meetF joinF edgesF) {x a b : S} {u : ℝ}
    (h : segment pos a b (pos.ht x) u) : ∃ z, pos.ht z = pos.ht x ∧ u = pos.hor z := by
  obtain ⟨q,r,⟨r0,r1⟩,h,u1⟩ := h
  rcases q with qab|q
  · subst b
    exact ⟨a,by simpa using h.symm,by simpa using u1⟩
  have step := checkS.2.1 _ _ (((graphMatch exactS).mp o a.id b.id).mp q)
  have hstep : pos.ht b = pos.ht a + 1 := by
    change (fig4H b.id:ℝ) = (fig4H a.id:ℝ) + 1
    exact_mod_cast step
  rw [hstep,add_sub_cancel_left,mul_one] at h
  have endpt : r=0 ∨ r=1 := by
    by_cases g : fig4H x.id ≤ fig4H a.id
    · have c : pos.ht x ≤ pos.ht a := Int.cast_le.mpr g
      exact .inl (by linarith)
    have c : pos.ht a + 1 ≤ pos.ht x := by
      change (fig4H a.id:ℝ) + 1 ≤ (fig4H x.id:ℝ)
      exact_mod_cast (show fig4H a.id + 1 ≤ fig4H x.id by omega)
    exact .inr (by linarith)
  rcases endpt with e|e
  · subst r; exact ⟨a,by simpa using h.symm,by simpa using u1⟩
  subst r
  exact ⟨b,hstep.trans h.symm,by simpa using u1⟩

abbrev outerF (v : Fin 10 → Bool) (r : Bool) :=
  ∀ i, v i → ∀ z, fig4H z = fig4H i →
    if r then fig4U z ≤ fig4U i else fig4U i ≤ fig4U z

theorem sideF (v : Fin 10 → Bool) (s : scF v) (o : orderData meetF joinF edgesF)
    (r : Bool) (h : outerF v r) : boundary pos r (rail fig4 v) := by
  refine ⟨satF _ s o,?_⟩
  intro x hx a b u he
  obtain ⟨y,hy,rfl⟩ := segRow o he
  have e : fig4H y.id = fig4H x.id := Int.cast_injective (α:=ℝ) hy
  have d := h x.id hx y.id e
  cases r
  · exact Int.cast_le.mpr d
  · exact Int.cast_le.mpr d

theorem irrMatch (h : Match C f m j) (i : Fin n) :
    doubleIrr (f i) ↔ bothIrr m j i := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro u v hi
      exact (a (f u) (f v) ((h.jn u v).symm.trans (congrArg f hi.symm))).imp
        (fun q => h.inj q.symm) (fun q => h.inj q.symm)
    intro u v hi
    exact (b (f u) (f v) ((h.mt u v).symm.trans (congrArg f hi.symm))).imp
      (fun q => h.inj q.symm) (fun q => h.inj q.symm)
  rintro ⟨a,b⟩
  constructor
  · intro u v hi
    obtain ⟨x,rfl⟩ := h.onto u
    obtain ⟨y,rfl⟩ := h.onto v
    exact (a x y (h.inj ((h.jn x y).trans hi).symm)).imp
      (fun q => congrArg f q.symm) (fun q => congrArg f q.symm)
  intro u v hi
  obtain ⟨x,rfl⟩ := h.onto u
  obtain ⟨y,rfl⟩ := h.onto v
  exact (b x y (h.inj ((h.mt x y).trans hi).symm)).imp
    (fun q => congrArg f q.symm) (fun q => congrArg f q.symm)

theorem cornerL : singleCorner (rail fig4 fig4L) (vs 6) := by
  have h : fig4L 6 ∧ bothIrr meetF joinF 6 ∧
      ∀ z, fig4L z → bothIrr meetF joinF z → z=6 := by
    unfold bothIrr
    decide +kernel
  refine ⟨h.1,(irrMatch exactS 6).mpr h.2.1,?_⟩
  intro x xL irr
  exact dot_inj (h.2.2 x.id xL ((irrMatch exactS x.id).mp irr))

theorem cornerR : lastCorner (rail fig4 fig4R) (vs 8) := by
  have h : fig4R 8 ∧ bothIrr meetF joinF 8 ∧
      ∀ z, fig4R z → bothIrr meetF joinF z → fig4.le z 8 := by
    unfold bothIrr
    decide +kernel
  refine ⟨h.1,(irrMatch exactS 8).mpr h.2.1,?_⟩
  intro x xR irr
  exact h.2.2 x.id xR ((irrMatch exactS x.id).mp irr)

theorem sideLeft (q : singleCorner (rail fig4 fig4L) (vs 6)) :
    sideOne {0,1,6,7,9} := by
  have u : ∀ z : Fin 10, z ∈ ({0,1,6,7,9} : Finset (Fin 10)) ↔ fig4L z := by
    decide +kernel
  refine ⟨6,⟨(u 6).mpr q.1,(irrMatch exactS 6).mp q.2.1⟩,?_⟩
  rintro z ⟨hz,irr⟩
  exact exactS.inj (q.2.2 (vs z) ((u z).mp hz) ((irrMatch exactS z).mpr irr))

theorem oneMatch : oneDist S ↔ ∀ a b c : Fin 10, joinF a b = 9 →
    meetF c (joinF a b) = joinF (meetF c a) (meetF c b) := by
  have peak : vs 9 = ⊤ := rfl
  constructor
  · intro k a b c ab
    apply exactS.inj
    rw [exactS.mt,ab,peak,inf_top_eq,exactS.jn,exactS.mt,exactS.mt]
    exact k _ _ ((exactS.jn a b).symm.trans ((congrArg vs ab).trans peak)) _
  intro k a b ab c
  obtain ⟨x,rfl⟩ := exactS.onto a
  obtain ⟨y,rfl⟩ := exactS.onto b
  obtain ⟨z,rfl⟩ := exactS.onto c
  have ij := exactS.inj (((exactS.jn x y).trans ab).trans peak.symm)
  have eq := congrArg vs (k x y z ij)
  rw [exactS.mt,ij,peak,inf_top_eq,exactS.jn,exactS.mt,exactS.mt] at eq
  exact eq

theorem solution : Audit.A9820.claim_1 ↔ Audit.A9820s1.claim_1 := by
  have cw := chartEncoding exactS arcs4 linkS
  have bot := irrMatch exactS 0
  have top := irrMatch exactS 9
  constructor
  · rintro ⟨edges,_,_,hn,_,_,_,modu,dist,_,corner,_⟩
    refine ⟨cw.mp edges,?_,(modMatch exactS).mp modu,?_,?_,Or.inl (sideLeft corner),
      oneMatch.mp dist⟩
    · rw [picS]
      exact chartDraw fig4U fig4H checkS
    · decide +kernel
    exact fun w => hn ⟨bot.mpr w.1,top.mpr w.2⟩
  rintro ⟨o,hd,hm,_,hn,_,dist⟩
  have l := sideF fig4L scL o false (by unfold outerF; decide +kernel)
  have r := sideF fig4R scR o true (by unfold outerF; decide +kernel)
  have planarS := isStraight o hd
  have ends : ¬bothIrr meetF joinF 0 ∧ ¬bothIrr meetF joinF 9 := by
    unfold bothIrr
    decide +kernel
  exact ⟨cw.mpr o,l,r,fun w => hn ⟨bot.mp w.1,top.mp w.2⟩,
    fun w => ends.1 (bot.mp w),fun w => ends.2 (top.mp w),
    ⟨pos,planarS⟩,(modMatch exactS).mpr hm,oneMatch.mpr dist,
    ⟨pos,false,rail fig4 fig4L,vs 6,planarS,l,cornerL⟩,cornerL,cornerR⟩

end Sub.S10721
