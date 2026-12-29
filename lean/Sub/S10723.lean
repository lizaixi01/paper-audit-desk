import Audit.A9821
import Audit.A9821s1
import Mathlib.Order.Cover
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10723

open Audit.A9821 Audit.A9821s1 Set

abbrev S := Dot fig3
abbrev P := Dot fig3plus
def perm : Fin 13 → Fin 13 := ![0,1,2,3,4,5,6,7,8,12,9,10,11]
def code : Fin 13 → Fin 13 := ![0,1,2,3,4,5,6,7,8,10,11,12,9]
def pt (x : Fin 13) : P := ⟨perm x⟩
def num (x : P) := code x.id

theorem cycleA : ∀ x, code (perm x) = x := by decide +kernel
theorem cycleB : ∀ x, perm (code x) = x := by decide +kernel
theorem leftPt (x : Fin 13) : num (pt x) = x := cycleA x
theorem rightPt (x : P) : pt (num x) = x := dot_inj (cycleB x.id)

variable {n : ℕ} {C : Chart n}

abbrev tab {r : ℕ} := Fin r → Fin r → Fin r
abbrev arc (n : ℕ) := Finset (Fin n × Fin n)

structure Match (C : Chart n) (f : Fin n → Dot C) (m j : tab (r:=n)) : Prop where
  inj : Function.Injective f
  onto : Function.Surjective f
  mt : ∀ i k, f (m i k) = f i ⊓ f k
  jn : ∀ i k, f (j i k) = f i ⊔ f k

def vs (i : Fin 10) : S := ⟨i⟩

theorem exactS : Match fig3 vs meetS joinS := by
  have a : ∀ i j, meetS i j = fig3.m i j ∧ joinS i j = fig3.j i j := by decide +kernel
  exact ⟨fun i j h => congrArg Dot.id h, fun v => ⟨v.id,rfl⟩,
    fun i j => dot_inj (a i j).1, fun i j => dot_inj (a i j).2⟩

theorem exactP : Match fig3plus pt meetP joinP := by
  have a : ∀ i j, perm (meetP i j) = fig3plus.m (perm i) (perm j) ∧
                  perm (joinP i j) = fig3plus.j (perm i) (perm j) := by decide +kernel
  exact ⟨Function.LeftInverse.injective (g:=num) leftPt, fun v => ⟨num v,rightPt v⟩,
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

theorem linkS (x y : Fin 10) : (x,y) ∈ edgesS ↔ ((vs x).id,(vs y).id) ∈ arcsS := by
  have k : ∀ i j, (i,j) ∈ edgesS ↔ (i,j) ∈ arcsS := by decide +kernel
  exact k x y
theorem linkP (x y : Fin 13) : (x,y) ∈ edgesP ↔ ((pt x).id,(pt y).id) ∈ arcsPlus := by
  have k : ∀ i j, (i,j) ∈ edgesP ↔ (perm i,perm j) ∈ arcsPlus := by decide +kernel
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

theorem distMatch (h : Match C f m j) :
    distributive (Dot C) ↔ ∀ x y z, m x (j y z) = j (m x y) (m x z) := by
  constructor
  · intro w x y z
    apply h.inj
    simp only [h.mt,h.jn,w (f x) (f y) (f z)]
  intro w x y z
  obtain ⟨a,rfl⟩ := h.onto x
  obtain ⟨b,rfl⟩ := h.onto y
  obtain ⟨c,rfl⟩ := h.onto z
  simpa only [h.mt,h.jn] using congrArg f (w a b c)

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

abbrev noPair {k : ℕ} (m j : tab (r:=k)) (b t : Fin k) :=
  ∀ x y : Fin k, x ≠ b → x ≠ t → m x y = b → j x y = t → False

theorem noS : noPair meetS joinS 0 9 := by decide +kernel
theorem noP : noPair meetP joinP 0 9 := by decide +kernel

theorem nrOld (h : Match C f m j) {b t : Fin n} (hb : f b = ⊥) (ht : f t = ⊤)
    (nn : noPair m j b t) : ¬ Audit.A9821.rect (Dot C) := by
  rintro ⟨p,l,r,x,y,_,_,_,_,_,x0,x1,_,_,xm,xj⟩
  obtain ⟨i,rfl⟩ := h.onto x
  obtain ⟨k,rfl⟩ := h.onto y
  exact nn i k (fun e => x0 ((congrArg f e).trans hb)) (fun e => x1 ((congrArg f e).trans ht))
    (h.inj ((h.mt i k).trans (xm.trans hb.symm))) (h.inj ((h.jn i k).trans (xj.trans ht.symm)))

theorem nrNew {k : ℕ} {v w : tab (r:=k)} {b t : Fin k} (nn : noPair v w b t)
    (B : Finset (Fin k)) : ¬ Audit.A9821s1.rect v w B b t := by
  rintro ⟨x,_,y,_,_,x0,x1,_,_,_,_,h1,h2,_⟩
  exact nn x y x0 x1 h1 h2

abbrev xy (X H : Fin n → ℤ) : Fin n → ℝ × ℝ := fun a => ((X a:ℝ),(H a:ℝ))
abbrev side (X : Fin n → ℤ) (a b c d : Fin n) :=
   (X a < X c ∧ X b ≤ X d) ∨ (X a ≤ X c ∧ X b < X d)
abbrev clean (E : arc n) (X H : Fin n → ℤ) :=
  (∀ i j, X i = X j → H i = H j → i=j) ∧
  (∀ i j, (i,j) ∈ E → H j = H i + 1) ∧
  ∀ i j, (i,j) ∈ E → ∀ k l, (k,l) ∈ E → (i,j) ≠ (k,l) → H i = H k →
    side X i j k l ∨ side X k l i j

def xS : Fin 10 → ℤ := ![0,-3,3,-6,0,-3,3,-6,0,-3]
def xP : Fin 13 → ℤ := ![0,-3,3,-6,0,-3,3,-6,0,-3,-1,1,-3]
def htS : Fin 10 → ℤ := ![0,1,1,2,2,3,3,4,4,5]
def htP : Fin 13 → ℤ := ![0,1,1,2,2,3,3,4,4,5,1,1,4]

theorem checkS : clean edgesS xS htS := by
  unfold clean side
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
theorem checkP : clean edgesP xP htP := by
  unfold clean side
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem picS : Audit.A9821s1.pictureS = xy xS htS := by
  funext i
  fin_cases i <;> norm_num [Audit.A9821s1.pictureS,xy,xS,htS]
theorem picP : pictureP = xy xP htP := by
  funext i
  fin_cases i <;> norm_num [pictureP,xy,xP,htP]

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

theorem planMatch (h : Match C f m j) (o : orderData m j e) {Q : Fin n → ℝ × ℝ}
    (draw : drawing e Q) : planar (Dot C) := by
  classical
  let E := Equiv.ofBijective f ⟨h.inj,h.onto⟩
  let W : Positions (Dot C) :=
    ⟨fun v => (Q (E.symm v)).1,fun v => (Q (E.symm v)).2⟩
  have link (a b : Dot C) : a ⋖ b ↔ (E.symm a,E.symm b) ∈ e := by
    have p := (graphMatch h).mp o (E.symm a) (E.symm b)
    change E (E.symm a) ⋖ E (E.symm b) ↔ _ at p
    simpa only [Equiv.apply_symm_apply] using p
  refine ⟨W,?_,?_⟩
  · let : Fintype (Dot C) := Fintype.ofFinite _
    let : LocallyFiniteOrder (Dot C) := Fintype.toLocallyFiniteOrder
    exact (strictMono_iff_forall_covBy _).mpr fun a b ab => draw.2.1 _ _ ((link a b).mp ab)
  have seg {a b : Dot C} {t u : ℝ} (h1 : segment W a b t u) :
      onArc e Q (E.symm a) (E.symm b) (u,t) := by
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

theorem solution : Audit.A9821.claim_1 ↔ Audit.A9821s1.claim_1 := by
  have cs := chartEncoding exactS arcsS linkS
  have cp := chartEncoding exactP arcsPlus linkP
  constructor
  · rintro ⟨a,b,_,v,_,_,w,_⟩
    exact ⟨cs.mp a,cp.mp b,picS.symm ▸ chartDraw xS htS checkS,picP.symm ▸ chartDraw xP htP checkP,
      (distMatch exactS).mp v,(modMatch exactP).mp w,nrNew noS _,nrNew noP _⟩
  rintro ⟨a,b,c,d,v,w,_,_⟩
  exact ⟨cs.mpr a,cp.mpr b,planMatch exactS a c,(distMatch exactS).mpr v,
    nrOld exactS rfl rfl noS,planMatch exactP b d,(modMatch exactP).mpr w,nrOld exactP rfl rfl noP⟩

end Sub.S10723
