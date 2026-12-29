import Audit.A9821
import Audit.A9821s2
import Mathlib.Order.Cover
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10718

open Audit.A9821 Audit.A9821s2 Set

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
theorem ipt (x : Fin 10) : pt (expand x) = insert3 ⟨x⟩ := by
  have e : ∀ i, perm (expand i) = lift3 i := by decide +kernel
  exact dot_inj (e x)

abbrev cc {n : ℕ} (C : Chart n) (x y : Fin n) : Prop :=
  (C.le x y ∧ ¬ C.le y x) ∧
  ∀ z : Fin n, C.le x z → C.le z y → z = x ∨ z = y

theorem chartCover {n : ℕ} (C : Chart n) (x y : Fin n) :
    (⟨x⟩ : Dot C) ⋖ ⟨y⟩ ↔ cc C x y := by
  rw [covBy_iff_lt_and_eq_or_eq,lt_iff_le_not_ge]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,fun z a b => (k ⟨z⟩ a b).imp (congrArg Dot.id) (congrArg Dot.id)⟩
  rintro ⟨h,k⟩
  exact ⟨h,fun z a b => (k z.id a b).imp (fun e => dot_inj e) (fun e => dot_inj e)⟩

theorem tabS : ∀ i j, cc fig3 i j ↔ (i,j) ∈ edgesS := by decide +kernel
theorem tabP : ∀ i j, cc fig3plus (perm i) (perm j) ↔ (i,j) ∈ edgesP := by decide +kernel

theorem covS (i j : Fin 10) : (⟨i⟩ : S) ⋖ ⟨j⟩ ↔ (i,j) ∈ edgesS :=
  (chartCover _ _ _).trans (tabS i j)
theorem covP (i j : Fin 13) : pt i ⋖ pt j ↔ (i,j) ∈ edgesP :=
  (chartCover _ _ _).trans (tabP i j)

noncomputable def pos := placed fig3plus fig3plusH fig3plusU
abbrev projI (q : ℤ) (a : Fin 13) := fig3plusU a + q * fig3plusH a
noncomputable def projR (q : ℤ) (a : P) := pos.hor a + (q:ℝ) * pos.ht a
abbrev ltPair (q : ℤ) (a b c d : Fin 13) :=
  max (projI q a) (projI q b) < min (projI q c) (projI q d)
abbrev apart (q : ℤ) (a b c d : Fin 13) :=
  ltPair q a b c d ∨ ltPair q c d a b
abbrev linkP (a b : Fin 13) := a=b ∨ (code a,code b) ∈ edgesP

theorem separated : ∀ a b : Fin 13, linkP a b → ∀ c d : Fin 13, linkP c d →
    a=c ∨ a=d ∨ b=c ∨ b=d ∨ apart 0 a b c d ∨ apart 10 a b c d ∨ apart (-10) a b c d := by
  decide +kernel
theorem heightTest : ∀ a b : Fin 13, fig3plus.le a b → ¬fig3plus.le b a →
    fig3plusH a < fig3plusH b := by decide +kernel

theorem linkSeg {a b : P} {t u : ℝ} (h : segment pos a b t u) : linkP a.id b.id := by
  rcases h.1 with h'|h'
  · exact Or.inl (congrArg Dot.id h')
  right
  change (num a,num b) ∈ edgesP
  rw [←covP,rightPt,rightPt]
  exact h'

theorem project {a b : P} {t u : ℝ} (h : segment pos a b t u) (q : ℤ) :
    min (projR q a) (projR q b) ≤ u + q*t ∧ u + q*t ≤ max (projR q a) (projR q b) := by
  obtain ⟨_,r,⟨hr,hr'⟩,rfl,rfl⟩ := h
  have k : pos.hor a + r * (pos.hor b - pos.hor a) +
      (q:ℝ)*(pos.ht a + r * (pos.ht b - pos.ht a)) =
      (1-r)*projR q a + r*projR q b := by unfold projR; ring
  rw [k]
  rcases le_total (projR q a) (projR q b) with w|w
  · rw [min_eq_left w,max_eq_right w]
    constructor <;> nlinarith
  rw [min_eq_right w,max_eq_left w]
  constructor <;> nlinarith

theorem apartSkip (q : ℤ) {a b c d : P} {t u : ℝ}
    (h : segment pos a b t u) (g : segment pos c d t u) :
    ¬ltPair q a.id b.id c.id d.id := by
  have e := (project g q).1.trans (project h q).2
  have w : min (projI q c.id) (projI q d.id) ≤ max (projI q a.id) (projI q b.id) := by
    unfold projR pos placed at e
    dsimp only at e
    unfold projI
    exact_mod_cast e
  exact not_lt_of_ge w

theorem straightProof : straight pos := by
  constructor
  · intro a b hab
    obtain ⟨p,q⟩ := lt_iff_le_not_ge.mp hab
    change (fig3plusH a.id:ℝ) < (fig3plusH b.id:ℝ)
    exact_mod_cast heightTest a.id b.id p q
  intro a b c d t u h g
  rcases separated _ _ (linkSeg h) _ _ (linkSeg g) with k|k|k|k|k|k|k
  · exact .inl (dot_inj k)
  · exact .inr (.inl (dot_inj k))
  · exact .inr (.inr (.inl (dot_inj k)))
  · exact .inr (.inr (.inr (dot_inj k)))
  all_goals exact (k.elim (apartSkip _ h g) (apartSkip _ g h)).elim

theorem midPt (a b c : P)
    (ha : fig3plusH a.id = fig3plusH b.id) (hc : fig3plusH c.id = fig3plusH b.id)
    (hu : fig3plusU a.id < fig3plusU b.id) (hv : fig3plusU b.id < fig3plusU c.id) :
    ∀ s, ¬ endpointOutside pos s b := by
  have atH (y : P) (g : fig3plusH y.id = fig3plusH b.id) :
      segment pos y y (pos.ht b) (pos.hor y) := by
    have k : pos.ht b = pos.ht y := congrArg (fun x : ℤ => (x:ℝ)) g.symm
    exact ⟨Or.inl rfl,0,⟨le_rfl,zero_le_one⟩,by simpa using k,by simp⟩
  have l : pos.hor a < pos.hor b := Int.cast_lt.mpr hu
  have r : pos.hor b < pos.hor c := Int.cast_lt.mpr hv
  intro s w
  cases s with
  | false => exact (not_le.mpr l) (w a a _ (atH a ha))
  | true => exact (not_le.mpr r) (w c c _ (atH c hc))

abbrev irrAt (i : Fin 13) :=
  (∀ x y, fig3plus.j x y = i → x=i ∨ y=i) ∧
  (∀ x y, fig3plus.m x y = i → x=i ∨ y=i)

theorem dbl (a : P) (h : irrAt a.id) : doubleIrr a := by
  constructor
  · intro x y e
    exact (h.1 x.id y.id (congrArg Dot.id e)).imp (fun q => dot_inj q) (fun q => dot_inj q)
  · intro x y e
    exact (h.2 x.id y.id (congrArg Dot.id e)).imp (fun q => dot_inj q) (fun q => dot_inj q)

theorem liftProper (x y : S) :
    insert3 (x ⊔ y) = insert3 x ⊔ insert3 y ∧
    insert3 (x ⊓ y) = insert3 x ⊓ insert3 y ∧ (insert3 x ≤ insert3 y ↔ x ≤ y) := by
  have w : ∀ a b : Fin 10,
      lift3 (fig3.j a b) = fig3plus.j (lift3 a) (lift3 b) ∧
      lift3 (fig3.m a b) = fig3plus.m (lift3 a) (lift3 b) ∧
      (fig3plus.le (lift3 a) (lift3 b) ↔ fig3.le a b) := by decide +kernel
  obtain ⟨g,h,k⟩ := w x.id y.id
  exact ⟨dot_inj g,dot_inj h,k⟩

theorem five (m a b c t : Fin 13) (x : between m t a) (y : between m t b)
    (z : between m t c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    fiveCovers (pt m) (pt a) (pt b) (pt c) (pt t) := by
  have inj : Function.Injective pt := Function.LeftInverse.injective (g:=num) leftPt
  exact ⟨(covP _ _).mpr x.1,(covP _ _).mpr y.1,(covP _ _).mpr z.1,
    (covP _ _).mpr x.2,(covP _ _).mpr y.2,(covP _ _).mpr z.2,
    fun e => hab (inj e),fun e => hac (inj e),fun e => hbc (inj e)⟩

theorem rangeCode (x : Fin 13) :
    (pt x ∈ range insert3) ↔ ∃ y, expand y = x := by
  constructor
  · rintro ⟨⟨i⟩,h⟩
    exact ⟨i,(leftPt _).symm.trans ((congrArg num ((ipt i).trans h)).trans (leftPt _))⟩
  rintro ⟨i,rfl⟩
  exact ⟨⟨i⟩,(ipt i).symm⟩
theorem marked (x : Fin 13) :
    ((pt x).id ≠ 9 ∧ (pt x).id ≠ 10 ∧ (pt x).id ≠ 11) ↔ ¬(x=10 ∨ x=11 ∨ x=12) := by
  have h : ∀ z : Fin 13, (perm z ≠ 9 ∧ perm z ≠ 10 ∧ perm z ≠ 11) ↔ ¬(z=10 ∨ z=11 ∨ z=12) := by
    decide +kernel
  exact h x

theorem eyesToEdges (h : Audit.A9821.claim_2) : Audit.A9821s2.claim_1 := by
  obtain ⟨hi,_,_,_,_,a,b,c,_,hmiss⟩ := h
  have aa : fiveCovers (pt 0) (pt 10) (pt 1) (pt 2) (pt 4) := a
  have bb : fiveCovers (pt 0) (pt 11) (pt 1) (pt 2) (pt 4) := b
  have cc' : fiveCovers (pt 5) (pt 12) (pt 7) (pt 8) (pt 9) := c
  have asEdge {m x y z t : Fin 13}
      (g : fiveCovers (pt m) (pt x) (pt y) (pt z) (pt t)) :
      between m t x ∧ between m t y ∧ between m t z :=
    ⟨⟨(covP _ _).mp g.1,(covP _ _).mp g.2.2.2.1⟩,
     ⟨(covP _ _).mp g.2.1,(covP _ _).mp g.2.2.2.2.1⟩,
     ⟨(covP _ _).mp g.2.2.1,(covP _ _).mp g.2.2.2.2.2.1⟩⟩
  obtain ⟨l₁,p₁,p₂⟩ := asEdge aa
  have l₂ := (asEdge bb).1
  obtain ⟨l₃,p₇,p₈⟩ := asEdge cc'
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    rw [←covP,←covS,ipt,ipt]
    exact (hi _ _).2.2
  · intro v
    rw [←rangeCode,hmiss,marked,not_not]
  · intro x
    constructor
    · have only : ∀ z : Fin 13, ((0,z) ∈ edgesP ∧ (z,4) ∈ edgesP) →
          z=1 ∨ z=2 ∨ z=10 ∨ z=11 := by decide +kernel
      exact only x
    rintro (rfl|rfl|rfl|rfl)
    · exact p₁
    · exact p₂
    · exact l₁
    · exact l₂
  · intro x
    constructor
    · have only : ∀ z : Fin 13, ((5,z) ∈ edgesP ∧ (z,9) ∈ edgesP) →
          z=7 ∨ z=8 ∨ z=12 := by decide +kernel
      exact only x
    rintro (rfl|rfl|rfl)
    · exact p₇
    · exact p₈
    · exact l₃
  intro x y
  constructor
  · have only : ∀ i j : Fin 13, (i,j) ∈ edgesP ∧ (10 ≤ i.val ∨ 10 ≤ j.val) →
        (i = 0 ∧ (j = 10 ∨ j = 11)) ∨ ((i = 10 ∨ i = 11) ∧ j = 4) ∨
        (i = 5 ∧ j = 12) ∨ (i = 12 ∧ j = 9) := by decide +kernel
    exact only x y
  rintro (⟨rfl,(rfl|rfl)⟩|⟨(rfl|rfl),rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨l₁.1,by decide⟩
  · exact ⟨l₂.1,by decide⟩
  · exact ⟨l₁.2,by decide⟩
  · exact ⟨l₂.2,by decide⟩
  · exact ⟨l₃.1,by decide⟩
  · exact ⟨l₃.2,by decide⟩

theorem edgesToEyes (h : Audit.A9821s2.claim_1) : Audit.A9821.claim_2 := by
  obtain ⟨hi,hmiss,l,u,_⟩ := h
  have ll (x : Fin 13) (hx : x=10 ∨ x=11) :
      fiveCovers (pt 0) (pt x) (pt 1) (pt 2) (pt 4) := by
    apply five
    · exact (l x).mpr (.inr (.inr hx))
    · exact (l 1).mpr (.inl rfl)
    · exact (l 2).mpr (.inr (.inl rfl))
    · rcases hx with rfl|rfl <;> decide
    · rcases hx with rfl|rfl <;> decide
    · decide
  have aa := ll 10 (.inl rfl)
  have bb := ll 11 (.inr rfl)
  have cc' := five 5 12 7 8 9 ((u 12).mpr (.inr (.inr rfl))) ((u 7).mpr (.inl rfl))
    ((u 8).mpr (.inr (.inl rfl))) (by decide) (by decide) (by decide)
  refine ⟨?_,straightProof,?_,?_,?_,aa,bb,cc',fun x y => (liftProper x y).2.2,?_⟩
  · rintro ⟨x⟩ ⟨y⟩
    refine ⟨(liftProper _ _).1,(liftProper _ _).2.1,?_⟩
    rw [←ipt,←ipt,covP,covS]
    exact hi x y
  · refine ⟨dbl (pt 10) (by decide +kernel),
      midPt (pt 1) (pt 10) (pt 2) (by decide) (by decide) (by decide) (by decide),
      pt 0,pt 1,pt 2,pt 4,aa⟩
  · refine ⟨dbl (pt 11) (by decide +kernel),
      midPt (pt 1) (pt 11) (pt 2) (by decide) (by decide) (by decide) (by decide),
      pt 0,pt 1,pt 2,pt 4,bb⟩
  · refine ⟨dbl (pt 12) (by decide +kernel),
      midPt (pt 7) (pt 12) (pt 8) (by decide) (by decide) (by decide) (by decide),
      pt 5,pt 7,pt 8,pt 9,cc'⟩
  intro x
  rw [←rightPt x,rangeCode,marked,←hmiss,not_not]

theorem solution : Audit.A9821.claim_2 ↔ Audit.A9821s2.claim_1 :=
  ⟨eyesToEdges,edgesToEyes⟩

end Sub.S10718
