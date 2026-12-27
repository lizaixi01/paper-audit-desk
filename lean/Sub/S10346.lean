import Mathlib
import Audit.A8199

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10346

open Audit.A8199
open scoped Classical

variable {k r p t i j u d v : ℕ} {a : Shape}

theorem topEven (f : at₂ a i u) (lo : belowOdd a u) : u%2=0 := by
  by_contra bad
  have : u < u := lo _ (atMem f) (by dsimp; omega)
  omega

theorem noClose (c : C k r a) (hu : (u,d) ∈ a) (ev : u%2=0) : (u+2,d) ∉ a := by
  intro hw
  have := separated c hw hu (by omega)
  omega

theorem forcedMark (c : C k r a) (lo : belowOdd a (u+1)) (ev : u%2=0)
    (f : (u+2,v) ∈ a) (pd : 0 < d) (b : d ≤ v) (no : (u,d) ∉ a) :
    (u+2,d) ∈ a := by
  rcases b.eq_or_lt with e | lt
  · rwa [e]
  obtain ⟨y,hy,m,n⟩ := c.least _ f d pd lt
  change y ≤ u+2 at m
  change u+2 < y+2+(1-(u+2)%2) at n
  have ne : y ≠ u := fun e => no (e ▸ hy)
  have od : y ≠ u+1 := by
    intro e
    have : y < u+1 := lo _ hy (by dsimp; omega)
    omega
  have : y=u+2 := by omega
  rwa [this] at hy

theorem notZeroTag (f : at₂ a i u) (lo : belowOdd a u) (no : (u-1,1) ∉ a) :
    tag a i = 1 ∨ tag a i = 2 ∨ tag a i = 3 := by
  cases i with
  | zero => exact False.elim ((Nat.lt_irrefl 0) f.1)
  | succ i =>
    simp only [tag,start,f.2.2,lo,not_true_eq_false,ite_false,no]
    split_ifs <;> norm_num

theorem typeOneMatch (f : at₂ a i u) (lo : belowOdd a u) (w : tag a i = 1) :
    (start a i).2=u-2 := by
  cases i with
  | zero => exact False.elim ((Nat.lt_irrefl 0) f.1)
  | succ i =>
    simp only [tag,start,f.2.2,lo,not_true_eq_false,ite_false] at w ⊢
    split_ifs at w ⊢ <;> norm_num at *

theorem typeTwoMark (f : at₂ a i u) (lo : belowOdd a u) (w : tag a i = 2) :
    (u+2,1) ∈ a ∧ (start a (i-1)).2 ≠ u+2 := by
  cases i with
  | zero => exact False.elim ((Nat.lt_irrefl 0) f.1)
  | succ i =>
    simp only [tag,start,f.2.2,lo,not_true_eq_false,ite_false] at w
    split_ifs at w with _ eq <;> norm_num at w
    exact eq

theorem countSplit (u d : ℕ) (a : Shape) :
    (parts a).count u = a.count (u,d) + (parts (a.filter fun z => z.2 != d)).count u := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨v,m⟩ := x
    by_cases e : v=u <;> by_cases f : m=d <;>
      simp [parts,e,f] at * <;> omega

theorem countRowTwo (c : C k r a) (m : (u,2) ∈ a) :
    (parts a).count u = 1 + (parts (a.filter fun z => z.2 != 2)).count u := by
  have nodup : a.Nodup := c.ordered.imp (by
    intro x y h e
    subst y
    have := h.2.2 rfl
    omega)
  rw [countSplit u 2,List.count_eq_one_of_mem nodup m]

theorem countOther (c : C k r a) (m : (u,2) ∈ a) (v : ℕ) (e : v≠2) (mem : (u,v) ∈ a) :
    2 ≤ (parts a).count u := by
  have w : u ∈ parts (a.filter fun z => z.2 != 2) :=
    inParts.mpr ⟨v,List.mem_filter.mpr ⟨mem,by simpa⟩⟩
  rw [countRowTwo c m]
  have := List.count_pos_iff.mpr w
  omega


theorem eqBelow (h : EqualC k r p t a) (b : 2*t+2 ≤ u) : belowOdd a u :=
  fun x hx f => (h.largest.2 x hx f).trans_le b

theorem eqTypes (h : EqualC k r p t a) (f : at₂ a i u) (b : 2*t+4 ≤ u) :
    tag a i = 1 ∨ tag a i = 2 ∨ tag a i = 3 := by
  have lo := eqBelow h (u:=u) (by omega)
  have ev := topEven f lo
  apply notZeroTag f lo
  intro x
  have : u-1 < 2*t+2 := h.largest.2 _ x (by dsimp; omega)
  omega

theorem chainTwo (h : EqualC k r p t a) (b : 2*t+2 ≤ val₂ a p)
    (w : tag a p=2) (ci : chain a p i) : tag a i=2 := by
  have lo := eqBelow h b
  have induct (n q : ℕ) (e : p=q+n) (cq : chain a p q) : tag a q=2 := by
    induction n generalizing q with
    | zero =>
      rwa [show q=p by omega]
    | succ n ih =>
      obtain ⟨next,val⟩ := chainNext h.valid cq lo (by omega)
      have wn := ih (q+1) (by omega) next
      obtain ⟨z,l,lim,v⟩ := next
      have fn : at₂ a (q+1) (val₂ a (q+1)) := ⟨z,l.trans lim,rfl⟩
      have f : at₂ a q (val₂ a (q+1)+4) := ⟨cq.1,by omega,val⟩
      obtain ⟨m,no⟩ := typeTwoMark fn (eqBelow h (by omega)) wn
      rcases eqTypes h f (by omega) with one|two|three
      · have := typeOneMatch f (eqBelow h (by omega)) one
        rw [Nat.add_sub_cancel] at no
        omega
      · exact two
      have hi := (selfTag f (eqBelow h (by omega))).mp three
      have ev := topEven fn (eqBelow h (by omega))
      exact False.elim (noClose h.valid m (by omega) hi)
  exact induct (p-i) i (by have := ci.2.1; omega) ci

theorem runTwoGap (h : EqualC k r p t a) (f : at₂ a p (2*t+2))
    (w : tag a p=2) : val₂ a (runStart a p)+4 ∉ parts a := by
  have b := f.2.2
  have cs : chain a p (runStart a p) :=
    Nat.sInf_mem (s:={q | chain a p q}) ⟨p,f.1,le_rfl,f.2.1,by simp⟩
  have ts := chainTwo h b.ge w cs
  obtain ⟨z,l,lim,v⟩ := cs
  have fs : at₂ a (runStart a p) (val₂ a (runStart a p)) := ⟨z,l.trans lim,rfl⟩
  have lo := eqBelow h (u:=val₂ a (runStart a p)) (by omega)
  have ev := topEven fs lo
  have m := (typeTwoMark fs lo ts).1
  have no1 := noClose h.valid m (by omega)
  have no2 := noClose h.valid (atMem fs) ev
  intro seen
  obtain ⟨d,mem⟩ := inParts.mp seen
  have pos : 0 < d := (h.valid.bounds _ mem).2.1
  have ge : 2 ≤ d := by
    by_contra! lt
    have e : d=1 := by omega
    exact no1 (e ▸ mem)
  have upp := forcedMark h.valid (eqBelow h (by omega)) (by omega) mem (by decide) ge no2
  obtain ⟨i,fi⟩ := findVal upp
  have succ := consecutive h.valid fi fs lo
  have ci : chain a p i := by
    refine ⟨fi.1,by omega,lim,?_⟩
    rw [fi.2.2]
    omega
  have low : runStart a p ≤ i := Nat.sInf_le (s:={q | chain a p q}) ci
  omega


theorem shiftedThree (h : EqualC k r p t a) (f : at₂ a p (2*t+2))
    (w : tag a p=2) (e : i < runStart a p) (m : shifted a p i) : tag a i=3 := by
  have b := f.2.2
  have lo := eqBelow h b.ge
  have cs : chain a p (runStart a p) :=
    Nat.sInf_mem (s:={q | chain a p q}) ⟨p,f.1,le_rfl,f.2.1,by simp⟩
  obtain ⟨zs,ls,lim,vs⟩ := cs
  have induct (n q : ℕ) (diff : runStart a p=q+n) (lt : q < runStart a p)
      (sq : shifted a p q) : (val₂ a q,1) ∈ a := by
    induction n generalizing q with
    | zero => omega
    | succ n ih =>
      obtain ⟨z,l,_,v⟩ := sq
      have mem := valMem z (l.trans lim)
      have no : (val₂ a q-2,1) ∉ a := by
        by_cases e : q+1=runStart a p
        · have eq : val₂ a q-2=val₂ a (runStart a p)+4 := by omega
          rw [eq]
          exact fun m => runTwoGap h f w (inParts.mpr ⟨1,m⟩)
        have g := gapTotal h.valid (show 0 < q+1 by omega) (show q+1 ≤ p by omega) lim lo
        have ln := eqBelow h (u:=val₂ a (q+1)) (by omega)
        have step := strideFour h.valid z (show q < q+1 by omega) (by omega) ln
        have ev := topEven (show at₂ a (q+1) (val₂ a (q+1)) from ⟨by omega,by omega,rfl⟩) ln
        have ne : val₂ a (q+1) ≠ val₂ a p + 4*(p-(q+1)) := by
          intro eq
          have le : runStart a p ≤ q+1 := Nat.sInf_le (s:={b | chain a p b}) ⟨by omega,by omega,lim,eq⟩
          omega
        have next := ih (q+1) (by omega) (by omega) ⟨by omega,by omega,lim,by omega⟩
        rw [show val₂ a q-2=val₂ a (q+1)+2 by omega]
        exact noClose h.valid next ev
      have ev := topEven (show at₂ a q (val₂ a q) from ⟨z,l.trans lim,rfl⟩) (eqBelow h (by omega))
      have eq : val₂ a q-2+2=val₂ a q := by omega
      have m2 : (val₂ a q-2+2,2) ∈ a := by rwa [eq]
      have m1 := forcedMark h.valid (eqBelow h (by omega)) (by omega) m2 (by decide) (by decide) no
      rwa [eq] at m1
  obtain ⟨zi,li,_,vi⟩ := m
  apply (selfTag ⟨zi,li.trans lim,rfl⟩ (eqBelow h (by omega))).mpr
  exact induct (runStart a p-i) i (by omega) e ⟨zi,li,lim,vi⟩

theorem zeroAtNext (par : parameters k r) (h : EqualC k r p t a)
    (q : at₂ a (p+1) (2*t+2)) : tag a (p+1)=0 := by
  rcases (prove_claim_8 k r par a h.valid t h.largest).1 _ q with w|w
  · exact w
  have := uniqueAtIndex h.valid (h.two ⟨_,q,w⟩) q
  omega

theorem chainAcross (f : at₂ a p (2*t+6)) (q : at₂ a (p+1) (2*t+2)) (l : i ≤ p) :
    chain a (p+1) i ↔ chain a p i := by
  have := f.2.2
  have := q.2.2
  have := q.2.1
  unfold chain chainAt
  omega

theorem firstLow (par : parameters k r) (h : EqualC k r p t a)
    (q : at₂ a (p+1) (2*t+2)) : ∃ s, chain a (p+1) s ∧ ¬occurs a s ∧
      ∀ i, i < s → chain a (p+1) i → tag a i=3 := by
  let U := {i | chainAt a i (p+1) ∧ low a i}
  have w := zeroAtNext par h q
  have non : U.Nonempty := ⟨p+1,⟨q.1,le_rfl,q.2.1,by simp⟩,Or.inl w⟩
  have least : IsLeast U (sInf U) := ⟨Nat.sInf_mem non,fun _ m => Nat.sInf_le m⟩
  exact ⟨sInf U,least.1.1,prove_claim_9 k r par p t a h q _ least⟩

theorem threeNotOnce (h : EqualC k r p t a) (q : at₂ a (p+1) (2*t+2))
    (ci : chain a (p+1) i) (w : tag a i=3) : ¬singleAt a i := by
  obtain ⟨z,l,b,v⟩ := ci
  have := q.2.2
  have f : at₂ a i (val₂ a i) := ⟨z,l.trans b,rfl⟩
  have m := (selfTag f (eqBelow h (by omega))).mp w
  have := countOther h.valid (atMem f) 1 (by decide) m
  unfold singleAt
  omega


theorem beforeSingle (par : parameters k r) (h : EqualC k r p t a)
    (f : at₂ a p (2*t+6)) (q : at₂ a (p+1) (2*t+2)) (non : ∃ i, onceIn a p i)
    (clear : ∀ i, i < singleStart a p → chain a p i → occurs a i) :
    ¬occurs a (singleStart a p) ∧ ∀ i, i < singleStart a p → chain a p i → tag a i=3 := by
  have sm : onceIn a p (singleStart a p) := Nat.sInf_mem (s:={i | onceIn a p i}) non
  have le := sm.1.2.1
  obtain ⟨s,cs,no,tags⟩ := firstLow par h q
  have eq : s=singleStart a p := by
    rcases lt_trichotomy s (singleStart a p) with l|e|g
    · exact False.elim (no (clear s l ((chainAcross f q (by omega)).mp cs)))
    · exact e
    have eq := (chainAcross f q le).mpr sm.1
    exact False.elim (threeNotOnce h q eq (tags _ g eq) sm.2)
  subst s
  exact ⟨no,fun i l m => tags i l ((chainAcross f q m.2.1).mpr m)⟩

theorem coverQ (par : parameters k r) (h : EqualC k r p t a)
    (f : at₂ a p (2*t+6)) (q : at₂ a (p+1) (2*t+2)) :
    ∃ j, validCase j ∧ equalCase p t a j := by
  by_cases clear : ∀ i, chain a p i → occurs a i
  · obtain ⟨s,cs,no,tags⟩ := firstLow par h q
    have gt : p < s := by
      by_contra! le
      exact no (clear s ((chainAcross f q le).mp cs))
    have cp : chain a p p := ⟨f.1,le_rfl,f.2.1,by simp⟩
    have w := tags p gt ((chainAcross f q le_rfl).mpr cp)
    exact ⟨3,by unfold validCase; decide,f,w,q,clear⟩
  by_cases non : ∃ i, onceIn a p i
  · by_cases hole' : ∃ i, i < singleStart a p ∧ hole a p i
    · exact ⟨12,by unfold validCase; decide,f,q,non,hole'⟩
    have all (i) (l : i < singleStart a p) (ci : chain a p i) : occurs a i := by
      by_contra no
      exact hole' ⟨i,l,ci,no⟩
    have tags := (beforeSingle par h f q non all).2
    exact ⟨10,by unfold validCase; decide,f,q,non,fun i l m => ⟨tags i l m,all i l m⟩⟩
  have least (i) (m : onceIn a (p+1) i) : p+1 ≤ i := by
    by_contra! lt
    exact non ⟨i,(chainAcross f q (by omega)).mp m.1,m.2⟩
  obtain ⟨s,cs,once⟩ := (h.zero ⟨_,q,zeroAtNext par h q⟩).2
  have e := le_antisymm cs.2.1 (least s ⟨cs,once⟩)
  subst s
  push Not at clear
  obtain ⟨i,ci,no⟩ := clear
  have l := ci.2.1
  exact ⟨7,by unfold validCase; decide,f,q,⟨⟨cs,once⟩,fun {i} m => least i m⟩,i,
    by omega,(chainAcross f q l).mpr ci,no⟩

theorem coverR (h : EqualC k r p t a) (f : at₂ a p (2*t+6))
    (b : val₂ a (p+1)<2*t+2) : ∃ j, validCase j ∧ equalCase p t a j := by
  rcases eqTypes h f (by omega) with one|two|three
  · exact ⟨4,by unfold validCase; decide,f,Or.inl one,b,fun w => by omega⟩
  · by_cases every : ∀ i, chain a p i → 2 ≤ (parts a).count (val₂ a i+2)
    · exact ⟨2,by unfold validCase; decide,f,Or.inl two,b,fun _ => every⟩
    push Not at every
    obtain ⟨i,ci,lt⟩ := every
    have eq := f.2.2
    have ti := chainTwo h (by omega) two ci
    obtain ⟨z,l,lim,v⟩ := ci
    have fi : at₂ a i (val₂ a i) := ⟨z,l.trans lim,rfl⟩
    have m := (typeTwoMark fi (eqBelow h (by omega)) ti).1
    have pos := List.count_pos_iff.mpr (inParts.mpr ⟨1,m⟩)
    exact ⟨4,by unfold validCase; decide,f,Or.inr two,b,fun _ => ⟨i,⟨z,l,lim,v⟩,by omega⟩⟩
  exact ⟨2,by unfold validCase; decide,f,Or.inr three,b,fun w => by omega⟩

theorem coverEqual (par : parameters k r) (h : EqualC k r p t a) :
    ∃ j, validCase j ∧ equalCase p t a j := by
  by_cases big : aboveAt a p (2*t+8)
  · exact ⟨1,by unfold validCase; decide,big⟩
  have pos : 0 < p := Nat.pos_of_ne_zero (fun e => big (Or.inl e))
  have l := h.left
  unfold aboveAt at big l
  have fp : at₂ a p (val₂ a p) := ⟨pos,h.limit,rfl⟩
  have ev := topEven fp (eqBelow h (by omega))
  have cases : val₂ a p=2*t+6 ∨ val₂ a p=2*t+4 ∨ val₂ a p=2*t+2 := by omega
  rcases cases with e|e|e
  · have f : at₂ a p (2*t+6) := ⟨pos,h.limit,e⟩
    rcases h.right.lt_or_eq with lt|eq
    · exact coverR h f lt
    have b : p+1 ≤ n₂ a := by
      by_contra! bad
      have := valOut bad
      omega
    exact coverQ par h f ⟨by omega,b,eq⟩
  · have f : at₂ a p (2*t+4) := ⟨pos,h.limit,e⟩
    have w := (prove_claim_8 k r par a h.valid t h.largest).2 p f
    by_cases full : ∀ i, chain a p i → occurs a i
    · exact ⟨5,by unfold validCase; decide,f,w,full⟩
    push Not at full
    obtain ⟨j,m⟩ := inParts.mp h.largest.1
    have posj : 0 < j := (h.valid.bounds _ m).2.1
    have lim := h.mark j m
    have : j=1 ∨ j=2 := by omega
    rcases this with rfl|rfl
    · exact ⟨6,by unfold validCase; decide,f,w,m,full⟩
    exact ⟨8,by unfold validCase; decide,f,w,m,full⟩
  have f : at₂ a p (2*t+2) := ⟨pos,h.limit,e⟩
  have w : tag a p=2 := by
    rcases (prove_claim_8 k r par a h.valid t h.largest).1 p f with z|w
    · have := uniqueAtIndex h.valid f (h.zero ⟨p,f,z⟩).1
      omega
    exact w
  by_cases all : ∀ i, i < runStart a p → shifted a p i → occurs a i
  · exact ⟨9,by unfold validCase; decide,f,fun i l ci => ⟨shiftedThree h f w l ci,all i l ci⟩⟩
  push Not at all
  obtain ⟨i,lt,ci,no⟩ := all
  exact ⟨11,by unfold validCase; decide,f,i,lt,ci,shiftedThree h f w lt ci,no⟩


theorem edgeNext (par : parameters k r) (h : EqualC k r p t a) (l : aboveAt a p (2*t+4))
    (m : (2*t+2,2) ∈ a) : at₂ a (p+1) (2*t+2) := by
  obtain ⟨i,fi⟩ := findVal m
  rcases (prove_claim_8 k r par a h.valid t h.largest).1 i fi with z|w
  · exact (h.zero ⟨i,fi,z⟩).1
  have f := h.two ⟨i,fi,w⟩
  have := f.1
  have := f.2.2
  unfold aboveAt at l
  omega

theorem edgeAtSix (par : parameters k r) (h : EqualC k r p t a) (l : aboveAt a p (2*t+6))
    (m : 2*t+2 ∈ parts a) : at₂ a (p+1) (2*t+2) := by
  unfold aboveAt at l
  apply edgeNext par h (by unfold aboveAt; omega)
  by_contra miss
  have f := (h.missing m miss).1
  have := f.1
  have := f.2.2
  omega

theorem edgeSingle (par : parameters k r) (h : EqualC k r p t a)
    (q : at₂ a (p+1) (2*t+2))
    (none : ∀ i, i < p+1 → chain a (p+1) i → occurs a i) :
    (parts a).count (2*t+2) = 1 ∧ 2*t+4 ∉ parts a := by
  obtain ⟨s,cs,no,tags⟩ := firstLow par h q
  have eq : s=p+1 := le_antisymm cs.2.1 (le_of_not_gt fun lt => no (none _ lt cs))
  subst s
  obtain ⟨i,ci,w⟩ := (h.zero ⟨_,q,zeroAtNext par h q⟩).2
  have e : i=p+1 := le_antisymm ci.2.1
    (le_of_not_gt fun lt => threeNotOnce h q ci (tags _ lt ci) w)
  subst i
  unfold occurs at no
  rw [q.2.2] at w no
  exact ⟨w,no⟩

theorem noFour (h : EqualC k r p t a) (l : aboveAt a p (2*t+6)) : (2*t+4,2) ∉ a := by
  intro m
  obtain ⟨i,f⟩ := findVal m
  have z := f.1
  have e := f.2.2
  rcases le_or_gt i p with le|gt
  · have := spanGap h.valid z le h.limit
    unfold aboveAt at l
    omega
  have := spanGap h.valid (show 0 < p+1 by omega) gt f.2.1
  have := h.right
  omega

theorem earlyEqualLaw (par : parameters k r) (h : EqualC k r p t a)
    (l : aboveAt a p (2*t+6)) (early : j ≤ 3)
    (none : at₂ a (p+1) (2*t+2) → ∀ i, i < p+1 → chain a (p+1) i → occurs a i) :
    indexLaw t j (2*t+2) a true := by
  have no : ¬ (2*t+2 ∈ parts a ∧ 2*t+4 ∈ parts a) := by
    rintro ⟨b,c⟩
    have q := edgeAtSix par h l b
    exact (edgeSingle par h q (none q)).2 c
  refine ⟨no,fun _ => ⟨?_,?_,no⟩,fun z => by omega,fun z => by omega⟩
  · intro v m
    have q := edgeAtSix par h l (inParts.mpr ⟨v,m⟩)
    have cnt := (edgeSingle par h q (none q)).1
    change v=2
    by_contra ne
    have := countOther h.valid (atMem q) v ne m
    omega
  intro v m
  have pos : 0 < v := (h.valid.bounds _ m).2.1
  have miss : (2*t+2,2) ∉ a := fun f => no ⟨inParts.mpr ⟨2,f⟩,inParts.mpr ⟨v,m⟩⟩
  by_contra ne
  exact noFour h l (forcedMark h.valid (eqBelow h (by omega)) (by omega) m
    (by decide) (by omega) miss)

theorem earlyEqual (par : parameters k r) (h : EqualC k r p t a) (l : 1 ≤ j)
    (u : j ≤ 3) (s : equalCase p t a j) : indexLaw t j (2*t+2) a true := by
  interval_cases j
  · have large : aboveAt a p (2*t+8) := s
    unfold aboveAt at large
    refine earlyEqualLaw par h (by unfold aboveAt; omega) (by decide) ?_
    intro q i lt ci
    have b := q.2.2
    have lo := eqBelow h b.ge
    have step := chainNext h.valid ci lo lt
    have z := ci.1
    have lower := gapTotal h.valid z (show i ≤ p by omega) h.limit
      (eqBelow h (by omega))
    have := ci.2.2.2
    omega
  · have f : at₂ a p (2*t+6) := s.1
    refine earlyEqualLaw par h (Or.inr f.2.2.ge) (by decide) ?_
    intro q
    have lt : val₂ a (p+1) < 2*t+2 := s.2.2.1
    have := q.2.2
    omega
  have f : at₂ a p (2*t+6) := s.1
  refine earlyEqualLaw par h (Or.inr f.2.2.ge) (by decide) ?_
  intro q i lt ci
  exact s.2.2.2 i ((chainAcross f q (by omega)).mp ci)

theorem midEqual (par : parameters k r) (h : EqualC k r p t a) (l : 4 ≤ j)
    (u : j ≤ 5) (s : equalCase p t a j) : 2*t+2 ∉ parts a := by
  intro seen
  interval_cases j
  · have f : at₂ a p (2*t+6) := s.1
    have lt : val₂ a (p+1) < 2*t+2 := s.2.2.1
    have := (edgeAtSix par h (Or.inr f.2.2.ge) seen).2.2
    omega
  have f : at₂ a p (2*t+4) := s.1
  have miss : (2*t+2,2) ∉ a := by
    intro m
    exact noClose h.valid m (by omega) (atMem f)
  obtain ⟨i,ci,no⟩ := (h.missing seen miss).2.2
  exact no (s.2.2 i ci)


theorem missingDiv (non : ∃ i, hole a p i) :
    val₂ a (sInf {i | hole a p i})+2 ∉ parts a := by
  have m : hole a p (sInf {i | hole a p i}) := Nat.sInf_mem (s:={i | hole a p i}) non
  exact m.2

theorem lateEqual (par : parameters k r) (h : EqualC k r p t a) (l : 6 ≤ j)
    (u : j ≤ 12) (s : equalCase p t a j) : divIdx p t a j+2 ∉ parts a := by
  interval_cases j
  · exact missingDiv s.2.2.2
  · obtain ⟨i,lt,ci,no⟩ := s.2.2.2
    exact missingDiv (p:=p) ⟨i,(chainAcross s.1 s.2.1 (by omega)).mp ci,no⟩
  · exact missingDiv s.2.2.2
  · have f : at₂ a p (2*t+2) := s.1
    rcases (prove_claim_8 k r par a h.valid t h.largest).1 p f with z|w
    · have := uniqueAtIndex h.valid f (h.zero ⟨p,f,z⟩).1
      omega
    exact runTwoGap h f w
  · exact (beforeSingle par h s.1 s.2.1 s.2.2.1 (fun i lt ci => (s.2.2.2 i lt ci).2)).1
  · obtain ⟨i,_,ci,_,no⟩ := s.2
    let U := {q | shifted a p q ∧ ¬occurs a q}
    have m : sInf U ∈ U := Nat.sInf_mem ⟨i,ci,no⟩
    exact m.2
  obtain ⟨i,_,hi⟩ := s.2.2.2
  exact missingDiv (p:=p) ⟨i,hi⟩

-- [REPAIR] SAFE_GENERALIZATION: The frozen statement also proves the twelve-case cover
-- of C_= asserted at TeX L615-L616, alongside every conclusion of Proposition 2.15.
theorem prove_claim_19 : Audit.A8199.claim_19 := by
  intro k r par p t a h
  refine ⟨coverEqual par h,?_⟩
  rintro j ⟨l,u⟩ s
  by_cases late : 6 ≤ j
  · have no := lateEqual par h late u s
    exact ⟨fun x => no x.2,fun z => by omega,fun _ z => by omega,fun _ => no⟩
  have early : j ≤ 5 := by omega
  rw [divIdx,ite_eq_left early]
  by_cases top : j ≤ 3
  · exact earlyEqual par h l top s
  have no := midEqual par h (by omega) early s
  exact ⟨fun x => no x.1,fun z => by omega,fun _ _ => no,fun z => by omega⟩

end Sub.S10346
