import Mathlib
import Audit.A8199

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10345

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

theorem topCluster (f : at₂ a p u) : cluster a p (firstCl a p) := by
  have non : {i | cluster a p i}.Nonempty :=
    ⟨p,⟨f.1,le_rfl,f.2.1,by simp⟩,fun j l u => by rw [le_antisymm u l]⟩
  exact Nat.sInf_mem non

theorem clusterBreak (cl : cluster a p (firstCl a p)) (pred : j+1=firstCl a p)
    (f : at₂ a j (val₂ a (firstCl a p)+4)) (eq : tag a j=tag a p) : False := by
  obtain ⟨⟨_,lim,b,v⟩,tags⟩ := cl
  have old : cluster a p j := by
    refine ⟨⟨f.1,by omega,b,?_⟩,?_⟩
    · rw [f.2.2]
      omega
    intro m le hj
    by_cases g : m=j
    · rwa [g]
    exact tags m (by omega) hj
  have mn : firstCl a p ≤ j := Nat.sInf_le (s := {i | cluster a p i}) old
  omega


theorem aboveSmall (h : Small k r p t a) (b : 2*t+1 ≤ u) : belowOdd a u :=
  fun z hz o => (h.odd z hz o).trans_le b

theorem typesSmall (h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u) :
    tag a i = 1 ∨ tag a i = 2 ∨ tag a i = 3 := by
  have lo := aboveSmall h (u:=u) (by omega)
  have ev := topEven f lo
  apply notZeroTag f lo
  intro x
  have : u-1 < 2*t+1 := h.odd _ x (by dsimp; omega)
  omega

theorem clusterInfo (_h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u) :
    let s := firstCl a i
    at₂ a s (val₂ a s) ∧ 2*t+2 ≤ val₂ a s ∧ tag a s = tag a i := by
  obtain ⟨⟨pos,lim,w,v⟩,tags⟩ := topCluster f
  have := f.2.2
  exact ⟨⟨pos,lim.trans w,rfl⟩,by omega,tags _ le_rfl lim⟩

theorem clusterOneGap (h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u)
    (w : tag a i = 1) : val₂ a (firstCl a i)+2 ∉ parts a := by
  let s := firstCl a i
  let x := val₂ a s
  obtain ⟨fs,bs,ts⟩ := clusterInfo h f b
  have lo := aboveSmall h (u:=x) (by dsimp [x,s]; omega)
  have ev := topEven fs lo
  have w1 : tag a s = 1 := ts.trans w
  have no : (x,1) ∉ a := by
    intro e
    have eq := (selfTag fs lo).mpr e
    exact (by norm_num : (3:ℤ) ≠ 1) (eq.symm.trans w1)
  intro occurs
  obtain ⟨v,m⟩ := inParts.mp occurs
  have pos : 0 < v := (h.valid.bounds _ m).2.1
  have plus := forcedMark h.valid (aboveSmall h (by omega)) ev m (by decide) pos no
  have used : (start a (s-1)).2 = x+2 := by
    by_contra free
    have e : s-1+1=s := Nat.sub_add_cancel fs.1
    have up : high a (s-1+1) := upTag (by rwa [e]) (by rwa [e]) (by rwa [e])
    rw [e] at up
    exact disjointTags (Or.inr w1) up
  have ps : 0 < s-1 := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,start] at used
    dsimp at used
    omega
  have g : x+4 ≤ val₂ a (s-1) :=
    strideFour h.valid ps (by have : 0 < s := fs.1; omega) fs.2.1 lo
  obtain ⟨rng,eq⟩ := matchRange ps (aboveSmall h (by dsimp [x] at g; dsimp [s] at g ⊢; omega))
  have e : s-1+1=s := Nat.sub_add_cancel fs.1
  exact clusterBreak (topCluster f) e
    ⟨ps,le_trans (Nat.sub_le _ _) fs.2.1,show val₂ a (s-1)=x+4 by omega⟩
    ((eq (by omega)).trans w.symm)

theorem clusterTwoGap (h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u)
    (w : tag a i = 2) : val₂ a (firstCl a i)+4 ∉ parts a := by
  let s := firstCl a i
  let x := val₂ a s
  obtain ⟨fs,bs,ts⟩ := clusterInfo h f b
  change 2*t+2 ≤ x at bs
  have lo := aboveSmall h (u:=x) (by omega)
  have ev : x%2=0 := topEven fs lo
  obtain ⟨plus,free⟩ := typeTwoMark fs lo (ts.trans w)
  have no1 := noClose h.valid plus (show (x+2)%2=0 by omega)
  have no2 := noClose h.valid (atMem fs) ev
  intro occurs
  obtain ⟨v,m⟩ := inParts.mp occurs
  have pos : 0 < v := (h.valid.bounds _ m).2.1
  have mv : 2 ≤ v := by
    by_contra! lt
    have e : v=1 := by omega
    exact no1 (e ▸ m)
  have m2 : (x+4,2) ∈ a :=
    forcedMark h.valid (aboveSmall h (u:=x+2+1) (by omega)) (by omega) m (by decide) mv no2
  obtain ⟨j,fj⟩ := findVal m2
  have succ : j+1=s := consecutive h.valid fj fs lo
  rcases typesSmall h fj (by omega) with one|two|three
  · have e := typeOneMatch fj (aboveSmall h (by omega)) one
    apply free
    change (start a (s-1)).2=x+2
    rw [←succ,Nat.add_sub_cancel,e]
    omega
  · exact clusterBreak (topCluster f) succ fj (two.trans w.symm)
  exact no1 ((selfTag fj (aboveSmall h (by omega))).mp three)


theorem clusterThreeNext (h : Small k r p t a) (f : at₂ a p (2*t+2))
    (w : tag a p = 3) :
    let s := firstCl a p
    let x := val₂ a s
    x+4 ∈ parts a → x+6 ∈ parts a →
    at₂ a (s-1) (x+6) ∧ (tag a (s-1)=1 ∨ tag a (s-1)=2) := by
  let s := firstCl a p
  let x := val₂ a s
  obtain ⟨fs,bs,ts⟩ := clusterInfo h f le_rfl
  change 2*t+2 ≤ x at bs
  have lo := aboveSmall h (u:=x) (by omega)
  have ev : x%2=0 := topEven fs lo
  have x1 := (selfTag fs lo).mp (ts.trans w)
  have no1 := noClose h.valid x1 ev
  have no2 := noClose h.valid (atMem fs) ev
  have only (v) (hv : (x+4,v) ∈ a) : v=1 := by
    have pos : 0 < v := (h.valid.bounds _ hv).2.1
    by_contra ne
    have lo' := aboveSmall h (u:=x+2+1) (by omega)
    have a1 := forcedMark h.valid lo' (by omega) hv (by decide) pos no1
    have a2 := forcedMark h.valid lo' (by omega) hv (by decide) (by omega) no2
    obtain ⟨j,fj⟩ := findVal a2
    have succ : j+1=s := consecutive h.valid fj fs lo
    have tj := (selfTag fj (aboveSmall h (by omega))).mpr a1
    exact clusterBreak (topCluster f) succ fj (tj.trans w.symm)
  dsimp only
  intro b4 b6
  obtain ⟨v,m⟩ := inParts.mp b4
  obtain ⟨d,n⟩ := inParts.mp b6
  have eq := only v m
  subst v
  have no := noClose h.valid m (show (x+4)%2=0 by omega)
  have pd : 0 < d := (h.valid.bounds _ n).2.1
  have mv : 2 ≤ d := by
    by_contra! lt
    have e : d=1 := by omega
    exact no (e ▸ n)
  have n2 : (x+6,2) ∈ a :=
    forcedMark h.valid (aboveSmall h (u:=x+4+1) (by omega)) (by omega) n (by decide) mv
      (fun h2 => (by decide : 2 ≠ 1) (only 2 h2))
  obtain ⟨j,fj⟩ := findVal n2
  have succ : j+1=s := by
    have z := fj.1
    have z' : 0 < s := fs.1
    have e := fj.2.2
    have defx : val₂ a s=x := rfl
    rcases le_or_gt s j with le|lt
    · have := spanGap h.valid z' le fj.2.1
      omega
    have := gapTotal h.valid z lt.le fs.2.1 lo
    omega
  have eq : s-1=j := by omega
  change at₂ a (s-1) (x+6) ∧ (tag a (s-1)=1 ∨ tag a (s-1)=2)
  rw [eq]
  refine ⟨fj,?_⟩
  rcases typesSmall h fj (by omega) with one|two|three
  · exact Or.inl one
  · exact Or.inr two
  exact False.elim (no ((selfTag fj (aboveSmall h (by omega))).mp three))

theorem smallCaseCover (par : parameters k r) (h : Small k r p t a) :
    ∃ j, validCase j ∧ smallCase p t a j := by
  by_cases large : aboveAt a p (2*t+6)
  · by_cases first : smallCase p t a 1
    · exact ⟨1,by unfold validCase; decide,first⟩
    have f : at₂ a p (2*t+6) := by
      by_contra miss
      exact first ⟨large,fun e => False.elim (miss e)⟩
    have highMany (up : high a p) : many a (2*t+6) := by
      by_contra absent
      exact first ⟨large,fun _ => ⟨up,absent⟩⟩
    by_cases small : 2*t+2 ∈ parts a
    · have no : (2*t+4,1) ∉ a :=
        fun m => prove_claim_5 k r par p t a h large ⟨small,inParts.mpr ⟨1,m⟩⟩
      have m := forcedMark h.valid (aboveSmall h (by omega)) (by omega) (atMem f)
        (by decide) (by decide) no
      have w := (selfTag f (aboveSmall h (by omega))).mpr m
      exact ⟨3,by unfold validCase; decide,f,w,small,highMany (Or.inr w)⟩
    exact ⟨2,by unfold validCase; decide,f,small,highMany⟩
  have pos : 0 < p := Nat.pos_of_ne_zero (fun e => large (Or.inl e))
  have ev := topEven (show at₂ a p (val₂ a p) from ⟨pos,h.limit,rfl⟩)
    (aboveSmall h (by have := h.left; unfold aboveAt at this; omega))
  have choices : val₂ a p=2*t+4 ∨ val₂ a p=2*t+2 := by
    have left := h.left
    unfold aboveAt at left large
    omega
  rcases choices with e|e
  · have f : at₂ a p (2*t+4) := ⟨pos,h.limit,e⟩
    rcases typesSmall h f (by omega) with z|z|z
    · exact ⟨6,by unfold validCase; decide,f,z⟩
    · exact ⟨7,by unfold validCase; decide,f,z⟩
    by_cases many4 : many a (2*t+4)
    · exact ⟨5,by unfold validCase; decide,f,z,many4⟩
    exact ⟨4,by unfold validCase; decide,f,z,many4⟩
  have f : at₂ a p (2*t+2) := ⟨pos,h.limit,e⟩
  rcases h.up f with z|z
  · exact ⟨8,by unfold validCase; decide,f,z⟩
  by_cases b4 : val₂ a (firstCl a p)+4 ∈ parts a
  · by_cases b6 : val₂ a (firstCl a p)+6 ∈ parts a
    · obtain ⟨u,w|w⟩ := clusterThreeNext h f z b4 b6
      · exact ⟨11,by unfold validCase; decide,f,z,u,w⟩
      exact ⟨12,by unfold validCase; decide,f,z,u,w⟩
    exact ⟨10,by unfold validCase; decide,f,z,b4,b6⟩
  exact ⟨9,by unfold validCase; decide,f,z,b4⟩


theorem smallMissing (h : Small k r p t a) (f : at₂ a p (2*t+4))
    (w : tag a p=3) : 2*t+2 ∉ parts a := by
  have x1 := (selfTag f (aboveSmall h (by omega))).mp w
  have x2 := atMem f
  have no (d) (m : (2*t+4,d) ∈ a) : (2*t+2,d) ∉ a := by
    intro u
    exact noClose h.valid u (by omega) m
  intro seen
  obtain ⟨v,m⟩ := inParts.mp seen
  have pos : 0 < v := (h.valid.bounds _ m).2.1
  have pv : 2 ≤ v := by
    by_contra! lt
    have e : v=1 := by omega
    exact no 1 x1 (e ▸ m)
  have both (d) (l : 0 < d) (u : d ≤ v) (m' : (2*t+4,d) ∈ a) : (2*t,d) ∈ a := by
    by_contra bad
    exact no d m' (forcedMark h.valid h.odd (by omega) m l u bad)
  have y1 := both 1 (by decide) pos x1
  have y2 := both 2 (by decide) pv x2
  obtain ⟨j,fj⟩ := findVal y2
  have lo : belowOdd a (2*t) := by
    intro z hz o
    have := h.odd _ hz o
    omega
  have adj := consecutive h.valid f fj lo
  subst j
  exact disjointTags (h.down fj) (Or.inr ((selfTag fj lo).mpr y1))

theorem lateGap (h : Small k r p t a) (l : 6 ≤ j) (u : j ≤ 12)
    (s : smallCase p t a j) : insIdx p t a j+2 ∉ parts a := by
  interval_cases j
  · exact clusterOneGap h s.1 (by omega) s.2
  · exact clusterTwoGap h s.1 (by omega) s.2
  · exact clusterTwoGap h s.1 le_rfl s.2
  · exact s.2.2
  · exact s.2.2.2
  · have b := (clusterInfo h s.1 le_rfl).2.1
    exact clusterOneGap h s.2.2.1 (by omega) s.2.2.2
  have b := (clusterInfo h s.1 le_rfl).2.1
  exact clusterTwoGap h s.2.2.1 (by omega) s.2.2.2

-- [REPAIR] SAFE_GENERALIZATION: The frozen statement also proves the twelve-case cover
-- of C_< asserted at TeX L419-L420. This adds a conclusion and retains all of Proposition 2.9.
theorem prove_claim_18 : Audit.A8199.claim_18 := by
  intro k r par p t a h
  refine ⟨smallCaseCover par h,?_⟩
  rintro j ⟨l,u⟩ s
  by_cases late : 6 ≤ j
  · have no := lateGap h late u s
    exact ⟨fun x => no x.2,fun z => by omega,fun _ z => by omega,fun _ => no⟩
  have early : j ≤ 5 := by omega
  rw [insIdx,ite_eq_left early]
  by_cases top : j ≤ 3
  · have b : aboveAt a p (2*t+6) := by
      interval_cases j
      · exact s.1
      · exact Or.inr s.1.2.2.ge
      exact Or.inr s.1.2.2.ge
    have no := prove_claim_5 k r par p t a h b
    obtain ⟨x,y⟩ := prove_claim_4 k r par p t a h b
    refine ⟨no,fun _ => ⟨?_,?_,no⟩,fun z => by omega,fun z => by omega⟩
    · intro v m
      have pos : 0 < v := (h.valid.bounds _ m).2.1
      exact le_antisymm (x v m) pos
    intro v m
    have pos : 0 < v := (h.valid.bounds _ m).2.1
    exact le_antisymm (y v m) pos
  have b : 4 ≤ j := by omega
  have no : 2*t+2 ∉ parts a := by
    interval_cases j <;> exact smallMissing h s.1 s.2.1
  exact ⟨fun x => no x.1,fun z => by omega,fun _ _ => no,fun z => by omega⟩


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

theorem countTop (c : C k r a) (m : (u,2) ∈ a) (h : ¬many a u) :
    (parts a).count u ≤ 2 := by
  rw [countRowTwo c m]
  have w : (parts (a.filter fun z => z.2 != 2)).count u ≤ 1 := by
    apply oneCopy (d:=1) (c.ordered.filter _)
    intro v x
    obtain ⟨mem,ne⟩ := List.mem_filter.mp x
    have pos : 0 < v := (c.bounds _ mem).2.1
    have le : v ≤ 2 := le_of_not_gt (fun l => h ⟨v,l,mem⟩)
    have : v ≠ 2 := by simpa using ne
    omega
  omega

theorem typeTwoCount (h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u)
    (w : tag a i=2) (none : ¬many a u) : (parts a).count u = 1 := by
  have z := List.count_pos_iff.mpr (inParts.mpr ⟨2,atMem f⟩)
  have s : (parts a).count u ≤ 1 := by
    apply oneCopy (d:=2) h.valid.ordered
    intro v m
    have pos : 0 < v := (h.valid.bounds _ m).2.1
    have le : v ≤ 2 := le_of_not_gt (fun l => none ⟨v,l,m⟩)
    by_contra ne
    have e : v=1 := by omega
    subst v
    have := (selfTag f (aboveSmall h (by omega))).mpr m
    omega
  omega

theorem typeThreeCount (h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u)
    (w : tag a i=3) (none : ¬many a u) : (parts a).count u = 2 := by
  have m := (selfTag f (aboveSmall h (by omega))).mp w
  exact le_antisymm (countTop h.valid (atMem f) none)
    (countOther h.valid (atMem f) 1 (by decide) m)

theorem oneBlock (h : Small k r p t a) (z : 0 < i) (b : i ≤ n₂ a)
    (l : 2*t+2 ≤ val₂ a i) : ∃ d, blockKind true a i i d := by
  have ch : chainAt a i i := ⟨z,le_rfl,b,by simp⟩
  have f : at₂ a i (val₂ a i) := ⟨z,b,rfl⟩
  rcases typesSmall h f l with one|two|three
  · exact ⟨2,ch,fun q g j => (le_antisymm j g).symm ▸ one⟩
  · by_cases many' : many a (val₂ a i)
    · obtain ⟨v,x,m⟩ := many'
      refine ⟨4,ch,?_⟩
      intro q g j
      rw [le_antisymm j g]
      exact ⟨two,countOther h.valid (atMem f) v x.ne' m⟩
    exact ⟨3,ch,(fun q g j => (le_antisymm j g).symm ▸ two),typeTwoCount h f l two many'⟩
  by_cases many' : many a (val₂ a i)
  · refine ⟨1,ch,?_⟩
    intro q g j
    rw [le_antisymm j g]
    exact ⟨three,many'⟩
  exact ⟨5,ch,(fun q g j => (le_antisymm j g).symm ▸ three),typeThreeCount h f l three many'⟩


theorem layoutUp (h : Small k r p t a) (l : ℕ) (b : l ≤ n₂ a)
    (above : ∀ i, 0 < i → i ≤ l → 2*t+2 ≤ val₂ a i) : ∃ B, layout true a l B := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases z : l=0
    · exact ⟨fun _ => (0,0,0),fun n p q => by omega⟩
    let S := {q | ∃ d, blockKind true a q l d}
    have non : S.Nonempty := ⟨l,oneBlock h (by omega) b (above l (by omega) le_rfl)⟩
    let i := sInf S
    obtain ⟨d,hd⟩ := show ∃ d, blockKind true a i l d from Nat.sInf_mem non
    have pi := hd.1.1
    have il := hd.1.2.1
    obtain ⟨B,hB⟩ := ih (i-1) (by omega) (by omega) (fun j x y => above j x (by omega))
    refine ⟨fun q => if i ≤ q then (i,l,d) else B q,?_⟩
    intro q x y
    by_cases up : i ≤ q
    · refine ⟨i,l,d,ite_eq_left up,up,y,le_rfl,hd,fun n r _ => ite_eq_left r,?_⟩
      exact fun u v hv => Nat.sInf_le (s:=S) ⟨v,hv⟩
    obtain ⟨j,u,v,e,x',y',f,g,m,win⟩ := hB q x (by omega)
    refine ⟨j,u,v,?_,x',y',by omega,g,?_,win⟩
    · simpa [up] using e
    intro n s w
    have lt : ¬ i ≤ n := by omega
    exact (ite_eq_right lt).trans (m n s w)

theorem lastDescription (h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u) :
    let K := lastKind true a i
    (K 1 ∧ tag a i=3 ∧ many a u) ∨ (K 2 ∧ tag a i=1) ∨
    (K 3 ∧ tag a i=2 ∧ (parts a).count u=1) ∨ (K 4 ∧ tag a i=2 ∧ 2 ≤ (parts a).count u) ∨
    (K 5 ∧ tag a i=3 ∧ (parts a).count u=2) := by
  have above (q) (z : 0 < q) (l : q ≤ i) : 2*t+2 ≤ val₂ a q := by
    have := spanGap h.valid z l f.2.1
    have := f.2.2
    omega
  obtain ⟨B,hB⟩ := layoutUp h i f.2.1 above
  obtain ⟨j,v,d,e,jl,iv,vi,g,_⟩ := hB i f.1 le_rfl
  have eq := le_antisymm vi iv
  subst v
  have hk : lastKind true a i d := ⟨f.1,le_rfl,B,hB,by rw [e]⟩
  dsimp only
  have gd := g.2
  simp only [↓reduceIte] at gd
  split at gd
  · exact Or.inl ⟨hk, by rw [←f.2.2]; exact gd i jl le_rfl⟩
  · exact Or.inr (Or.inl ⟨hk,gd i jl le_rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hk,gd.1 i jl le_rfl,by rw [←f.2.2]; exact gd.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk,by rw [←f.2.2]; exact gd i jl le_rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hk,gd.1 i jl le_rfl,by rw [←f.2.2]; exact gd.2⟩)))
  exact False.elim gd


theorem threeMany (h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u)
    (w : tag a i=3) (m : many a u) : 3 ≤ (parts a).count u := by
  obtain ⟨v,l,mv⟩ := m
  have m1 := (selfTag f (aboveSmall h (by omega))).mp w
  let a' := a.filter fun z => z.2 != 2
  have t1 : 0 < a'.count (u,1) := List.count_pos_iff.mpr (List.mem_filter.mpr ⟨m1,by simp⟩)
  have tv : 0 < (parts (a'.filter fun z => z.2 != 1)).count u :=
    List.count_pos_iff.mpr (inParts.mpr ⟨v,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨mv,by simp; omega⟩,by simp; omega⟩⟩)
  rw [countRowTwo h.valid (atMem f)]
  change 3 ≤ 1+(parts a').count u
  rw [countSplit u 1]
  omega

theorem lastThree (h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u)
    (w : tag a i=3) :
    (many a u → lastKind true a i 1) ∧ (¬many a u → lastKind true a i 5) := by
  rcases lastDescription h f b with ⟨k,_,m⟩|⟨_,t1⟩|⟨_,t2,_⟩|⟨_,t2,_⟩|⟨k,_,n⟩
  · exact ⟨fun _ => k,fun no => False.elim (no m)⟩
  · omega
  · omega
  · omega
  exact ⟨fun m => False.elim (by have := threeMany h f b w m; omega),fun _ => k⟩

theorem lastGood (h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u)
    (w : high a i) (n : ¬many a u) : lastKind true a i 3 ∨ lastKind true a i 5 := by
  unfold high at w
  rcases lastDescription h f b with ⟨_,_,m⟩|⟨_,t1⟩|⟨k,_⟩|⟨_,t2,m⟩|⟨k,_⟩
  · exact False.elim (n m)
  · omega
  · exact Or.inl k
  · have := typeTwoCount h f b t2 n
    omega
  exact Or.inr k

theorem lastMany (h : Small k r p t a) (f : at₂ a i u) (b : 2*t+2 ≤ u)
    (w : high a i → many a u) :
    lastKind true a i 1 ∨ lastKind true a i 2 ∨ lastKind true a i 4 := by
  rcases lastDescription h f b with ⟨k,_⟩|⟨k,_⟩|⟨_,t2,m⟩|⟨k,_⟩|⟨_,t3,m⟩
  · exact Or.inl k
  · exact Or.inr (Or.inl k)
  · obtain ⟨v,l,mv⟩ := w (Or.inl t2)
    have := countOther h.valid (atMem f) v l.ne' mv
    omega
  · exact Or.inr (Or.inr k)
  have := threeMany h f b t3 (w (Or.inr t3))
  omega

theorem heightSmall (h : Small k r p t a) (l : aboveAt a p (2*t+4)) :
    height a (2*t+2)=p := by
  let x := row a 2
  have b : p ≤ x.length := h.limit
  have hr : val₂ a (p+1) < 2*t+1 := h.right
  have e1 : (x.take p).filter (2*t+2 < ·) = x.take p := by
    apply List.filter_eq_self.mpr
    intro v hv
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hv
    have il : i < p := by simp at hi; omega
    have g := spanGap h.valid (show 0 < i+1 by omega) il h.limit
    have f : val₂ a (i+1)=v := by
      rw [valGet (Nat.succ_pos _) (le_trans il h.limit)]
      rwa [List.getElem_take] at ei
    unfold aboveAt at l
    simp
    omega
  have e2 : (x.drop p).filter (2*t+2 < ·) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hv
    have il : p+i+1 ≤ n₂ a := by
      change p+i+1 ≤ x.length
      simp at hi
      omega
    have g := spanGap h.valid (show 0 < p+1 by omega) (by omega) il
    have f : val₂ a (p+i+1)=v := by
      rw [valGet (Nat.succ_pos _) il]
      rwa [List.getElem_drop] at ei
    simp
    omega
  change (x.filter (2*t+2 < ·)).length = p
  rw [←List.take_append_drop p x,List.filter_append,e1,e2,List.append_nil,List.length_take]
  exact min_eq_left b


theorem cutSmall (h : Small k r p t a) (s : smallCase p t a j) (e : j ≤ 5)
    (l : aboveAt a p (2*t+4)) : I p t a=2*t+2 ∧ cutI p t a=p := by
  have b : sInf {q | smallCase p t a q} ≤ 5 :=
    le_trans (Nat.sInf_le (s:={q | smallCase p t a q}) s) e
  have d : I p t a=2*t+2 := by rw [I,insIdx,ite_eq_left b]
  exact ⟨d,by rw [cutI,d,heightSmall h l]⟩

theorem lateBound (h : Small k r p t a) (l : 6 ≤ j) (u : j ≤ 12)
    (s : smallCase p t a j) : 2*t+2 ≤ insIdx p t a j := by
  have f : at₂ a p (2*t+4) ∨ at₂ a p (2*t+2) := by
    interval_cases j
    · exact Or.inl s.1
    · exact Or.inl s.1
    all_goals exact Or.inr s.1
  have b : 2*t+2 ≤ val₂ a (firstCl a p) := by
    rcases f with f|f
    · exact (clusterInfo h f (by omega)).2.1
    exact (clusterInfo h f le_rfl).2.1
  have step : ¬j ≤ 5 := by omega
  rw [insIdx,ite_eq_right step]
  split
  · omega
  have b' : 11 ≤ j := by omega
  have g : at₂ a (firstCl a p-1) (val₂ a (firstCl a p)+6) := by
    interval_cases j <;> exact s.2.2.1
  have bound := (clusterInfo h g (by omega)).2.1
  unfold secondCl
  omega

theorem selectedLate (h : Small k r p t a) (l : 6 ≤ j) (u : j ≤ 12)
    (s : smallCase p t a j) : 2*t+2 ≤ I p t a ∧ I p t a+2 ∉ parts a := by
  let m := sInf {q | smallCase p t a q}
  have upper : m ≤ 12 := le_trans (Nat.sInf_le (s:={q | smallCase p t a q}) s) u
  have ms : smallCase p t a m := Nat.sInf_mem (s:={q | smallCase p t a q}) ⟨j,s⟩
  have cut : (at₂ a p (2*t+4) ∧ tag a p ≠ 3) ∨ at₂ a p (2*t+2) := by
    interval_cases j
    · exact Or.inl ⟨s.1,by rw [s.2]; decide⟩
    · exact Or.inl ⟨s.1,by rw [s.2]; decide⟩
    all_goals exact Or.inr s.1
  have lower : 6 ≤ m := by
    by_contra! early
    have alt : aboveAt a p (2*t+6) ∨ (at₂ a p (2*t+4) ∧ tag a p=3) := by
      interval_cases m
      · exact False.elim ms
      · exact Or.inl ms.1
      · exact Or.inl (Or.inr ms.1.2.2.ge)
      · exact Or.inl (Or.inr ms.1.2.2.ge)
      · exact Or.inr ⟨ms.1,ms.2.1⟩
      exact Or.inr ⟨ms.1,ms.2.1⟩
    unfold aboveAt at alt
    unfold at₂ at alt cut
    omega
  exact ⟨lateBound h lower upper ms,lateGap h lower upper ms⟩

theorem lateLast (h : Small k r p t a) (l : 6 ≤ j) (u : j ≤ 12) (s : smallCase p t a j)
    (e : at₂ a i (I p t a+2) ∨ at₂ a i (I p t a+4)) :
    at₂ a i (I p t a+4) ∧ (lastKind true a i 1 ∨ lastKind true a i 5) := by
  obtain ⟨b,no⟩ := selectedLate h l u s
  rcases e with e|e
  · exact False.elim (no (inParts.mpr ⟨2,atMem e⟩))
  have lo := aboveSmall h (u:=I p t a+4) (by omega)
  have ev := topEven e lo
  have m1 : (I p t a+4,1) ∈ a :=
    forcedMark h.valid (aboveSmall h (u:=I p t a+2+1) (by omega)) (by omega)
      (atMem e) (by decide) (by decide) (fun m => no (inParts.mpr ⟨1,m⟩))
  have z := (selfTag e lo).mpr m1
  have g := lastThree h e (by omega) z
  exact ⟨e,or_iff_not_imp_left.mpr fun w => g.2 (fun m => w (g.1 m))⟩

theorem prove_claim_23 : Audit.A8199.claim_23 := by
  intro k r _ p t a h
  dsimp only
  intro e
  refine ⟨?_,?_,?_,?_,?_,fun j l u s => lateLast h l u s e⟩
  · intro s
    have b : aboveAt a p (2*t+6) := s.1
    obtain ⟨d,i⟩ := cutSmall h s (by decide) (by unfold aboveAt at *; omega)
    rw [i,d] at e
    rw [i]
    have f : at₂ a p (2*t+6) := by
      unfold aboveAt at b
      unfold at₂ at e ⊢
      omega
    obtain ⟨up,no⟩ := s.2 f
    exact ⟨f,lastGood h f (by omega) up no⟩
  · intro s
    have f : at₂ a p (2*t+6) := s.1
    have b : aboveAt a p (2*t+4) := Or.inr (by rw [f.2.2]; omega)
    rw [(cutSmall h s (by decide) b).2]
    exact ⟨f,lastMany h f (by omega) s.2.2⟩
  · intro s
    have f : at₂ a p (2*t+6) := s.1
    have b : aboveAt a p (2*t+4) := Or.inr (by rw [f.2.2]; omega)
    rw [(cutSmall h s (by decide) b).2]
    exact ⟨f,(lastThree h f (by omega) s.2.1).1 s.2.2.2⟩
  · intro s
    have f : at₂ a p (2*t+4) := s.1
    rw [(cutSmall h s (by decide) (Or.inr f.2.2.ge)).2]
    exact ⟨f,(lastThree h f (by omega) s.2.1).2 s.2.2⟩
  intro s
  have f : at₂ a p (2*t+4) := s.1
  rw [(cutSmall h s (by decide) (Or.inr f.2.2.ge)).2]
  exact ⟨f,(lastThree h f (by omega) s.2.1).1 s.2.2⟩

end Sub.S10345
