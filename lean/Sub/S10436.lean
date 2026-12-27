import Mathlib
import Audit.A8199

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10436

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




open Audit.A8199 Finset
open scoped Classical

variable {k r p t i j u d v n l : ℕ} {a b : Shape} {L : List ℕ}

def near24 (x y : ℕ) : Prop := y ≤ x ∧ x < y+2+(1-x%2)
noncomputable def width24 (x : ℕ) (L : List ℕ) := (L.filter fun y => decide (near24 x y)).length
noncomputable def forbidden24 (x : ℕ) (a : Shape) := (a.filter fun z => decide (near24 x z.1)).map Prod.snd

theorem forbMem24 : d ∈ forbidden24 u a ↔ ∃ y, (y,d) ∈ a ∧ near24 u y := by
  simp [forbidden24,Prod.exists]

theorem forbLen24 : (forbidden24 u a).length = width24 u (parts a) := by
  simp [forbidden24,width24,parts,List.filter_map,Function.comp_def]

theorem forbUnique24 (c : C k r a) : (forbidden24 u a).Nodup := by
  rw [forbidden24,List.Nodup,List.pairwise_map]
  apply (c.ordered.filter _).imp_of_mem
  intro x y hx hy rel e
  have a1 : near24 u x.1 := of_decide_eq_true (List.mem_filter.mp hx).2
  have a2 : near24 u y.1 := of_decide_eq_true (List.mem_filter.mp hy).2
  have l := rel.2.2 e
  unfold near24 at a1 a2
  omega

theorem widthBound24 (c : C k r a) (par : parameters k r) (u : ℕ) :
    width24 u (parts a) < if u ≤ 2 then r else k := by
  let cap := if u ≤ 2 then r else k
  have big : 3 ≤ cap := by
    unfold cap
    unfold parameters at par
    split <;> omega
  have sub : (forbidden24 u a).toFinset ⊆ Ico 1 cap := by
    intro d hd
    obtain ⟨x,m,q,h⟩ := forbMem24.mp (List.mem_toFinset.mp hd)
    obtain ⟨_,b,e,g⟩ := c.bounds _ m
    rw [mem_Ico]
    refine ⟨b,?_⟩
    unfold cap
    split
    · exact g (show x ≤ 2 by omega)
    exact e
  have f := card_le_card sub
  rw [List.toFinset_card_of_nodup (forbUnique24 c),forbLen24,Nat.card_Ico] at f
  change width24 u (parts a) < cap
  omega

structure Fits24 (k r : ℕ) (L : List ℕ) : Prop where
  pos : ∀ z ∈ L, 0 < z
  odd : ∀ z, z%2=1 → L.count z ≤ 1
  cap : ∀ z, width24 z L < if z ≤ 2 then r else k

theorem fresh24 (c : C k r a) (u : ℕ)
    (room : width24 u (parts a)+1 < if u ≤ 2 then r else k) :
    ∃ d, 0 < d ∧ d < (if u ≤ 2 then r else k) ∧ d ∉ forbidden24 u a ∧
         ∀ j, 0 < j → j < d → j ∈ forbidden24 u a := by
  let cap := if u ≤ 2 then r else k
  have ex : ∃ d, 0 < d ∧ d < cap ∧ d ∉ forbidden24 u a := by
    by_contra! bad
    have sub : Ico 1 cap ⊆ (forbidden24 u a).toFinset :=
      fun j hj => List.mem_toFinset.mpr (bad _ (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
    have f := card_le_card sub
    rw [List.toFinset_card_of_nodup (forbUnique24 c),forbLen24,Nat.card_Ico] at f
    change width24 u (parts a)+1 < cap at room
    omega
  obtain ⟨p,q,e⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,p,q,e,?_⟩
  intro j jp jd
  exact Classical.byContradiction fun m => Nat.find_min ex jd ⟨jp,jd.trans q,m⟩


theorem widthCons24 (u v : ℕ) (L : List ℕ) :
    width24 u (v::L) = width24 u L + if near24 u v then 1 else 0 := by
  by_cases f : near24 u v <;> simp [width24,f]

theorem markOrdered24 (par : parameters k r) (fit : Fits24 k r L)
    (ord : L.Pairwise (· ≥ ·)) : ∃ a, C k r a ∧ parts a = L := by
  induction L with
  | nil =>
    exact ⟨[],⟨List.Pairwise.nil,by simp,by simp⟩,rfl⟩
  | cons x L ih =>
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp ord
    have rest : Fits24 k r L := by
      refine ⟨fun z hz => fit.pos z (List.mem_cons_of_mem _ hz),?_,?_⟩
      · intro z zo
        have f := fit.odd z zo
        rw [List.count_cons] at f
        omega
      · intro z
        have f := fit.cap z
        rw [widthCons24] at f
        omega
    obtain ⟨a,c,e⟩ := ih rest tl
    have room := fit.cap x
    rw [widthCons24,ite_eq_left (show near24 x x from ⟨le_rfl,by omega⟩),← e] at room
    obtain ⟨d,pd,bd,absent,least⟩ := fresh24 c x room
    have low (w : Entry) (hw : w ∈ a) : w.1 ≤ x :=
      hd _ (e ▸ List.mem_map_of_mem (f:=Prod.fst) hw)
    have f (w : Entry) (hw : w ∈ a) : before (x,d) w := by
      obtain ⟨y,j⟩ := w
      have m : y ≤ x := low _ hw
      have diff (e : j = d) : ¬near24 x y := by
        subst j
        exact fun near => absent (forbMem24.mpr ⟨y,hw,near⟩)
      refine ⟨m,?_,?_⟩
      · intro eq
        change y = x at eq
        subst y
        have xx : near24 x x := ⟨le_rfl,by omega⟩
        constructor
        · change x%2=0
          by_contra odd
          have b := fit.odd x (by omega)
          have mem : x ∈ L := e ▸ inParts.mpr ⟨j,hw⟩
          rw [List.count_cons_self] at b
          have := List.count_pos_iff.mpr mem
          omega
        · change j<d
          rcases lt_trichotomy j d with lt|eq|gt
          · exact lt
          · exact (diff eq xx).elim
          obtain ⟨u,mu,lo,hi⟩ := c.least _ hw d pd gt
          exact (absent (forbMem24.mpr ⟨u,mu,lo,hi⟩)).elim
      · intro eq
        change d = j at eq
        change y+2+(1-x%2) ≤ x
        exact le_of_not_gt fun gt => diff eq.symm ⟨m,gt⟩
    refine ⟨(x,d)::a,⟨List.pairwise_cons.mpr ⟨f,c.ordered⟩,?_,?_⟩,by simp [parts] at e ⊢;exact e⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · refine ⟨fit.pos x (by simp),pd,?_,?_⟩
        · split at bd
          · exact bd.trans_le par.2
          exact bd
        · intro h
          rwa [ite_eq_left (show x ≤ 2 from h)] at bd
      exact c.bounds w hw
    intro w hw j jp jd
    rcases List.mem_cons.mp hw with rfl|hw
    · obtain ⟨y,hm,near⟩ := forbMem24.mp (least j jp jd)
      exact ⟨y,List.mem_cons_of_mem _ hm,near⟩
    obtain ⟨y,hm,low,near⟩ := c.least w hw j jp jd
    exact ⟨y,List.mem_cons_of_mem _ hm,low,near⟩

theorem Fits24.perm {M : List ℕ} (fit : Fits24 k r L) (e : L.Perm M) : Fits24 k r M := by
  refine ⟨fun z hz => fit.pos _ (e.mem_iff.mpr hz),fun z zo => ?_,fun z => ?_⟩
  · rw [← e.count_eq z]
    exact fit.odd z zo
  · unfold width24
    rw [← (e.filter _).length_eq]
    exact fit.cap z

theorem mark24 (par : parameters k r) (fit : Fits24 k r L) :
    ∃ a, C k r a ∧ (parts a).Perm L := by
  have pm := List.mergeSort_perm L (fun x y => decide (x ≥ y))
  obtain ⟨a,c,e⟩ := markOrdered24 par (fit.perm pm.symm) (List.pairwise_mergeSort' (· ≥ ·) L)
  exact ⟨a,c,e ▸ pm⟩


theorem fits24 (par : parameters k r) (c : C k r a) : Fits24 k r (parts a) := by
  refine ⟨?_,?_,widthBound24 c par⟩
  · intro z hz
    obtain ⟨d,hd⟩ := inParts.mp hz
    exact (c.bounds _ hd).1
  intro u hu
  have main (L : Shape) (ord : L.Pairwise before) : (parts L).count u ≤ 1 := by
    induction L with
    | nil => simp [parts]
    | cons z L ih =>
      obtain ⟨hd,tl⟩ := List.pairwise_cons.mp ord
      change (z.1 :: parts L).count u ≤ 1
      by_cases eq : z.1 = u
      · have no : u ∉ parts L := by
          intro m
          obtain ⟨d,e⟩ := inParts.mp m
          have f := ((hd _ e).2.1 eq.symm).1
          omega
        simp [eq,List.count_eq_zero_of_not_mem no]
      simpa [List.count_cons,eq] using ih tl
  exact main a c.ordered

theorem twoMarks24 (m : (u,1) ∈ a) (n : (u,2) ∈ a) :
    2 ≤ (parts a).count u := by
  have f (L : Shape) (m : (u,1) ∈ L) (n : (u,2) ∈ L) : 2 ≤ (parts L).count u := by
    induction L with
    | nil => simp at m
    | cons z L ih =>
      change 2 ≤ (z.1 :: parts L).count u
      rcases List.mem_cons.mp m with e|mt
      · subst z
        have z := List.count_pos_iff.mpr (inParts.mpr ⟨2,show (u,2) ∈ L by simpa using n⟩)
        rw [List.count_cons_self]
        omega
      rcases List.mem_cons.mp n with e|nt
      · subst z
        have z : 0 < (parts L).count u := List.count_pos_iff.mpr (inParts.mpr ⟨1,mt⟩)
        rw [List.count_cons_self]
        omega
      rw [List.count_cons]
      have := ih mt nt
      omega
  exact f a m n

def blockLow24 (a : Shape) (u d : ℕ) := ∃ y, y < u ∧ near24 u y ∧ (y,d) ∈ a

theorem selfFree24 (c : C k r a) (m : (u,d) ∈ a) : ¬blockLow24 a u d := by
  rintro ⟨y,lt,⟨_,b⟩,n⟩
  exact b.not_ge (separated c m n lt)

theorem forced24 (c : C k r a) (no : ¬blockLow24 a u d)
    (m : (u,v) ∈ a) (p : 0 < d) (q : d ≤ v) : (u,d) ∈ a := by
  rcases q.eq_or_lt with eq|lt
  · exact eq.symm ▸ m
  obtain ⟨y,hy,le,b⟩ := c.least _ m d p lt
  rcases (show y ≤ u from le).eq_or_lt with eq|lt
  · rwa [eq] at hy
  exact (no ⟨y,lt,⟨le,b⟩,hy⟩).elim

theorem oneRule24 (c : C k r a) (u : ℕ) :
    (u,1) ∈ a ↔ 0 < (parts a).count u ∧ ¬blockLow24 a u 1 := by
  refine ⟨fun m => ⟨List.count_pos_iff.mpr (inParts.mpr ⟨1,m⟩),selfFree24 c m⟩,?_⟩
  rintro ⟨p,h⟩
  obtain ⟨v,m⟩ := inParts.mp (List.count_pos_iff.mp p)
  exact forced24 c h m (by decide) (c.bounds _ m).2.1

theorem twoRule24 (c : C k r a) (u : ℕ) :
    (u,2) ∈ a ↔ 0 < (parts a).count u ∧ ¬blockLow24 a u 2 ∧
      ((u,1) ∈ a → 2 ≤ (parts a).count u) := by
  refine ⟨fun m => ⟨List.count_pos_iff.mpr (inParts.mpr ⟨2,m⟩),selfFree24 c m,
    fun one => twoMarks24 one m⟩,?_⟩
  rintro ⟨p,h,q⟩
  by_contra no
  have only (v : ℕ) (m : (u,v) ∈ a) : v=1 := by
    have b : 0 < v := (c.bounds _ m).2.1
    have e : ¬2 ≤ v := fun le => no (forced24 c h m (by decide) le)
    omega
  obtain ⟨v,m⟩ := inParts.mp (List.count_pos_iff.mp p)
  have le := oneCopy c.ordered only
  have := q (only v m ▸ m)
  omega

theorem shortRule24 (lo : belowOdd a (u-1)) (ev : u%2=0) (p : 2 ≤ u) (d : ℕ) :
    blockLow24 a u d ↔ (u-2,d) ∈ a := by
  constructor
  · rintro ⟨y,lt,⟨_,b⟩,m⟩
    have g : y%2≠1 := by
      intro f
      have : y<u-1 := lo _ m f
      omega
    have eq : y = u-2 := by omega
    rwa [eq] at m
  exact fun m => ⟨u-2,by omega,⟨by omega,by omega⟩,m⟩


theorem margin24 (c : C k r a) (p : 0<d) (q : d<k) (h : d ∉ forbidden24 u a) :
    width24 u (parts a)+1 < k := by
  have sub : insert d (forbidden24 u a).toFinset ⊆ Ico 1 k := by
    intro v hv
    rw [mem_Ico]
    rcases mem_insert.mp hv with eq|m
    · exact eq ▸ ⟨p,q⟩
    obtain ⟨x,f,_⟩ := forbMem24.mp (List.mem_toFinset.mp m)
    exact ⟨(c.bounds _ f).2.1,(c.bounds _ f).2.2.1⟩
  have r := card_le_card sub
  rw [card_insert_of_notMem (by simpa),List.toFinset_card_of_nodup (forbUnique24 c),
    forbLen24,Nat.card_Ico] at r
  omega

theorem widthSplit24 (x : ℕ) (L M : List ℕ) :
    width24 x (L++M) = width24 x L + width24 x M := by
  simp [width24]

theorem widthShift24 (ev : ∀ x ∈ L, x%2 = 0) (z : u%2 = 0) :
    width24 u L + (L.map (·+4)).count u = width24 u (L.map (·+2)) + L.count u := by
  induction L with
  | nil => simp [width24]
  | cons x L ih =>
    have o := ev x (by simp)
    have ind := ih fun y hy => ev y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons,List.count_cons,beq_iff_eq,widthCons24]
    split_ifs <;> unfold near24 at * <;> omega

theorem oddWidth24 (z : u%2=1) : width24 u L ≤ width24 (u+1) L := by
  induction L with
  | nil => simp [width24]
  | cons x L ih =>
    rw [widthCons24,widthCons24]
    unfold near24
    split_ifs <;> omega

theorem countShift24 (L : List ℕ) (d u : ℕ) (no : ∀ x ∈ L, x+d ≠ u) :
    (L.map (·+d)).count u = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro mem
  obtain ⟨x,m,e⟩ := List.mem_map.mp mem
  exact no x m e

theorem markShift24 (par : parameters k r) (c : C k r a)
    (nd : L.Nodup) (sub : L ⊆ parts a)
    (ev : ∀ x ∈ L, x%2=0)
    (margin : ∀ x ∈ L, x+4 ∉ L → width24 (x+4) (parts a)+1 < k) :
    ∃ b, C k r b ∧ exchange a b L (L.map (·+2)) := by
  obtain ⟨P,hp,sm⟩ := List.subperm_of_subset nd sub
  obtain ⟨M,em'⟩ := sm.exists_perm_append
  have em := em'.trans (hp.append_right M)
  have fit := (fits24 par c).perm em
  let L' := L.map (·+2)
  have newPos (z : ℕ) (hz : z ∈ L' ++ M) : 0<z := by
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨x,_,e⟩ := List.mem_map.mp h
      omega
    exact fit.pos z (List.mem_append_right _ h)
  have newOdd (z : ℕ) (zo : z%2=1) : (L'++M).count z ≤ 1 := by
    have v := fit.odd z zo
    have f : L'.count z=0 := countShift24 _ _ _ fun x m => by have := ev x m; omega
    rw [List.count_append] at v ⊢
    omega
  have h (z : ℕ) (zo : z%2=0) : width24 z (L'++M) < if z ≤ 2 then r else k := by
    have f := fit.cap z
    have w := widthShift24 (fun x m => ev x m) zo
    change width24 z L + _ = width24 z L' + _ at w
    rw [widthSplit24] at f ⊢
    by_cases hit : z ∈ L.map (·+4)
    · obtain ⟨x,m,e⟩ := List.mem_map.mp hit
      subst z
      have ct : (L.map (·+4)).count (x+4) = 1 := by
        rw [List.count_map_of_injective L (·+4) (fun i j e => by change i+4 = j+4 at e; omega),
          List.count_eq_one_of_mem nd m]
      by_cases seen : x+4 ∈ L
      · have z := List.count_pos_iff.mpr seen
        omega
      have om := margin x m seen
      have ge : width24 (x+4) (parts a) = width24 (x+4) (L++M) := (em.filter _).length_eq
      rw [ge,widthSplit24] at om
      rw [ite_eq_right (by omega : ¬x+4 ≤ 2)]
      omega
    have missing := List.count_eq_zero_of_not_mem hit
    omega
  have cap (z : ℕ) : width24 z (L'++M) < if z ≤ 2 then r else k := by
    rcases Nat.mod_two_eq_zero_or_one z with ze|zo
    · exact h z ze
    have v := h (z+1) (by omega)
    have q := oddWidth24 (L:=L'++M) zo
    split_ifs at v ⊢ <;> omega
  obtain ⟨b,cb,e⟩ := mark24 par (L:=L'++M) ⟨newPos,newOdd,cap⟩
  exact ⟨b,cb,M,em,e⟩


noncomputable def source24 (a : Shape) (i : ℕ) :=
  if tag a i=1 then val₂ a i-2 else val₂ a i

theorem sourceSpan24 (a : Shape) (i : ℕ) :
    source24 a i ≤ val₂ a i ∧ val₂ a i ≤ source24 a i+2 := by
  unfold source24
  split <;> omega

theorem sourceTag24 {B : Blocks} (h : layout true a l B) (p : 0 < i) (q : i≤l) :
    (B i).2.2=2 ↔ tag a i=1 := by
  obtain ⟨u,v,d,e,w,z,_,b,_⟩ := h i p q
  rw [e]
  change d=2 ↔ _
  have f := b.2
  simp only [ite_true] at f
  split at f
  · have := (f i w z).1
    omega
  · exact iff_of_true rfl (f i w z)
  · have := f.1 i w z
    omega
  · have := (f i w z).1
    omega
  · have := f.1 i w z
    omega
  contradiction

theorem sourceRange24 (n i : ℕ) :
    i ∈ List.range' 1 (n+1-1) ↔ 0 < i ∧ i≤n := by
  simp [List.mem_range']
  constructor
  · rintro ⟨j,h,e⟩
    omega
  · intro h
    exact ⟨i-1,by omega,by omega⟩

theorem inSegment24 {f : ℕ → ℕ} :
    u ∈ Audit.A8199.segment f 1 l ↔ ∃ i, 0 < i ∧ i≤l ∧ f i = u := by
  simp only [Audit.A8199.segment,List.mem_map,sourceRange24,and_assoc]

structure Upper24 (k r t l : ℕ) (a : Shape) : Prop where
  valid : C k r a
  odd : belowOdd a (2*t+1)
  bound : l ≤ n₂ a
  above : ∀ i, 0 < i → i≤l → 2*t+4 ≤ val₂ a i

theorem Upper24.lo (h : Upper24 k r t l a) (b : 2*t+1 ≤ u) : belowOdd a u :=
  fun z hz e => (h.odd z hz e).trans_le b

theorem Upper24.val (h : Upper24 k r t l a) (p : 0 < i) (q : i≤l) : at₂ a i (val₂ a i) :=
  ⟨p,q.trans h.bound,rfl⟩

theorem Upper24.ev (h : Upper24 k r t l a) (p : 0 < i) (q : i≤l) : val₂ a i%2=0 := by
  have := h.above _ p q
  by_contra bad
  have r : val₂ a i<2*t+1 := h.odd _ (atMem (h.val p q)) (by dsimp; omega)
  omega

theorem Upper24.gap (h : Upper24 k r t l a) (p : 0 < i) (lt : i < j) (q : j≤l) :
    val₂ a j+4 ≤ val₂ a i := by
  have := h.above _ (p.trans lt) q
  exact strideFour h.valid p lt (q.trans h.bound) (h.lo (by omega))

theorem Upper24.nodup (h : Upper24 k r t l a) : (Audit.A8199.segment (source24 a) 1 l).Nodup := by
  unfold Audit.A8199.segment
  apply List.Nodup.map_on _ (List.nodup_range' 1 (by decide))
  intro i pi j pj e
  obtain ⟨ip,iq⟩ := (sourceRange24 _ _).mp pi
  obtain ⟨jp,jq⟩ := (sourceRange24 _ _).mp pj
  have t := sourceSpan24 a i
  have v := sourceSpan24 a j
  rcases lt_trichotomy i j with lt|eq|gt
  · have := h.gap ip lt jq
    omega
  · exact eq
  have := h.gap jp gt iq
  omega

theorem Upper24.base (h : Upper24 k r t l a) (p : 0 < i) (q : i≤l) (one : tag a i=1) :
    (val₂ a i-2,1) ∈ a ∧ (val₂ a i,1) ∉ a ∧ (start a i).2 = val₂ a i-2 := by
  have b := h.above _ p q
  have lo : belowOdd a (val₂ a i) := h.lo (by omega)
  have no : (val₂ a i,1) ∉ a := fun m => by
    have := (selfTag (h.val p q) lo).mpr m
    omega
  refine ⟨?_,no,?_⟩
  · have z := (oneRule24 h.valid (val₂ a i)).not.mp no
    have pos := List.count_pos_iff.mpr (inParts.mpr ⟨2,atMem (h.val p q)⟩)
    have d : blockLow24 a (val₂ a i) 1 := by tauto
    exact (shortRule24 (h.lo (by omega)) (h.ev p q) (by omega) _).mp d
  cases i with
  | zero => omega
  | succ i =>
    simp only [tag,start,lo,not_true_eq_false,ite_false,no] at one ⊢
    split_ifs at one ⊢ <;> norm_num at *


theorem Upper24.oneTop (h : Upper24 k r t l a) (p : 0 < i) (q : i ≤ l)
    (one : tag a i=1) (stop : val₂ a i+2 ∉ Audit.A8199.segment (source24 a) 1 l) :
    (val₂ a i+2,1) ∉ a := by
  intro m
  have b := h.above _ p q
  have used : (start a (i-1)).2=val₂ a i+2 := by
    by_contra bad
    have eq : i-1+1=i := by omega
    have up : high a (i-1+1) := upTag (by rw [eq];exact h.lo (by omega))
      (by rwa [eq]) (by rwa [eq])
    rw [eq] at up
    unfold high at up
    omega
  have z : 0 < i-1 := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le,start] at used
    dsimp at used
    omega
  have f := h.gap z (show i-1 < i by omega) q
  obtain ⟨left,right⟩ := matchRange z (h.lo (by omega))
  apply stop
  apply inSegment24.mpr
  refine ⟨i-1,z,by omega,?_⟩
  rw [source24,ite_eq_left (right (by omega))]
  omega

theorem Upper24.otherTop (h : Upper24 k r t l a) (p : 0 < i) (q : i ≤ l)
    (one : tag a i≠1) (stop : val₂ a i+4 ∉ Audit.A8199.segment (source24 a) 1 l) :
    (val₂ a i+4,2) ∉ a := by
  intro m
  have b := h.above _ p q
  obtain ⟨j,f⟩ := findVal m
  have e : j+1=i := consecutive h.valid f (h.val p q) (h.lo (by omega))
  have tg : tag a j=1 := by
    by_contra bad
    apply stop
    exact inSegment24.mpr ⟨j,f.1,by omega,by rw [source24,ite_eq_right bad,f.2.2]⟩
  obtain ⟨n,_,z⟩ := h.base f.1 (by omega) tg
  rw [f.2.2,show val₂ a i+4-2=val₂ a i+2 by omega] at n z
  have no : (val₂ a i,1) ∉ a := by
    intro n'
    have u := separated h.valid n n' (by omega)
    have := h.ev p q
    omega
  have ev := h.ev p q
  have odd : (val₂ a i-1,1) ∉ a := by
    intro y
    have : val₂ a i-1 < 2*t+1 := h.odd _ y (by dsimp;omega)
    omega
  have lo : belowOdd a (val₂ a i) := h.lo (by omega)
  apply one
  rw [← e,tag,start,e]
  simp only [lo,not_true_eq_false,ite_false,no,z,ne_eq,and_false,odd]

theorem Upper24.sourceMem (h : Upper24 k r t l a) :
    Audit.A8199.segment (source24 a) 1 l ⊆ parts a := by
  intro x hx
  obtain ⟨i,p,q,rfl⟩ := inSegment24.mp hx
  rw [source24]
  split
  · rename_i one
    exact inParts.mpr ⟨1,(h.base p q one).1⟩
  exact inParts.mpr ⟨2,atMem (h.val p q)⟩

theorem Upper24.sourcesEven (h : Upper24 k r t l a)
    (x : ℕ) (hx : x ∈ Audit.A8199.segment (source24 a) 1 l) : x%2=0 := by
  obtain ⟨i,p,q,rfl⟩ := inSegment24.mp hx
  have := h.ev p q
  unfold source24
  split <;> omega

theorem Upper24.move (par : parameters k r) (h : Upper24 k r t l a) :
    let S := Audit.A8199.segment (source24 a) 1 l
    ∃ b, C k r b ∧ exchange a b S (S.map (·+2)) := by
  apply markShift24 par h.valid h.nodup h.sourceMem h.sourcesEven
  rintro x m stop
  obtain ⟨i,p,q,rfl⟩ := inSegment24.mp m
  have b := h.above _ p q
  have ev := h.ev p q
  have pa := par.1.trans par.2
  rw [source24] at stop ⊢
  split at stop
  · rename_i one
    rw [ite_eq_left one]
    rw [show val₂ a i-2+4=val₂ a i+2 by omega] at stop ⊢
    apply margin24 (d:=1) h.valid (by decide) (by omega)
    intro mem
    obtain ⟨y,n,⟨low,high⟩⟩ := forbMem24.mp mem
    have yev : y%2=0 := by
      by_contra bad
      have : y < 2*t+1 := h.odd _ n (by dsimp;omega)
      omega
    rcases show y=val₂ a i ∨ y=val₂ a i+2 by omega with rfl|rfl
    · exact (h.base p q one).2.1 n
    exact h.oneTop p q one stop n
  rename_i other
  rw [ite_eq_right other]
  apply margin24 (d:=2) h.valid (by decide) (by omega)
  intro mem
  obtain ⟨y,n,⟨low,high⟩⟩ := forbMem24.mp mem
  have yev : y%2=0 := by
    by_contra bad
    have : y < 2*t+1 := h.odd _ n (by dsimp;omega)
    omega
  rcases show y=val₂ a i+2 ∨ y=val₂ a i+4 by omega with rfl|rfl
  · have := separated h.valid n (atMem (h.val p q)) (by omega)
    omega
  exact h.otherTop p q other stop n

theorem Upper24.dilate (par : parameters k r) (h : Upper24 k r t l a) {B : Blocks}
    (lay : layout true a l B) : ∃ b, C k r b ∧ dilation a b l := by
  obtain ⟨b,c,m⟩ := h.move par
  refine ⟨b,c,B,lay,?_⟩
  have e : Audit.A8199.segment
      (fun i => if (B i).2.2=2 then val₂ a i-2 else val₂ a i) 1 l =
      Audit.A8199.segment (source24 a) 1 l := by
    unfold Audit.A8199.segment
    apply List.map_congr_left
    intro i hi
    obtain ⟨p,q⟩ := (sourceRange24 _ _).mp hi
    simp only [source24,sourceTag24 lay p q]
  dsimp only
  rw [e]
  exact m


def local24 (M N P Q : Prop) (m : ℕ) :=
  (P ↔ 0 < m ∧ ¬M) ∧ (Q ↔ 0 < m ∧ ¬N ∧ (P → 2 ≤ m))

theorem rowLocal24 (c : C k r a) (lo : belowOdd a (u-1)) (ev : u%2=0) (p : 2 ≤ u) :
    local24 ((u-2,1) ∈ a) ((u-2,2) ∈ a) ((u,1) ∈ a) ((u,2) ∈ a) ((parts a).count u) := by
  simpa only [local24,shortRule24 lo ev p] using And.intro (oneRule24 c u) (twoRule24 c u)

theorem localHold24 {M N P Q M' N' P' Q' H J : Prop} {m : ℕ}
    (f : local24 M N P Q m) (g : local24 M' N' P' Q' m)
    (r : M' ↔ M ∨ H) (s : N' ↔ N ∨ J) (u : H → ¬P) (v : J → ¬Q) :
    (P' ↔ P) ∧ (Q' ↔ Q) := by
  unfold local24 at *
  grind only

theorem localGain24 {M N P Q M' N' P' Q' H J : Prop} {m : ℕ}
    (f : local24 M N P Q m) (g : local24 M' N' P' Q' (m+1))
    (r : M' ↔ M ∧ ¬H) (s : N' ↔ N ∧ ¬J)
    (a : H → M ∧ Q) (u : M ∨ P) (v : N ∨ Q) :
    (P' ↔ P ∨ H) ∧ (Q' ↔ Q ∨ J) := by
  unfold local24 at *
  grind only

theorem localLoss24 {M N P Q M' N' P' Q' H J H₀ J₀ : Prop} {m : ℕ}
    (f : local24 M N P Q (m+1)) (g : local24 M' N' P' Q' m)
    (r : M' ↔ M ∨ H₀) (s : N' ↔ N ∨ J₀)
    (a : H ↔ ¬Q) (b : H → P ∧ (m=0 ∨ H₀))
    (t : Q → (J ↔ J₀ ∨ m=0 ∨ (P ∧ m=1)))
    (e : H₀ → P → H) :
    (P' ↔ P ∧ ¬H) ∧ (Q' ↔ Q ∧ ¬J) := by
  unfold local24 at *
  grind only

structure Tracks24 (a : Shape) (t : ℕ) (L : List ℕ) (O P : ℕ → Prop) : Prop where
  nodup : L.Nodup
  sizes : ∀ x ∈ L, x%2 = 0 ∧ 2*t+2 ≤ x
  gap : ∀ x ∈ L, x+2 ∉ L
  one : ∀ x ∈ L, O x ↔ (x,2) ∉ a
  free : ∀ x, O x → x ∈ L ∧ (x,1) ∈ a ∧ (x+2,2) ∈ a
  two : ∀ x, P x → x ∈ L
  adj : ∀ x ∈ L, ((x,1) ∈ a ∨ (x+2,1) ∈ a) ∧ ((x,2) ∈ a ∨ (x+2,2) ∈ a)
  oneDrop : ∀ x, O x → (parts a).count x=1 ∨ O (x-4)
  twoDrop : ∀ x ∈ L, (x,2) ∈ a →
    (P x ↔ P (x-4) ∨ (parts a).count x=1 ∨ ((x,1) ∈ a ∧ (parts a).count x=2))
  next1 : ∀ x, O x → (x+4,1) ∈ a → O (x+4)
  next2 : ∀ x, P x → (x+4,2) ∈ a → P (x+4)

def atTrack24 (a b : Shape) (O P : ℕ → Prop) (x : ℕ) :=
  ((x,1) ∈ b ↔ (x,1) ∈ a ∧ ¬O x ∨ O (x-2)) ∧
  ((x,2) ∈ b ↔ (x,2) ∈ a ∧ ¬P x ∨ P (x-2))

variable {O P : ℕ → Prop}

theorem Tracks24.noStep (h : Tracks24 a t L O P) (m : u ∉ L) : ¬O u ∧ ¬P u :=
  ⟨fun f => m (h.free _ f).1,fun f => m (h.two _ f)⟩

theorem Tracks24.after (h : Tracks24 a t L O P) :
    (O (u-4) → (u,1) ∈ a → O u) ∧ (P (u-4) → (u,2) ∈ a → P u) := by
  have g : u-4 ∈ L → u-4+4=u := by
    intro m
    have := (h.sizes _ m).2
    omega
  constructor
  · intro o z
    have e := g (h.free _ o).1
    exact e ▸ (h.next1 _ o (e.symm ▸ z))
  intro p z
  have e := g (h.two _ p)
  exact e ▸ (h.next2 _ p (e.symm ▸ z))

theorem Tracks24.ind (h : Tracks24 a t L O P)
    (f : local24 ((u-2,1) ∈ a) ((u-2,2) ∈ a) ((u,1) ∈ a) ((u,2) ∈ a) ((parts a).count u))
    (g : local24 ((u-2,1) ∈ b) ((u-2,2) ∈ b) ((u,1) ∈ b) ((u,2) ∈ b) ((parts b).count u))
    (pp : 2 ≤ u)
    (n : (parts a).count u + L.count (u-2) = (parts b).count u + L.count u)
    (ih : atTrack24 a b O P (u-2)) : atTrack24 a b O P u := by
  obtain ⟨v,w⟩ := h.after (u:=u)
  unfold atTrack24 at *
  rw [Nat.sub_sub] at ih
  change ((u-2,1) ∈ b ↔ (u-2,1) ∈ a ∧ ¬O (u-2) ∨ O (u-4)) ∧
    ((u-2,2) ∈ b ↔ (u-2,2) ∈ a ∧ ¬P (u-2) ∨ P (u-4)) at ih
  by_cases u2 : u-2 ∈ L
  · have u4 : u-4 ∉ L := by
      intro bad
      have := (h.sizes _ bad).2
      exact h.gap _ bad (by rwa [show u-4+2=u-2 by omega])
    have e := Nat.sub_add_cancel pp
    have out : u ∉ L := by simpa only [e] using h.gap _ u2
    obtain ⟨z₁,z₂⟩ := h.noStep out
    obtain ⟨a₁,a₂⟩ := h.noStep u4
    simp only [a₁,a₂,or_false] at ih
    simp only [z₁,z₂,not_false_eq_true,and_true]
    rw [List.count_eq_one_of_mem h.nodup u2,List.count_eq_zero_of_not_mem out,add_zero] at n
    rw [← n] at g
    obtain ⟨x,y⟩ := h.adj _ u2
    rw [e] at x y
    exact localGain24 f g ih.1 ih.2 (by simpa only [e] using
      (show O (u-2) → (u-2,1) ∈ a ∧ (u-2+2,2) ∈ a from fun r => (h.free _ r).2)) x y
  obtain ⟨a₁,a₂⟩ := h.noStep u2
  simp only [a₁,a₂,not_false_eq_true,and_true,or_false] at ih ⊢
  rw [List.count_eq_zero_of_not_mem u2,add_zero] at n
  by_cases us : u ∈ L
  · rw [List.count_eq_one_of_mem h.nodup us] at n
    rw [n] at f
    apply localLoss24 f g ih.1 ih.2 (h.one _ us) _ _ v
    · intro b
      exact ⟨(h.free _ b).2.1,(h.oneDrop _ b).imp (fun c => by omega) id⟩
    intro two
    simpa only [n,Nat.succ_inj] using h.twoDrop _ us two
  obtain ⟨z₁,z₂⟩ := h.noStep us
  simp only [z₁,z₂,not_false_eq_true,and_true]
  rw [List.count_eq_zero_of_not_mem us,add_zero] at n
  rw [n] at f
  exact localHold24 f g ih.1 ih.2 (fun m e => z₁ (v m e)) (fun m e => z₂ (w m e))


theorem sameRow24 (c : C k r a) (f : C k r b)
    (eq : ∀ x, x≤u → (parts a).count x=(parts b).count x) :
    ((u,1) ∈ b ↔ (u,1) ∈ a) ∧ ((u,2) ∈ b ↔ (u,2) ∈ a) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    have same (d : ℕ) (hd : d=1 ∨ d=2) : blockLow24 b u d ↔ blockLow24 a u d := by
      have e (x : ℕ) (lt : x < u) : (x,d) ∈ b ↔ (x,d) ∈ a := by
        have pair := ih x lt fun y ly => eq y (ly.trans lt.le)
        rcases hd with rfl|rfl
        · exact pair.1
        exact pair.2
      exact ⟨fun ⟨x,lt,m,z⟩ => ⟨x,lt,m,(e x lt).mp z⟩,fun ⟨x,lt,m,z⟩ => ⟨x,lt,m,(e x lt).mpr z⟩⟩
    have one : (u,1) ∈ b ↔ (u,1) ∈ a := by
      rw [oneRule24 c,oneRule24 f,eq u le_rfl,same 1 (Or.inl rfl)]
    refine ⟨one,?_⟩
    rw [twoRule24 c,twoRule24 f,eq u le_rfl,same 2 (Or.inr rfl),one]

theorem shiftCounts24 (ex : exchange a b L (L.map (·+2))) (x : ℕ) :
    (parts a).count x + (L.map (·+2)).count x = (parts b).count x + L.count x := by
  obtain ⟨rest,e,f⟩ := ex
  rw [e.count_eq x,f.count_eq x,List.count_append,List.count_append]
  omega

theorem Tracks24.below (h : Tracks24 a t L O P) (ex : exchange a b L (L.map (·+2)))
    (x : ℕ) (lo : x < 2*t+2 ∨ x%2=1) : (parts a).count x = (parts b).count x := by
  have s : x ∉ L := by
    intro m
    have := h.sizes _ m
    omega
  have m : (L.map (·+2)).count x = 0 :=
    countShift24 _ _ _ fun y p => by have := h.sizes _ p; omega
  have := shiftCounts24 ex x
  rwa [List.count_eq_zero_of_not_mem s,m,add_zero,add_zero] at this

theorem Tracks24.rows (h : Tracks24 a t L O P) (ex : exchange a b L (L.map (·+2)))
    (c : C k r a) (f : C k r b) (odd : belowOdd a (2*t+1)) :
    belowOdd b (2*t+1) ∧ ∀ u, atTrack24 a b O P u := by
  have ub : belowOdd b (2*t+1) := by
    intro z hz o
    have m : 0 < (parts b).count z.1 :=
      List.count_pos_iff.mpr (List.mem_map_of_mem (f:=Prod.fst) hz)
    rw [←h.below ex _ (Or.inr o)] at m
    obtain ⟨d,hd⟩ := inParts.mp (List.count_pos_iff.mp m)
    exact odd (z.1,d) hd o
  refine ⟨ub,?_⟩
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases low : u<2*t+2
    · have no : u ∉ L := fun m => low.not_ge (h.sizes _ m).2
      have no' : u-2 ∉ L := by intro m;have := (h.sizes _ m).2;omega
      obtain ⟨a₁,a₂⟩ := h.noStep no
      obtain ⟨b₁,b₂⟩ := h.noStep no'
      have e := sameRow24 (u:=u) c f (fun x l => h.below ex x (Or.inl (by omega)))
      simpa only [atTrack24,a₁,a₂,b₁,b₂,not_false_eq_true,and_true,or_false] using e
    rcases Nat.mod_two_eq_zero_or_one u with ev|ev
    · have old := rowLocal24 (u:=u) c
        (fun z m p => (odd z m p).trans_le (by omega)) ev (by omega)
      have new := rowLocal24 (u:=u) f
        (fun z m p => (ub z m p).trans_le (by omega)) ev (by omega)
      apply h.ind old new (by omega) _ (ih _ (by omega))
      have ct : (L.map (·+2)).count u = L.count (u-2) := by
        simpa only [Nat.sub_add_cancel (by omega : 2 ≤ u)] using
          List.count_map_of_injective L (·+2)
            (fun i j e => by change i+2=j+2 at e;omega) (u-2)
      simpa only [ct] using shiftCounts24 ex u
    have no : u ∉ L := by intro m;have := (h.sizes _ m).1;omega
    have no' : u-2 ∉ L := by intro m;have := (h.sizes _ m).1;omega
    obtain ⟨a₁,a₂⟩ := h.noStep no
    obtain ⟨b₁,b₂⟩ := h.noStep no'
    have x (d : ℕ) : (u,d) ∉ a := by
      intro m
      have : u < 2*t+1 := odd _ m ev
      omega
    have y (d : ℕ) : (u,d) ∉ b := by
      intro m
      have : u < 2*t+1 := ub _ m ev
      omega
    simp [atTrack24,a₁,a₂,b₁,b₂,x,y]


noncomputable def S24 (a : Shape) (l : ℕ) := Audit.A8199.segment (source24 a) 1 l
def O24 (a : Shape) (l u : ℕ) := u ∈ S24 a l ∧ (u,2) ∉ a
def P24 (a : Shape) (l : ℕ) (B : Blocks) (u : ℕ) :=
  ∃ i, 0 < i ∧ i ≤ l ∧ val₂ a i=u ∧ ((B i).2.2=3 ∨ (B i).2.2=5)
def moveBy24 (B : Blocks) (i : ℕ) := if (B i).2.2=3 ∨ (B i).2.2=5 then 2 else 0

structure Tracked24 (a b : Shape) (l : ℕ) (B : Blocks) : Prop where
  ex : exchange a b (S24 a l) ((S24 a l).map (·+2))
  rows : ∀ u, atTrack24 a b (O24 a l) (P24 a l B) u
  size : n₂ b=n₂ a
  first : ∀ i, 0 < i → i ≤ l → val₂ b i=val₂ a i+moveBy24 B i
  rest : ∀ i, l < i → i ≤ n₂ a → val₂ b i=val₂ a i

def bound24 (a : Shape) (l : ℕ) :=
  0 < l → tag a l=1 → (val₂ a l-4,2) ∈ a → False


variable {B : Blocks}

theorem Upper24.onePair (h : Upper24 k r t l a) (p : 0 < i) (q : i≤l)
    (f : tag a i=1) : (source24 a i,1) ∈ a ∧ (source24 a i+2,2) ∈ a := by
  have b := h.above _ p q
  rw [source24,ite_eq_left f,Nat.sub_add_cancel (by omega)]
  exact ⟨(h.base p q f).1,atMem (h.val p q)⟩

theorem Upper24.oddSrc (h : Upper24 k r t l a) (p : 0 < i) (q : i≤l) :
    (source24 a i,2) ∉ a ↔ tag a i=1 := by
  constructor
  · intro n
    by_contra ne
    rw [source24,ite_eq_right ne] at n
    exact n (atMem (h.val p q))
  intro one x
  have := h.above _ p q
  have f := h.ev p q
  rw [source24,ite_eq_left one] at x
  have := separated h.valid (atMem (h.val p q)) x (by omega)
  omega

theorem Upper24.Osrc (h : Upper24 k r t l a) (p : 0 < i) (q : i≤l) (one : tag a i=1) :
    O24 a l (source24 a i) :=
  ⟨inSegment24.mpr ⟨i,p,q,rfl⟩,(h.oddSrc p q).mpr one⟩

theorem Upper24.lowerOne (h : Upper24 k r t l a) (p : 0 < i) (q : i≤l)
    (q1 : i+1 ≤ l) (one : tag a i=1) (f : at₂ a j (val₂ a i-4)) : j=i+1 ∧ tag a j=1 := by
  have b := h.above _ p q
  have g : val₂ a i=val₂ a j+4 := by have := f.2.2;omega
  have ev := h.ev p q
  have big := h.above _ (by omega : 0 < i+1) q1
  have gx := h.gap p (show i < i+1 by omega) q1
  have lo : belowOdd a (val₂ a j) := h.lo (by omega)
  have e := consecutive h.valid (i:=i) (j:=j) ⟨p,q.trans h.bound,g⟩ ⟨f.1,f.2.1,rfl⟩ lo
  have no : (val₂ a j,1) ∉ a := by
    intro m
    have := separated h.valid (h.base p q one).1 m (by omega)
    omega
  have no' : (val₂ a j-1,1) ∉ a := by
    intro m
    have : val₂ a j-1 < 2*t+1 := h.odd _ m (by dsimp;omega)
    omega
  have z := (h.base p q one).2.2
  rw [show val₂ a i-2=val₂ a j+2 by omega] at z
  refine ⟨e.symm,?_⟩
  rw [← e,tag,start,e]
  simp only [lo,not_true_eq_false,ite_false,no,z,ne_eq,and_false,no']


theorem Upper24.gapSrc (h : Upper24 k r t l a)
    (m : u ∈ S24 a l) : u+2 ∉ S24 a l := by
  intro n
  obtain ⟨i,p,q,e⟩ := inSegment24.mp m
  obtain ⟨j,r,s,f⟩ := inSegment24.mp n
  have p1 := sourceSpan24 a i
  have p2 := sourceSpan24 a j
  have g : j < i := by
    rcases lt_trichotomy j i with v|v|v
    · exact v
    · subst j
      omega
    have := h.gap p v s
    omega
  have d := h.gap r g q
  have one : tag a j=1 := by
    by_contra bad
    rw [source24,ite_eq_right bad] at f
    omega
  have b := h.above _ p q
  have z := (h.lowerOne r s (by omega) one
    (i:=j) (j:=i) ⟨p,q.trans h.bound,by omega⟩).2
  rw [source24,ite_eq_left z] at e
  omega

theorem Upper24.srcOdd (h : Upper24 k r t l a) (o : O24 a l u) :
    u ∈ S24 a l ∧ (u,1) ∈ a ∧ (u+2,2) ∈ a := by
  refine ⟨o.1,?_⟩
  obtain ⟨m,no⟩ := o
  obtain ⟨i,p,q,rfl⟩ := inSegment24.mp m
  exact h.onePair p q ((h.oddSrc p q).mp no)

theorem Upper24.srcNext (h : Upper24 k r t l a) (o : O24 a l u) (m : (u+4,1) ∈ a) :
    O24 a l (u+4) := by
  obtain ⟨z,no⟩ := o
  obtain ⟨i,p,q,rfl⟩ := inSegment24.mp z
  have one := (h.oddSrc p q).mp no
  have b := h.above _ p q
  rw [source24,ite_eq_left one,show val₂ a i-2+4=val₂ a i+2 by omega] at m ⊢
  refine ⟨Classical.byContradiction fun stop => h.oneTop p q one stop m,?_⟩
  intro n
  have := h.ev p q
  have := separated h.valid n (atMem (h.val p q)) (by omega)
  omega

theorem Upper24.srcLow (h : Upper24 k r t l a) (bn : bound24 a l) (o : O24 a l u) :
    (parts a).count u=1 ∨ O24 a l (u-4) := by
  obtain ⟨z,no⟩ := o
  obtain ⟨i,p,q,rfl⟩ := inSegment24.mp z
  have one := (h.oddSrc p q).mp no
  have b := h.above _ p q
  have ev := h.ev p q
  have e : source24 a i=val₂ a i-2 := by rw [source24,ite_eq_left one]
  have pos := List.count_pos_iff.mpr (inParts.mpr ⟨1,(h.onePair p q one).1⟩)
  by_cases v : (parts a).count (source24 a i) = 1
  · exact Or.inl v
  have lo : belowOdd a (source24 a i-1) := h.lo (by omega)
  have extra : (val₂ a i-4,2) ∈ a := by
    rw [twoRule24 h.valid,shortRule24 lo (by omega) (by omega)] at no
    rw [show val₂ a i-4=source24 a i-2 by omega]
    exact Classical.byContradiction fun d => no ⟨pos,d,fun _ => by omega⟩
  have aux : i+1 ≤ l := by
    rcases q.eq_or_lt with rfl|lt
    · exact (bn p one extra).elim
    exact lt
  obtain ⟨j,f⟩ := findVal extra
  obtain ⟨g,tg⟩ := h.lowerOne p q aux one f
  have o := h.Osrc f.1 (by omega) tg
  rw [source24,ite_eq_left tg,f.2.2,show val₂ a i-4-2=source24 a i-4 by omega] at o
  exact Or.inr o

theorem Upper24.srcAdjacent (h : Upper24 k r t l a) (m : u ∈ S24 a l) :
    ((u,1) ∈ a ∨ (u+2,1) ∈ a) ∧ ((u,2) ∈ a ∨ (u+2,2) ∈ a) := by
  by_cases no : (u,2) ∉ a
  · have z := h.srcOdd ⟨m,no⟩
    exact ⟨Or.inl z.2.1,Or.inr z.2.2⟩
  refine ⟨?_,Or.inl (not_not.mp no)⟩
  obtain ⟨i,p,q,rfl⟩ := inSegment24.mp m
  have notOne : tag a i≠1 := fun one => no ((h.oddSrc p q).mpr one)
  rw [source24,ite_eq_right notOne]
  have b := h.above _ p q
  have ev := h.ev p q
  have odd : (val₂ a i-1,1) ∉ a := by
    intro m
    have : val₂ a i-1 < 2*t+1 := h.odd _ m (by dsimp;omega)
    omega
  have lo : belowOdd a (val₂ a i) := h.lo (by omega)
  by_contra! bad
  apply notOne
  cases i with
  | zero => omega
  | succ i =>
    simp only [tag,start,lo,not_true_eq_false,ite_false,bad.1,bad.2,false_and,odd]


theorem Upper24.backTag (h : Upper24 k r t l a) (p : 0 < i) (q : i ≤ l)
    (s : high a i) (f : at₂ a j (val₂ a i+4)) : j+1=i ∧ tag a j=tag a i := by
  have b := h.above _ p q
  have lo : belowOdd a (val₂ a i) := h.lo (by omega)
  have ev := h.ev p q
  have e := consecutive h.valid f (h.val p q) lo
  refine ⟨e,?_⟩
  rcases s with two|three
  · have ne : tag a j≠1 := by
      intro one
      have z := (h.base f.1 (by omega) one).2.2
      rw [f.2.2,show val₂ a i+4-2=val₂ a i+2 by omega] at z
      have no : (val₂ a i,1) ∉ a := by
        intro m
        have := (selfTag (h.val p q) lo).mpr m
        omega
      have odd : (val₂ a i-1,1) ∉ a := by
        intro m
        have : val₂ a i-1 < 2*t+1 := h.odd _ m (by dsimp;omega)
        omega
      rw [← e,tag,start,e] at two
      simp only [lo,not_true_eq_false,ite_false,no,z,ne_eq,and_false,odd] at two
      omega
    have m : (val₂ a i+2,1) ∈ a := by
      cases i with
      | zero => omega
      | succ i =>
        simp only [tag,start,lo,not_true_eq_false,ite_false] at two
        split_ifs at two with _ e <;> norm_num at two
        exact e.1
    have no : (val₂ a i+4,1) ∉ a := by
      intro y
      have := separated h.valid y m (by omega)
      omega
    have odd : (val₂ a i+4-1,1) ∉ a := by
      intro n
      have : val₂ a i+4-1 < 2*t+1 := h.odd _ n (by dsimp;omega)
      omega
    have lb : belowOdd a (val₂ a i+4) := h.lo (by omega)
    rw [two]
    cases j with
    | zero => exact ((Nat.lt_irrefl 0) f.1).elim
    | succ j =>
      simp only [tag,start,f.2.2,lb,not_true_eq_false,ite_false,no,odd] at ne ⊢
      split_ifs at ne ⊢ <;> norm_num at *
  rw [three]
  have x := (selfTag (h.val p q) lo).mp three
  have missing : (val₂ a i+2,1) ∉ a := by
    intro y
    have := separated h.valid y x (by omega)
    omega
  apply (selfTag f (h.lo (by omega))).mpr
  exact blockFour h.valid (h.lo (by omega)) ev missing (atMem f) (by decide) (by decide)

theorem Upper24.Pmem (_h : Upper24 k r t l a) (lay : layout true a l B)
    (y : P24 a l B u) : u ∈ S24 a l := by
  obtain ⟨i,p,q,rfl,w⟩ := y
  refine inSegment24.mpr ⟨i,p,q,?_⟩
  have no : tag a i≠1 := by intro z;have := (sourceTag24 lay p q).mpr z;omega
  rw [source24,ite_eq_right no]

theorem Upper24.Pnext (h : Upper24 k r t l a) (lay : layout true a l B)
    (y : P24 a l B u) (m : (u+4,2) ∈ a) : P24 a l B (u+4) := by
  obtain ⟨i,p,q,rfl,w⟩ := y
  obtain ⟨j,f⟩ := findVal m
  obtain ⟨s,v,d,e,w₁,w₂,w₃,b,all,best⟩ := lay i p q
  rw [e] at w
  change d=3 ∨ d=5 at w
  have sw : high a i := by
    rcases w with rfl|rfl
    · have w : intervalAll s v (fun y => tag a y=2) ∧ singleAt a v := b.2
      exact Or.inl (w.1 _ w₁ w₂)
    have w : intervalAll s v (fun y => tag a y=3) ∧ (parts a).count (val₂ a v)=2 := b.2
    exact Or.inr (w.1 _ w₁ w₂)
  obtain ⟨ji,eq⟩ := h.backTag p q sw f
  refine ⟨j,f.1,by omega,f.2.2,?_⟩
  have lz : s ≤ j := by
    by_contra! bad
    have si : s=i := by omega
    subst s
    have line := b.1.2.2.2
    have rel := f.2.2
    have ch : chainAt a j v := ⟨f.1,by omega,b.1.2.2.1,by omega⟩
    have ext (z : ℤ) (t : intervalAll i v fun y => tag a y=z) :
        intervalAll j v fun y => tag a y=z := by
      intro y yj yv
      rcases yj.eq_or_lt with rfl|lt
      · exact eq.trans (t _ le_rfl w₂)
      exact t y (by omega) yv
    apply bad.not_ge
    apply best j d
    rcases w with rfl|rfl
    · have w : intervalAll i v (fun y => tag a y=2) ∧ singleAt a v := b.2
      exact ⟨ch,ext _ w.1,w.2⟩
    have w : intervalAll i v (fun y => tag a y=3) ∧ (parts a).count (val₂ a v)=2 := b.2
    exact ⟨ch,ext _ w.1,w.2⟩
  rw [all j lz (by omega)]
  exact w


theorem countSplit24 (u d : ℕ) (a : Shape) :
    (parts a).count u = a.count (u,d) + (parts (a.filter fun z => z.2 != d)).count u := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨v,m⟩ := x
    by_cases e : v=u <;> by_cases f : m=d <;>
      simp [parts,e,f] at * <;> omega


theorem threeBoth24 (one : (u,1) ∈ a) (two : (u,2) ∈ a) (f : many a u) :
    3 ≤ (parts a).count u := by
  obtain ⟨v,gt,m⟩ := f
  let a' := a.filter fun z => z.2 != 2
  have p : 0 < a.count (u,2) := List.count_pos_iff.mpr two
  have s : 0 < a'.count (u,1) := List.count_pos_iff.mpr (List.mem_filter.mpr ⟨one,by simp⟩)
  have t : 0 < (parts (a'.filter fun z => z.2 != 1)).count u :=
    List.count_pos_iff.mpr (inParts.mpr ⟨v,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨m,by simp; omega⟩,by simp; omega⟩⟩)
  rw [countSplit24 u 2]
  change 3 ≤ a.count (u,2)+(parts a').count u
  rw [countSplit24 u 1]
  omega

theorem Upper24.Pdrop (h : Upper24 k r t l a) (lay : layout true a l B)
    (m : u ∈ S24 a l) (z : (u,2) ∈ a) :
    P24 a l B u ↔ P24 a l B (u-4) ∨ (parts a).count u=1 ∨
      ((u,1) ∈ a ∧ (parts a).count u=2) := by
  have decomp : ∃ i, 0 < i ∧ i ≤ l ∧ val₂ a i=u ∧ tag a i ≠ 1 := by
    obtain ⟨i,p,q,rfl⟩ := inSegment24.mp m
    have no : tag a i ≠ 1 := fun f => (h.oddSrc p q).mpr f z
    exact ⟨i,p,q,by rw [source24,ite_eq_right no],no⟩
  constructor
  · rintro ⟨i,p,q,rfl,w⟩
    obtain ⟨s,v,d,e,si,iv,vl,b,all,_⟩ := lay i p q
    rw [e] at w
    change d=3 ∨ d=5 at w
    have big := h.above _ p q
    rcases iv.eq_or_lt with rfl|lt
    · right
      rcases w with rfl|rfl
      · have r : intervalAll s i (fun y => tag a y=2) ∧ singleAt a i := b.2
        exact Or.inl r.2
      have r : intervalAll s i (fun y => tag a y=3) ∧ (parts a).count (val₂ a i)=2 := b.2
      exact Or.inr ⟨(selfTag (h.val p q) (h.lo (by omega))).mp (r.1 i si le_rfl),r.2⟩
    left
    have b1 := h.above _ (p.trans lt) vl
    have ss := b.1.1
    have line := b.1.2.2.2
    have front := gapTotal h.valid ss si (q.trans h.bound) (h.lo (by omega))
    have back := gapTotal h.valid p iv (vl.trans h.bound) (h.lo (by omega))
    have ci : chainAt a i v := ⟨p,iv,vl.trans h.bound,by omega⟩
    have rel := (chainNext h.valid ci (h.lo (by omega)) lt).2
    refine ⟨i+1,by omega,by omega,by omega,?_⟩
    rw [all _ (by omega) lt]
    exact w
  obtain ⟨i,p,q,rfl,no⟩ := decomp
  have big := h.above _ p q
  rintro (prev|small)
  · have eq : val₂ a i-4+4=val₂ a i := by omega
    have aux := h.Pnext lay prev (by rwa [eq])
    rwa [eq] at aux
  obtain ⟨s,v,d,e,si,iv,_,b,_⟩ := lay i p q
  refine ⟨i,p,q,rfl,?_⟩
  rw [e]
  change d=3 ∨ d=5
  have tag3 := selfTag (h.val p q) (h.lo (by omega))
  have y := b.2
  simp only [ite_true] at y
  split at y
  · obtain ⟨tg,ma⟩ := y i si iv
    have := threeBoth24 (tag3.mp tg) z ma
    omega
  · exact (no (y _ si iv)).elim
  · exact Or.inl rfl
  · obtain ⟨tg,ct⟩ := y i si iv
    rcases small with e|⟨one,_⟩
    · omega
    have := tag3.mpr one
    omega
  · exact Or.inr rfl
  contradiction

theorem Upper24.policy (h : Upper24 k r t l a) (lay : layout true a l B) (bn : bound24 a l) :
    Tracks24 a t (S24 a l) (O24 a l) (P24 a l B) := by
  refine ⟨h.nodup,?_,fun _ => h.gapSrc,fun x m => ⟨And.right,fun z => ⟨m,z⟩⟩,
    fun _ => h.srcOdd,fun _ => h.Pmem lay,fun _ => h.srcAdjacent,
    fun _ => h.srcLow bn,fun _ => h.Pdrop lay,fun _ => h.srcNext,fun _ => h.Pnext lay⟩
  intro u e
  refine ⟨h.sourcesEven u e,?_⟩
  obtain ⟨i,p,q,rfl⟩ := inSegment24.mp e
  have := sourceSpan24 a i
  have := h.above _ p q
  omega


noncomputable def lifted24 (a : Shape) (l : ℕ) (B : Blocks) (u : ℕ) :=
  if P24 a l B u then u+2 else u

theorem rowOrdered24 (c : C k r a) : (row a 2).Pairwise (· > ·) := by
  rw [row,List.pairwise_map]
  apply (c.ordered.filter _).imp_of_mem
  intro x y hx hy rel
  have x1 := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have x2 := beq_iff_eq.mp (List.mem_filter.mp hy).2
  have := rel.2.2 (x1.trans x2.symm)
  omega

theorem Upper24.list (h : Upper24 k r t l a) (c : C k r b)
    (rows : ∀ u, atTrack24 a b (O24 a l) (P24 a l B) u) :
    row b 2 = (row a 2).map (lifted24 a l B) := by
  have big (x) (e : P24 a l B x) : 2*t+4 ≤ x ∧ (x,2) ∈ a := by
    obtain ⟨i,p,q,rfl,_⟩ := e
    exact ⟨h.above _ p q,atMem (h.val p q)⟩
  have order : ((row a 2).map (lifted24 a l B)).Pairwise (· > ·) := by
    rw [List.pairwise_map]
    apply (rowOrdered24 h.valid).imp_of_mem
    intro x y hx hy xy
    have up : x ≤ lifted24 a l B x := by unfold lifted24;split <;> omega
    apply lt_of_lt_of_le _ up
    unfold lifted24
    split
    · rename_i mv
      have g := (big _ mv).1
      have ev : x%2=0 := by
        by_contra bad
        have : x < 2*t+1 := h.odd _ (inRow.mp hx) (by dsimp;omega)
        omega
      have := separated h.valid (inRow.mp hx) (inRow.mp hy) xy
      omega
    exact xy
  apply List.Pairwise.eq_of_mem_iff (rowOrdered24 c) order
  intro u
  rw [inRow,(rows u).2,List.mem_map]
  constructor
  · rintro (⟨m,no⟩|prev)
    · exact ⟨u,inRow.mpr m,by rw [lifted24,ite_eq_right no]⟩
    have p := big _ prev
    exact ⟨u-2,inRow.mpr p.2,by rw [lifted24,ite_eq_left prev];omega⟩
  rintro ⟨x,m,rfl⟩
  rw [lifted24]
  split
  · rename_i prev
    exact Or.inr (by rwa [Nat.add_sub_cancel])
  rename_i no
  exact Or.inl ⟨inRow.mp m,no⟩

theorem Upper24.track (h : Upper24 k r t l a) (c : C k r b)
    (ex : exchange a b (S24 a l) ((S24 a l).map (·+2)))
    (rows : ∀ u, atTrack24 a b (O24 a l) (P24 a l B) u) :
    Tracked24 a b l B := by
  have eq := h.list c rows
  have size : n₂ b=n₂ a := by rw [n₂,eq,List.length_map];rfl
  have get (i) (p : 0 < i) (q : i ≤ n₂ a) :
      val₂ b i = lifted24 a l B (val₂ a i) := by
    rw [valGet p (q.trans size.ge),valGet p q]
    simp only [eq,List.getElem_map]
  refine ⟨ex,rows,size,?_,?_⟩
  · intro i p q
    have iff : P24 a l B (val₂ a i) ↔ (B i).2.2=3 ∨ (B i).2.2=5 := by
      refine ⟨?_,fun m => ⟨i,p,q,rfl,m⟩⟩
      rintro ⟨j,z,w,e,m⟩
      have g := uniqueAtIndex h.valid (h.val p q) (j:=j) ⟨z,w.trans h.bound,e⟩
      rwa [g]
    rw [get i p (q.trans h.bound),lifted24,moveBy24,iff]
    split <;> omega
  intro i z w
  have p : 0 < i := by omega
  have no : ¬P24 a l B (val₂ a i) := by
    rintro ⟨j,y,x,e,_⟩
    have g := uniqueAtIndex h.valid (i:=i) (j:=j) ⟨p,w,rfl⟩ ⟨y,x.trans h.bound,e⟩
    omega
  rw [get _ p w,lifted24,ite_eq_right no]

theorem Upper24.forward (par : parameters k r) (h : Upper24 k r t l a)
    {B : Blocks} (lay : layout true a l B) (bn : bound24 a l) :
    ∃ b, C k r b ∧ belowOdd b (2*t+1) ∧ dilation a b l ∧ Tracked24 a b l B := by
  obtain ⟨b,c,m⟩ := h.move par
  obtain ⟨odd,rows⟩ := (h.policy lay bn).rows m h.valid c h.odd
  refine ⟨b,c,odd,?_,h.track c m rows⟩
  refine ⟨B,lay,?_⟩
  have e : Audit.A8199.segment
      (fun i => if (B i).2.2=2 then val₂ a i-2 else val₂ a i) 1 l =
      Audit.A8199.segment (source24 a) 1 l := by
    unfold Audit.A8199.segment
    apply List.map_congr_left
    intro i hi
    obtain ⟨p,q⟩ := (sourceRange24 _ _).mp hi
    simp only [source24,sourceTag24 lay p q]
  dsimp only
  rw [e]
  exact m


def marksLay (a : Shape) (u : ℕ) := (a.filter fun z => z.1 == u).map Prod.snd

theorem memLay : d ∈ marksLay a u ↔ (u,d) ∈ a := by
  simp [marksLay,Prod.exists]

theorem countLay (c : C k r a) (u : ℕ) :
    (marksLay a u).toFinset.card = (parts a).count u := by
  have m : (marksLay a u).Nodup := by
    rw [marksLay,List.Nodup,List.pairwise_map]
    apply (c.ordered.filter _).imp_of_mem
    intro x y hx hy rel e
    have a1 : x.1 = u := eq_of_beq (List.mem_filter.mp hx).2
    have a2 : y.1 = u := eq_of_beq (List.mem_filter.mp hy).2
    exact (rel.2.1 (a2.trans a1.symm)).2.ne e.symm
  rw [List.toFinset_card_of_nodup m]
  simp [parts,marksLay,List.count_eq_length_filter,List.filter_map,Function.comp_def]

theorem manyLay (c : C k r a) (m : (u,1) ∈ a) (n : (u,2) ∈ a) :
    many a u ↔ 3 ≤ (parts a).count u := by
  rw [← countLay c]
  have sub : ({1,2} : Finset ℕ) ⊆ (marksLay a u).toFinset := by
    simp [insert_subset_iff,memLay,m,n]
  have card : ({1,2} : Finset ℕ).card=2 := by decide
  constructor
  · rintro ⟨d,g,h⟩
    have lt : ({1,2} : Finset ℕ) ⊂ (marksLay a u).toFinset := by
      refine ⟨sub,fun rev => ?_⟩
      have s := rev (List.mem_toFinset.mpr (memLay.mpr h))
      simp at s
      omega
    have := card_lt_card lt
    omega
  intro t
  by_contra f
  have rev : (marksLay a u).toFinset ⊆ ({1,2} : Finset ℕ) := by
    intro d hd
    have v := memLay.mp (List.mem_toFinset.mp hd)
    have b : 0 < d := (c.bounds _ v).2.1
    have q : ¬2<d := fun z => f ⟨d,z,v⟩
    simp
    omega
  have := card_le_card rev
  omega

theorem Upper24.tagsLay (h : Upper24 k r t l a) (m : 0 < i) (n : i ≤ l) :
    tag a i = 1 ∨ tag a i = 2 ∨ tag a i = 3 := by
  have big := h.above i m n
  have lo : belowOdd a (val₂ a i) := h.lo (by omega)
  have ev := h.ev m n
  have no : (val₂ a i - 1,1) ∉ a := by
    intro e
    have : val₂ a i - 1 < 2*t+1 := h.odd _ e (by dsimp; omega)
    omega
  cases i with
  | zero => omega
  | succ i =>
    simp only [tag,start,lo,not_true_eq_false,ite_false,no]
    split_ifs <;> norm_num

theorem Upper24.threeLay (h : Upper24 k r t l a) (m : 0 < i) (n : i ≤ l)
    (e : tag a i=3) :
    2 ≤ (parts a).count (val₂ a i) ∧
    (many a (val₂ a i) ↔ 3 ≤ (parts a).count (val₂ a i)) := by
  have big := h.above i m n
  have one := (selfTag (h.val m n) (h.lo (by omega))).mp e
  have two := atMem (h.val m n)
  exact ⟨twoMarks24 one two,manyLay h.valid one two⟩

def endpointLay (a : Shape) (i d : ℕ) :=
  match d with
  | 1 => tag a i = 3 ∧ many a (val₂ a i)
  | 2 => tag a i = 1
  | 3 => tag a i = 2 ∧ singleAt a i
  | 4 => tag a i = 2 ∧ 2 ≤ (parts a).count (val₂ a i)
  | 5 => tag a i = 3 ∧ (parts a).count (val₂ a i) = 2
  | _ => False

theorem Upper24.uniqueLay (h : Upper24 k r t l a) (m : 0 < i) (n : i ≤ l)
    (x : endpointLay a i d) (y : endpointLay a i j) : d = j := by
  have k : tag a i=3 → many a (val₂ a i) → 3 ≤ (parts a).count (val₂ a i) :=
    fun e => (h.threeLay m n e).2.mp
  unfold endpointLay singleAt at x y
  split at x <;> split at y <;> grind

theorem tailLay (b : blockKind true a i j d) : endpointLay a j d := by
  have q := b.1.2.1
  have f := b.2
  simp only [ite_true] at f
  split at f
  · exact f j q le_rfl
  · exact f j q le_rfl
  · exact ⟨f.1 j q le_rfl,f.2⟩
  · exact f j q le_rfl
  · exact ⟨f.1 j q le_rfl,f.2⟩
  contradiction

theorem endOfLayoutLay {B : Blocks} (lay : layout true a l B) (m : 0 < l) :
    endpointLay a l (B l).2.2 := by
  obtain ⟨i,j,d,e,_,l₁,l₂,b,_⟩ := lay l m le_rfl
  have := le_antisymm l₂ l₁
  subst j
  rw [e]
  exact tailLay b

theorem Upper24.lastIffLay (h : Upper24 k r t l a) {B : Blocks} (lay : layout true a l B)
    (p : 0 < l) : (B l).2.2=d ↔ endpointLay a l d := by
  have e := endOfLayoutLay lay p
  exact ⟨fun eq => eq ▸ e,h.uniqueLay p le_rfl e⟩

theorem Upper24.lastLay (h : Upper24 k r t l a) {B : Blocks} (lay : layout true a l B)
    (p : 0 < l) :
    ((B l).2.2=1 ↔ tag a l = 3 ∧ many a (val₂ a l)) ∧
    ((B l).2.2=2 ↔ tag a l = 1) ∧
    ((B l).2.2=3 ↔ tag a l = 2 ∧ singleAt a l) ∧
    ((B l).2.2=4 ↔ tag a l = 2 ∧ 2 ≤ (parts a).count (val₂ a l)) ∧
    ((B l).2.2=5 ↔ tag a l = 3 ∧ (parts a).count (val₂ a l) = 2) :=
  ⟨h.lastIffLay lay p,h.lastIffLay lay p,h.lastIffLay lay p,h.lastIffLay lay p,h.lastIffLay lay p⟩

def groupLay (a : Shape) (i d : ℕ) :=
  match d with
  | 1 => tag a i = 3 ∧ many a (val₂ a i)
  | 2 => tag a i = 1
  | 3 => tag a i = 2
  | 4 => tag a i = 2 ∧ 2 ≤ (parts a).count (val₂ a i)
  | 5 => tag a i = 3
  | _ => False

theorem groupOfLay (x : blockKind true a i j d) (m : i ≤ u) (n : u ≤ j) :
    groupLay a u d := by
  have f := x.2
  simp only [ite_true] at f
  split at f
  · exact f u m n
  · exact f u m n
  · exact f.1 u m n
  · exact f u m n
  · exact f.1 u m n
  contradiction

structure StageLay (k r t l : ℕ) (a b : Shape) (B : Blocks) : Prop where
  h : Upper24 k r t l a
  lay : layout true a l B
  f : C k r b
  lo : belowOdd b (2*t+1)
  tr : Tracked24 a b l B

variable {s : ℕ}

theorem StageLay.new (z : StageLay k r t l a b B) : Upper24 k r t l b := by
  refine ⟨z.f,z.lo,z.tr.size.symm ▸ z.h.bound,?_⟩
  intro i m n
  rw [z.tr.first _ m n]
  exact le_trans (z.h.above i m n) (Nat.le_add_right _ _)

theorem StageLay.group (z : StageLay k r t l a b B) (p : 0 < i) (q : i ≤ l) :
    groupLay a i (B i).2.2 := by
  obtain ⟨u,v,d,e,m,n,_,b,_⟩ := z.lay i p q
  rw [e]
  exact groupOfLay b m n

theorem StageLay.trackOne (z : StageLay k r t l a b B) (p : 0 < i) (q : i ≤ l)
    (e : tag a i=1 ∨ tag a i=3) :
    (val₂ a i,1) ∈ b := by
  apply (z.tr.rows _).1.mpr
  rcases e with e|e
  · have x := z.h.Osrc p q e
    rw [source24,ite_eq_left e] at x
    exact .inr x
  have g := z.h.above _ p q
  exact .inl ⟨(selfTag (z.h.val p q) (z.h.lo (by omega))).mp e,
    fun y => y.2 (atMem (z.h.val p q))⟩

theorem Upper24.twoDataLay (h : Upper24 k r t l a) (p : 0 < i) (q : i ≤ l)
    (e : tag a i=2) :
    (val₂ a i,1) ∉ a ∧ (val₂ a i+2,1) ∈ a ∧ (val₂ a i-2,1) ∈ a := by
  have g := h.above _ p q
  have ev := h.ev p q
  have m := atMem (h.val p q)
  have n : (val₂ a i,1) ∉ a := by
    intro y
    have := (selfTag (h.val p q) (h.lo (by omega))).mpr y
    omega
  have source : val₂ a i ∈ S24 a l :=
    inSegment24.mpr ⟨i,p,q,by rw [source24,ite_eq_right (by omega)]⟩
  have b := (h.srcAdjacent source).1.resolve_left n
  have r := (rowLocal24 h.valid (u:=val₂ a i) (h.lo (by omega)) ev (by omega)).1
  have v := List.count_pos_iff.mpr (inParts.mpr ⟨2,m⟩)
  exact ⟨n,b,Classical.byContradiction (fun f => n (r.mpr ⟨v,f⟩))⟩

theorem StageLay.twoDown (z : StageLay k r t l a b B) (p : 0 < i) (q : i ≤ l)
    (e : tag a i=2) :
    (val₂ a i,1) ∉ b ∧ (val₂ a i+2,1) ∈ b ∧ (val₂ a i-2,1) ∈ b := by
  obtain ⟨x,y,w⟩ := z.h.twoDataLay p q e
  have g := z.h.above _ p q
  have u : val₂ a i ∈ S24 a l :=
    inSegment24.mpr ⟨i,p,q,by rw [source24,ite_eq_right (by omega)]⟩
  have v : val₂ a i-2 ∉ S24 a l := by
    intro j
    exact z.h.gapSrc j (by rw [Nat.sub_add_cancel (by omega)];exact u)
  refine ⟨?_,(z.tr.rows _).1.mpr (.inl ⟨y,fun f => z.h.gapSrc u f.1⟩),
    (z.tr.rows _).1.mpr (.inl ⟨w,fun f => v f.1⟩)⟩
  intro t
  rcases (z.tr.rows _).1.mp t with f|f
  · exact x f.1
  exact v f.1

theorem StageLay.twoTag (z : StageLay k r t l a b B) (p : 0 < i) (q : i ≤ l)
    (same : val₂ b i = val₂ a i) (e : tag a i=2) : tag b i=2 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have g := z.new.above _ p q
    have o : belowOdd b (val₂ b (i+1)) := z.new.lo (by omega)
    obtain ⟨no,y,_⟩ := z.twoDown p q e
    rw [← same] at no y
    have ne : (start b i).2 ≠ val₂ b (i+1)+2 := by
      intro eq
      by_cases u : 0 < i
      · have r := z.new.gap u (show i < i+1 by omega) q
        have a1 := z.h.gap u (show i < i+1 by omega) q
        have a2 := z.tr.first i u (by omega)
        obtain ⟨s,w⟩ := matchRange u (z.new.lo (u:=val₂ b i) (by omega))
        have old := (z.h.backTag p q (Or.inl e) (i:=i+1) (j:=i)
          ⟨u,by have := z.h.bound;omega,by omega⟩).2
        have := ih u (by omega) (by omega) (old.trans e)
        have := w (by omega)
        omega
      have ij : i=0 := by omega
      subst i
      simp [start] at eq
    exact (upTag o y ne).resolve_right fun x => no ((selfTag (z.new.val p q) o).mp x)

theorem StageLay.gain (z : StageLay k r t l a b B) (m : u ∈ S24 a l) :
    (parts b).count (u+2) = (parts a).count (u+2) + 1 := by
  have w := shiftCounts24 z.tr.ex (u+2)
  have n : u+2 ∉ S24 a l := z.h.gapSrc m
  have m' : u+2 ∈ (S24 a l).map (·+2) := List.mem_map_of_mem (f:=fun x => x+2) m
  have nodup : ((S24 a l).map (·+2)).Nodup := by
    apply List.Nodup.map _ z.h.nodup
    exact fun i j e => Nat.add_right_cancel e
  rw [List.count_eq_one_of_mem nodup m',List.count_eq_zero_of_not_mem n] at w
  omega

def newGroupLay (b : Shape) (i d : ℕ) :=
  match d with
  | 1 => tag b i=3 ∧ occurs b i
  | 2 => tag b i=3
  | 3 => tag b i=3
  | 4 => tag b i=2 ∧ 2 ≤ (parts b).count (val₂ b i+2)
  | 5 => tag b i=1 ∨ tag b i=2
  | _ => False

theorem StageLay.newGroup (z : StageLay k r t l a b B) (m : 0 < i) (n : i ≤ l)
    (e : (B i).2.2=d) : newGroupLay b i d := by
  have g := z.group m n
  rw [e] at g
  have v := z.tr.first _ m n
  rw [moveBy24,e] at v
  have w := z.new.above _ m n
  have sg := selfTag (z.new.val m n) (z.new.lo (by omega))
  have gain : tag a i≠1 →
      (parts b).count (val₂ a i+2) = (parts a).count (val₂ a i+2) + 1 := by
    intro h
    exact z.gain (inSegment24.mpr ⟨i,m,n,by rw [source24,ite_eq_right h]⟩)
  unfold groupLay at g
  split at g
  · norm_num at v
    refine ⟨sg.mpr (v.symm ▸ z.trackOne m n (Or.inr g.1)),?_⟩
    rw [occurs,v,← List.count_pos_iff,gain (by omega)]
    omega
  · norm_num at v
    exact sg.mpr (v.symm ▸ z.trackOne m n (Or.inl g))
  · norm_num at v
    exact sg.mpr (v.symm ▸ (z.twoDown m n g).2.1)
  · norm_num at v
    have t := (z.h.twoDataLay m n g.1).2.1
    have := List.count_pos_iff.mpr (inParts.mpr ⟨1,t⟩)
    refine ⟨z.twoTag m n v g.1,?_⟩
    rw [v,gain (by omega)]
    omega
  · norm_num at v
    have no : tag b i≠3 := by
      intro h
      have y := sg.mp h
      rw [v] at y
      have ev := z.h.ev m n
      have := separated z.f y (z.trackOne m n (Or.inr g)) (by omega)
      omega
    change tag b i=1 ∨ tag b i=2
    have := z.new.tagsLay m n
    omega
  contradiction

def bestLay (a : Shape) (i j : ℕ) := ∀ u v, blockKind true a u j v → i ≤ u

theorem extLay (m : 0 < u) (e : u+1=i) (x : val₂ a u=val₂ a i+4)
    (g : groupLay a u d) (b : blockKind true a i j d) (best : bestLay a i j) : False := by
  have le := b.1.2.1
  have eq := b.1.2.2.2
  have ch : chainAt a u j := ⟨m,by omega,b.1.2.2.1,by omega⟩
  have ext {P : ℕ → Prop} (h : P u) (l : intervalAll i j P) : intervalAll u j P := by
    intro v p q
    rcases p.eq_or_lt with rfl|lt
    · exact h
    exact l v (by omega) q
  apply (show ¬i ≤ u by omega)
  apply best u d
  have t := b.2
  simp only [ite_true] at t
  split at t
  · exact ⟨ch,ext g t⟩
  · exact ⟨ch,ext g t⟩
  · exact ⟨ch,ext g t.1,t.2⟩
  · exact ⟨ch,ext g t⟩
  · exact ⟨ch,ext g t.1,t.2⟩
  contradiction

theorem StageLay.noGain (z : StageLay k r t l a b B) (m : u ∈ S24 a l) :
    (parts b).count (u+4) ≤ (parts a).count (u+4) := by
  have w := shiftCounts24 z.tr.ex (u+4)
  have n : u+4 ∉ (S24 a l).map (·+2) := by
    intro k
    obtain ⟨v,h,e⟩ := List.mem_map.mp k
    exact z.h.gapSrc m ((show v=u+2 by omega) ▸ h)
  rw [List.count_eq_zero_of_not_mem n] at w
  omega

theorem StageLay.topTwo (z : StageLay k r t l a b B) (b₂ : blockKind true a i j 2)
    (q : j ≤ l) (best : bestLay a i j) :
    val₂ a i+2 ∉ parts b := by
  have p := b₂.1.1
  have n := b₂.1.2.1.trans q
  have one : tag a i=1 := groupOfLay b₂ le_rfl b₂.1.2.1
  have m := z.h.Osrc p n one
  have u := z.h.above _ p n
  have v := z.h.ev p n
  rw [source24,ite_eq_left one] at m
  have eq : val₂ a i-2+4=val₂ a i+2 := by omega
  have no : (val₂ a i+2,1) ∉ a := by
    intro x
    have h := z.h.srcNext m (by rwa [eq])
    rw [eq] at h
    obtain ⟨w,mw,nw,hw⟩ := inSegment24.mp h.1
    have tg := (z.h.oddSrc mw nw).mp (hw.symm ▸ h.2)
    rw [source24,ite_eq_left tg] at hw
    have hwm : at₂ a w (val₂ a i+4) := ⟨mw,nw.trans z.h.bound,by omega⟩
    exact extLay (d:=2) mw (consecutive z.h.valid hwm (z.h.val p n) (z.h.lo (by omega)))
      hwm.2.2 tg b₂ best
  have c := (rowLocal24 z.h.valid (u:=val₂ a i+2) (z.h.lo (by omega))
    (by omega) (by omega)).1
  rw [Nat.add_sub_cancel] at c
  have bnd := z.noGain m.1
  rw [eq] at bnd
  intro x
  exact no (c.mpr ⟨(List.count_pos_iff.mpr x).trans_le bnd,(z.h.base p n one).2.1⟩)

theorem StageLay.topMove (z : StageLay k r t l a b B) (bl : blockKind true a i j d)
    (q : j ≤ l) (best : bestLay a i j) (move : d=3 ∨ d=5) :
    (parts b).count (val₂ a i+4) ≤ 1 ∧ (d=3 → val₂ a i+4 ∉ parts b) := by
  have p := bl.1.1
  have n := bl.1.2.1.trans q
  have g := groupOfLay bl le_rfl bl.1.2.1
  have highI : high a i := by
    rcases move with rfl|rfl
    · exact Or.inl g
    exact Or.inr g
  have ts : tag a i≠1 := by unfold high at highI;omega
  have m : val₂ a i ∈ S24 a l :=
    inSegment24.mpr ⟨i,p,n,by rw [source24,ite_eq_right ts]⟩
  have no : (val₂ a i+4,2) ∉ a := by
    intro x
    obtain ⟨y,r⟩ := findVal x
    obtain ⟨e,w⟩ := z.h.backTag p n highI r
    apply extLay r.1 e r.2.2 _ bl best
    rcases move with rfl|rfl
    · exact w.trans g
    exact w.trans g
  have u := z.h.above _ p n
  have v := z.h.ev p n
  have c := (rowLocal24 z.h.valid (u:=val₂ a i+4) (z.h.lo (by omega))
    (by omega) (by omega)).2
  have no₂ : (val₂ a i+4-2,2) ∉ a := by
    intro e
    have := separated z.h.valid e (atMem (z.h.val p n)) (by omega)
    omega
  have count := z.noGain m
  constructor
  · by_contra! t
    exact no (c.mpr ⟨by omega,no₂,fun _ => by omega⟩)
  rintro rfl t
  apply no
  refine c.mpr ⟨(List.count_pos_iff.mpr t).trans_le count,no₂,?_⟩
  intro x
  have := separated z.h.valid x (z.h.twoDataLay p n g).2.1 (by omega)
  omega

theorem StageLay.nextBlock (z : StageLay k r t l a b B) (q : j < l)
    (eq : B j=(i,j,d)) :
    ∃ v e, B (j+1)=(j+1,v,e) ∧ j+1 ≤ v ∧ v ≤ l ∧
      blockKind true a (j+1) v e ∧ bestLay a (j+1) v := by
  obtain ⟨s,v,e,et,m,n,w,b,r,best⟩ := z.lay (j+1) (by omega) q
  have sj : s=j+1 := by
    by_contra bad
    have rx := eq.symm.trans (r j (by omega) (by omega))
    have := (Prod.mk.inj (Prod.mk.inj rx).2).1
    omega
  subst s
  exact ⟨v,e,et,n,w,b,best⟩

theorem StageLay.apart (z : StageLay k r t l a b B) (p : 0 < j) (q : j < l)
    (eq : B j=(i,j,d)) (x : val₂ a j = val₂ a (j+1)+4) : (B (j+1)).2.2≠d := by
  obtain ⟨v,e,et,_,_,bl,best⟩ := z.nextBlock q eq
  rw [et]
  change e≠d
  rintro rfl
  have g := z.group p q.le
  rw [eq] at g
  exact extLay p rfl x g bl best

theorem StageLay.bottomTwo (z : StageLay k r t l a b B)
    (p : 0 < j) (q : j ≤ l) (eq : B j=(i,j,2)) :
    (val₂ a j-4,1) ∉ b := by
  have one : tag a j=1 := (sourceTag24 z.lay p q).mp (by rw [eq])
  have m := (z.h.base p q one).1
  have big := z.h.above _ p q
  have ev := z.h.ev p q
  intro t
  rcases (z.tr.rows _).1.mp t with x | x
  · have := separated z.h.valid m x.1 (by omega)
    omega
  obtain ⟨u,pu,qu,f⟩ := inSegment24.mp x.1
  have tg := (z.h.oddSrc pu qu).mp (f.symm ▸ x.2)
  rw [source24,ite_eq_left tg] at f
  have y := z.h.above _ pu qu
  have n : val₂ a j=val₂ a u+4 := by omega
  have g := consecutive z.h.valid (i:=j) (j:=u) ⟨p,q.trans z.h.bound,n⟩
    (z.h.val pu qu) (z.h.lo (by omega))
  subst u
  exact z.apart p qu eq n ((sourceTag24 z.lay pu qu).mpr tg)

theorem rangeLay (x : blockKind true a i j d) : 1 ≤ d ∧ d ≤ 5 := by
  have f := x.2
  simp only [ite_true] at f
  split at f <;> first | contradiction | decide

theorem StageLay.newBlock (z : StageLay k r t l a b B)
    (bl : blockKind true a i j d) (q : j ≤ l)
    (r : intervalAll i j (fun u => B u = (i,j,d))) (best : bestLay a i j) :
    blockKind false b i j d := by
  obtain ⟨p,n,_,x⟩ := bl.1
  have pj := p.trans_le n
  have qi := n.trans q
  have ei := r i le_rfl n
  have ej := r j n le_rfl
  have v := z.tr.first i p qi
  have w := z.tr.first j pj q
  rw [moveBy24,ei] at v
  rw [moveBy24,ej] at w
  have ch : chainAt b i j := ⟨p,n,q.trans z.new.bound,by dsimp at v w;omega⟩
  have all : intervalAll i j (fun u => newGroupLay b u d) := by
    intro u m n
    exact z.newGroup (p.trans_le m) (n.trans q) (by rw [r u m n])
  have ⟨d1,d5⟩ := rangeLay bl
  interval_cases d
  · exact ⟨ch,all⟩
  · norm_num at v w
    exact ⟨ch,all,by rw [occurs,v];exact z.topTwo bl q best,
      by rw [w];exact z.bottomTwo pj q ej⟩
  · norm_num at v w
    obtain ⟨_,m⟩ := z.topMove bl q best (.inl rfl)
    have g : tag a j = 2 := groupOfLay bl n le_rfl
    have bnd := z.h.above _ pj q
    exact ⟨ch,all,by rw [occurs,v];exact m rfl,
      by rw [w,show val₂ a j+2-4=val₂ a j-2 by omega];exact (z.twoDown pj q g).2.2⟩
  · exact ⟨ch,all⟩
  norm_num at v
  exact ⟨ch,all,by rw [v];exact (z.topMove bl q best (.inr rfl)).1⟩

noncomputable def classLay (b : Shape) (i : ℕ) :=
  if tag b i=3 then (if occurs b i then 1 else 2)
  else if 2 ≤ (parts b).count (val₂ b i+2) then 4 else 5

def normLay (d : ℕ) := if d=3 then 2 else d

theorem dataLay (x : blockKind false b i j d) : 1 ≤ d ∧ d ≤ 5 ∧
    classLay b i = normLay d ∧ intervalAll i j (fun u => newGroupLay b u d) := by
  have n := x.1.2.1
  have f := x.2
  simp only [Bool.false_eq_true,ite_false] at f
  split at f
  · have h := f i le_rfl n
    exact ⟨by decide,by decide,by simp [classLay,normLay,h],f⟩
  · have h := f.1 i le_rfl n
    exact ⟨by decide,by decide,by simp [classLay,normLay,h,f.2.1],f.1⟩
  · have h := f.1 i le_rfl n
    exact ⟨by decide,by decide,by simp [classLay,normLay,h,f.2.1],f.1⟩
  · have h := f i le_rfl n
    exact ⟨by decide,by decide,by simp [classLay,normLay,h],f⟩
  · have h := f.1 i le_rfl n
    have no : tag b i≠3 := by omega
    have sm : ¬ 2 ≤ (parts b).count (val₂ b i+2) := by have := f.2;omega
    exact ⟨by decide,by decide,by simp [classLay,normLay,no,sm],f.1⟩
  contradiction

theorem edgeLay (bl : blockKind false b i j d) (big : blockKind false b i u v)
    (lt : j < u) (next : blockKind false b (j+1) s n) :
    (d=1 → n=1) ∧ ((d=2 ∨ d=3) → tag b (j+1)=3 ∧ n≤3) ∧
    (d=4 → n=4) ∧ (d=5 → 4≤n) := by
  obtain ⟨d₁,d₂,D,_⟩ := dataLay bl
  obtain ⟨v₁,v₂,V,F⟩ := dataLay big
  obtain ⟨n₁,n₂,N,_⟩ := dataLay next
  have g := F (j+1) (by have := bl.1.2.1;omega) lt
  have ev := D.symm.trans V
  clear F V D
  unfold normLay at *
  unfold classLay at N
  unfold newGroupLay at g
  split at g <;> grind

theorem Upper24.tightLay (h : Upper24 k r t l a) (ch : chainAt a i u)
    (ul : u ≤ l) (m : i ≤ j) (n : j < u) :
    val₂ a j = val₂ a (j+1) + 4 := by
  have p := ch.1
  have pu : 0 < u := by omega
  have pj : 0 < j := by omega
  have e := ch.2.2.2
  have b := h.above _ pj (by omega)
  have f := h.above _ pu ul
  have g := gapTotal h.valid p m (by have := h.bound;omega) (h.lo (by omega))
  have w := gapTotal h.valid (show 0 < j+1 by omega) n (by have := h.bound;omega)
    (h.lo (by omega))
  have r := h.gap pj (show j < j+1 by omega) (by omega)
  omega

theorem joinLay (p : 1 ≤ d) (q : d ≤ 5) (m : 1 ≤ n) (w : n ≤ 5)
    (r : d=1 → n=1) (s : d=2 ∨ d=3 → n≤3)
    (u : d=4 → n=4) (v : d=5 → 4 ≤ n)
    (ge : (if d=3 ∨ d=5 then 2 else (0:ℕ)) ≤ (if n=3 ∨ n=5 then 2 else 0))
    (no : d≠2) : d=n := by
  split_ifs at ge <;> omega

theorem StageLay.longest (z : StageLay k r t l a b B)
    (bl : blockKind false b i j d) (q : j ≤ l) (eq : B j=(i,j,d))
    (u v : ℕ) (w : u ≤ l) (big : blockKind false b i u v) : u ≤ j := by
  by_contra! lt
  have m := bl.1.2.1
  have p := bl.1.1.trans_le m
  have jl : j < l := lt.trans_le w
  have y := z.new.tightLay big.1 w m lt
  have x := z.h.gap p (show j < j+1 by omega) jl
  obtain ⟨s,n,en,ns,sl,next,best⟩ := z.nextBlock jl eq
  have mem : intervalAll (j+1) s (fun u => B u=(j+1,s,n)) := by
    obtain ⟨i',j',d',e,_,_,_,_,r,_⟩ := z.lay (j+1) (by omega) jl
    rw [en] at e
    obtain ⟨rfl,rfl,rfl⟩ := show j+1=i' ∧ s=j' ∧ n=d' from by simpa using e
    exact r
  obtain ⟨r,h,t,case5⟩ := edgeLay bl big lt (z.newBlock next sl mem best)
  have nd : d ≠ 2 := by
    rintro rfl
    have bnd := z.new.above _ (show 0 < j+1 by omega) jl
    have c := (selfTag (z.new.val (show 0 < j+1 by omega) jl)
      (z.new.lo (by omega))).mp (h (.inl rfl)).1
    have e := z.tr.first j p q
    rw [moveBy24,eq] at e
    norm_num at e
    rw [show val₂ b (j+1)=val₂ a j-4 by omega] at c
    exact z.bottomTwo p q eq c
  have b₁ := z.tr.first j p q
  have b₂ := z.tr.first (j+1) (by omega) jl
  rw [moveBy24,eq] at b₁
  rw [moveBy24,en] at b₂
  dsimp only at b₁ b₂
  have range := dataLay bl
  have nr := rangeLay next
  have e := joinLay range.1 range.2.1 nr.1 nr.2 r (fun e => (h e).2) t case5 (by omega) nd
  subst n
  exact z.apart p jl eq (by omega) (by rw [en])

theorem Upper24.downLay (h : Upper24 k r t l a) {B : Blocks} (lay : layout true a l B)
    (_bn : bound24 a l) (f : C k r b) (lo : belowOdd b (2*t+1)) (tr : Tracked24 a b l B) :
    layout false b l B := by
  have z : StageLay k r t l a b B := ⟨h,lay,f,lo,tr⟩
  intro u p q
  obtain ⟨i,j,d,e,m,n,w,bl,r,best⟩ := lay u p q
  have g := z.newBlock bl w r best
  exact ⟨i,j,d,e,m,n,w,g,r,z.longest g w (r j (m.trans n) le_rfl)⟩


open Audit.A8199
open scoped Classical

variable {k r p t i j u d v n l : ℕ} {a b : Shape} {B : Blocks}

theorem beforeTail24 (lo : belowOdd a (2*t+1)) (mx : 2*t ≤ u)
    (top : ∀ i, 0 < i → i≤l → u+4 ≤ val₂ a i ∧ (val₂ a i=u+4 → tag a i=3))
    (x : ℕ) (xu : x≤u) : (start a l).2 ≠ x+2 := by
  intro eq
  by_cases z : l=0
  · rw [z,start] at eq
    dsimp at eq
    omega
  obtain ⟨b,f⟩ := top l (by omega) le_rfl
  have up : belowOdd a (val₂ a l) := fun w m e => (lo w m e).trans_le (by omega)
  obtain ⟨le,one⟩ := matchRange (by omega : 0 < l) up
  have := one (by omega)
  have := f (by omega)
  omega

theorem belowTrack24 (h : Upper24 k r t l a) (f : C k r b) (lo : belowOdd b (2*t+1))
    (tr : Tracked24 a b l B)
    (top : ∀ i, 0 < i → i≤l → u+4 ≤ val₂ a i ∧ (val₂ a i=u+4 → tag a i=3))
    (bot : ∀ i, l < i → i≤n₂ a → val₂ a i ≤ u) (mx : 2*t ≤ u) :
    (∀ i, l < i → i≤n₂ a → tag b i=tag a i) ∧
    (∀ v, v ≤ u+2 → (v∈parts b ↔ v∈parts a)) ∧
    (∀ i, 0 < i → i≤l → val₂ b i=u+4 → tag b i=3) := by
  have ns (v) (le : v ≤ u+2) : v ∉ S24 a l := by
    intro z
    obtain ⟨i,p,q,rfl⟩ := inSegment24.mp z
    obtain ⟨b,eq⟩ := top i p q
    unfold source24 at le
    split at le
    · have := eq (by omega)
      omega
    omega
  have cnt (v) (le : v ≤ u+2) : (parts a).count v=(parts b).count v := by
    have z := shiftCounts24 tr.ex v
    have e := countShift24 (S24 a l) 2 v (fun x m eq => ns x (by omega) m)
    rwa [e,List.count_eq_zero_of_not_mem (ns v le),add_zero,add_zero] at z
  have mem (v) (le : v ≤ u+2) : v∈parts b ↔ v∈parts a := by
    rw [←List.count_pos_iff,←List.count_pos_iff,cnt v le]
  have marked (v) (le : v ≤ u+2) : (v,1) ∈ b ↔ (v,1) ∈ a :=
    (sameRow24 h.valid f (u:=v) (fun z m => cnt z (by omega))).1
  have odds (x) : belowOdd b x ↔ belowOdd a x := by
    constructor
    · intro ob z m e
      have p : z.1 ≤ u+2 := by have := h.odd z m e;omega
      obtain ⟨d,w⟩ := inParts.mp ((mem z.1 p).mpr (List.mem_map_of_mem (f:=Prod.fst) m))
      exact ob (z.1,d) w e
    intro oa z m e
    have p : z.1 ≤ u+2 := by have := lo z m e;omega
    obtain ⟨d,w⟩ := inParts.mp ((mem z.1 p).mp (List.mem_map_of_mem (f:=Prod.fst) m))
    exact oa (z.1,d) w e
  have first (i) (p : 0 < i) (q : i≤l) :
      u+4 ≤ val₂ b i ∧ (val₂ b i=u+4 → tag b i=3) := by
    obtain ⟨a1,a2⟩ := top i p q
    have e := tr.first i p q
    refine ⟨by omega,?_⟩
    intro eq
    have old : val₂ a i=u+4 := by omega
    have m : (u+4,1) ∈ a :=
      (selfTag (i:=i) ⟨p,q.trans h.bound,old⟩ (h.lo (by omega))).mp (a2 old)
    have z : (u+4,2) ∈ a := atMem (i:=i) ⟨p,q.trans h.bound,old⟩
    have bg : belowOdd b (u+4) := fun w m e => (lo w m e).trans_le (by omega)
    apply (selfTag (i:=i) ⟨p,by rw [tr.size];exact q.trans h.bound,eq⟩ bg).mpr
    exact (tr.rows _).1.mpr (Or.inl ⟨m,fun o => o.2 z⟩)
  refine ⟨?_,mem,fun i p q => (first i p q).2⟩
  have fixed (j : ℕ) (gt : l < j) (le : j ≤ n₂ a) : start b j=start a j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have small := bot _ gt le
      have prev : ((start b j).2 ≠ val₂ a (j+1)+2) ↔
          ((start a j).2 ≠ val₂ a (j+1)+2) := by
        rcases (show l ≤ j by omega).eq_or_lt with rfl|lt
        · exact iff_of_true
            (beforeTail24 lo mx first _ small)
            (beforeTail24 h.odd mx top _ small)
        rw [ih lt (by omega)]
      rw [start,start,tr.rest _ gt le]
      simp only [odds,marked (val₂ a (j+1)) (by omega),marked (val₂ a (j+1)+2) (by omega),prev,
        marked (val₂ a (j+1)-1) (by omega)]
  exact fun i p q => congrArg Prod.fst (fixed i p q)


-- In cases 11 and 12 the two-marked part at x+6 is not of type 3.
-- Its one-marked blocker therefore occurs at x+4, excluding case 9.
theorem lateFour24 (h : Small k r p t a) (f : at₂ a p (2*t+2))
    (g : at₂ a (firstCl a p-1) (val₂ a (firstCl a p)+6))
    (nt : tag a (firstCl a p-1) ≠ 3) : val₂ a (firstCl a p)+4 ∈ parts a := by
  have b := (clusterInfo h f le_rfl).2.1
  have ev := topEven g (aboveSmall h (by omega))
  by_contra no
  apply nt
  apply (selfTag g (aboveSmall h (by omega))).mpr
  exact forcedMark h.valid (aboveSmall h (u:=val₂ a (firstCl a p)+4+1) (by omega))
    (by omega) (atMem g) (by decide) (by decide) (fun e => no (inParts.mpr ⟨1,e⟩))

-- All cases near the boundary can be read off from the same data.
-- This also settles the choice of the least case in the definition of I.
theorem lateClass24 (h : Small k r p t a) (pos : 0 < p) (mx : val₂ a p ≤ 2*t+4)
    (hi : j ≤ 12) (s : smallCase p t a j) :
    (if val₂ a p = 2*t+4 then
        if tag a p = 1 then 6 else if tag a p = 2 then 7 else
          if many a (2*t+4) then 5 else 4
      else if tag a p = 2 then 8 else
        if val₂ a (firstCl a p)+4 ∉ parts a then 9 else
        if val₂ a (firstCl a p)+6 ∉ parts a then 10 else
        if tag a (firstCl a p-1) = 1 then 11 else 12) = j := by
  interval_cases j
  · exact False.elim s
  · have b : aboveAt a p (2*t+6) := s.1
    unfold aboveAt at b
    omega
  · have b : val₂ a p = 2*t+6 := s.1.2.2
    omega
  · have b : val₂ a p = 2*t+6 := s.1.2.2
    omega
  · have b : val₂ a p = 2*t+4 := s.1.2.2
    have no : ¬many a (2*t+4) := s.2.2
    norm_num [b,s.2.1,no]
  · have b : val₂ a p = 2*t+4 := s.1.2.2
    have m : many a (2*t+4) := s.2.2
    norm_num [b,s.2.1,m]
  · have b : val₂ a p = 2*t+4 := s.1.2.2
    norm_num [b,s.2]
  · have b : val₂ a p = 2*t+4 := s.1.2.2
    norm_num [b,s.2]
  · norm_num [s.1.2.2,s.2]
  · norm_num [s.1.2.2,s.2.1,s.2.2]
  · norm_num [s.1.2.2,s.2.1,s.2.2.1,s.2.2.2]
  · have m := lateFour24 h s.1 s.2.2.1 (by rw [s.2.2.2]; decide)
    have w := inParts.mpr ⟨2,atMem s.2.2.1⟩
    norm_num [s.1.2.2,s.2.1,m,w,s.2.2.2]
  · have m := lateFour24 h s.1 s.2.2.1 (by rw [s.2.2.2]; decide)
    have w := inParts.mpr ⟨2,atMem s.2.2.1⟩
    norm_num [s.1.2.2,s.2.1,m,w,s.2.2.2]

theorem lateBase24 (lo : 6≤j) (hi : j≤12) (s : smallCase p t a j) :
    at₂ a p (val₂ a p) ∧ 2*t+2 ≤ val₂ a p ∧ val₂ a p ≤ 2*t+4 := by
  interval_cases j <;> (have e := s.1.2.2; exact ⟨⟨s.1.1,s.1.2.1,rfl⟩,by omega,by omega⟩)

theorem lateChoice24 (h : Small k r p t a) (lo : 6≤j) (hi : j≤12)
    (s : smallCase p t a j) : I p t a = insIdx p t a j := by
  obtain ⟨f,_,mx⟩ := lateBase24 lo hi s
  let c := sInf {i | smallCase p t a i}
  have w : smallCase p t a c := Nat.sInf_mem (s := {i | smallCase p t a i}) ⟨j,s⟩
  have l : c ≤ j := Nat.sInf_le (s := {i | smallCase p t a i}) s
  have e := (lateClass24 h f.1 mx (l.trans hi) w).symm.trans (lateClass24 h f.1 mx hi s)
  exact congrArg (insIdx p t a) e

theorem lateSecond24 (h : Small k r p t a) (lo : 11≤j) (hi : j≤12)
    (s : smallCase p t a j) :
    let x := val₂ a (firstCl a p)
    let y := val₂ a (secondCl a p)
    at₂ a (firstCl a p-1) (x+6) ∧ x+6 ≤ y ∧
      y ≤ I p t a ∧ (y < I p t a ∨ tag a (firstCl a p-1) = 1) ∧ I p t a % 2 = 0 := by
  have f : at₂ a p (2*t+2) := by interval_cases j <;> exact s.1
  have g : at₂ a (firstCl a p-1) (val₂ a (firstCl a p)+6) := by
    interval_cases j <;> exact s.2.2.1
  obtain ⟨⟨_,_,_,v⟩,_⟩ := topCluster g
  have bg := (clusterInfo h f le_rfl).2.1
  obtain ⟨gy,by',_⟩ := clusterInfo h g (by omega)
  have ev := topEven gy (aboveSmall h (by omega))
  dsimp only [secondCl]
  have e := g.2.2
  refine ⟨g,by omega,?_⟩
  rw [lateChoice24 h (by omega) hi s]
  interval_cases j
  · exact ⟨le_rfl,Or.inr s.2.2.2,ev⟩
  · simp only [insIdx,secondCl,show ¬(12:ℕ) ≤ 5 by decide,show ¬(12:ℕ) ≤ 10 by decide,
      show (12:ℕ) ≠ 11 by decide,ite_false]
    omega

theorem lateBound24 (h : Small k r p t a) (lo : 6≤j) (hi : j≤12)
    (s : smallCase p t a j) :
    let x := val₂ a (firstCl a p)
    x ≤ I p t a ∧ (x < I p t a ∨ tag a p = 1) ∧ I p t a % 2 = 0 := by
  dsimp only
  by_cases m : 11 ≤ j
  · obtain ⟨_,le,lim,_,ev⟩ := lateSecond24 h m hi s
    exact ⟨by omega,Or.inl (by omega),ev⟩
  obtain ⟨f,b,_⟩ := lateBase24 lo hi s
  obtain ⟨g,u,_⟩ := clusterInfo h f b
  have ev := topEven g (aboveSmall h (by omega))
  rw [lateChoice24 h lo hi s]
  have le : j ≤ 10 := by omega
  interval_cases j
  · exact ⟨le_rfl,Or.inr s.2,ev⟩
  all_goals norm_num [insIdx]; omega

theorem lateIndex24 (h : Small k r p t a) (lo : 6≤j) (hi : j≤12)
    (s : smallCase p t a j) :
    I p t a=insIdx p t a j ∧ val₂ a p ≤ I p t a ∧ I p t a % 2=0 := by
  obtain ⟨f,_,_⟩ := lateBase24 lo hi s
  have v := (topCluster f).1.2.2.2
  obtain ⟨bound,_,ev⟩ := lateBound24 h lo hi s
  exact ⟨lateChoice24 h lo hi s,by omega,ev⟩

-- A cluster below the cut survives intact. If its top is the cut itself,
-- a new predecessor at distance four has type 3, whereas the cluster has type 1.
theorem lateCluster24 {q D : ℕ} {b : Shape} (h : Small k r p t a) (hb : Small k r p t b)
    (f : at₂ a q u) (bu : 2*t+2 ≤ u)
    (cut : val₂ a (firstCl a q) ≤ D) (edgeCase : val₂ a (firstCl a q) < D ∨ tag a q=1)
    (size : n₂ b=n₂ a)
    (keep : ∀ i, 0 < i → i ≤ n₂ a → val₂ a i ≤ D → val₂ b i=val₂ a i ∧ tag b i=tag a i)
    (grow : ∀ i, 0 < i → i ≤ n₂ a → D < val₂ a i → D+4 ≤ val₂ b i)
    (edge : ∀ i, 0 < i → i ≤ n₂ a → val₂ b i=D+4 → tag b i=3) :
    firstCl b q = firstCl a q ∧ val₂ b (firstCl b q)=val₂ a (firstCl a q) := by
  let m := firstCl a q
  change val₂ a m ≤ D at cut
  change val₂ a m < D ∨ tag a q=1 at edgeCase
  have cl : cluster a q m := topCluster f
  obtain ⟨⟨zm,lm,bq,vm⟩,tags⟩ := cl
  have agree (i : ℕ) (l : m ≤ i) (w : i ≤ q) :
      val₂ b i = val₂ a i ∧ tag b i = tag a i := by
    have g := spanGap h.valid zm l (w.trans bq)
    exact keep i (zm.trans_le l) (w.trans bq) (by omega)
  have am := (agree m le_rfl lm).1
  have aq := agree q lm le_rfl
  have cb : cluster b q m := by
    refine ⟨⟨zm,lm,by rwa [size],by rw [am,aq.1,vm]⟩,?_⟩
    intro i l w
    rw [(agree i l w).2, tags i l w, aq.2]
  have fb : at₂ b q u := ⟨f.1,by rwa [size],aq.1.trans f.2.2⟩
  have le : firstCl b q ≤ m := Nat.sInf_le (s := {i | cluster b q i}) cb
  suffices e : firstCl b q = m by exact ⟨e,by rw [e]; exact am⟩
  by_contra ne
  obtain ⟨⟨z,_,_,v⟩,tb⟩ := topCluster fb
  have l : firstCl b q ≤ m-1 := by omega
  have pos : 0 < m-1 := by omega
  have hi : m-1 ≤ n₂ a := by omega
  have mark : tag b (m-1) = tag a q := (tb _ l (by omega)).trans aq.2
  have step : val₂ b (m-1) = val₂ a m + 4 := by
    have ev := f.2.2
    have vq := aq.1
    have odd := aboveSmall hb (u:=val₂ b m) (by omega)
    have low := strideFour hb.valid pos (show m-1 < m by omega) (by omega) odd
    have up := gapTotal hb.valid z l (by omega) (aboveSmall hb (by omega))
    omega
  by_cases below : val₂ a (m-1) ≤ D
  · obtain ⟨e,tg⟩ := keep _ pos hi below
    exact clusterBreak (topCluster f) (Nat.sub_add_cancel zm)
      ⟨pos,hi,e.symm.trans step⟩ (tg.symm.trans mark)
  have ge := grow _ pos hi (by omega)
  have same := edge _ pos hi (by omega)
  omega

theorem lateKeep24 {b : Shape} (h : Small k r p t a) (hb : Small k r p t b)
    (lo : 6 ≤ j) (hi : j ≤ 12) (s : smallCase p t a j)
    (size : n₂ b=n₂ a)
    (keep : ∀ i, 0 < i → i ≤ n₂ a → val₂ a i ≤ I p t a →
      val₂ b i=val₂ a i ∧ tag b i=tag a i)
    (grow : ∀ i, 0 < i → i ≤ n₂ a → I p t a < val₂ a i → I p t a+4 ≤ val₂ b i)
    (mem : ∀ v, v ≤ I p t a+2 → (v ∈ parts b ↔ v ∈ parts a))
    (edge : ∀ i, 0 < i → i ≤ n₂ a → val₂ b i=I p t a+4 → tag b i=3) :
    smallCase p t b j ∧ I p t b=I p t a := by
  obtain ⟨f,bu,_⟩ := lateBase24 lo hi s
  obtain ⟨idx,bp,_⟩ := lateIndex24 h lo hi s
  obtain ⟨cut,ec,_⟩ := lateBound24 h lo hi s
  obtain ⟨cm,vm⟩ := lateCluster24 h hb f bu cut ec size keep grow edge
  obtain ⟨vp,tp⟩ := keep p f.1 f.2.1 bp
  have transfer (u) (g : at₂ a p u) : at₂ b p u := ⟨g.1,hb.limit,vp.trans g.2.2⟩
  suffices w : smallCase p t b j ∧ insIdx p t b j=insIdx p t a j by
    exact ⟨w.1,(lateChoice24 hb lo hi w.1).trans (w.2.trans idx.symm)⟩
  by_cases early : j ≤ 10
  · refine ⟨?_,by simp only [insIdx,early,ite_true,vm]⟩
    interval_cases j
    · exact ⟨transfer _ s.1,tp.trans s.2⟩
    · exact ⟨transfer _ s.1,tp.trans s.2⟩
    · exact ⟨transfer _ s.1,tp.trans s.2⟩
    · have e : I p t a = val₂ a (firstCl a p)+2 := idx
      refine ⟨transfer _ s.1,tp.trans s.2.1,?_⟩
      rw [vm,mem _ (by omega)]
      exact s.2.2
    · have e : I p t a = val₂ a (firstCl a p)+4 := idx
      refine ⟨transfer _ s.1,tp.trans s.2.1,?_⟩
      rw [vm,mem _ (by omega),mem _ (by omega)]
      exact s.2.2
  have l : 11 ≤ j := by omega
  obtain ⟨g,bx,cy,ey,_⟩ := lateSecond24 h l hi s
  have low := (clusterInfo h f bu).2.1
  obtain ⟨_,vy⟩ := lateCluster24 h hb g (by omega) cy ey size keep grow edge
  have second : val₂ b (secondCl b p) = val₂ a (secondCl a p) := by
    unfold secondCl
    rw [cm]
    exact vy
  obtain ⟨vg,tg⟩ := keep _ g.1 g.2.1 (by have e := g.2.2; omega)
  have gb : at₂ b (firstCl b p-1) (val₂ b (firstCl b p)+6) := by
    rw [vm,cm]
    exact ⟨g.1,by rw [size]; exact g.2.1,vg.trans g.2.2⟩
  refine ⟨?_,by simp only [insIdx,early,ite_false,second]⟩
  interval_cases j <;>
    exact ⟨transfer _ s.1,tp.trans s.2.1,gb,by rw [cm]; exact tg.trans s.2.2.2⟩


variable {B : Blocks}
theorem heightExact24 (e : l ≤ n₂ a)
    (up : ∀ i, 0 < i → i≤l → u<val₂ a i)
    (down : ∀ i, l < i → i≤n₂ a → val₂ a i≤u) : height a u=l := by
  let x := row a 2
  have b : l ≤ x.length := e
  have e1 : (x.take l).filter (u < ·) = x.take l := by
    apply List.filter_eq_self.mpr
    intro v hv
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hv
    have il : i+1 ≤ l := by simp at hi; omega
    have f : val₂ a (i+1)=v := by
      rw [valGet (Nat.succ_pos _) (il.trans e)]
      rwa [List.getElem_take] at ei
    simpa [← f] using up (i+1) (by omega) il
  have e2 : (x.drop l).filter (u < ·) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hv
    have il : l+i+1 ≤ n₂ a := by
      change l+i+1 ≤ x.length
      simp at hi
      omega
    have f : val₂ a (l+i+1)=v := by
      rw [valGet (Nat.succ_pos _) il]
      rwa [List.getElem_drop] at ei
    simpa [← f] using down (l+i+1) (by omega) il
  change (x.filter (u < ·)).length = l
  rw [←List.take_append_drop l x,List.filter_append,e1,e2,List.append_nil,List.length_take]
  exact min_eq_left b

structure Zone24 (a : Shape) (l u : ℕ) : Prop where
  bound : l ≤ n₂ a
  top : ∀ i, 0 < i → i≤l → u<val₂ a i
  bot : ∀ i, l < i → i≤n₂ a → val₂ a i≤u

theorem zone24 (c : C k r a) (u : ℕ) : Zone24 a (height a u) u := by
  let S := {i | u < val₂ a i ∧ 0 < i ∧ i≤n₂ a ∨ i=0}
  have m : S.Nonempty := ⟨0,Or.inr rfl⟩
  have b : BddAbove S := ⟨n₂ a,fun i f => by
    rcases f with ⟨_,_,e⟩|e
    · exact e
    rw [e];omega⟩
  let l := sSup S
  have h : l ∈ S := Nat.sSup_mem m b
  have w : l ≤ n₂ a := by rcases h with ⟨_,_,e⟩|e <;> omega
  have top (i) (p : 0 < i) (q : i≤l) : u<val₂ a i := by
    have := spanGap c p q w
    rcases h with ⟨g,_,_⟩|e <;> omega
  have bot (i) (p : l < i) (q : i≤n₂ a) : val₂ a i≤u := by
    by_contra! hi
    exact (not_le.mpr p) (le_csSup b (show i ∈ S from Or.inl ⟨hi,by omega,q⟩))
  rw [heightExact24 w top bot]
  exact ⟨w,top,bot⟩

theorem Zone24.moved (z : Zone24 a l u) (tr : Tracked24 a b l B) : height b u=l := by
  refine heightExact24 (z.bound.trans tr.size.ge) ?_ ?_
  · intro i ip iq
    rw [tr.first i ip iq]
    exact lt_of_lt_of_le (z.top i ip iq) (Nat.le_add_right _ _)
  intro i ip iq
  rw [tr.size] at iq
  rw [tr.rest i ip iq]
  exact z.bot i ip iq


structure BandR24 (k r p t l u : ℕ) (a : Shape) : Prop where
  small : Small k r p t a
  lp : l ≤ p
  mx : 2*t ≤ u
  top : ∀ i, 0 < i → i≤l → u+4 ≤ val₂ a i ∧ (val₂ a i=u+4 → tag a i=3)
  bot : ∀ i, l < i → i≤n₂ a → val₂ a i ≤ u

theorem BandR24.upper (w : BandR24 k r p t l u a) : Upper24 k r t l a := by
  refine ⟨w.small.valid,w.small.odd,w.lp.trans w.small.limit,?_⟩
  intro i x y
  have := w.mx
  have := (w.top i x y).1
  omega

theorem BandR24.bn (w : BandR24 k r p t l u a) : bound24 a l := by
  intro pos one f
  obtain ⟨i,ip,ib,iv⟩ := findVal f
  have lim := w.upper.bound
  obtain ⟨t,e⟩ := w.top l pos le_rfl
  rcases le_or_gt i l with h|h
  · have := spanGap w.small.valid ip h lim
    omega
  have := w.bot i h ib
  omega

theorem BandR24.smallB (w : BandR24 k r p t l u a) (f : C k r b)
    (lo : belowOdd b (2*t+1)) (tr : Tracked24 a b l B)
    (tags : ∀ i, l < i → i≤n₂ a → tag b i=tag a i) :
    Small k r p t b := by
  have h := w.small
  have hlim := h.limit
  have sz := tr.size
  have le := w.lp
  have eq : val₂ b (p+1)=val₂ a (p+1) := by
    by_cases v : p+1 ≤ n₂ a
    · exact tr.rest _ (by omega) v
    rw [valOut (by omega : n₂ a < p+1),valOut (by omega : n₂ b < p+1)]
  refine ⟨f,lo,by omega,?_,eq.trans_lt h.right,?_,?_⟩
  · rcases h.left with z|big
    · exact .inl z
    by_cases z : p=0
    · exact .inl z
    right
    by_cases e : l=p
    · rw [tr.first p (by omega) (by omega)]
      omega
    rw [tr.rest _ (by omega) hlim]
    exact big
  · rintro ⟨pos,_,v⟩
    have g : l < p := by
      by_contra! q
      have e := tr.first p pos q
      have := w.upper.above p pos q
      omega
    rw [high,tags p g hlim]
    exact h.up ⟨pos,hlim,(tr.rest p g hlim).symm.trans v⟩
  rintro ⟨pos,bc,v⟩
  rw [low,tags (p+1) (by omega) (by omega)]
  exact h.down ⟨pos,by omega,eq.symm.trans v⟩

theorem Tracked24.mass (tr : Tracked24 a b l B) :
    weight b = weight a + 2*l ∧ b.length=a.length := by
  obtain ⟨r,e,g⟩ := tr.ex
  have n : (S24 a l).length=l := by simp [S24,Audit.A8199.segment]
  have sum (L : List ℕ) : (L.map (·+2)).sum=L.sum+2*L.length := by
    induction L with
    | nil => simp
    | cons v t ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      omega
  constructor
  · rw [weight,weight,e.sum_eq,g.sum_eq,List.sum_append,List.sum_append,sum,n]
    omega
  have aa := e.length_eq
  have bb := g.length_eq
  simp only [parts,List.length_append,List.length_map] at aa bb
  omega

theorem earlyBand24 (h : Small k r p t a) (z : 1 ≤ j) (q : j ≤ 5)
    (s : smallCase p t a j) :
    cutI p t a=p ∧ BandR24 k r p t p (2*t) a := by
  have alt : aboveAt a p (2*t+6) ∨ (at₂ a p (2*t+4) ∧ tag a p=3) := by
    interval_cases j
    · exact .inl s.1
    · exact .inl (.inr s.1.2.2.ge)
    · exact .inl (.inr s.1.2.2.ge)
    · exact .inr ⟨s.1,s.2.1⟩
    exact .inr ⟨s.1,s.2.1⟩
  unfold aboveAt at alt
  unfold at₂ at alt
  refine ⟨(cutSmall h s q (by unfold aboveAt; omega)).2,h,le_rfl,le_rfl,?_,?_⟩
  · intro i ip il
    have := spanGap h.valid ip il h.limit
    refine ⟨by omega,?_⟩
    intro e
    have : i=p := by omega
    subst i
    omega
  intro i ip il
  have := spanGap h.valid (show 0 < p+1 by omega) ip il
  have := h.right
  omega


theorem lateBandR24 (h : Small k r p t a) (z : 6 ≤ j) (q : j ≤ 12)
    (s : smallCase p t a j) (ev : I p t a % 2=0) :
    BandR24 k r p t (cutI p t a) (I p t a) a := by
  obtain ⟨low,no⟩ := selectedLate h z q s
  have fl : Zone24 a (cutI p t a) (I p t a) := zone24 h.valid _
  have le : cutI p t a ≤ p := by
    by_contra! o
    have := fl.top (p+1) (by omega) o
    have := h.right
    omega
  refine ⟨h,le,by omega,?_,fl.bot⟩
  intro i ip il
  have m := fl.top i ip il
  have f : at₂ a i (val₂ a i) := ⟨ip,il.trans fl.bound,rfl⟩
  have e := topEven f (aboveSmall h (by omega))
  have ne : val₂ a i ≠ I p t a + 2 :=
    fun eq => no (inParts.mpr ⟨2,atMem ⟨ip,f.2.1,eq⟩⟩)
  refine ⟨by omega,?_⟩
  intro g
  have fm : at₂ a i (I p t a+4) := ⟨ip,f.2.1,g⟩
  apply (selfTag fm (aboveSmall h (by omega))).mpr
  exact forcedMark h.valid (aboveSmall h (u:=I p t a+2+1) (by omega)) (by omega)
    (atMem fm) (by decide) (by decide) (fun m => no (inParts.mpr ⟨1,m⟩))

theorem earlierCut24 (par : parameters k r) (h : Small k r p t a)
    (big : aboveAt a p (2*t+6) ∨ (at₂ a p (2*t+4) ∧ tag a p=3)) :
    cutI p t a=p := by
  obtain ⟨j,⟨z,q⟩,s⟩ := smallCaseCover par h
  have e : j≤5 := by
    by_contra! u
    have cut : (at₂ a p (2*t+4) ∧ tag a p ≠ 3) ∨ at₂ a p (2*t+2) := by
      interval_cases j
      · exact Or.inl ⟨s.1,by rw [s.2]; decide⟩
      · exact Or.inl ⟨s.1,by rw [s.2]; decide⟩
      all_goals exact Or.inr s.1
    unfold aboveAt at big
    unfold at₂ at big cut
    omega
  exact (earlyBand24 h z e s).1

theorem Tracked24.increases (tr : Tracked24 a b l B) (p : 0 < i) (q : i ≤ l) :
    val₂ a i ≤ val₂ b i := by rw [tr.first i p q]; omega

theorem Tracked24.leaps (tr : Tracked24 a b l B) (p : 0 < l)
    (q : (B l).2.2=3 ∨ (B l).2.2=5) :
    val₂ b l=val₂ a l+2 := by rw [tr.first l p le_rfl,moveBy24,ite_eq_left q]

theorem Tracked24.stays (tr : Tracked24 a b l B) (p : 0 < l)
    (q : (B l).2.2=1 ∨ (B l).2.2=2 ∨ (B l).2.2=4) :
    val₂ b l=val₂ a l := by
  rw [tr.first l p le_rfl,moveBy24,ite_eq_right (by omega),Nat.add_zero]

theorem atLastR24 (lay : layout false a l B) (p : 0 < l) (eq : (B l).2.2=d) :
    kindAt false a l l d := ⟨p,le_rfl,B,lay,eq⟩


theorem fixKind24 (h : Upper24 k r t l a) (lay : layout true a l B)
    (w : lastKind true a l d) : (B l).2.2=d := by
  obtain ⟨m,_,B',lay',e⟩ := w
  exact ((h.lastIffLay lay m).mpr ((h.lastIffLay lay' m).mp e))

theorem earlyMidR24 (par : parameters k r) (h : Small k r p t a) (z : 1 ≤ j) (q : j ≤ 5)
    (s : smallCase p t a j) (hb : Small k r p t b)
    (lay : layout true a p B) (back : layout false b p B)
    (tr : Tracked24 a b p B) (mem : 2*t+2 ∈ parts b ↔ 2*t+2 ∈ parts a)
    (edge : 0 < p → val₂ b p=2*t+4 → tag b p=3) :
    midCase p t b j := by
  have w := (earlyBand24 h z q s).2
  have hU := w.upper
  have kf {d : ℕ} : lastKind true a p d → (B p).2.2=d := fixKind24 hU lay
  have one (pa : at₂ a p (2*t+4)) (tg : tag a p=3) (many' : many a (2*t+4)) :
      (B p).2.2=1 := kf ((lastThree h pa (by omega) tg).1 many')
  interval_cases j
  · change aboveAt b p (2*t+8)
    rcases (show aboveAt a p (2*t+6) from s.1) with e|e
    · exact .inl e
    by_cases y : p=0
    · exact .inl y
    right
    have x : 0 < p := by omega
    have old : at₂ a p (val₂ a p) := ⟨x,h.limit,rfl⟩
    have ev := topEven old (aboveSmall h (by omega))
    have g := tr.increases x le_rfl
    by_cases t6 : val₂ a p=2*t+6
    · have f : at₂ a p (2*t+6) := ⟨x,h.limit,t6⟩
      obtain ⟨hi,no⟩ := s.2 f
      have e := tr.leaps x (Or.imp kf kf (lastGood h f (by omega) hi no))
      omega
    omega
  · have f : at₂ a p (2*t+6) := s.1
    have q := lastMany h f (by omega) s.2.2
    have s' := Or.imp kf (Or.imp kf kf) q
    have n : val₂ b p=2*t+6 := (tr.stays f.1 s').trans f.2.2
    have c := earlierCut24 par hb (.inl (.inr n.ge))
    change at₂ b p (2*t+6) ∧ (kindAt false b (cutI p t b) p 1 ∨
      kindAt false b (cutI p t b) p 2 ∨ kindAt false b (cutI p t b) p 4) ∧ _
    rw [c]
    exact ⟨⟨f.1,hb.limit,n⟩,Or.imp (atLastR24 back f.1)
      (Or.imp (atLastR24 back f.1) (atLastR24 back f.1)) s',fun g => s.2.1 (mem.mp g)⟩
  · have f : at₂ a p (2*t+6) := s.1
    have t1 := kf ((lastThree h f (by omega) s.2.1).1 s.2.2.2)
    have n : val₂ b p=2*t+6 := (tr.stays f.1 (.inl t1)).trans f.2.2
    have c := earlierCut24 par hb (.inl (.inr n.ge))
    exact ⟨⟨f.1,hb.limit,n⟩,by rw [c];exact atLastR24 back f.1 t1,mem.mpr s.2.2.1⟩
  · have f : at₂ a p (2*t+4) := s.1
    have t5 := kf ((lastThree h f (by omega) s.2.1).2 s.2.2)
    have n : val₂ b p=2*t+6 := by
      rw [tr.leaps f.1 (.inr t5),f.2.2]
    have c := earlierCut24 par hb (.inl (.inr n.ge))
    exact ⟨⟨f.1,hb.limit,n⟩,by rw [c];exact atLastR24 back f.1 t5,
      fun g => smallMissing h f s.2.1 (mem.mp g)⟩
  have f : at₂ a p (2*t+4) := s.1
  have t1 := one f s.2.1 s.2.2
  have n : val₂ b p=2*t+4 := (tr.stays f.1 (.inl t1)).trans f.2.2
  have fm : at₂ b p (2*t+4) := ⟨f.1,hb.limit,n⟩
  have c := earlierCut24 par hb (.inr ⟨fm,edge f.1 n⟩)
  exact ⟨fm,by rw [c];exact atLastR24 back f.1 t1⟩



open Audit.A8199 Finset
open scoped Classical

variable {k r p t i j n m g d u x y v : ℕ} {a b : Shape} {L : List ℕ}

def low28 (t i : ℕ) := 2*t+2+4*i
def high28 (t n g i : ℕ) := 2*t+2+4*n+2*g+4*i

structure Feed28 (k r t n m g d u : ℕ) (a : Shape) (L : List ℕ) : Prop where
  valid : C k r a
  odd : belowOdd a (2*t+1)
  size : 0 < n+m
  bit : g ≤ 1
  kind : (d=1 ∧ (g=0 → m=0) ∧ (2*t,1) ∉ a) ∨
    (d=2 ∧ n=0 ∧ g=0 ∧ (2*t,1) ∈ a ∧ (2*t,2) ∉ a)
  endEq : u+2=high28 t n g m
  gap : u+2 ∉ parts a
  base : ∀ i, i < n → (low28 t i,1) ∈ a
  join : g=1 → (parts a).count (low28 t n)=1 ∧ (low28 t n,1) ∈ a ∧
    (low28 t n-2,2) ∉ a
  tail : ∀ i, i < m → (high28 t n g i,2) ∈ a ∧ (high28 t n g i+2,1) ∈ a
  nodup : L.Nodup
  mem : ∀ x, x ∈ L ↔ (∃ i, i < n ∧ x=low28 t i) ∨ (∃ i, i < m ∧ x=high28 t n g i)

structure Output28 (t n m g d u : ℕ) (a b : Shape) (L : List ℕ) : Prop where
  ex : exchange a b L ((2*t+1)::L.map (·+2))
  odd : lastOdd b t
  mark : (2*t+1,d) ∈ b ∧ ∀ j, (2*t+1,j) ∈ b → j=d
  gap : u+2 ∉ parts b
  above : ∀ x, u < x → ∀ j, j=1 ∨ j=2 → ((x,j) ∈ b ↔ (x,j) ∈ a)
  below : ∀ x, x ≤ 2*t → ∀ j, j=1 ∨ j=2 → ((x,j) ∈ b ↔ (x,j) ∈ a)
  base : ∀ i, i < n → (low28 t i+2,1) ∈ b ∧
      ((low28 t i,2) ∈ b ↔ (low28 t i,2) ∈ a) ∧
      ((low28 t i+2,2) ∈ b ↔ (low28 t i+2,2) ∈ a)
  join : g=1 → (parts b).count (low28 t n)=1 ∧ (low28 t n,2) ∈ b
  tail : ∀ i, i < m → (high28 t n g i,2) ∉ b ∧ (high28 t n g i+2,2) ∈ b ∧
    2 ≤ (parts b).count (high28 t n g i+2)
  first : d=2 → (2*t+4,1) ∈ b




theorem Feed28.bounds (h : Feed28 k r t n m g d u a L) : 2*t+4 ≤ u ∧ u%2=0 := by
  have z := h.endEq
  have := h.size
  unfold high28 at z
  omega

theorem Feed28.small (h : Feed28 k r t n m g d u a L) (p : i < n) : low28 t i ∈ L :=
  (h.mem _).mpr (Or.inl ⟨i,p,rfl⟩)

theorem Feed28.big (h : Feed28 k r t n m g d u a L) (p : i < m) : high28 t n g i ∈ L :=
  (h.mem _).mpr (Or.inr ⟨i,p,rfl⟩)

theorem Feed28.src (h : Feed28 k r t n m g d u a L) (p : x ∈ L) :
    x%2=0 ∧ 2*t+2 ≤ x ∧ x+2 ≤ u ∧ x ∈ parts a := by
  have z := h.endEq
  unfold high28 at z
  rcases (h.mem _).mp p with ⟨i,q,rfl⟩|⟨i,q,rfl⟩
  · have y := h.base _ q
    exact ⟨by unfold low28;omega,by unfold low28;omega,by unfold low28;omega,inParts.mpr ⟨1,y⟩⟩
  have y := h.tail _ q
  exact ⟨by unfold high28;omega,by unfold high28;omega,by unfold high28;omega,inParts.mpr ⟨2,y.1⟩⟩

theorem Feed28.sep (h : Feed28 k r t n m g d u a L) (xL : x ∈ L) : x+2 ∉ L := by
  intro y
  have bit := h.bit
  rcases (h.mem _).mp xL with ⟨i,p,e⟩|⟨i,p,e⟩ <;>
    rcases (h.mem _).mp y with ⟨j,q,f⟩|⟨j,q,f⟩ <;>
      simp only [low28,high28] at e f <;> omega

theorem Feed28.seam (h : Feed28 k r t n m g d u a L) (g1 : g=1) :
    low28 t n ∉ L ∧ ∀ x ∈ L, x+2 ≠ low28 t n := by
  constructor
  · intro y
    rcases (h.mem _).mp y with ⟨i,p,e⟩|⟨i,p,e⟩ <;>
      simp only [low28,high28] at e <;> omega
  intro x y
  rcases (h.mem _).mp y with ⟨i,p,e⟩|⟨i,p,e⟩ <;>
    simp only [low28,high28] at e ⊢ <;> omega

theorem Feed28.follow (h : Feed28 k r t n m g d u a L) (p : x ∈ L) (stop : x+4 ∉ L) :
    x+4=u+2 ∨ g=1 ∧ x+4=low28 t n := by
  have bit := h.bit
  have z := h.endEq
  unfold high28 at z
  rcases (h.mem _).mp p with ⟨i,q,rfl⟩|⟨i,q,rfl⟩
  · have last : n=i+1 := by
      by_contra bad
      apply stop
      rw [show low28 t i+4=low28 t (i+1) by unfold low28;omega]
      exact h.small (by omega)
    rcases h.kind with ⟨_,f,_⟩|⟨_,f,_⟩ <;> unfold low28 <;> omega
  have last : m=i+1 := by
    by_contra bad
    apply stop
    rw [show high28 t n g i+4=high28 t n g (i+1) by unfold high28;omega]
    exact h.big (by omega)
  left
  unfold high28
  omega

theorem Feed28.first (h : Feed28 k r t n m g d u a L) :
    2*t+2 ∈ L ∨ (g=1 ∧ 2*t+2=low28 t n) := by
  have c := h.size
  have bit := h.bit
  by_cases v : 0 < n
  · exact Or.inl (h.small (i:=0) v)
  by_cases z : g=0
  · left
    rw [show 2*t+2=high28 t n g 0 by unfold high28;omega]
    exact h.big (by omega)
  exact Or.inr ⟨by omega,by unfold low28;omega⟩

theorem Feed28.margin (par : parameters k r) (h : Feed28 k r t n m g d u a L)
    (exception : x=u+2 ∨ g=1 ∧ x=low28 t n) :
    width24 x (parts a)+1 < if x ≤ 2 then r else k := by
  have cap := par.1.trans par.2
  have bd := h.bounds
  have bs : 2*t+2 ≤ x ∧ x%2=0 := by
    unfold low28 at exception
    omega
  have free (j : ℕ) (p : 0 < j) (q : j < k)
      (m1 : (x,j) ∉ a) (m2 : (x-2,j) ∉ a) : width24 x (parts a)+1 < k := by
    apply margin24 h.valid p q
    intro s
    obtain ⟨y,e,lo,hi⟩ := forbMem24.mp s
    have ev : y%2=0 := by
      by_contra bad
      have : y < 2*t+1 := h.odd _ e (by dsimp;omega)
      omega
    rcases show y=x ∨ y=x-2 by omega with rfl|rfl
    · exact m1 e
    exact m2 e
  rcases exception with rfl|⟨g1,rfl⟩
  · rw [ite_eq_right (by omega)]
    have top : ∃ j, 0 < j ∧ j < k ∧ (u,j) ∉ a := by
      by_cases e : g=1 ∧ m=0
      · obtain ⟨ct,one,_⟩ := h.join e.1
        have endEq := h.endEq
        have eq : low28 t n=u := by unfold low28 high28 at *;omega
        rw [eq] at one ct
        exact ⟨2,by decide,by omega,by intro s;have := twoMarks24 one s;omega⟩
      have old : u-2 ∈ L := by
        have endEq := h.endEq
        have := h.size
        have := h.bit
        by_cases pos : 0 < m
        · rw [show u-2=high28 t n g (m-1) by unfold high28 at endEq ⊢;omega]
          exact h.big (by omega)
        rw [show u-2=low28 t (n-1) by simp only [high28,low28] at endEq ⊢;omega]
        exact h.small (by omega)
      obtain ⟨j,s⟩ := inParts.mp (h.src old).2.2.2
      obtain ⟨_,p,q,_⟩ := h.valid.bounds _ s
      exact ⟨j,p,q,fun t => by have := separated h.valid t s (by omega);omega⟩
    obtain ⟨j,p,q,s⟩ := top
    exact free j p q (fun f => h.gap (inParts.mpr ⟨j,f⟩)) (by rwa [Nat.add_sub_cancel])
  obtain ⟨ct,one,pre⟩ := h.join g1
  have no : (low28 t n,2) ∉ a := by intro s;have := twoMarks24 one s;omega
  split
  · rename_i tiny
    have eq : low28 t n = 2 := by unfold low28 at *;omega
    have width : width24 2 (parts a) = (parts a).count 2 := by
      have e : ∀ y ∈ parts a, decide (near24 2 y) = (y == 2) := by
        intro y m
        obtain ⟨d,f⟩ := inParts.mp m
        have p : 0 < y := (h.valid.bounds _ f).1
        have o : y%2=1 → y<2*t+1 := fun ev => h.odd _ f ev
        have : t=0 := by unfold low28 at eq;omega
        simp only [near24]
        by_cases yy : y=2
        · subst y;simp
        have : 2 < y := by omega
        simp [this.not_ge,yy]
      rw [width24,List.count_eq_length_filter]
      congr 1
      exact List.filter_congr e
    rw [eq,width]
    rw [eq] at ct
    have := par.1
    omega
  exact free 2 (by decide) (by omega) no pre


theorem Feed28.marked (par : parameters k r) (h : Feed28 k r t n m g d u a L) :
    ∃ b, C k r b ∧ exchange a b L ((2*t+1)::L.map (·+2)) := by
  have sub : L ⊆ parts a := fun _ e => (h.src e).2.2.2
  obtain ⟨P,hp,sm⟩ := List.subperm_of_subset h.nodup sub
  obtain ⟨M,em'⟩ := sm.exists_perm_append
  have em := em'.trans (hp.append_right M)
  have fit := (fits24 par h.valid).perm em
  let R := (2*t+1)::L.map (·+2)
  have newPos (z : ℕ) (hz : z ∈ R ++ M) : 0 < z := by
    rcases List.mem_append.mp hz with e|e
    · rcases List.mem_cons.mp e with rfl|y
      · omega
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp y
      omega
    exact fit.pos _ (List.mem_append_right _ e)
  have newOdd (z : ℕ) (zo : z%2=1) : (R++M).count z ≤ 1 := by
    have v := fit.odd z zo
    have f : (L.map (·+2)).count z=0 :=
      countShift24 _ _ _ fun x m => by have := (h.src m).1;omega
    unfold R
    rw [List.count_append] at v ⊢
    rw [List.count_cons,f]
    split
    · rename_i e
      have eq := beq_iff_eq.mp e
      have n : z ∉ M := by
        intro m
        have y := em.mem_iff.mpr (List.mem_append_right L m)
        obtain ⟨d,e⟩ := inParts.mp y
        have : z < 2*t+1 := h.odd _ e zo
        omega
      rw [List.count_eq_zero_of_not_mem n]
    omega
  have even (z : ℕ) (zo : z%2=0) : width24 z (R++M) < if z ≤ 2 then r else k := by
    have f := fit.cap z
    have w := widthShift24 (fun _ m => (h.src m).1) zo
    have margin (x : z=u+2 ∨ g=1 ∧ z=low28 t n) :
        width24 z L + width24 z M + 1 < if z ≤ 2 then r else k := by
      rw [←widthSplit24]
      have e : width24 z (parts a) = width24 z (L++M) := (em.filter _).length_eq
      rw [←e]
      exact h.margin par x
    unfold R
    rw [widthSplit24] at f ⊢
    rw [widthCons24]
    split
    · rename_i y
      unfold near24 at y
      have eq : z=2*t+2 := by omega
      have no : (L.map (·+4)).count z = 0 :=
        countShift24 _ _ _ fun x m => by have := (h.src m).2.1;omega
      rcases h.first with a|a
      · have r := List.count_pos_iff.mpr (eq.symm ▸ a : z ∈ L)
        omega
      have := margin (Or.inr ⟨a.1,eq.trans a.2⟩)
      omega
    by_cases hit : z ∈ L.map (·+4)
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp hit
      have ct : (L.map (·+4)).count (x+4) = 1 := by
        rw [List.count_map_of_injective L (·+4) (fun i j e => by change i+4=j+4 at e;omega),
          List.count_eq_one_of_mem h.nodup m]
      by_cases again : x+4 ∈ L
      · have := List.count_pos_iff.mpr again
        omega
      have := margin (h.follow m again)
      omega
    have := List.count_eq_zero_of_not_mem hit
    omega
  have cap (z : ℕ) : width24 z (R++M) < if z ≤ 2 then r else k := by
    rcases Nat.mod_two_eq_zero_or_one z with ze|zo
    · exact even z ze
    have v := even (z+1) (by omega)
    have q := oddWidth24 (L:=R++M) zo
    split_ifs at v ⊢ <;> omega
  obtain ⟨b,cb,e⟩ := mark24 par (L:=R++M) ⟨newPos,newOdd,cap⟩
  exact ⟨b,cb,M,em,e⟩

structure Moved28 (k r t n m g d u : ℕ) (a b : Shape) (L : List ℕ) : Prop where
  source : Feed28 k r t n m g d u a L
  valid : C k r b
  ex : exchange a b L ((2*t+1)::L.map (·+2))

theorem Moved28.delta (z : Moved28 k r t n m g d u a b L) (x : ℕ) :
    (parts b).count x + L.count x = (parts a).count x + (L.map (·+2)).count x +
      (if 2*t+1=x then 1 else 0) := by
  obtain ⟨R,e,f⟩ := z.ex
  rw [e.count_eq x,f.count_eq x,List.count_append,List.count_append,List.count_cons]
  simp only [beq_iff_eq]
  omega

theorem Moved28.down (z : Moved28 k r t n m g d u a b L) (y : x ∈ L) :
    (parts a).count x=(parts b).count x+1 ∧ (parts b).count (x+2)=(parts a).count (x+2)+1 := by
  have h := z.source
  have g := h.sep y
  have v := (h.src y).2.1
  have nd : (L.map (·+2)).Nodup := h.nodup.map (fun i j e => Nat.add_right_cancel e)
  have e := z.delta x
  have f := z.delta (x+2)
  rw [List.count_eq_one_of_mem h.nodup y,
    countShift24 _ _ _ (fun w p e => h.sep p (by rwa [e])),ite_eq_right (by omega)] at e
  rw [List.count_eq_one_of_mem nd (List.mem_map_of_mem (f:=fun v => v+2) y),
    List.count_eq_zero_of_not_mem g,ite_eq_right (by omega)] at f
  omega


theorem Moved28.unchanged (z : Moved28 k r t n m g d u a b L) (x : ℕ)
    (p : x ≤ 2*t ∨ u < x ∨ x%2=1 ∧ x ≠ 2*t+1) :
    (parts a).count x = (parts b).count x := by
  have g := z.source.bounds
  have e := z.delta x
  have no : x ∉ L := by intro m;have := z.source.src m;omega
  have miss : (L.map (·+2)).count x = 0 :=
    countShift24 _ _ _ (fun y m => by have := z.source.src m;omega)
  rw [List.count_eq_zero_of_not_mem no,miss,ite_eq_right (by omega)] at e
  omega

theorem Moved28.low (z : Moved28 k r t n m g d u a b L) (x : ℕ) (p : x ≤ 2*t)
    (j : ℕ) (d : j=1 ∨ j=2) : (x,j) ∈ b ↔ (x,j) ∈ a := by
  have y := sameRow24 z.source.valid z.valid (u:=x)
    (fun u le => z.unchanged u (Or.inl (le.trans p)))
  rcases d with rfl|rfl
  · exact y.1
  exact y.2

theorem Moved28.separate (z : Moved28 k r t n m g d u a b L) : u+2 ∉ parts b := by
  have e := z.unchanged (u+2) (Or.inr (Or.inl (by omega)))
  rw [List.count_eq_zero_of_not_mem z.source.gap] at e
  exact fun h => (List.count_pos_iff.mpr h).ne e

theorem Moved28.last (z : Moved28 k r t n m g d u a b L) :
    lastOdd b t ∧ (parts b).count (2*t+1)=1 := by
  have h := z.source
  have n : 2*t+1 ∉ parts a := by
    intro y
    obtain ⟨j,m⟩ := inParts.mp y
    have : 2*t+1 < 2*t+1 := h.odd _ m (by dsimp;omega)
    omega
  have e := z.delta (2*t+1)
  have no : 2*t+1 ∉ L := by intro m;have := h.src m;omega
  have miss : (L.map (·+2)).count (2*t+1) = 0 :=
    countShift24 _ _ _ (fun y m => by have := h.src m;omega)
  rw [List.count_eq_zero_of_not_mem n,List.count_eq_zero_of_not_mem no,
    miss,ite_eq_left rfl] at e
  refine ⟨⟨List.count_pos_iff.mp (by omega),?_⟩,by omega⟩
  intro y m odd
  by_contra! bad
  have ct := z.unchanged y.1 (Or.inr (Or.inr ⟨odd,by omega⟩))
  have p : 0 < (parts b).count y.1 :=
    List.count_pos_iff.mpr (List.mem_map_of_mem (f:=Prod.fst) m)
  rw [←ct] at p
  obtain ⟨j,f⟩ := inParts.mp (List.count_pos_iff.mp p)
  have : y.1 < 2*t+1 := h.odd (y.1,j) f odd
  omega

theorem distinct28 (_c : C k r a) (mu : (x,i) ∈ a) (mv : (x,j) ∈ a) (ne : i ≠ j) :
    2 ≤ (parts a).count x := by
  have p := List.count_pos_iff.mpr mu
  have q : 0 < (parts (a.filter fun z => z.2 != i)).count x :=
    List.count_pos_iff.mpr (inParts.mpr ⟨j,List.mem_filter.mpr ⟨mv,by simpa using ne.symm⟩⟩)
  rw [countSplit24 x i]
  omega

theorem Moved28.head (z : Moved28 k r t n m g d u a b L) :
    (2*t+1,d) ∈ b ∧ ∀ j, (2*t+1,j) ∈ b → j=d := by
  have ct := z.last.2
  have block (j : ℕ) (jj : j=1 ∨ j=2) :
      blockLow24 b (2*t+1) j ↔ (2*t,j) ∈ a := by
    rw [←z.low (2*t) le_rfl j jj]
    constructor
    · rintro ⟨y,f,⟨_,e⟩,m⟩
      rwa [show y=2*t by omega] at m
    intro m
    exact ⟨2*t,by omega,⟨by omega,by omega⟩,m⟩
  have pos : (2*t+1,d) ∈ b := by
    rcases z.source.kind with ⟨rfl,_,no⟩|⟨rfl,_,_,one,no⟩
    · rw [oneRule24 z.valid,block 1 (Or.inl rfl)]
      exact ⟨by omega,no⟩
    rw [twoRule24 z.valid,block 2 (Or.inr rfl)]
    refine ⟨by omega,no,fun g => ?_⟩
    exact ((selfFree24 z.valid g) ((block 1 (Or.inl rfl)).mpr one)).elim
  refine ⟨pos,fun j m => ?_⟩
  by_contra ne
  have := distinct28 z.valid m pos ne
  omega


theorem Moved28.high (z : Moved28 k r t n m g d u a b L) (x : ℕ) (p : u < x)
    (j : ℕ) (jj : j=1 ∨ j=2) : (x,j) ∈ b ↔ (x,j) ∈ a := by
  have bound := z.source.bounds
  induction x using Nat.strong_induction_on generalizing j with
  | ind x ih =>
    have ct := z.unchanged x (Or.inr (Or.inl p))
    by_cases no : x ∉ parts a
    · have zero := List.count_eq_zero_of_not_mem no
      rw [ct] at zero
      have ab : (x,j) ∉ a := fun m => no (inParts.mpr ⟨j,m⟩)
      have bb : (x,j) ∉ b := fun m => (List.count_pos_iff.mpr (inParts.mpr ⟨j,m⟩)).ne' zero
      exact iff_of_false bb ab
    have seen := not_not.mp no
    obtain ⟨v,m⟩ := inParts.mp seen
    have ev : x%2=0 := by
      by_contra bad
      have : x < 2*t+1 := z.source.odd _ m (by dsimp;omega)
      omega
    have diff : x ≠ u+2 := by intro e; exact z.source.gap (e ▸ seen)
    have step (j : ℕ) (q : j=1 ∨ j=2) : blockLow24 b x j ↔ blockLow24 a x j := by
      rw [shortRule24 (fun y m e => (z.last.1.2 y m e).trans_le (by omega)) ev (by omega),
        shortRule24 (fun y m e => (z.source.odd y m e).trans_le (by omega)) ev (by omega)]
      exact ih _ (by omega) (by omega) j q
    have first : (x,1) ∈ b ↔ (x,1) ∈ a := by
      rw [oneRule24 z.valid,oneRule24 z.source.valid,ct,step 1 (Or.inl rfl)]
    rcases jj with rfl|rfl
    · exact first
    rw [twoRule24 z.valid,twoRule24 z.source.valid,ct,first,step 2 (Or.inr rfl)]

theorem Moved28.block (z : Moved28 k r t n m g d u a b L) (ge : 2*t+2 ≤ x)
    (ev : x%2=0) (j : ℕ) :
    blockLow24 b x j ↔ (x-2,j) ∈ b ∨ (x=2*t+2 ∧ j=d) := by
  constructor
  · rintro ⟨v,lt,⟨_,hi⟩,m⟩
    by_cases y : v=x-2
    · exact Or.inl (y ▸ m)
    have vo : v%2=1 := by omega
    have h : v < 2*t+2 := z.last.1.2 _ m vo
    have eq : v=2*t+1 := by omega
    exact Or.inr ⟨by omega,z.head.2 j (eq ▸ m)⟩
  rintro (m|⟨rfl,rfl⟩)
  · exact ⟨x-2,by omega,⟨by omega,by omega⟩,m⟩
  exact ⟨2*t+1,by omega,⟨by omega,by omega⟩,z.head.1⟩

theorem Moved28.firstTag (z : Moved28 k r t n m g d u a b L) (p : i ≤ n) (d1 : d=1) :
    (low28 t i,1) ∉ b ∧
      (i < n → (low28 t i+2,1) ∈ b) := by
  have low : 2*t+2 ≤ low28 t i := by unfold low28;omega
  induction i with
  | zero =>
    have no : (low28 t 0,1) ∉ b := by
      intro y
      have := separated z.valid y (d1 ▸ z.head.1 : (2*t+1,1) ∈ b)
        (by unfold low28;omega)
      unfold low28 at *
      omega
    refine ⟨no,fun lt => ?_⟩
    have up := (z.down (z.source.small lt)).2
    rw [oneRule24 z.valid,z.block (by omega) (by unfold low28;omega),Nat.add_sub_cancel]
    exact ⟨by omega,by rintro (g|⟨g,_⟩);exact no g;omega⟩
  | succ i ih =>
    have prev := (ih (by omega) (by unfold low28;omega)).2 p
    have no : (low28 t (i+1),1) ∉ b := by
      intro y
      have := separated z.valid y prev (by unfold low28;omega)
      unfold low28 at *
      omega
    refine ⟨no,fun lt => ?_⟩
    have up := (z.down (z.source.small lt)).2
    rw [oneRule24 z.valid,z.block (by omega) (by unfold low28;omega),Nat.add_sub_cancel]
    exact ⟨by omega,by rintro (g|⟨g,_⟩);exact no g;omega⟩


theorem Moved28.pair (z : Moved28 k r t n m g d u a b L) (p : i < n)
    (prev : (low28 t i-2,2) ∈ b ↔ (low28 t i-2,2) ∈ a) :
    (low28 t i+2,1) ∈ b ∧
    ((low28 t i,2) ∈ b ↔ (low28 t i,2) ∈ a) ∧
    ((low28 t i+2,2) ∈ b ↔ (low28 t i+2,2) ∈ a) := by
  have h := z.source
  have d1 : d=1 := by rcases h.kind with v|v <;> omega
  have ev : low28 t i%2=0 := by unfold low28;omega
  have ge : 2*t+2 ≤ low28 t i := by unfold low28;omega
  obtain ⟨no,mark⟩ := z.firstTag p.le d1
  have next := mark p
  have first := h.base _ p
  have gone : (low28 t i+2,1) ∉ a := by
    intro m
    have := separated h.valid m first (by omega)
    omega
  obtain ⟨x,y⟩ := z.down (h.small p)
  have r : (low28 t i,2) ∈ b ↔ (low28 t i,2) ∈ a := by
    have lo : belowOdd a (low28 t i-1) := fun z m e => (h.odd z m e).trans_le (by omega)
    rw [twoRule24 z.valid,twoRule24 h.valid,z.block ge ev,
      shortRule24 lo ev (by omega),prev]
    simp only [d1,show ¬(2:ℕ)=1 by decide,and_false,or_false,no,first,
      false_implies,true_implies,and_true]
    grind only
  refine ⟨next,r,?_⟩
  have lo : belowOdd a (low28 t i+2-1) := fun z m e => (h.odd z m e).trans_le (by omega)
  rw [twoRule24 z.valid,twoRule24 h.valid,z.block (by omega) (by omega),
    shortRule24 lo (by omega) (by omega),Nat.add_sub_cancel,r]
  simp only [d1,show ¬(2:ℕ)=1 by decide,and_false,or_false,gone,next,
    false_implies,true_implies,and_true]
  grind only

theorem Moved28.pre (z : Moved28 k r t n m g d u a b L) (p : i ≤ n) :
    (low28 t i-2,2) ∈ b ↔ (low28 t i-2,2) ∈ a := by
  induction i with
  | zero =>
    rw [show low28 t 0-2=2*t by unfold low28;omega]
    exact z.low _ le_rfl _ (Or.inr rfl)
  | succ i ih =>
    rw [show low28 t (i+1)-2=low28 t i+2 by unfold low28;omega]
    exact (z.pair p (ih (by omega))).2.2

theorem Moved28.join (z : Moved28 k r t n m g d u a b L) (g1 : g=1) :
    (parts b).count (low28 t n)=1 ∧ (low28 t n,2) ∈ b := by
  have h := z.source
  obtain ⟨ct,_,pre⟩ := h.join g1
  obtain ⟨out,miss⟩ := h.seam g1
  have d1 : d=1 := by rcases h.kind with v|v <;> omega
  have lo : 2*t+2 ≤ low28 t n := by unfold low28;omega
  have e := z.delta (low28 t n)
  rw [ct,List.count_eq_zero_of_not_mem out,countShift24 _ _ _ miss,
    ite_eq_right (by omega)] at e
  refine ⟨by omega,?_⟩
  rw [twoRule24 z.valid,z.block lo (by unfold low28;omega),z.pre le_rfl]
  refine ⟨by omega,?_,fun m => ((z.firstTag le_rfl d1).1 m).elim⟩
  rintro (v|⟨_,v⟩)
  · exact pre v
  omega

theorem Moved28.tail (z : Moved28 k r t n m g d u a b L) (p : i < m) :
    (high28 t n g i,2) ∉ b ∧ (high28 t n g i+2,2) ∈ b ∧
    2 ≤ (parts b).count (high28 t n g i+2) := by
  have h := z.source
  have no : (high28 t n g i,2) ∉ b := by
    induction i with
    | zero =>
      intro y
      by_cases f : g=1
      · have := separated z.valid y (z.join f).2 (by unfold low28 high28;omega)
        unfold low28 high28 at *
        omega
      have v := h.bit
      have b1 : g=0 := by omega
      have y2 : d=2 ∧ n=0 := by rcases h.kind with q|q <;> omega
      have g1 : (2*t+1,2) ∈ b := y2.1 ▸ z.head.1
      have := separated z.valid y g1 (by unfold high28;omega)
      unfold high28 at *
      omega
    | succ j ih =>
      have ev : (high28 t n g j+2)%2=0 := by unfold high28;omega
      have big : 2*t+2 ≤ high28 t n g j := by unfold high28;omega
      have jlt : j < m := by omega
      have cnt := (z.down (h.big jlt)).2
      have up := List.count_pos_iff.mpr (inParts.mpr ⟨1,(h.tail _ jlt).2⟩)
      have prev : (high28 t n g j+2,2) ∈ b := by
        rw [twoRule24 z.valid,z.block (by omega) ev,Nat.add_sub_cancel]
        refine ⟨by omega,?_,fun _ => by omega⟩
        rintro (e|⟨e,_⟩)
        · exact ih jlt e
        omega
      intro y
      have := separated z.valid y prev (by unfold high28;omega)
      unfold high28 at *
      omega
  have eq := (z.down (h.big p)).2
  have up := List.count_pos_iff.mpr (inParts.mpr ⟨1,(h.tail _ p).2⟩)
  refine ⟨no,?_,by omega⟩
  have ge := (h.src (h.big p)).2.1
  rw [twoRule24 z.valid,z.block (by omega) (by unfold high28;omega),Nat.add_sub_cancel]
  refine ⟨by omega,?_,fun _ => by omega⟩
  rintro (v|⟨v,_⟩)
  · exact no v
  omega


theorem Moved28.edge (z : Moved28 k r t n m g d u a b L) (d2 : d=2) :
    (2*t+4,1) ∈ b := by
  have h := z.source
  have y : n=0 ∧ g=0 ∧ (2*t,1) ∈ a := by
    rcases h.kind with ⟨d1,_⟩|⟨_,v,f,p,_⟩
    · omega
    exact ⟨v,f,p⟩
  have m1 := (z.low _ le_rfl _ (Or.inl rfl)).mpr y.2.2
  have no : (2*t+2,1) ∉ b := by
    intro t4
    have := separated z.valid t4 m1 (by omega)
    omega
  have cnt := (z.tail (i:=0) (by have := h.size;omega)).2.2
  have eq : high28 t n g 0+2=2*t+4 := by unfold high28;omega
  rw [eq] at cnt
  rw [oneRule24 z.valid,z.block (by omega) (by omega),show 2*t+4-2=2*t+2 by omega]
  refine ⟨by omega,?_⟩
  rintro (v|⟨v,_⟩)
  · exact no v
  omega

theorem Feed28.ready (par : parameters k r) (h : Feed28 k r t n m g d u a L) :
    ∃ b, C k r b ∧ Output28 t n m g d u a b L := by
  obtain ⟨b,c,e⟩ := h.marked par
  have z : Moved28 k r t n m g d u a b L := ⟨h,c,e⟩
  exact ⟨b,c,e,z.last.1,z.head,z.separate,z.high,z.low,
    fun _ p => z.pair p (z.pre p.le),z.join,fun _ p => z.tail p,z.edge⟩


-- Write l = cutI p t a and s = firstCl a p.
--   j      low length n   high length m    join g   odd mark d
--   6          p-l             0             0          1
--   7           0             p-l            1          1
--   8           0             p-l            0          2
--   9          p-l             0             0          1
--  10          p-l             0             1          1
--  11          p-l             0             0          1
--  12          p+1-s          s-1-l          1          1
noncomputable def nl28 (p t j : ℕ) (a : Shape) :=
  if j=7 ∨ j=8 then 0 else if j=12 then p+1-firstCl a p else p-cutI p t a
noncomputable def nh28 (p t j : ℕ) (a : Shape) :=
  if j=7 ∨ j=8 then p-cutI p t a else if j=12 then firstCl a p-1-cutI p t a else 0
def g28 (j : ℕ) := if j=7 ∨ j=10 ∨ j=12 then 1 else 0
def d28 (j : ℕ) := if j=8 then 2 else 1

variable {q z : ℕ}

theorem valChain28 (h : Small k r p t a) (f : at₂ a q x) (big : 2*t+2 ≤ x)
    (m : firstCl a q ≤ i) (n : i ≤ q) :
    at₂ a i (x+4*(q-i)) ∧ tag a i=tag a q := by
  obtain ⟨⟨pos,_,lim,line⟩,tg⟩ := topCluster f
  have ip := pos.trans_le m
  have y := f.2.2
  have lg := gapTotal h.valid ip n lim (aboveSmall h (by omega))
  have ug := gapTotal h.valid pos m (n.trans lim) (aboveSmall h (by omega))
  exact ⟨⟨ip,n.trans lim,by omega⟩,tg _ m n⟩

theorem markOneIn28 (h : Small k r p t a) (f : at₂ a q x) (big : 2*t+2 ≤ x)
    (ne : tag a q≠3) : (x-2,1) ∈ a := by
  have ev := topEven f (aboveSmall h (by omega))
  have no := (selfTag f (aboveSmall h (by omega))).not.mp ne
  have c := (rowLocal24 h.valid (aboveSmall h (u:=x-1) (by omega)) ev (by omega)).1
  exact Classical.byContradiction fun y => no (c.mpr
    ⟨List.count_pos_iff.mpr (inParts.mpr ⟨2,atMem f⟩),y⟩)

theorem firstOneIn28 (h : Small k r p t a) (f : at₂ a p (2*t+4)) (ne : tag a p≠3) :
    (2*t+2,1) ∈ a := by
  simpa using markOneIn28 h f (by omega) ne

theorem firstEightIn28 (h : Small k r p t a) (f : at₂ a p (2*t+2)) (tg : tag a p=2) :
    (2*t,1) ∈ a ∧ (2*t,2) ∉ a := by
  have one := markOneIn28 h f (by omega) (by omega)
  exact ⟨by simpa using one,fun x => noClose h.valid x (by omega) (atMem f)⟩

theorem noSecondIn28 (h : Small k r p t a) (f : at₂ a p (2*t+4)) (tg : tag a p=2) :
    (2*t,2) ∉ a := by
  intro m
  obtain ⟨i,mi⟩ := findVal m
  have pos := f.1
  have ix := mi.2.2
  have px := f.2.2
  have lt : p < i := by
    by_contra! b
    have := spanGap h.valid mi.1 b h.limit
    omega
  have gap := spanGap h.valid (show 0 < p+1 by omega) lt mi.2.1
  have r := h.right
  have pi : p+1=i := by omega
  subst i
  have lowP := h.down mi
  have o : belowOdd a (2*t) := by
    by_contra n
    have nt : tag a (p+1) = -1 := by simp [tag,start,ix,n]
    unfold low at lowP
    omega
  have prev : (start a p).2=2*t+6 := by
    cases p with
    | zero => omega
    | succ p =>
      have hi : belowOdd a (2*t+4) := aboveSmall h (by omega)
      simp only [tag,start,px,hi,not_true_eq_false,ite_false] at tg ⊢
      split_ifs at tg ⊢ <;> norm_num at *
  exact disjointTags lowP (upTag (by rwa [ix]) (by rw [ix];exact firstOneIn28 h f (by omega))
    (by omega))

def Joint28 (a : Shape) (x : ℕ) :=
  (parts a).count x=1 ∧ (x,1) ∈ a ∧ (x-2,2) ∉ a

theorem jointIn28 (h : Small k r p t a) (b : 2*t+2≤x) (ev : x%2=0)
    (m : x ∈ parts a) (no : (x,2) ∉ a) (n : (x-2,2) ∉ a) : Joint28 a x := by
  have r := (rowLocal24 h.valid (aboveSmall h (u:=x-1) (by omega)) ev (by omega)).2
  have pos := List.count_pos_iff.mpr m
  have w : (x,1) ∈ a := by
    by_contra bad
    exact no (r.mpr ⟨pos,n,fun y => (bad y).elim⟩)
  exact ⟨by by_contra bad;exact no (r.mpr ⟨pos,n,fun _ => by omega⟩),w,n⟩

theorem jointSeven28 (h : Small k r p t a) (f : at₂ a p (2*t+4)) (tg : tag a p=2) :
    Joint28 a (2*t+2) := by
  apply jointIn28 h le_rfl (by omega) (inParts.mpr ⟨1,firstOneIn28 h f (by omega)⟩)
  · exact fun m => noClose h.valid m (by omega) (atMem f)
  simpa using noSecondIn28 h f tg

theorem noFourIn28 (h : Small k r p t a) (f : at₂ a p (2*t+2)) (tg : tag a p=3) :
    (val₂ a (firstCl a p)+4,2) ∉ a := by
  intro m
  obtain ⟨fs,bs,ts⟩ := clusterInfo h f le_rfl
  have ev := topEven fs (aboveSmall h (by omega))
  have n := (selfTag fs (aboveSmall h (by omega))).mp (ts.trans tg)
  have one := blockFour h.valid (aboveSmall h (by omega)) ev (noClose h.valid n ev) m
    (by decide) (by decide)
  obtain ⟨j,g⟩ := findVal m
  have e := consecutive h.valid g fs (aboveSmall h (by omega))
  exact clusterBreak (topCluster f) e g
    (((selfTag g (aboveSmall h (by omega))).mpr one).trans tg.symm)

theorem jointThree28 (h : Small k r p t a) (f : at₂ a p (2*t+2)) (tg : tag a p=3)
    (m : val₂ a (firstCl a p)+4 ∈ parts a) :
    Joint28 a (val₂ a (firstCl a p)+4) := by
  obtain ⟨fs,bs,_⟩ := clusterInfo h f le_rfl
  have ev := topEven fs (aboveSmall h (by omega))
  apply jointIn28 h (by omega) (by omega) m (noFourIn28 h f tg)
  exact noClose h.valid (atMem fs) ev

theorem heightIn28 (h : Small k r p t a) (f : at₂ a q x) (big : 2*t+2 ≤ x)
    (low : val₂ a (firstCl a q) ≤ I p t a)
    (top : I p t a ≤ val₂ a (firstCl a q)+2 ∨
      (I p t a = val₂ a (firstCl a q)+4 ∧ (val₂ a (firstCl a q)+4,2) ∉ a)) :
    cutI p t a+1=firstCl a q := by
  obtain ⟨fs,b,_⟩ := clusterInfo h f big
  have m := fs.1
  have n := fs.2.1
  have y : height a (I p t a) = firstCl a q - 1 := by
    apply heightExact24 (by omega)
    · intro i pi w
      have g := strideFour h.valid pi (show i < firstCl a q by omega) n
        (aboveSmall h (by omega))
      rcases top with t|⟨t,r⟩
      · omega
      have ne : val₂ a i ≠ val₂ a (firstCl a q)+4 :=
        fun e => r (atMem (a:=a) (i:=i) ⟨pi,by omega,e⟩)
      omega
    intro i w n
    have := spanGap h.valid m (show firstCl a q ≤ i by omega) n
    omega
  rw [cutI,y,Nat.sub_add_cancel m]

theorem cutChain28 (h : Small k r p t a) (lo : 6 ≤ j) (hi : j ≤ 12) (s : smallCase p t a j) :
    cutI p t a + 1 = if j ≤ 10 then firstCl a p else secondCl a p := by
  have ix := lateChoice24 h lo hi s
  by_cases z : j ≤ 10
  · rw [ite_eq_left z]
    obtain ⟨f,b,_⟩ := lateBase24 lo hi s
    apply heightIn28 h f b (lateBound24 h lo hi s).1
    by_cases e : j=10
    · subst j
      exact .inr ⟨by norm_num [ix,insIdx],noFourIn28 h s.1 s.2.1⟩
    left
    rw [ix]
    unfold insIdx
    split_ifs <;> omega
  rw [ite_eq_right z]
  obtain ⟨g,_,lim,_⟩ := lateSecond24 h (by omega) hi s
  obtain ⟨f,b,_⟩ := lateBase24 lo hi s
  have k := (clusterInfo h f b).2.1
  apply heightIn28 h g (by omega) lim
  left
  rw [ix]
  have l : 11 ≤ j := by omega
  interval_cases j <;> norm_num [insIdx,secondCl]

theorem lengthIn28 (h : Small k r p t a) (lo : 6 ≤ j) (hi : j ≤ 12) (s : smallCase p t a j) :
    nl28 p t j a + nh28 p t j a = p-cutI p t a := by
  obtain ⟨f,b,_⟩ := lateBase24 lo hi s
  have u := (topCluster f).1.2.1
  unfold nl28 nh28
  by_cases e : j=12
  · subst j
    have m := cutChain28 h lo hi s
    norm_num at m
    have g : at₂ a (firstCl a p-1) (val₂ a (firstCl a p)+6) := s.2.2.1
    have n : secondCl a p ≤ firstCl a p-1 := (topCluster g).1.2.1
    norm_num
    omega
  split_ifs <;> omega

variable {M : List ℕ} {P Q : ℕ → Prop}

structure StripIn28 (P : ℕ → Prop) (L : List ℕ) (x n : ℕ) : Prop where
  nd : L.Nodup
  mem : ∀ y, y ∈ L ↔ ∃ i, i < n ∧ y=x+4*i
  marks : ∀ i, i < n → P (x+4*i)

def loMark28 (a : Shape) (x : ℕ) := (x,1) ∈ a
def hiMark28 (a : Shape) (x : ℕ) := (x,2) ∈ a ∧ (x+2,1) ∈ a

theorem stripNil28 : StripIn28 P [] x 0 := by
  constructor <;> simp

theorem stripMake28 {F : ℕ → ℕ} (p : 0 < i) (le : i ≤ q)
    (v : ∀ z, i ≤ z → z ≤ q → F z = x+4*(q-z) ∧ P (F z)) :
    StripIn28 P (Audit.A8199.segment F i q) x (q+1-i) := by
  have mem (z) : z ∈ List.range' i (q+1-i) ↔ i ≤ z ∧ z ≤ q := by
    simp [List.mem_range']
    constructor
    · rintro ⟨j,g,e⟩
      omega
    intro w
    exact ⟨z-i,by omega,by omega⟩
  unfold Audit.A8199.segment
  constructor
  · apply List.Nodup.map_on _ (List.nodup_range' _ (by decide))
    intro y u z w e
    have r := (v y ((mem y).mp u).1 ((mem y).mp u).2).1
    have s := (v z ((mem z).mp w).1 ((mem z).mp w).2).1
    have := (mem y).mp u
    have := (mem z).mp w
    omega
  · intro y
    simp only [List.mem_map,mem]
    constructor
    · rintro ⟨j,⟨m,n⟩,rfl⟩
      exact ⟨q-j,by omega,(v j m n).1⟩
    rintro ⟨j,m,rfl⟩
    exact ⟨q-j,⟨by omega,by omega⟩,by have := (v (q-j) (by omega) (by omega)).1;omega⟩
  intro j m
  obtain ⟨e,g⟩ := v (q-j) (by omega) (by omega)
  rwa [e,show q-(q-j)=j by omega] at g

theorem stripOne28 (h : Small k r p t a) (f : at₂ a q x) (big : 2*t+2 ≤ x)
    (tg : tag a q=1) :
    StripIn28 (loMark28 a) (Audit.A8199.segment (fun i => val₂ a i-2) (firstCl a q) q)
      (x-2) (q+1-firstCl a q) := by
  have c := (topCluster f).1
  apply stripMake28 c.1 c.2.1
  intro z m n
  obtain ⟨e,t⟩ := valChain28 h f big m n
  have w := e.2.2
  have v := markOneIn28 h e (by omega) (by omega)
  exact ⟨by omega,by rw [w];exact v⟩

theorem stripTwo28 (h : Small k r p t a) (f : at₂ a q x) (big : 2*t+2 ≤ x)
    (tg : tag a q=2) :
    StripIn28 (hiMark28 a) (Audit.A8199.segment (val₂ a) (firstCl a q) q)
      x (q+1-firstCl a q) := by
  have c := (topCluster f).1
  apply stripMake28 c.1 c.2.1
  intro z m n
  obtain ⟨e,t⟩ := valChain28 h f big m n
  exact ⟨e.2.2,by rw [e.2.2];exact ⟨atMem e,(typeTwoMark e
    (aboveSmall h (by omega)) (t.trans tg)).1⟩⟩

theorem stripThree28 (h : Small k r p t a) (f : at₂ a q x) (big : 2*t+2 ≤ x)
    (tg : tag a q=3) :
    StripIn28 (loMark28 a) (Audit.A8199.segment (val₂ a) (firstCl a q) q)
      x (q+1-firstCl a q) := by
  have c := (topCluster f).1
  apply stripMake28 c.1 c.2.1
  intro z m n
  obtain ⟨e,t⟩ := valChain28 h f big m n
  exact ⟨e.2.2,by rw [e.2.2];exact (selfTag e (aboveSmall h (by omega))).mp (t.trans tg)⟩

theorem StripIn28.disj (f : StripIn28 P L x n) (h : StripIn28 Q M y m)
    (e : x+4*n ≤ y) : (L++M).Nodup := by
  rw [List.nodup_append]
  refine ⟨f.nd,h.nd,?_⟩
  intro i mi j mj eq
  obtain ⟨r,mr,v⟩ := (f.mem i).mp mi
  obtain ⟨s,ms,w⟩ := (h.mem j).mp mj
  omega

theorem StripIn28.merge (f : StripIn28 P L x n) (h : StripIn28 P M y m)
    (e : x+4*n=y) : StripIn28 P (L++M) x (n+m) := by
  refine ⟨f.disj h e.le,?_,?_⟩
  · intro w
    rw [List.mem_append,f.mem,h.mem]
    constructor
    · rintro (⟨i,q,r⟩|⟨i,q,r⟩)
      · exact ⟨i,by omega,r⟩
      exact ⟨n+i,by omega,by omega⟩
    rintro ⟨i,q,r⟩
    by_cases g : i < n
    · exact Or.inl ⟨i,g,r⟩
    exact Or.inr ⟨i-n,by omega,by omega⟩
  intro i q
  by_cases g : i < n
  · exact f.marks _ g
  rw [show x+4*i=y+4*(i-n) by omega]
  exact h.marks _ (by omega)

theorem feedFrom28 (h : Small k r p t a) (lo : 6 ≤ j) (hi : j ≤ 12)
    (s : smallCase p t a j) (size : 0 < n+m) (bit : g ≤ 1)
    (kind : (d=1 ∧ (g=0 → m=0) ∧ (2*t,1) ∉ a) ∨
      (d=2 ∧ n=0 ∧ g=0 ∧ (2*t,1) ∈ a ∧ (2*t,2) ∉ a))
    (endEq : I p t a+2=high28 t n g m)
    (left : StripIn28 (loMark28 a) L (2*t+2) n)
    (join : g=1 → Joint28 a (low28 t n))
    (right : StripIn28 (hiMark28 a) M (2*t+2+4*n+2*g) m) :
    Feed28 k r t n m g d (I p t a) a (L++M) := by
  refine ⟨h.valid,h.odd,size,bit,kind,endEq,(selectedLate h lo hi s).2,
    left.marks,join,right.marks,left.disj right (by omega),?_⟩
  intro y
  rw [List.mem_append,left.mem,right.mem]
  rfl

theorem feedLow28 (h : Small k r p t a) (lo : 6 ≤ j) (hi : j ≤ 12)
    (s : smallCase p t a j) (size : 0 < n) (bit : g ≤ 1)
    (endEq : I p t a+2=high28 t n g 0)
    (left : StripIn28 (loMark28 a) L (2*t+2) n)
    (join : g=1 → Joint28 a (low28 t n)) :
    Feed28 k r t n 0 g 1 (I p t a) a L := by
  have first : (2*t+2,1) ∈ a := left.marks _ size
  have no : (2*t,1) ∉ a := fun x => noClose h.valid x (by omega) first
  simpa only [List.append_nil] using (feedFrom28 h lo hi s size bit
    (Or.inl ⟨rfl,fun _ => rfl,no⟩) endEq left join stripNil28)

theorem feedHigh28 (h : Small k r p t a) (lo : 6 ≤ j) (hi : j ≤ 12)
    (s : smallCase p t a j) (size : 0 < m) (bit : g ≤ 1)
    (kind : (d=1 ∧ g=1 ∧ (2*t,1) ∉ a) ∨
      (d=2 ∧ g=0 ∧ (2*t,1) ∈ a ∧ (2*t,2) ∉ a))
    (endEq : I p t a+2=high28 t 0 g m)
    (join : g=1 → Joint28 a (2*t+2))
    (right : StripIn28 (hiMark28 a) M (2*t+2+2*g) m) :
    Feed28 k r t 0 m g d (I p t a) a M := by
  apply feedFrom28 (L:=[]) (M:=M) h lo hi s (by omega) bit _ endEq stripNil28 join right
  rcases kind with ⟨r,e,a⟩|⟨r,e,a⟩
  · exact .inl ⟨r,by omega,a⟩
  exact .inr ⟨r,rfl,e,a⟩

theorem clusterEnds28 (f : at₂ a p (2*t+2)) :
    val₂ a (firstCl a p) + 4 = low28 t (p+1-firstCl a p) := by
  obtain ⟨_,n,_,v⟩ := (topCluster f).1
  have := f.2.2
  unfold low28
  omega

theorem fromShort28 (h : Small k r p t a) (lo : 6 ≤ j) (hi : j ≤ 10)
    (s : smallCase p t a j) : Feed28 k r t (nl28 p t j a) (nh28 p t j a) (g28 j)
      (d28 j) (I p t a) a (insertSources p j a) := by
  have z : j ≤ 12 := by omega
  have eq := cutChain28 h lo z s
  rw [ite_eq_left hi] at eq
  have ix := lateChoice24 h lo z s
  obtain ⟨f,_,_⟩ := lateBase24 lo z s
  obtain ⟨_,n,_,v⟩ := (topCluster f).1
  have len : p-cutI p t a=p+1-firstCl a p := by omega
  have sz : 0 < p+1-firstCl a p := by omega
  interval_cases j <;>
    norm_num [nl28,nh28,g28,d28,insertSources,len]
  · have fe : at₂ a p (2*t+4) := s.1
    have fx := fe.2.2
    have one := stripOne28 h fe (by omega) s.2
    rw [show 2*t+4-2=2*t+2 by omega] at one
    exact feedLow28 h lo z s sz (by decide) (by norm_num [ix,insIdx,high28]; omega) one
      (by simp)
  · have fe : at₂ a p (2*t+4) := s.1
    have fx := fe.2.2
    have joint := jointSeven28 h fe s.2
    have no : (2*t,1) ∉ a := fun y => noClose h.valid y (by omega) joint.2.1
    exact feedHigh28 h lo z s sz (by decide) (.inl ⟨rfl,rfl,no⟩)
      (by norm_num [ix,insIdx,high28]; omega) (fun _ => joint) (stripTwo28 h fe (by omega) s.2)
  · have fe : at₂ a p (2*t+2) := s.1
    have fx := fe.2.2
    exact feedHigh28 h lo z s sz (by decide) (.inr ⟨rfl,rfl,firstEightIn28 h fe s.2⟩)
      (by norm_num [ix,insIdx,high28]; omega) (by simp) (stripTwo28 h fe le_rfl s.2)
  · have fe : at₂ a p (2*t+2) := s.1
    have fx := fe.2.2
    exact feedLow28 h lo z s sz (by decide) (by norm_num [ix,insIdx,high28]; omega)
      (stripThree28 h fe le_rfl s.2.1) (by simp)
  have fe : at₂ a p (2*t+2) := s.1
  have fx := fe.2.2
  exact feedLow28 h lo z s sz (by decide) (by norm_num [ix,insIdx,high28]; omega)
    (stripThree28 h fe le_rfl s.2.1) (fun _ => by
      rw [← clusterEnds28 fe]
      exact jointThree28 h fe s.2.1 s.2.2.1)

theorem fromLong28 (h : Small k r p t a) (lo : 11 ≤ j) (hi : j ≤ 12)
    (s : smallCase p t a j) : Feed28 k r t (nl28 p t j a) (nh28 p t j a) (g28 j)
      (d28 j) (I p t a) a (insertSources p j a) := by
  have z : 6 ≤ j := by omega
  have eq := cutChain28 h z hi s
  rw [ite_eq_right (by omega)] at eq
  have ix := lateChoice24 h z hi s
  have fe : at₂ a p (2*t+2) := by interval_cases j <;> exact s.1
  have tg : tag a p=3 := by interval_cases j <;> exact s.2.1
  have low := stripThree28 h fe le_rfl tg
  obtain ⟨g,_,_,_,_⟩ := lateSecond24 h lo hi s
  have c := topCluster g
  have ln : secondCl a p ≤ firstCl a p-1 := c.1.2.1
  have line : val₂ a (secondCl a p) =
      val₂ a (firstCl a p-1) + 4*(firstCl a p-1-secondCl a p) := c.1.2.2.2
  have gx := g.2.2
  have pos := g.1
  have e := clusterEnds28 fe
  unfold low28 at e
  have u := (topCluster fe).1.2.1
  have bound : 2*t+2 ≤ val₂ a (firstCl a p)+6 := by omega
  have len : firstCl a p-1-cutI p t a=firstCl a p-1+1-secondCl a p := by omega
  have sum : p-cutI p t a=(p+1-firstCl a p)+(firstCl a p-1+1-secondCl a p) := by omega
  have n : 0 < (p+1-firstCl a p)+(firstCl a p-1+1-secondCl a p) := by omega
  interval_cases j
  · have d : tag a (firstCl a p-1)=1 := s.2.2.2
    have right := stripOne28 h g bound d
    have both := low.merge right (by omega)
    norm_num [nl28,nh28,g28,d28,insertSources,sum]
    exact feedLow28 h z hi s n (by decide) (by norm_num [ix,insIdx,high28];omega)
      both (by simp)
  have d : tag a (firstCl a p-1)=2 := s.2.2.2
  have joint := jointThree28 h fe tg (lateFour24 h fe g (by omega))
  rw [clusterEnds28 fe] at joint
  have right := stripTwo28 h g bound d
  rw [show val₂ a (firstCl a p)+6=2*t+2+4*(p+1-firstCl a p)+2*1 by omega] at right
  have no : (2*t,1) ∉ a := fun m => noClose h.valid m (by omega)
    ((selfTag fe (aboveSmall h (by omega))).mp tg)
  norm_num [nl28,nh28,g28,d28,insertSources,len]
  exact feedFrom28 h z hi s n (by decide) (.inl ⟨rfl,by simp,no⟩)
    (by norm_num [ix,insIdx,high28];omega) low (fun _ => joint) right

theorem input28 (h : Small k r p t a) (lo : 6 ≤ j) (hi : j ≤ 12)
    (s : smallCase p t a j) (_mid : midCase p t a j) :
    Feed28 k r t (nl28 p t j a) (nh28 p t j a) (g28 j) (d28 j)
      (I p t a) a (insertSources p j a) := by
  rcases le_or_gt j 10 with z|z
  · exact fromShort28 h lo z s
  exact fromLong28 h z hi s

theorem sourceLength28 (h : Small k r p t a) (lo : 6 ≤ j) (hi : j ≤ 12)
    (s : smallCase p t a j) :
    (insertSources p j a).length+cutI p t a=p := by
  have ix := cutChain28 h lo hi s
  obtain ⟨f,_,_⟩ := lateBase24 lo hi s
  have q := (topCluster f).1.2.1
  by_cases z : j ≤ 10
  · rw [ite_eq_left z] at ix
    unfold insertSources
    dsimp only
    split_ifs <;> simp [Audit.A8199.segment] <;> omega
  rw [ite_eq_right z] at ix
  obtain ⟨f,_,_,_,_⟩ := lateSecond24 h (by omega) hi s
  have v : secondCl a p ≤ firstCl a p-1 := (topCluster f).1.2.1
  unfold insertSources
  dsimp only
  split_ifs <;> simp [Audit.A8199.segment] <;> omega

theorem massIn28 (h : Small k r p t a) (lo : 6 ≤ j) (hi : j ≤ 12)
    (s : smallCase p t a j) (ex : insertOdd p t j a b) : incSize p t a b := by
  obtain ⟨R,e,g⟩ := ex
  have sum (L : List ℕ) : (L.map (·+2)).sum=L.sum+2*L.length := by
    induction L with
    | nil => simp
    | cons v t ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      omega
  have len := sourceLength28 h lo hi s
  constructor
  · rw [weight,weight,e.sum_eq,g.sum_eq,List.sum_append,List.sum_append,List.sum_cons,sum]
    omega
  have aa := e.length_eq
  have bb := g.length_eq
  simp only [parts,List.length_append,List.length_cons,List.length_map] at aa bb
  omega



variable {l s : ℕ}

structure Local28 (k r p t l u j : ℕ) (b : Shape) : Prop where
  valid : C k r b
  odd : lastOdd b t
  pos : l < p
  wide : 2*t+4 ≤ u
  even : u%2=0
  oddmark : (2*t+1,d28 j) ∈ b ∧ ∀ d, (2*t+1,d) ∈ b → d=d28 j
  gap : u+2 ∉ parts b
  zone : Zone24 b l u
  top : ∀ i, 0 < i → i≤l → val₂ b i=u+4+4*(l-i) → tag b i=3 ∧ occurs b i

structure Joined28 (k r p t l u j s : ℕ) (b : Shape) : Prop where
  loc : Local28 k r p t l u j b
  family : (j=7 ∧ s=p+1) ∨ (j=10 ∧ s=l+1) ∨ (j=12 ∧ l+1<s ∧ s≤p)
  size : u=2*t+2+4*(p-l)
  line : ∀ i, l < i → i≤p+1 → at₂ b i (2*t+2+4*(p+1-i))
  once : singleAt b s
  more : ∀ i, l < i → i<s → 2 ≤ (parts b).count (val₂ b i)

structure Single28 (k r p t l u j s : ℕ) (b : Shape) : Prop where
  loc : Local28 k r p t l u j b
  family : (j=9 ∧ s=l+1) ∨ (j=11 ∧ l+1<s ∧ s≤p)
  size : u=2*t+4+4*(p-(l+1))
  line : ∀ i, l < i → i≤p → at₂ b i (2*t+2+4*(p-i)+(if i<s then 2 else 0))
  plus : ∀ i, s ≤ i → i≤p → (val₂ b i+2,1) ∈ b
  stem : j=11 → (u,1) ∈ b

variable {P : ℕ}

theorem tagChainR28 (h : Small k r P t a) (rdy : 2*t+4 ≤ val₂ a p)
    (top : high a p) (ci : chain a p i) : tag a i = tag a p := by
  have pos := ci.1
  have le := ci.2.1
  have bound := rdy
  have lo (v) (ge : 2*t+1 ≤ v) : belowOdd a v := fun z hz o => (h.odd z hz o).trans_le ge
  have aux (m n : ℕ) (eq : p=n+m) (cn : chain a p n) : tag a n=tag a p := by
    induction m generalizing n with
    | zero => rw [show n=p by omega]
    | succ m ih =>
      obtain ⟨nxt,v⟩ := chainNext h.valid cn (lo _ (by omega)) (by omega)
      have w := ih (n+1) (by omega) nxt
      obtain ⟨z,l,lim,r⟩ := nxt
      have f : at₂ a (n+1) (val₂ a (n+1)) := ⟨z,l.trans lim,rfl⟩
      have g : at₂ a n (val₂ a (n+1)+4) := ⟨cn.1,by omega,v⟩
      have ev : val₂ a (n+1)%2=0 := by
        by_contra bad
        have : val₂ a (n+1)<2*t+1 := h.odd _ (atMem f) (by dsimp;omega)
        omega
      rcases top with two|three
      · rw [two] at w ⊢
        have wt : (val₂ a (n+1)+2,1) ∈ a ∧ (start a n).2 ≠ val₂ a (n+1)+2 := by
          simp only [tag,start,lo (val₂ a (n+1)) (by omega),not_true_eq_false,ite_false] at w
          split_ifs at w with _ eq <;> norm_num at w
          exact eq
        have absent : (val₂ a (n+1)+4,1) ∉ a := by
          intro zz
          have := separated h.valid zz wt.1 (by omega)
          omega
        have no : (val₂ a (n+1)+4-1,1) ∉ a := by
          intro zz
          have : val₂ a (n+1)+4-1 < 2*t+1 := h.odd _ zz (by dsimp;omega)
          omega
        cases n with
        | zero => exact (Nat.lt_irrefl _ g.1).elim
        | succ n =>
          have nm := wt.2
          simp only [tag,start,g.2.2,lo (val₂ a (n+1+1)+4) (by omega),not_true_eq_false,ite_false,absent,no] at nm ⊢
          split_ifs at nm ⊢ <;> norm_num at nm
          omega
      rw [three] at w ⊢
      have x1 := (selfTag f (lo _ (by omega))).mp w
      have absent : (val₂ a (n+1)+2,1) ∉ a := by
        intro zz
        have := separated h.valid zz x1 (by omega)
        omega
      apply (selfTag g (lo _ (by omega))).mpr
      exact blockFour h.valid (lo _ (by omega)) ev absent (atMem g) (by decide) (by decide)
  exact aux (p-i) i (by omega) ci


def Good (a : Shape) (i : ℕ) : Prop :=
  tag a i = 3 ∧ occurs a i ∨ tag a i = 2 ∧ 2 ≤ (parts a).count (val₂ a i + 2)

theorem intervalStep {P : ℕ → Prop} (h : intervalAll i j P) (last : P (j+1)) :
    intervalAll i (j+1) P := by
  intro q z le
  rcases le.eq_or_lt with eq|lt
  · rwa [eq]
  exact h q z (by omega)

theorem extendBlock (f : blockKind false a i j d) (c : chainAt a i (j+1))
    (same : tag a j=tag a (j+1)) (g : Good a (j+1)) :
    ∃ v, blockKind false a i (j+1) v := by
  have le := f.1.2.1
  have ran : 1 ≤ d ∧ d ≤ 5 := by
    have w := f.2
    simp only [Bool.false_eq_true,ite_false] at w
    split at w <;> first | contradiction | omega
  obtain ⟨l,r⟩ := ran
  interval_cases d
  · have old : intervalAll i j (fun h => tag a h=3 ∧ occurs a h) := f.2
    have := (old j le le_rfl).1
    exact ⟨1,c,intervalStep old (g.resolve_right (fun x => by have := x.1; omega))⟩
  · have old : intervalAll i j (fun h => tag a h=3) ∧ ¬occurs a i ∧
        (val₂ a j-4,1) ∉ a := f.2
    have all := intervalStep old.1 (same.symm.trans (old.1 j le le_rfl))
    by_cases m : (val₂ a (j+1)-4,1) ∈ a
    · exact ⟨3,c,all,old.2.1,m⟩
    exact ⟨2,c,all,old.2.1,m⟩
  · have old : intervalAll i j (fun h => tag a h=3) ∧ ¬occurs a i ∧
        (val₂ a j-4,1) ∈ a := f.2
    have all := intervalStep old.1 (same.symm.trans (old.1 j le le_rfl))
    by_cases m : (val₂ a (j+1)-4,1) ∈ a
    · exact ⟨3,c,all,old.2.1,m⟩
    exact ⟨2,c,all,old.2.1,m⟩
  · have old : intervalAll i j (fun h => tag a h=2 ∧ 2 ≤ (parts a).count (val₂ a h + 2)) := f.2
    have := (old j le le_rfl).1
    exact ⟨4,c,intervalStep old (g.resolve_left (fun x => by have := x.1; omega))⟩
  have old : intervalAll i j (fun h => tag a h=1 ∨ tag a h=2) ∧
      (parts a).count (val₂ a i+2) ≤ 1 := f.2
  exact ⟨5,c,intervalStep old.1 (by rw [←same];exact old.1 j le le_rfl),old.2⟩

theorem blockProp {B : Blocks} (lay : layout false a l B)
    (z : 0 < p) (le : p ≤ l) (e : (B p).2.2=d) :
    (d=1 → tag a p=3 ∧ occurs a p) ∧ (d=2 → tag a p=3) ∧
    (d=4 → tag a p=2 ∧ 2 ≤ (parts a).count (val₂ a p+2)) := by
  obtain ⟨i,j,v,eq,lo,hi,_,f,_⟩ := lay p z le
  rw [eq] at e
  change v=d at e
  subst v
  refine ⟨?_,?_,?_⟩ <;> intro hd <;> subst d
  · have all : intervalAll i j (fun h => tag a h=3 ∧ occurs a h) := f.2
    exact all p lo hi
  · have all : intervalAll i j (fun h => tag a h=3) := f.2.1
    exact all p lo hi
  have all : intervalAll i j (fun h => tag a h=2 ∧ 2 ≤ (parts a).count (val₂ a h+2)) := f.2
  exact all p lo hi

-- A cut inside this four-step chain would contradict greedy maximality.
theorem blockChainR28 (h : Small k r P t a) (rdy : 2*t+4 ≤ val₂ a p)
    (kind : kindAt false a l p d) (pick : d=1 ∨ d=4) (ci : chain a p i) :
    (d=1 → tag a i=3 ∧ occurs a i) ∧
    (d=4 → tag a i=2 ∧ 2 ≤ (parts a).count (val₂ a i+2)) := by
  obtain ⟨z,lim,B,lay,eq⟩ := kind
  have top := blockProp lay z lim eq
  have hi : high a p := pick.elim (fun e => Or.inr (top.1 e).1) (fun e => Or.inl (top.2.2 e).1)
  have bound := rdy
  have lo : belowOdd a (val₂ a p) := fun w m o => (h.odd w m o).trans_le (by omega)
  have aux (m n : ℕ) (e : p=n+m) (cn : chain a p n) : (B n).2.2=d := by
    induction m generalizing n with
    | zero => rwa [show n=p by omega]
    | succ m ih =>
      obtain ⟨nxt,v⟩ := chainNext h.valid cn lo (by omega)
      have ne := ih (n+1) (by omega) nxt
      have atn := blockProp lay (show 0 < n+1 by omega) (by omega) ne
      have good : Good a (n+1) := pick.elim (fun e => Or.inl (atn.1 e)) (fun e => Or.inr (atn.2.2 e))
      have same := (tagChainR28 h rdy hi cn).trans (tagChainR28 h rdy hi nxt).symm
      obtain ⟨u,j,w,defn,le,bj,_,f,all,best⟩ := lay n cn.1 (by omega)
      rcases bj.eq_or_lt with eqj|lt
      · subst j
        have extend : chainAt a u (n+1) := by
          obtain ⟨pos,_,_,rel⟩ := f.1
          exact ⟨pos,by omega,nxt.2.1.trans nxt.2.2.1,by omega⟩
        obtain ⟨j',f'⟩ := extendBlock f extend same good
        have bound : n+1 ≤ n := best (n+1) j' (by omega) f'
        omega
      rw [defn]
      rwa [all (n+1) (by omega) lt] at ne
  have here := blockProp lay ci.1 (ci.2.1.trans lim) (aux (p-i) i (by have := ci.2.1;omega) ci)
  exact ⟨here.1,here.2.2⟩




theorem hSameR28 (ca : C k r a) (cb : C k r b) (u : ℕ)
    (hm : ∀ x, u < x → ((x,2) ∈ b ↔ (x,2) ∈ a)) :
    height b u=height a u ∧ ∀ i, 0 < i → i ≤ height a u → val₂ b i=val₂ a i := by
  have heightEq (v : ℕ) (v0 : u ≤ v) : height b v=height a v := by
    unfold height
    congr 1
    apply List.Pairwise.eq_of_mem_iff ((rowOrdered24 cb).filter _) ((rowOrdered24 ca).filter _)
    intro x
    simp only [List.mem_filter,inRow,decide_eq_true_eq]
    exact and_congr_left (fun e => hm x (by omega))
  have eq := heightEq u le_rfl
  refine ⟨eq,?_⟩
  intro i p q
  have te (a b : Shape) (ca : C k r a) (cb : C k r b) (ip : i ≤ height a u)
      (e : ∀ v, u ≤ v → height b v=height a v) : val₂ b i ≤ val₂ a i := by
    have za := zone24 ca u
    have m := za.top i p ip
    have zb := zone24 cb (val₂ a i)
    have f := zone24 ca (val₂ a i)
    have small : height a (val₂ a i) < i :=
      lt_of_not_ge (fun g => (f.top i p g).false)
    apply zb.bot i
    · rw [e _ m.le]
      exact small
    exact (ip.trans (e _ le_rfl).ge).trans (zone24 cb u).bound
  exact le_antisymm (te a b ca cb q heightEq)
    (te b a cb ca (q.trans eq.ge) (fun v g => (heightEq v g).symm))

theorem makeLocalR28 (h : Small k r p t a) (s : smallCase p t a j) (mid : midCase p t a j)
    (z : 6 ≤ j) (q : j ≤ 12) (f : Feed28 k r t n m g (d28 j) (I p t a) a L)
    (ln : n+m=p-cutI p t a) (cb : C k r b)
    (o : Output28 t n m g (d28 j) (I p t a) a b L) :
    Local28 k r p t (cutI p t a) (I p t a) j b := by
  have mx := f.bounds.1
  obtain ⟨eq,val⟩ := hSameR28 h.valid cb (I p t a)
    (fun x g => o.above x g 2 (.inr rfl))
  have zone : Zone24 b (cutI p t a) (I p t a) :=
    by rw [cutI,←eq];exact zone24 cb (I p t a)
  have aw : Zone24 a (cutI p t a) (I p t a) := zone24 h.valid _
  have ord : Moved28 k r t n m g (d28 j) (I p t a) a b L := ⟨f,cb,o.ex⟩
  have lip : cutI p t a < p := by have := f.size; omega
  refine ⟨cb,o.odd,lip,mx,f.bounds.2,o.mark,o.gap,zone,?_⟩
  intro i ip il pos
  rw [val i ip il] at pos
  have lp := ip.trans_le il
  have hot := selectedLate h z q s
  have x := aw.top _ lp le_rfl
  have low := aboveSmall h (u:=val₂ a (cutI p t a)) (by omega)
  have g := gapTotal h.valid ip il aw.bound low
  have fr : at₂ a (cutI p t a) (val₂ a (cutI p t a)) := ⟨lp,aw.bound,rfl⟩
  have ev := topEven fr low
  have even := f.bounds.2
  have no : val₂ a (cutI p t a) ≠ I p t a+2 := fun eq =>
    hot.2 (inParts.mpr ⟨2,atMem (i:=cutI p t a) ⟨lp,aw.bound,eq⟩⟩)
  have e : val₂ a (cutI p t a)=I p t a+4 := by omega
  have fin : at₂ a (cutI p t a) (I p t a+4) → lastKind false a (cutI p t a) 1 := by
    interval_cases j <;> exact mid.2.2.2
  have h1 := fin ⟨lp,aw.bound,e⟩
  have ch : chain a (cutI p t a) i := ⟨ip,il,aw.bound,by omega⟩
  obtain ⟨tag1,occ⟩ :=
    (blockChainR28 h (by omega) h1 (Or.inl rfl) ch).1 rfl
  have vi := val i ip il
  have one := (selfTag (i:=i) ⟨ip,il.trans aw.bound,rfl⟩
    (aboveSmall h (u:=val₂ a i) (by omega))).mp tag1
  have odd : belowOdd b (val₂ a i) := fun x hx y => (o.odd.2 x hx y).trans_le (by omega)
  refine ⟨(selfTag (i:=i) ⟨ip,il.trans zone.bound,vi⟩ odd).mpr
    ((o.above _ (by omega) 1 (.inl rfl)).mpr one),?_⟩
  unfold occurs at occ ⊢
  rw [vi,←List.count_pos_iff,←ord.unchanged _ (.inr (.inl (by omega)))]
  exact List.count_pos_iff.mpr occ


theorem Local28.locate (w : Local28 k r p t l u j b) (v : ℕ → ℕ) (q : ℕ) (le : l < q)
    (head : v (l+1) ≤ u ∧ u < v (l+1)+4)
    (step : ∀ i, l < i → i < q → v (i+1)<v i ∧ v i ≤ v (i+1)+6)
    (inside : ∀ i, l < i → i≤q → 2*t+2 ≤ v i ∧ (v i,2) ∈ b)
    (i : ℕ) (ip : l < i) (iq : i ≤ q) : at₂ b i (v i) := by
  induction i, ip using Nat.le_induction with
  | base =>
    obtain ⟨a,e⟩ := inside (l+1) (by omega) le
    obtain ⟨i,g,h,r⟩ := findVal e
    have low : belowOdd b (val₂ b i) := fun z hz y => (w.odd.2 z hz y).trans_le (by omega)
    have g1 : l < i := lt_of_not_ge (fun k => by have := w.zone.top i g k; omega)
    have g2 : i=l+1 := by
      by_contra n
      have := w.zone.bot (l+1) (by omega) (by omega)
      have := strideFour w.valid (show 0 < l+1 by omega) (show l+1 < i by omega) h low
      omega
    subst i
    exact ⟨g,h,r⟩
  | succ m g ih =>
    obtain ⟨a,e⟩ := inside _ (by omega) iq
    obtain ⟨i,px,lim,r⟩ := findVal e
    obtain ⟨p₀,b₀,z⟩ := ih (by omega)
    have st := step m g iq
    have low : belowOdd b (val₂ b i) := fun z hz y => (w.odd.2 z hz y).trans_le (by omega)
    have g1 : m < i := lt_of_not_ge (fun k => by have := spanGap w.valid px k b₀; omega)
    have g2 : i=m+1 := by
      have := gapTotal w.valid p₀ g1.le lim low
      omega
    subst i
    exact ⟨px,lim,r⟩


theorem mkSingle28 (h : Small k r p t a) (s : smallCase p t a j) (fam : j=9 ∨ j=11)
    (w : Local28 k r p t (cutI p t a) (I p t a) j b)
    (f : Feed28 k r t (nl28 p t j a) (nh28 p t j a) (g28 j) (d28 j) (I p t a) a L)
    (o : Output28 t (nl28 p t j a) (nh28 p t j a) (g28 j) (d28 j) (I p t a) a b L) :
    Single28 k r p t (cutI p t a) (I p t a) j (firstCl a p) b := by
  have nf : nl28 p t j a=p-cutI p t a := by unfold nl28;split_ifs <;> omega
  have mf : nh28 p t j a=0 := by unfold nh28;split_ifs <;> omega
  have gf : g28 j=0 := by unfold g28;split_ifs <;> omega
  have eq := f.endEq
  rw [nf,mf,gf,high28] at eq
  have lp := w.pos
  have r : I p t a=2*t+4+4*(p-(cutI p t a+1)) := by omega
  have fp : at₂ a p (2*t+2) := by rcases fam with rfl|rfl <;> exact s.1
  have cs := (topCluster fp).1
  have cp := cs.2.1
  have cval := cs.2.2.2
  have cut := cutChain28 h (by omega : 6 ≤ j) (by omega) s
  have pair : (j=9 ∧ firstCl a p=cutI p t a+1) ∨
      (j=11 ∧ cutI p t a+1<firstCl a p ∧ firstCl a p ≤ p) := by
    rcases fam with ej|ej
    · exact .inl ⟨ej,by rwa [ite_eq_left (by omega),eq_comm] at cut⟩
    right
    subst j
    have g : at₂ a (firstCl a p-1) (val₂ a (firstCl a p)+6) := s.2.2.1
    have n := (topCluster g).1.2.1
    rw [ite_eq_right (by omega)] at cut
    unfold secondCl at cut
    exact ⟨rfl,by omega,cp⟩
  let v := fun i => 2*t+2+4*(p-i)+(if i<firstCl a p then 2 else 0)
  have data (i) (x : cutI p t a < i) (y : i≤p) :
      (v i,2) ∈ b ∧ (low28 t (p-i)+2,1) ∈ b := by
    obtain ⟨one,base,shift⟩ := o.base (p-i) (by omega)
    refine ⟨?_,one⟩
    by_cases gt : i < firstCl a p
    · have ej : j=11 := by omega
      subst j
      have g : at₂ a (firstCl a p-1) (val₂ a (firstCl a p)+6) := s.2.2.1
      rw [ite_eq_right (by omega)] at cut
      have index : firstCl a (firstCl a p-1) ≤ i := by unfold secondCl at cut;omega
      have elem := (valChain28 h g (by have := fp.2.2;omega) index (by omega)).1
      have e : val₂ a (firstCl a p)+6+4*(firstCl a p-1-i) = low28 t (p-i)+2 := by
        unfold low28
        have := fp.2.2
        omega
      rw [e] at elem
      simp only [v,ite_eq_left gt]
      exact shift.mpr (atMem elem)
    have elem := (valChain28 h fp le_rfl (le_of_not_gt gt) y).1
    simp only [v,ite_eq_right gt,Nat.add_zero]
    exact base.mpr (atMem elem)
  have line (i) (x : cutI p t a < i) (y : i≤p) : at₂ b i (v i) := by
    apply w.locate v p lp _ _ _ i x y
    · unfold v;split <;> omega
    · intro i g y
      unfold v
      split_ifs <;> omega
    intro i g y
    exact ⟨by unfold v;omega,(data i g y).1⟩
  refine ⟨w,pair,r,line,?_,?_⟩
  · intro i x y
    have z : cutI p t a < i := by omega
    rw [(line i z y).2.2]
    simp only [v,ite_eq_right x.not_gt,Nat.add_zero]
    exact (data i z y).2
  intro _
  rw [r]
  have e : 2*t+4+4*(p-(cutI p t a+1))=low28 t (p-(cutI p t a+1))+2 := by
    unfold low28;omega
  rw [e]
  exact (data (cutI p t a+1) (by omega) lp).2

-- The joined row in cases 7, 10 and 12 ends at p+1. Its new top
-- at l+1 is the first hole, while the first singleton is at s.
theorem Joined28.ends (w : Joined28 k r p t l u j s b) :
    at₂ b p (2*t+6) ∧ at₂ b (p+1) (2*t+2) ∧ val₂ b (l+1)=u := by
  have lp := w.loc.pos
  have eq := w.size
  have f := w.line p lp (by omega)
  have g := w.line (p+1) (by omega) le_rfl
  have y := (w.line (l+1) (by omega) (by omega)).2.2
  exact ⟨⟨f.1,f.2.1,by have := f.2.2; omega⟩,⟨g.1,g.2.1,by have := g.2.2; omega⟩,by omega⟩

theorem Joined28.lineChain (w : Joined28 k r p t l u j s b) (lo : l < i) (hi : i ≤ p+1) :
    chain b (p+1) i := by
  have f := w.ends.2.1
  exact ⟨by omega,hi,f.2.1,by rw [f.2.2]; exact (w.line i lo hi).2.2⟩

theorem Joined28.across (w : Joined28 k r p t l u j s b) (le : i ≤ p) :
    chain b (p+1) i ↔ chain b p i := by
  have f := w.ends.1.2.2
  have g := w.ends.2.1.2.2
  have q := w.ends.2.1.2.1
  unfold chain chainAt
  omega

theorem Joined28.beforeCut (w : Joined28 k r p t l u j s b)
    (le : i ≤ l) (c : chain b (p+1) i) : tag b i=3 ∧ occurs b i := by
  apply w.loc.top i c.1 le
  have x := w.size
  have y := w.ends.2.1.2.2
  have z := c.2.2.2
  have lp := w.loc.pos
  omega

theorem Joined28.leastSingle (w : Joined28 k r p t l u j s b) :
    IsLeast {i | onceIn b (p+1) i} s := by
  have lp := w.loc.pos
  have fs := w.family
  refine ⟨⟨w.lineChain (by omega) (by omega),w.once⟩,?_⟩
  intro i m
  obtain ⟨ci,one⟩ := (show onceIn b (p+1) i from m)
  unfold singleAt at one
  by_contra! lt
  by_cases le : i ≤ l
  · have tg := (w.beforeCut le ci).1
    have f : at₂ b i (val₂ b i) := ⟨ci.1,ci.2.1.trans ci.2.2.1,rfl⟩
    have y := w.loc.zone.top i ci.1 le
    have z := w.loc.wide
    have odd : belowOdd b (val₂ b i) := fun x hx h => (w.loc.odd.2 x hx h).trans_le (by omega)
    have double := countOther w.loc.valid (atMem f) 1 (by decide) ((selfTag f odd).mp tg)
    omega
  have := w.more i (by omega) lt
  omega

theorem Joined28.leastHole (w : Joined28 k r p t l u j s b) :
    IsLeast {i | hole b p i} (l+1) := by
  have lp := w.loc.pos
  refine ⟨⟨(w.across (by omega)).mp (w.lineChain (by omega) (by omega)),?_⟩,?_⟩
  · unfold occurs
    rw [w.ends.2.2]
    exact w.loc.gap
  intro i m
  obtain ⟨ci,no⟩ := (show hole b p i from m)
  by_contra! lt
  exact no (w.beforeCut (by omega) ((w.across ci.2.1).mpr ci)).2

-- A type 2 at the bottom would propagate up the row to the hole at l+1.
theorem Joined28.noTwo (w : Joined28 k r p t l u j s b) : tag b (p+1) ≠ 2 := by
  have lp := w.loc.pos
  have odd (y) (le : 2*t+2 ≤ y) : belowOdd b y :=
    fun x hx h => (w.loc.odd.2 x hx h).trans_le le
  suffices aux : ∀ i, l+1 ≤ i → i ≤ p+1 → tag b i ≠ 2 by
    exact aux _ (by omega) le_rfl
  intro i lo
  induction i, lo using Nat.le_induction with
  | base =>
    intro hi two
    have f : at₂ b (l+1) u := ⟨by omega,(w.line _ (by omega) hi).2.1,w.ends.2.2⟩
    have z := w.loc.wide
    exact w.loc.gap (inParts.mpr ⟨1,(typeTwoMark f (odd _ (by omega)) two).1⟩)
  | succ i lo ih =>
    intro hi two
    have f := w.line (i+1) (by omega) hi
    have g := w.line i (by omega) (by omega)
    obtain ⟨m,no⟩ := typeTwoMark f (odd _ (by omega)) two
    have noOdd : (2*t+2+4*(p+1-i)-1,1) ∉ b := by
      intro seen
      have : 2*t+2+4*(p+1-i)-1 < 2*t+2 := w.loc.odd.2 _ seen (by dsimp; omega)
      omega
    rcases notZeroTag g (odd _ (by omega)) noOdd with a|a|a
    · have matchEq := typeOneMatch g (odd _ (by omega)) a
      rw [Nat.add_sub_cancel] at no
      omega
    · exact ih (by omega) a
    · have one := (selfTag g (odd _ (by omega))).mp a
      have := separated w.loc.valid one m (by omega)
      omega

theorem Joined28.equal (par : parameters k r) (w : Joined28 k r p t l u j s b) :
    EqualC k r p t b := by
  obtain ⟨f,g,_⟩ := w.ends
  have z := (prove_claim_8 k r par b w.loc.valid t w.loc.odd).1 _ g |>.resolve_right w.noTwo
  refine ⟨w.loc.valid,w.loc.odd,?_,f.2.1,Or.inr (by have := f.2.2; omega),g.2.2.le,?_,?_,?_⟩
  · intro d m
    rw [w.loc.oddmark.2 d m,d28]
    split <;> omega
  · exact fun _ => ⟨g,s,w.leastSingle.1⟩
  · rintro ⟨i,hi,tg⟩
    rw [uniqueAtIndex w.loc.valid hi g] at tg
    omega
  · exact fun _ absent => (absent (atMem g)).elim

theorem Joined28.singleIndex (w : Joined28 k r p t l u j s b) (sp : s ≤ p) :
    onceIn b p s ∧ singleStart b p = s := by
  have m : onceIn b p s := ⟨(w.across sp).mp w.leastSingle.1.1,w.once⟩
  have f : onceIn b p (singleStart b p) := Nat.sInf_mem (s:={i | onceIn b p i}) ⟨s,m⟩
  exact ⟨m,le_antisymm (Nat.sInf_le (s:={i | onceIn b p i}) m)
    (w.leastSingle.2 ⟨(w.across f.1.2.1).mpr f.1,f.2⟩)⟩

theorem Joined28.classify (w : Joined28 k r p t l u j s b) : equalCase p t b j := by
  obtain ⟨f,g,_⟩ := w.ends
  have lp := w.loc.pos
  have holeP : hole b p (l+1) := w.leastHole.1
  rcases w.family with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,lt,sp⟩
  · exact ⟨f,g,w.leastSingle,l+1,by omega,(w.across lp).mpr holeP.1,holeP.2⟩
  · obtain ⟨m,eq⟩ := w.singleIndex lp
    refine ⟨f,g,⟨_,m⟩,?_⟩
    intro i lt ci
    exact w.beforeCut (by omega) ((w.across ci.2.1).mpr ci)
  · obtain ⟨m,eq⟩ := w.singleIndex sp
    exact ⟨f,g,⟨_,m⟩,l+1,by omega,holeP⟩

-- Any earlier classification would put a singleton above s, or
-- require the absent part u+2 at the first hole.
theorem Joined28.selected (w : Joined28 k r p t l u j s b) :
    sInf {i | equalCase p t b i} = j := by
  let c := sInf {i | equalCase p t b i}
  have cur := w.classify
  have le : c ≤ j := Nat.sInf_le (s:={i | equalCase p t b i}) cur
  have other : equalCase p t b c := Nat.sInf_mem (s:={i | equalCase p t b i}) ⟨j,cur⟩
  suffices aux : ∀ i, i < j → equalCase p t b i → False from
    le_antisymm le (le_of_not_gt fun lt => aux c lt other)
  intro i lt e
  have fam := w.family
  have lp := w.loc.pos
  have pf := w.ends.1.1
  have vp := w.ends.1.2.2
  have vq := w.ends.2.1.2.2
  have h : hole b p (l+1) := w.leastHole.1
  have bound : i ≤ 11 := by omega
  interval_cases i
  · exact e
  · change aboveAt b p (2*t+8) at e
    unfold aboveAt at e
    omega
  · have r : val₂ b (p+1) < 2*t+2 := e.2.2.1
    omega
  · exact h.2 (e.2.2.2 _ h.1)
  · have r : val₂ b (p+1) < 2*t+2 := e.2.2.1
    omega
  · have := e.1.2.2
    omega
  · have := e.1.2.2
    omega
  · have ge : p+1 ≤ s := e.2.2.1.2 w.leastSingle.1
    omega
  · have := e.1.2.2
    omega
  · have := e.1.2.2
    omega
  · have eq := (w.singleIndex (by omega)).2
    exact h.2 (e.2.2.2 _ (by omega) h.1).2
  · have := e.1.2.2
    omega

theorem Joined28.finish (par : parameters k r) (w : Joined28 k r p t l u j s b) :
    EqualC k r p t b ∧ equalCase p t b j ∧ D p t b=u := by
  refine ⟨w.equal par,w.classify,?_⟩
  rw [D,w.selected]
  have lp := w.loc.pos
  have holeIndex : sInf {i | hole b p i} = l+1 := by
    have h := w.leastHole
    exact le_antisymm (Nat.sInf_le h.1) (h.2 (Nat.sInf_mem ⟨_,h.1⟩))
  rcases w.family with ⟨rfl,_⟩|⟨rfl,rfl⟩|⟨rfl,_⟩
  · change val₂ b (sInf {i | hole b p i}) = u
    rw [holeIndex,w.ends.2.2]
  · change val₂ b (singleStart b p) = u
    rw [(w.singleIndex lp).2,w.ends.2.2]
  · change val₂ b (sInf {i | hole b p i}) = u
    rw [holeIndex,w.ends.2.2]

-- In the joined cases, n is the number of old two-marked parts below
-- the new singleton. They come from the first cluster in cases 10 and 12.
theorem joinedBand28 (h : Small k r p t a) (s : smallCase p t a j)
    (fam : j=7 ∨ j=10 ∨ j=12) :
    let n := nl28 p t j a
    let z := p+1-n
    ((j=7 ∧ z=p+1) ∨ (j=10 ∧ z=cutI p t a+1) ∨
      (j=12 ∧ cutI p t a+1 < z ∧ z ≤ p)) ∧
      ∀ i, i < n → (low28 t i,2) ∈ a := by
  have base (f : at₂ a p (2*t+2)) (n : ℕ) (len : n+firstCl a p=p+1) :
      ∀ i, i < n → (low28 t i,2) ∈ a := by
    intro i lt
    have b := (topCluster f).1.1
    have v := (valChain28 h f le_rfl (i:=p-i) (by omega) (by omega)).1
    rw [show p-(p-i)=i by omega] at v
    exact atMem v
  have cut := cutChain28 h (by omega) (by omega) s
  dsimp only
  rcases fam with rfl|rfl|rfl
  · simp [nl28]
  · have f : at₂ a p (2*t+2) := s.1
    have le := (topCluster f).1.2.1
    norm_num at cut
    exact ⟨Or.inr (Or.inl ⟨rfl,by norm_num [nl28]; omega⟩),
      base f _ (by norm_num [nl28]; omega)⟩
  · have f : at₂ a p (2*t+2) := s.1
    have le := (topCluster f).1.2.1
    have above : at₂ a (firstCl a p-1) (val₂ a (firstCl a p)+6) := s.2.2.1
    have upper : secondCl a p ≤ firstCl a p-1 := (topCluster above).1.2.1
    norm_num at cut
    have eq : p+1-nl28 p t 12 a=firstCl a p := by norm_num [nl28]; omega
    exact ⟨Or.inr (Or.inr ⟨rfl,by omega,by omega⟩),base f _ (by norm_num [nl28]; omega)⟩

theorem joinedOutput28 (w : Local28 k r p t l u j b)
    (o : Output28 t n m g d u a b L) (join : g=1) (len : n+m=p-l)
    (size : u=2*t+2+4*(p-l)) (base : ∀ i, i < n → (low28 t i,2) ∈ a)
    (family : (j=7 ∧ p+1-n=p+1) ∨ (j=10 ∧ p+1-n=l+1) ∨
      (j=12 ∧ l+1 < p+1-n ∧ p+1-n ≤ p)) : Joined28 k r p t l u j (p+1-n) b := by
  have lp := w.pos
  have front (i) (lo : l < i) (hi : i < p+1-n) :
      (2*t+2+4*(p+1-i),2) ∈ b ∧ 2 ≤ (parts b).count (2*t+2+4*(p+1-i)) := by
    have z := (o.tail (p+1-n-i-1) (by omega)).2
    have eq : high28 t n g (p+1-n-i-1)+2 = 2*t+2+4*(p+1-i) := by
      unfold high28
      omega
    rwa [eq] at z
  have inside (i) (lo : l < i) (hi : i ≤ p+1) :
      2*t+2 ≤ 2*t+2+4*(p+1-i) ∧ (2*t+2+4*(p+1-i),2) ∈ b := by
    refine ⟨by omega,?_⟩
    rcases lt_trichotomy i (p+1-n) with lt|eq|gt
    · exact (front i lo lt).1
    · rw [show p+1-i=n by omega]
      exact (o.join join).2
    · have bn : p+1-i < n := by omega
      exact (o.base _ bn).2.1.mpr (base _ bn)
  have line := w.locate (fun i => 2*t+2+4*(p+1-i)) (p+1) (by omega)
    (by omega) (by intro i lo hi; omega) inside
  refine ⟨w,family,size,line,?_,?_⟩
  · unfold singleAt
    rw [(line (p+1-n) (by omega) (by omega)).2.2,show p+1-(p+1-n)=n by omega]
    exact (o.join join).1
  · intro i lo hi
    rw [(line i lo (by omega)).2.2]
    exact (front i lo hi).2

theorem mkJoined28 (h : Small k r p t a) (s : smallCase p t a j)
    (fam : j=7 ∨ j=10 ∨ j=12) (w : Local28 k r p t (cutI p t a) (I p t a) j b)
    (f : Feed28 k r t (nl28 p t j a) (nh28 p t j a) (g28 j) (d28 j) (I p t a) a L)
    (o : Output28 t (nl28 p t j a) (nh28 p t j a) (g28 j) (d28 j) (I p t a) a b L) :
    ∃ r', Joined28 k r p t (cutI p t a) (I p t a) j r' b := by
  have len := lengthIn28 h (by omega) (by omega) s
  have join : g28 j=1 := ite_eq_left fam
  obtain ⟨family,base⟩ := joinedBand28 h s fam
  have endEq := f.endEq
  unfold high28 at endEq
  exact ⟨_,joinedOutput28 w o join len (by omega) base family⟩

theorem Local28.flat (par : parameters k r) (w : Local28 k r p t l u j b)
    (fam : j=6 ∨ j=8) (sz : u=2*t+4+4*(p-(l+1)))
    (line : ∀ i, l < i → i≤p → at₂ b i (2*t+4+4*(p-i))) :
    EqualC k r p t b ∧ equalCase p t b j ∧ D p t b=u := by
  have pos := w.pos
  have f : at₂ b p (2*t+4) := by simpa using line p pos le_rfl
  have tag3 := (prove_claim_8 k r par b w.valid t w.odd).2 p f
  have start : val₂ b (l+1)=u := (line _ (by omega) pos).2.2.trans sz.symm
  have m : hole b p (l+1) := by
    refine ⟨⟨by omega,pos,f.2.1,?_⟩,?_⟩
    · rw [start,f.2.2,sz]
    rw [occurs,start]
    exact w.gap
  have no : (2*t+2,2) ∉ b := fun x => noClose w.valid x (by omega) (atMem f)
  have right : val₂ b (p+1) < 2*t+2 := by
    by_cases h : p+1 ≤ n₂ b
    · have gap := rowGap w.valid f.1 (show p < p+1 by omega) h
      rw [f.2.2] at gap
      omega
    rw [valOut (by omega)]
    omega
  have eq : EqualC k r p t b := by
    refine ⟨w.valid,w.odd,?_,f.2.1,.inr (by have := f.2.2;omega),right.le,?_,?_,?_⟩
    · intro d h
      rw [w.oddmark.2 d h,d28]
      split <;> decide
    · rintro ⟨_,g,_⟩
      exact (no (atMem g)).elim
    · rintro ⟨_,g,_⟩
      exact (no (atMem g)).elim
    exact fun _ _ => ⟨f,tag3,_,m⟩
  have ec : equalCase p t b j := by
    rcases fam with rfl|rfl
    · exact ⟨f,tag3,w.oddmark.1,l+1,m⟩
    exact ⟨f,tag3,w.oddmark.1,l+1,m⟩
  refine ⟨eq,ec,?_⟩
  have first : sInf {i | hole b p i} = l+1 := by
    apply le_antisymm (Nat.sInf_le (s:={i | hole b p i}) m)
    have any (i) (h : hole b p i) : l+1 ≤ i := by
      by_contra! bad
      have x := h.1.2.2.2
      have y := f.2.2
      exact h.2 (w.top i h.1.1 (by omega) (by omega)).2
    exact any _ (Nat.sInf_mem (s:={i | hole b p i}) ⟨l+1,m⟩)
  let r := sInf {i | equalCase p t b i}
  have rc : equalCase p t b r := Nat.sInf_mem (s:={i | equalCase p t b i}) ⟨j,ec⟩
  have le : r ≤ j := Nat.sInf_le (s:={i | equalCase p t b i}) ec
  have low : ¬r ≤ 5 := by
    intro sm
    have x := f.2.2
    interval_cases r
    · exact rc
    · have g : aboveAt b p (2*t+8) := rc
      unfold aboveAt at g
      omega
    · have := rc.1.2.2;omega
    · have := rc.1.2.2;omega
    · have := rc.1.2.2;omega
    exact m.2 (rc.2.2 _ m.1)
  have lim : r ≤ 8 := by omega
  change divIdx p t b r=u
  simp only [divIdx,low,show r≠9 by omega,show r≠10 by omega,show r≠11 by omega,
    ite_false,first,start]


theorem mkFlat28 (par : parameters k r) (h : Small k r p t a) (s : smallCase p t a j)
    (fam : j=6 ∨ j=8) (w : Local28 k r p t (cutI p t a) (I p t a) j b)
    (f : Feed28 k r t (nl28 p t j a) (nh28 p t j a) (g28 j) (d28 j) (I p t a) a L)
    (o : Output28 t (nl28 p t j a) (nh28 p t j a) (g28 j) (d28 j) (I p t a) a b L) :
    EqualC k r p t b ∧ equalCase p t b j ∧ D p t b=I p t a := by
  have lp := w.pos
  have sz : I p t a=2*t+4+4*(p-(cutI p t a+1)) := by
    have eq := f.endEq
    rcases fam with rfl|rfl <;> norm_num [high28,nl28,nh28,g28] at eq <;> omega
  apply w.flat par fam sz
  apply w.locate (fun i => 2*t+4+4*(p-i)) p lp
  · omega
  · intro i m n
    omega
  intro i m n
  refine ⟨by omega,?_⟩
  rcases fam with rfl|rfl
  · have a₀ : at₂ a p (2*t+4) := s.1
    have c := cutChain28 h (j:=6) (by decide) (by decide) s
    norm_num at c
    have old := (valChain28 h a₀ (by omega) (i:=i) (by omega) n).1
    have bd : p-i < nl28 p t 6 a := by norm_num [nl28];omega
    have e := (o.base _ bd).2.2
    rw [show low28 t (p-i)+2=2*t+4+4*(p-i) by unfold low28;omega] at e
    exact e.mpr (atMem old)
  have bd : p-i < nh28 p t 8 a := by norm_num [nh28];omega
  have e := (o.tail _ bd).2.1
  rw [show high28 t (nl28 p t 8 a) (g28 8) (p-i)+2=2*t+4+4*(p-i) by
    norm_num [high28,nl28,g28];omega] at e
  exact e


variable {k r p t l u i j s : ℕ} {b : Shape}

theorem Single28.range (w : Single28 k r p t l u j s b) : l < s ∧ s ≤ p := by
  have := w.family
  have := w.loc.pos
  omega

theorem Single28.locBound (w : Single28 k r p t l u j s b) (ip : 0 < i) (il : i ≤ l) :
    u+4+4*(l-i) ≤ val₂ b i := by
  have m := w.loc
  have n := m.zone
  have lim := n.bound
  have pos : 0 < l := ip.trans_le il
  have big := n.top l pos le_rfl
  have uev := m.even
  have wide := m.wide
  have lo : belowOdd b (val₂ b l) := fun z e f => (m.odd.2 z e f).trans_le (by omega)
  have ev := topEven (i:=l) (u:=val₂ b l) ⟨pos,lim,rfl⟩ lo
  have ne : val₂ b l ≠ u+2 := by
    intro eq
    exact m.gap (inParts.mpr ⟨2,eq ▸ valMem pos lim⟩)
  have := gapTotal m.valid ip il lim lo
  omega

theorem Single28.bottom (w : Single28 k r p t l u j s b) (si : s ≤ i) (ip : i ≤ p) :
    at₂ b i (2*t+2+4*(p-i)) := by
  simpa only [ite_eq_right (not_lt.mpr si),Nat.add_zero] using
    w.line i (w.range.1.trans_le si) ip

theorem Single28.last (w : Single28 k r p t l u j s b) : at₂ b p (2*t+2) := by
  simpa using w.bottom w.range.2 le_rfl

theorem Single28.run (w : Single28 k r p t l u j s b) : runStart b p=s := by
  obtain ⟨ls,sp⟩ := w.range
  obtain ⟨_,lim,px⟩ := w.last
  have ps := w.loc.pos
  have size := w.size
  have f : chain b p s :=
    ⟨by omega,sp,lim,by have := (w.bottom le_rfl sp).2.2;omega⟩
  have e : ∀ i, chain b p i → s ≤ i := by
    rintro i ⟨z,ip,_,v⟩
    by_contra! lt
    rcases le_or_gt i l with il|il
    · have := w.locBound z il
      omega
    have g := (w.line i il ip).2.2
    rw [ite_eq_left lt] at g
    omega
  exact le_antisymm (Nat.sInf_le (s:={i | chain b p i}) f)
    (e _ (Nat.sInf_mem (s:={i | chain b p i}) ⟨s,f⟩))

theorem Single28.highTail (w : Single28 k r p t l u j s b)
    (si : s ≤ i) (ip : i ≤ p) : high b i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨ls,sp⟩ := w.range
    have z := w.loc.valid
    have size := w.size
    obtain ⟨pi,lim,val⟩ := w.bottom si ip
    have lo : belowOdd b (val₂ b i) := fun y m e => (w.loc.odd.2 y m e).trans_le (by omega)
    have one := w.plus i si ip
    have free : (start b (i-1)).2 ≠ val₂ b i+2 := by
      intro used
      have pos : 0 < i-1 := by
        by_contra! zero
        rw [Nat.eq_zero_of_le_zero zero,start] at used
        dsimp at used
        omega
      have step := strideFour z pos (show i-1 < i by omega) lim lo
      have front : belowOdd b (val₂ b (i-1)) :=
        fun y m e => (w.loc.odd.2 y m e).trans_le (by omega)
      obtain ⟨a,f⟩ := matchRange pos front
      have eq : val₂ b (i-1)=val₂ b i+4 := by omega
      have tag1 := f (by omega)
      by_cases above : i-1 ≤ l
      · have := w.locBound pos above
        omega
      by_cases tail : s ≤ i-1
      · exact disjointTags (Or.inr tag1) (ih (i-1) (by omega) tail (by omega))
      have g := (w.line (i-1) (by omega) (by omega)).2.2
      rw [ite_eq_left (by omega : i-1 < s)] at g
      omega
    have e : i-1+1=i := Nat.sub_add_cancel pi
    have up : high b (i-1+1) := upTag (by rwa [e]) (by rwa [e]) (by rwa [e])
    rwa [e] at up


theorem Single28.validEq (_par : parameters k r) (w : Single28 k r p t l u j s b) :
    EqualC k r p t b := by
  have z := w.loc
  obtain ⟨pp,lim,px⟩ := w.last
  have right : val₂ b (p+1) ≤ 2*t+2 := by
    by_cases q : p+1 ≤ n₂ b
    · have := rowGap z.valid pp (show p < p+1 by omega) q
      omega
    rw [valOut (by omega : n₂ b < p+1)]
    omega
  refine ⟨z.valid,z.odd,?_,lim,.inr px.ge,right,?_,fun _ => w.last,?_⟩
  · intro d m
    rw [z.oddmark.2 _ m,d28]
    split <;> omega
  · rintro ⟨i,f,t0⟩
    have eq := uniqueAtIndex z.valid f w.last
    subst i
    exact (disjointTags (Or.inl t0) (w.highTail w.range.2 le_rfl)).elim
  exact fun _ no => (no (atMem w.last)).elim

theorem Single28.shiftTop (w : Single28 k r p t l u j s b)
    (il : i ≤ l) (f : shifted b p i) : tag b i=3 ∧ occurs b i := by
  obtain ⟨pi,_,_,g⟩ := f
  have := w.size
  have := w.last.2.2
  have := w.loc.pos
  exact w.loc.top i pi il (by omega)

theorem Single28.hole11 (w : Single28 k r p t l u j s b) (hj : j=11) :
    val₂ b (l+1)=u ∧ l+1 < runStart b p ∧ shifted b p (l+1) ∧
      tag b (l+1)=3 ∧ ¬occurs b (l+1) := by
  have lt : l+1 < s := by have := w.family;omega
  have v := w.line (l+1) (by omega) w.loc.pos
  have eq := v.2.2
  rw [ite_eq_left lt] at eq
  have := w.size
  have val : val₂ b (l+1)=u := by omega
  have lo : belowOdd b u := fun z m e => (w.loc.odd.2 z m e).trans_le (by have := w.loc.wide;omega)
  refine ⟨val,by rw [w.run];omega,⟨by omega,w.loc.pos,w.last.2.1,by have := w.last.2.2;omega⟩,
    (selfTag (i:=l+1) ⟨v.1,v.2.1,val⟩ lo).mpr (w.stem hj),?_⟩
  rw [occurs,val]
  exact w.loc.gap

theorem Single28.caseAt (w : Single28 k r p t l u j s b) : equalCase p t b j := by
  rcases w.family with ⟨rfl,sl⟩|⟨rfl,_,_⟩
  · exact ⟨w.last,fun i pre sh => w.shiftTop (by rw [w.run] at pre;omega) sh⟩
  exact ⟨w.last,l+1,(w.hole11 rfl).2⟩

theorem Single28.selected (w : Single28 k r p t l u j s b) :
    sInf {q | equalCase p t b q}=j := by
  have none : ∀ q, q < j → ¬equalCase p t b q := by
    intro q lt eqc
    have fam := w.family
    have pp := w.last.1
    have val := w.last.2.2
    have lim : q ≤ 10 := by omega
    interval_cases q
    · exact eqc
    · have : p=0 ∨ 2*t+2+6 ≤ val₂ b p := eqc
      omega
    · have : val₂ b p=2*t+2+4 := eqc.1.2.2
      omega
    · have : val₂ b p=2*t+2+4 := eqc.1.2.2
      omega
    · have : val₂ b p=2*t+2+4 := eqc.1.2.2
      omega
    · have : val₂ b p=2*t+2+2 := eqc.1.2.2
      omega
    · have : val₂ b p=2*t+2+2 := eqc.1.2.2
      omega
    · have : val₂ b p=2*t+2+4 := eqc.1.2.2
      omega
    · have : val₂ b p=2*t+2+2 := eqc.1.2.2
      omega
    · obtain ⟨_,lt',sh,_,no⟩ := w.hole11 (by omega)
      exact no (eqc.2 _ lt' sh).2
    · have : val₂ b p=2*t+2+4 := eqc.1.2.2
      omega
  apply le_antisymm (Nat.sInf_le (s:={q | equalCase p t b q}) w.caseAt)
  exact le_of_not_gt fun bad =>
    none _ bad (Nat.sInf_mem (s:={q | equalCase p t b q}) ⟨j,w.caseAt⟩)

theorem Single28.finish (par : parameters k r) (w : Single28 k r p t l u j s b) :
    EqualC k r p t b ∧ equalCase p t b j ∧ D p t b=u := by
  refine ⟨w.validEq par,w.caseAt,?_⟩
  rw [D,w.selected]
  rcases w.family with ⟨rfl,sl⟩|⟨rfl,_,_⟩
  · rw [divIdx,ite_eq_right (by decide),ite_eq_left rfl,w.run]
    have := (w.bottom le_rfl w.range.2).2.2
    have := w.size
    omega
  obtain ⟨val,_,sh,_,no⟩ := w.hole11 rfl
  let T := {i | shifted b p i ∧ ¬occurs b i}
  have e : sInf T=l+1 := by
    apply le_antisymm (Nat.sInf_le (s:=T) ⟨sh,no⟩)
    have hit : shifted b p (sInf T) ∧ ¬occurs b (sInf T) := Nat.sInf_mem (s:=T) ⟨_,sh,no⟩
    exact Nat.lt_of_not_ge fun le => hit.2 (w.shiftTop le hit.1).2
  rw [divIdx,ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),
    ite_eq_left rfl,e]
  exact val


theorem insertedR28 (par : parameters k r) (h : Small k r p t a)
    (lo : 6 ≤ j) (hi : j ≤ 12) (mid : midCase p t a j) :
    ∃ b, insertOdd p t j a b ∧ EqualC k r p t b ∧ equalCase p t b j ∧
         D p t b = I p t a ∧ incSize p t a b := by
  have s : smallCase p t a j := by interval_cases j <;> exact mid.2.2.1
  have f := input28 h lo hi s mid
  obtain ⟨b,cb,o⟩ := f.ready par
  have w := makeLocalR28 h s mid lo hi f (lengthIn28 h lo hi s) cb o
  have out : EqualC k r p t b ∧ equalCase p t b j ∧ D p t b = I p t a := by
    by_cases z : j=6 ∨ j=8
    · exact mkFlat28 par h s z w f o
    by_cases y : j=9 ∨ j=11
    · exact Single28.finish par (mkSingle28 h s y w f o)
    obtain ⟨v,r⟩ := mkJoined28 h s (by omega) w f o
    exact Joined28.finish par r
  exact ⟨b,o.ex,out.1,out.2.1,out.2.2,massIn28 h lo hi s o.ex⟩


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

open Audit.A8199 Finset
open scoped Classical

variable {k r p t i j n m g d u x y v : ℕ} {a b : Shape} {L : List ℕ}

structure Out31 (k r t n m g d u : ℕ) (b : Shape) (L : List ℕ) : Prop where
  valid : C k r b
  odd : lastOdd b t
  mark : (2*t+1,d) ∈ b
  size : 0 < n+m
  bit : g ≤ 1
  kind : (d=1 ∧ (g=0 → m=0)) ∨ (d=2 ∧ n=0 ∧ g=0)
  endEq : u+2=high28 t n g m
  gap : u+2 ∉ parts b
  base : ∀ i, i < n → low28 t i+2 ∈ parts b
  join : g=1 → (parts b).count (low28 t n)=1 ∧ (low28 t n,2) ∈ b
  tail : ∀ i, i < m → (high28 t n g i+2,2) ∈ b ∧
    2 ≤ (parts b).count (high28 t n g i+2)
  nodup : L.Nodup
  mem : ∀ x, x ∈ L ↔ (∃ i, i < n ∧ x=low28 t i) ∨ (∃ i, i < m ∧ x=high28 t n g i)




theorem Out31.bounds (h : Out31 k r t n m g d u b L) : 2*t+4 ≤ u ∧ u%2=0 := by
  have z := h.endEq
  have := h.size
  unfold high28 at z
  omega

theorem Out31.small (h : Out31 k r t n m g d u b L) (p : i < n) : low28 t i ∈ L :=
  (h.mem _).mpr (Or.inl ⟨i,p,rfl⟩)

theorem Out31.big (h : Out31 k r t n m g d u b L) (p : i < m) : high28 t n g i ∈ L :=
  (h.mem _).mpr (Or.inr ⟨i,p,rfl⟩)

theorem Out31.src (h : Out31 k r t n m g d u b L) (p : x ∈ L) :
    x%2=0 ∧ 2*t+2 ≤ x ∧ x+2 ≤ u ∧ x+2 ∈ parts b := by
  have z := h.endEq
  unfold high28 at z
  rcases (h.mem _).mp p with ⟨i,q,rfl⟩|⟨i,q,rfl⟩
  · exact ⟨by unfold low28;omega,by unfold low28;omega,by unfold low28;omega,h.base _ q⟩
  exact ⟨by unfold high28;omega,by unfold high28;omega,by unfold high28;omega,
    inParts.mpr ⟨2,(h.tail _ q).1⟩⟩

theorem Out31.sep (h : Out31 k r t n m g d u b L) (xL : x ∈ L) : x+2 ∉ L := by
  intro y
  rcases (h.mem _).mp xL with ⟨i,p,e⟩|⟨i,p,e⟩ <;>
    rcases (h.mem _).mp y with ⟨j,q,f⟩|⟨j,q,f⟩ <;>
      simp only [low28,high28] at e f <;> omega

theorem Out31.seam (h : Out31 k r t n m g d u b L) (g1 : g=1) :
    low28 t n ∉ L ∧ ∀ x ∈ L, x+2 ≠ low28 t n := by
  constructor
  · intro y
    rcases (h.mem _).mp y with ⟨i,p,e⟩|⟨i,p,e⟩ <;>
      simp only [low28,high28] at e ⊢ <;> omega
  intro x y
  rcases (h.mem _).mp y with ⟨i,p,e⟩|⟨i,p,e⟩ <;>
    simp only [low28,high28] at e ⊢ <;> omega

theorem Out31.prior (h : Out31 k r t n m g d u b L) (p : x ∈ L)
    (stop : x ∉ L.map (·+4)) (different : x ≠ 2*t+2) :
    g=1 ∧ x=high28 t n g 0 ∧ 0 < m := by
  have bit := h.bit
  rcases (h.mem _).mp p with ⟨i,q,rfl⟩|⟨i,q,rfl⟩
  · exfalso
    apply stop
    exact List.mem_map.mpr ⟨low28 t (i-1),h.small (by omega),
      by unfold low28 at different ⊢;omega⟩
  have first : i=0 := by
    by_contra bad
    apply stop
    exact List.mem_map.mpr ⟨high28 t n g (i-1),h.big (by omega),by unfold high28;omega⟩
  have one : g=1 := by
    have := h.kind
    unfold high28 at different
    omega
  exact ⟨one,by rw [first],by omega⟩

theorem Out31.margin (h : Out31 k r t n m g d u b L)
    (one : g=1) (eq : x=high28 t n g 0) (pos : 0 < m) :
    width24 x (parts b)+1 < if x ≤ 2 then r else k := by
  have ev : x%2=0 ∧ 2*t+4 ≤ x := by unfold high28 at eq;omega
  rw [ite_eq_right (by omega)]
  have ct := (h.tail 0 pos).2
  rw [←eq] at ct
  obtain ⟨j,ne,jm⟩ : ∃ j, j ≠ 2 ∧ (x+2,j) ∈ b := by
    by_contra! bad
    have only (j : ℕ) (m : (x+2,j) ∈ b) : j=2 :=
      Classical.byContradiction fun ne => bad j ne m
    have := oneCopy h.valid.ordered only
    omega
  apply margin24 h.valid (d:=j) (h.valid.bounds _ jm).2.1 (h.valid.bounds _ jm).2.2.1
  intro blocked
  obtain ⟨y,ym,⟨ye,gy⟩⟩ := forbMem24.mp blocked
  have yev : y%2=0 := by
    by_contra f
    have : y < 2*t+2 := h.odd.2 _ ym (by change y%2=1;omega)
    omega
  by_cases top : y=x
  · have := separated h.valid jm ym (by omega)
    omega
  have bot : y=low28 t n := by unfold high28 at eq;unfold low28;omega
  obtain ⟨single,two⟩ := h.join one
  have := countOther h.valid two _ ne (bot ▸ ym)
  omega


structure Down31 (k r t n m g d u : ℕ) (a b : Shape) (L : List ℕ) : Prop where
  source : Out31 k r t n m g d u b L
  valid : C k r a
  odd : belowOdd a (2*t+1)
  ex : exchange a b L ((2*t+1)::L.map (·+2))

theorem Out31.marked (par : parameters k r) (h : Out31 k r t n m g d u b L) :
    ∃ a, Down31 k r t n m g d u a b L := by
  let R := (2*t+1)::L.map (·+2)
  have nd : R.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,h.nodup.map (fun i j e => Nat.add_right_cancel e)⟩
    intro m
    obtain ⟨x,xm,eq⟩ := List.mem_map.mp m
    have := (h.src xm).2.1
    omega
  have sub : R ⊆ parts b := by
    intro z m
    rcases List.mem_cons.mp m with rfl|inL
    · exact h.odd.1
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp inL
    exact (h.src xm).2.2.2
  obtain ⟨P,hp,sm⟩ := List.subperm_of_subset nd sub
  obtain ⟨M,em'⟩ := sm.exists_perm_append
  have em := em'.trans (hp.append_right M)
  have fit := (fits24 par h.valid).perm em
  have newPos (z : ℕ) (hz : z ∈ L ++ M) : 0 < z := by
    rcases List.mem_append.mp hz with e|e
    · have := (h.src e).2.1
      omega
    exact fit.pos _ (List.mem_append_right _ e)
  have newOdd (z : ℕ) (zo : z%2=1) : (L++M).count z ≤ 1 := by
    have v := fit.odd z zo
    have f : L.count z=0 := List.count_eq_zero_of_not_mem (by intro m;have := (h.src m).1;omega)
    rw [List.count_append] at v ⊢
    omega
  have even (z : ℕ) (zo : z%2=0) : width24 z (L++M) < if z ≤ 2 then r else k := by
    have f := fit.cap z
    have w := widthShift24 (fun _ m => (h.src m).1) zo
    rw [widthSplit24] at f ⊢
    have cmp : width24 z (L.map (·+2)) ≤ width24 z R := by
      rw [show R=(2*t+1)::L.map (·+2) from rfl,widthCons24]
      omega
    by_cases hit : z ∈ L
    · have ct := List.count_eq_one_of_mem h.nodup hit
      by_cases seen : z ∈ L.map (·+4)
      · have := List.count_pos_iff.mpr seen
        omega
      by_cases same : z=2*t+2
      · have nz : near24 z (2*t+1) := by unfold near24;omega
        unfold R at f
        rw [widthCons24,ite_eq_left nz] at f
        omega
      obtain ⟨one,eq,pos⟩ := h.prior hit seen same
      have om := h.margin one eq pos
      have ge : width24 z (parts b) = width24 z (R++M) := (em.filter _).length_eq
      rw [ge,widthSplit24] at om
      omega
    have missing := List.count_eq_zero_of_not_mem hit
    omega
  have cap (z : ℕ) : width24 z (L++M) < if z ≤ 2 then r else k := by
    rcases Nat.mod_two_eq_zero_or_one z with ze|zo
    · exact even z ze
    have v := even (z+1) (by omega)
    have q := oddWidth24 (L:=L++M) zo
    split_ifs at v ⊢ <;> omega
  obtain ⟨a,ca,e⟩ := mark24 par (L:=L++M) ⟨newPos,newOdd,cap⟩
  refine ⟨a,h,ca,?_,M,e,em⟩
  rintro ⟨x,d⟩ xm xo
  change x%2=1 at xo
  change x < 2*t+1
  rcases List.mem_append.mp (e.mem_iff.mp (inParts.mpr ⟨d,xm⟩)) with xL|xM
  · have := (h.src xL).1
    omega
  obtain ⟨i,mi⟩ := inParts.mp (em.mem_iff.mpr (List.mem_append_right R xM))
  have mx : x < 2*t+2 := h.odd.2 _ mi xo
  have cnt := fit.odd x xo
  have pos := List.count_pos_iff.mpr xM
  rw [List.count_append] at cnt
  by_contra! eq
  have e : x ∈ R := List.mem_cons.mpr (Or.inl (by omega))
  have := List.count_pos_iff.mpr e
  omega


theorem Down31.delta (z : Down31 k r t n m g d u a b L) (x : ℕ) :
    (parts b).count x + L.count x = (parts a).count x + (L.map (·+2)).count x +
      (if 2*t+1=x then 1 else 0) := by
  obtain ⟨R,e,f⟩ := z.ex
  rw [e.count_eq x,f.count_eq x,List.count_append,List.count_append,List.count_cons]
  simp only [beq_iff_eq]
  omega

theorem Down31.down (z : Down31 k r t n m g d u a b L) (y : x ∈ L) :
    (parts a).count x=(parts b).count x+1 ∧ (parts b).count (x+2)=(parts a).count (x+2)+1 := by
  have h := z.source
  have g := h.sep y
  have v := (h.src y).2.1
  have nd : (L.map (·+2)).Nodup := h.nodup.map (fun i j e => Nat.add_right_cancel e)
  have e := z.delta x
  have f := z.delta (x+2)
  rw [List.count_eq_one_of_mem h.nodup y,
    countShift24 _ _ _ (fun w p e => h.sep p (by rwa [e])),ite_eq_right (by omega)] at e
  rw [List.count_eq_one_of_mem nd (List.mem_map_of_mem (f:=fun v => v+2) y),
    List.count_eq_zero_of_not_mem g,ite_eq_right (by omega)] at f
  omega


theorem Down31.unchanged (z : Down31 k r t n m g d u a b L) (x : ℕ)
    (p : x ≤ 2*t ∨ u < x ∨ x%2=1 ∧ x ≠ 2*t+1) :
    (parts a).count x = (parts b).count x := by
  have g := z.source.bounds
  have e := z.delta x
  have no : x ∉ L := by intro m;have := z.source.src m;omega
  have miss : (L.map (·+2)).count x = 0 :=
    countShift24 _ _ _ (fun y m => by have := z.source.src m;omega)
  rw [List.count_eq_zero_of_not_mem no,miss,ite_eq_right (by omega)] at e
  omega

theorem Down31.low (z : Down31 k r t n m g d u a b L) (x : ℕ) (p : x ≤ 2*t)
    (j : ℕ) (d : j=1 ∨ j=2) : (x,j) ∈ b ↔ (x,j) ∈ a := by
  have y := sameRow24 z.valid z.source.valid (u:=x)
    (fun u le => z.unchanged u (Or.inl (le.trans p)))
  rcases d with rfl|rfl
  · exact y.1
  exact y.2


theorem Down31.gap (z : Down31 k r t n m g d u a b L) : u+2 ∉ parts a := by
  have e := z.unchanged (u+2) (Or.inr (Or.inl (by omega)))
  rw [List.count_eq_zero_of_not_mem z.source.gap] at e
  exact fun h => (List.count_pos_iff.mpr h).ne e.symm

theorem Down31.oddCount (z : Down31 k r t n m g d u a b L) :
    (parts b).count (2*t+1) ≤ 1 := by
  have a0 : 2*t+1 ∉ parts a := by
    intro ex
    obtain ⟨j,m⟩ := inParts.mp ex
    have : 2*t+1 < 2*t+1 := z.odd _ m (by dsimp;omega)
    omega
  have f := z.delta (2*t+1)
  rw [List.count_eq_zero_of_not_mem a0,ite_eq_left rfl,
    countShift24 _ _ _ (fun x m => by have := (z.source.src m).2.1;omega)] at f
  omega

theorem Down31.kind (z : Down31 k r t n m g d u a b L) :
    (d=1 ∧ (g=0 → m=0) ∧ (2*t,1) ∉ a) ∨
    (d=2 ∧ n=0 ∧ g=0 ∧ (2*t,1) ∈ a ∧ (2*t,2) ∉ a) := by
  have h := z.source
  have mark := h.mark
  have no : (2*t,d) ∉ b := by
    intro m
    have := separated h.valid mark m (by omega)
    omega
  rcases h.kind with ⟨rfl,g0⟩|⟨rfl,rfl,rfl⟩
  · exact Or.inl ⟨rfl,g0,fun m => no ((z.low _ le_rfl _ (Or.inl rfl)).mpr m)⟩
  refine Or.inr ⟨rfl,rfl,rfl,?_,fun m => no ((z.low _ le_rfl _ (Or.inr rfl)).mpr m)⟩
  obtain ⟨y,ym,le,lt⟩ := h.valid.least _ mark 1 (by decide) (by change 1 < 2;omega)
  dsimp at le lt
  have ne : y ≠ 2*t+1 := by
    intro eq
    have ct := twoMarks24 (eq ▸ ym : (2*t+1,1) ∈ b) mark
    have := z.oddCount
    omega
  exact (z.low _ le_rfl _ (Or.inl rfl)).mp ((show y=2*t by omega) ▸ ym)

theorem Down31.noBlock (z : Down31 k r t n m g d u a b L)
    (d1 : d=1) (ge : 2*t+2 ≤ x) (ev : x%2=0) :
    blockLow24 b x 2 ↔ (x-2,2) ∈ b := by
  constructor
  · rintro ⟨y,lt,⟨_,gy⟩,m⟩
    have evy : y%2=0 := by
      by_contra bad
      have : y < 2*t+2 := z.source.odd.2 _ m (by change y%2=1;omega)
      have one : (2*t+1,1) ∈ b := d1 ▸ z.source.mark
      have ct := twoMarks24 one ((show y=2*t+1 by omega) ▸ m)
      have := z.oddCount
      omega
    exact (show y=x-2 by omega) ▸ m
  exact fun m => ⟨x-2,by omega,⟨by omega,by omega⟩,m⟩

theorem Down31.pre (z : Down31 k r t n m g d u a b L) (p : i ≤ n) (d1 : d=1) :
    (low28 t i-2,1) ∉ a ∧ (low28 t i,1) ∉ b ∧
    ((low28 t i-2,2) ∈ b ↔ (low28 t i-2,2) ∈ a) := by
  have h := z.source
  induction i with
  | zero =>
    rw [show low28 t 0-2=2*t by unfold low28;omega]
    refine ⟨?_,?_,z.low _ le_rfl _ (Or.inr rfl)⟩
    · rcases z.kind with ⟨_,_,no⟩|⟨two,_⟩
      · exact no
      omega
    intro m
    have := separated h.valid m (d1 ▸ h.mark : (2*t+1,1) ∈ b) (by unfold low28;omega)
    unfold low28 at *
    omega
  | succ i ih =>
    obtain ⟨pre,no,prev⟩ := ih (by omega)
    have ge : 2*t+2 ≤ low28 t i := by unfold low28;omega
    have ev : low28 t i%2=0 := by unfold low28;omega
    have la : belowOdd a (low28 t i-1) := fun y m q => (z.odd y m q).trans_le (by omega)
    have lb : belowOdd b (low28 t i+2-1) := fun y m q => (h.odd.2 y m q).trans_le (by omega)
    have lc : belowOdd a (low28 t i+2-1) := fun y m q => (z.odd y m q).trans_le (by omega)
    obtain ⟨x,y⟩ := z.down (h.small p)
    have first : (low28 t i,1) ∈ a := by
      rw [oneRule24 z.valid,shortRule24 la ev (by omega)]
      exact ⟨by omega,pre⟩
    have gone : (low28 t i+2,1) ∉ a := by
      intro m
      have := separated z.valid m first (by omega)
      omega
    have next : (low28 t i+2,1) ∈ b := by
      rw [oneRule24 h.valid,shortRule24 lb (by omega) (by omega),Nat.add_sub_cancel]
      exact ⟨by omega,no⟩
    have r : (low28 t i,2) ∈ b ↔ (low28 t i,2) ∈ a := by
      rw [twoRule24 h.valid,twoRule24 z.valid,z.noBlock d1 ge ev,
        shortRule24 la ev (by omega),prev]
      simp only [no,first,false_implies,true_implies,and_true]
      grind only
    rw [show low28 t (i+1)-2=low28 t i+2 by unfold low28;omega]
    refine ⟨gone,?_,?_⟩
    · intro m
      have := separated h.valid m next (by unfold low28;omega)
      unfold low28 at *
      omega
    rw [twoRule24 h.valid,twoRule24 z.valid,shortRule24 lb (by omega) (by omega),
      shortRule24 lc (by omega) (by omega),Nat.add_sub_cancel,r]
    simp only [gone,next,false_implies,true_implies,and_true]
    grind only

theorem Down31.base (z : Down31 k r t n m g d u a b L) (p : i < n) :
    (low28 t i,1) ∈ a := by
  have ge : 2*t+2 ≤ low28 t i := by unfold low28;omega
  have la : belowOdd a (low28 t i-1) := fun y m q => (z.odd y m q).trans_le (by omega)
  have d1 : d=1 := by have := z.source.kind;omega
  rw [oneRule24 z.valid,shortRule24 la (by unfold low28;omega) (by omega)]
  exact ⟨by have := (z.down (z.source.small p)).1;omega,(z.pre p.le d1).1⟩

theorem Down31.join (z : Down31 k r t n m g d u a b L) (one : g=1) :
    (parts a).count (low28 t n)=1 ∧ (low28 t n,1) ∈ a ∧ (low28 t n-2,2) ∉ a := by
  have h := z.source
  have ge : 2*t+2 ≤ low28 t n := by unfold low28;omega
  have la : belowOdd a (low28 t n-1) := fun y m q => (z.odd y m q).trans_le (by omega)
  obtain ⟨ct,two⟩ := h.join one
  obtain ⟨out,miss⟩ := h.seam one
  have e := z.delta (low28 t n)
  rw [ct,List.count_eq_zero_of_not_mem out,countShift24 _ _ _ miss,
    ite_eq_right (by omega)] at e
  obtain ⟨no,_,prev⟩ := z.pre le_rfl (by have := h.kind;omega)
  refine ⟨by omega,?_,?_⟩
  · rw [oneRule24 z.valid,shortRule24 la (by unfold low28;omega) (by omega)]
    exact ⟨by omega,no⟩
  intro bad
  have := separated h.valid two (prev.mpr bad) (by omega)
  have ev : low28 t n%2=0 := by unfold low28;omega
  omega


theorem Down31.tail (z : Down31 k r t n m g d u a b L) (p : i < m) :
    (high28 t n g i,2) ∈ a ∧ (high28 t n g i+2,1) ∈ a := by
  have h := z.source
  have prev : (high28 t n g i-2,1) ∈ a ∧ (high28 t n g i-2,2) ∉ a := by
    induction i with
    | zero =>
      by_cases one : g=1
      · rw [show high28 t n g 0-2=low28 t n by unfold high28 low28;omega]
        obtain ⟨ct,mark,_⟩ := z.join one
        exact ⟨mark,fun m => by have := twoMarks24 mark m;omega⟩
      have bit := h.bit
      rcases z.kind with ⟨_,nil,_⟩|⟨_,zero,ge,m1,m2⟩
      · have := nil (by omega)
        omega
      rw [show high28 t n g 0-2=2*t by unfold high28;omega]
      exact ⟨m1,m2⟩
    | succ i ih =>
      have ip : i < m := by omega
      obtain ⟨prev,no2⟩ := ih ip
      have big : 2*t+2 ≤ high28 t n g i := by unfold high28;omega
      have ev : high28 t n g i%2=0 := by unfold high28;omega
      have small : belowOdd a (high28 t n g i-1) := fun y m q => (z.odd y m q).trans_le (by omega)
      have large : belowOdd a (high28 t n g i+2-1) := fun y m q => (z.odd y m q).trans_le (by omega)
      obtain ⟨x,y⟩ := z.down (h.big ip)
      have cnt := (h.tail _ ip).2
      have no : (high28 t n g i,1) ∉ a := by
        intro m
        have := separated z.valid m prev (by omega)
        omega
      have two : (high28 t n g i,2) ∈ a := by
        rw [twoRule24 z.valid,shortRule24 small ev (by omega)]
        exact ⟨by omega,no2,fun m => (no m).elim⟩
      rw [show high28 t n g (i+1)-2=high28 t n g i+2 by unfold high28;omega]
      constructor
      · rw [oneRule24 z.valid,shortRule24 large (by omega) (by omega),Nat.add_sub_cancel]
        exact ⟨by omega,no⟩
      intro m
      have := separated z.valid m two (by omega)
      omega
  have big : 2*t+2 ≤ high28 t n g i := by unfold high28;omega
  have ev : high28 t n g i%2=0 := by unfold high28;omega
  have small : belowOdd a (high28 t n g i-1) := fun y m q => (z.odd y m q).trans_le (by omega)
  have large : belowOdd a (high28 t n g i+2-1) := fun y m q => (z.odd y m q).trans_le (by omega)
  obtain ⟨x,y⟩ := z.down (h.big p)
  have cnt := (h.tail _ p).2
  have no : (high28 t n g i,1) ∉ a := by
    intro m
    have := separated z.valid m prev.1 (by omega)
    omega
  constructor
  · rw [twoRule24 z.valid,shortRule24 small ev (by omega)]
    exact ⟨by omega,prev.2,fun m => (no m).elim⟩
  rw [oneRule24 z.valid,shortRule24 large (by omega) (by omega),Nat.add_sub_cancel]
  exact ⟨by omega,no⟩

theorem Out31.ready (par : parameters k r) (h : Out31 k r t n m g d u b L) :
    ∃ a, Feed28 k r t n m g d u a L ∧ Output28 t n m g d u a b L := by
  obtain ⟨a,z⟩ := h.marked par
  have feed : Feed28 k r t n m g d u a L :=
    ⟨z.valid,z.odd,h.size,h.bit,z.kind,h.endEq,z.gap,fun _ p => z.base p,z.join,
      fun _ p => z.tail p,h.nodup,h.mem⟩
  have f : Moved28 k r t n m g d u a b L := ⟨feed,h.valid,z.ex⟩
  exact ⟨a,feed,z.ex,h.odd,f.head,h.gap,f.high,f.low,
    fun _ p => f.pair p (f.pre p.le),f.join,fun _ p => f.tail p,f.edge⟩

theorem intervalStepR25 {P : ℕ → Prop} (h : intervalAll i j P) (last : P (j+1)) :
    intervalAll i (j+1) P := by
  intro q z le
  rcases le.eq_or_lt with eq|lt
  · rwa [eq]
  exact h q z (by omega)

theorem singleR25 (h : Upper24 k r t p a) (pos : 0 < i) (le : i ≤ p)
    (fresh : 0 < i-1 → tag a (i-1)=1 → val₂ a (i-1)=val₂ a i+4 → tag a i=1 → False) :
    ∃ d, blockKind false a i i d := by
  have ci : chainAt a i i := ⟨pos,le_rfl,le.trans h.bound,by simp⟩
  have ge := h.above _ pos le
  have lo : belowOdd a (val₂ a i) := h.lo (by omega)
  have all {P : ℕ → Prop} (q : P i) : intervalAll i i P := by
    intro j l u
    rwa [le_antisymm u l]
  rcases h.tagsLay pos le with z|z|z
  · have gap : val₂ a i+2 ∉ parts a := by
      intro seen
      obtain ⟨d,m⟩ := inParts.mp seen
      have up := forcedMark h.valid (h.lo (u:=val₂ a i+1) (by omega)) (h.ev pos le) m
        (by decide : 0 < 1) (h.valid.bounds _ m).2.1 (h.base pos le z).2.1
      have prev : (start a (i-1)).2 = val₂ a i+2 := by
        by_contra free
        have succ : i-1+1=i := by omega
        have g : high a (i-1+1) := upTag (by rwa [succ]) (by rwa [succ]) (by rwa [succ])
        rw [succ] at g
        exact disjointTags (Or.inr z) g
      have pi : 0 < i-1 := by
        by_contra bad
        rw [show i-1=0 by omega,start] at prev
        dsimp at prev
        omega
      have dist := h.gap pi (show i-1 < i by omega) le
      have bound := matchRange pi (h.lo (u:=val₂ a (i-1)) (by omega))
      exact fresh pi (bound.2 (by omega)) (by omega) z
    exact ⟨5,ci,all (Or.inl z),by simp [List.count_eq_zero_of_not_mem gap]⟩
  · by_cases big : 2 ≤ (parts a).count (val₂ a i+2)
    · exact ⟨4,ci,all ⟨z,big⟩⟩
    exact ⟨5,ci,all (Or.inr z),by omega⟩
  by_cases m : occurs a i
  · exact ⟨1,ci,all ⟨z,m⟩⟩
  by_cases y : (val₂ a i-4,1) ∈ a
  · exact ⟨3,ci,all z,m,y⟩
  exact ⟨2,ci,all z,m,y⟩

-- An index matched two steps below itself can be forced to continue the previous block.
theorem Upper24.layoutR25 (h : Upper24 k r t p a) : ∃ B, layout false a p B := by
  let fresh := fun x : ℕ =>
    0 < x → tag a x=1 → val₂ a x=val₂ a (x+1)+4 → tag a (x+1)=1 → False
  have aux (n x) (b : p ≤ x+n) (ok : fresh x) :
      ∃ B : Blocks, ∀ m, x < m → m ≤ p →
        ∃ i j d, B m=(i,j,d) ∧ x < i ∧ i ≤ m ∧ m ≤ j ∧ j ≤ p ∧ blockKind false a i j d ∧
          (intervalAll i j fun r => B r = (i,j,d)) ∧
          ∀ u v, u ≤ p → blockKind false a i u v → u ≤ j := by
    induction n generalizing x with
    | zero => exact ⟨fun _ => (0,0,0),fun m z l => by omega⟩
    | succ n ih =>
      by_cases endp : p ≤ x
      · exact ⟨fun _ => (0,0,0),fun m z l => by omega⟩
      let P := fun j => ∃ d, blockKind false a (x+1) j d
      let j := Nat.findGreatest P p
      have first : P (x+1) := singleR25 h (by omega) (by omega) (by simpa [fresh] using ok)
      have hj : x+1 ≤ j := Nat.le_findGreatest (by omega) first
      have jp : j ≤ p := Nat.findGreatest_le _
      obtain ⟨d,blk⟩ := show P j from Nat.findGreatest_spec (by omega) first
      have best (u v) (up : u ≤ p) (f : blockKind false a (x+1) u v) : u ≤ j :=
        Nat.le_findGreatest up (show P u from ⟨v,f⟩)
      by_cases last : j=p
      · exact ⟨fun _ => (x+1,j,d),fun m z l =>
          ⟨x+1,j,d,rfl,by omega,z,by omega,jp,blk,fun _ _ _ => rfl,best⟩⟩
      have next : fresh j := by
        intro pos one val two
        have dc : d=5 := by
          have info := blk.2
          simp only [Bool.false_eq_true,ite_false] at info
          split at info
          · have := (info j hj le_rfl).1
            omega
          · have := info.1 j hj le_rfl
            omega
          · have := info.1 j hj le_rfl
            omega
          · have := (info j hj le_rfl).1
            omega
          · rfl
          contradiction
        subst d
        have old : intervalAll (x+1) j (fun h => tag a h=1 ∨ tag a h=2) ∧
            (parts a).count (val₂ a (x+1)+2) ≤ 1 := blk.2
        have ch : chainAt a (x+1) (j+1) := by
          have rel := blk.1.2.2.2
          have := h.bound
          exact ⟨by omega,by omega,by omega,by omega⟩
        have absurd := best (j+1) 5 (by omega)
          ⟨ch,intervalStepR25 old.1 (Or.inl two),old.2⟩
        omega
      obtain ⟨B,hb⟩ := ih j (by omega) next
      refine ⟨fun m => if m ≤ j then (x+1,j,d) else B m,?_⟩
      intro m z l
      by_cases up : m ≤ j
      · exact ⟨x+1,j,d,ite_eq_left up,by omega,z,up,jp,blk,fun _ _ le => ite_eq_left le,best⟩
      obtain ⟨u,v,g,eq,ju,um,mv,vp,f,all,maxi⟩ := hb m (by omega) l
      refine ⟨u,v,g,(ite_eq_right up).trans eq,by omega,um,mv,vp,f,?_,maxi⟩
      intro i lo hi
      exact (ite_eq_right (show ¬i ≤ j by omega)).trans (all i lo hi)
  obtain ⟨B,hb⟩ := aux p 0 (by omega) (fun hz => by omega)
  refine ⟨B,?_⟩
  intro m z l
  obtain ⟨i,j,d,eq,_,im,mj,jp,f,all,best⟩ := hb m z l
  exact ⟨i,j,d,eq,im,mj,jp,f,all,best⟩




theorem cutIs31 (h : EqualC k r p t b) (f : at₂ b i x) (big : 2*t+2 ≤ x)
    (eq : D p t b=x) : cutD p t b+1=i := by
  obtain ⟨pi,ni,ix⟩ := f
  have e : height b x=i-1 := by
    apply heightExact24 (by omega)
    · intro j m n
      have := strideFour h.valid m (show j < i by omega) ni (eqBelow h (by omega))
      omega
    intro j m n
    have := spanGap h.valid pi (show i ≤ j by omega) n
    omega
  rw [cutD,eq,e,Nat.sub_add_cancel pi]

theorem stepMarks31 (h : EqualC k r p t b) (f : at₂ b i x) (big : 2*t+2 ≤ x)
    (m : 0 < q) (le : q ≤ i) (line : val₂ b q=x+4*(i-q))
    (jq : q ≤ j) (ji : j ≤ i) : at₂ b j (x+4*(i-j)) := by
  have lim := f.2.1
  have e := f.2.2
  have p := m.trans_le jq
  have v := gapTotal h.valid p ji lim (eqBelow h (by omega))
  have w := gapTotal h.valid m jq (ji.trans lim) (eqBelow h (by omega))
  exact ⟨p,ji.trans lim,by omega⟩

theorem topMarks31 (h : EqualC k r p t b) (f : at₂ b i x) (big : 2*t+2 ≤ x)
    (no : x+2 ∉ parts b) (m : 0 < q) (le : q < i)
    (line : val₂ b q=x+4*(i-q)) : tag b q=3 := by
  have ev := topEven f (eqBelow h big)
  have aux (n j : ℕ) (e : i=j+n) (qi : q ≤ j) (ji : j < i) :
      (x+4*(i-j),1) ∈ b := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      have mt := atMem (stepMarks31 h f big m le.le line qi ji.le)
      have y : x+4*(i-j)=x+4*(i-(j+1))+4 := by omega
      rw [y] at mt ⊢
      apply blockFour h.valid (eqBelow h (by omega)) (by omega) _ mt (by decide) (by decide)
      by_cases k : j+1=i
      · simp only [k,Nat.sub_self,mul_zero,add_zero]
        exact fun v => no (inParts.mpr ⟨1,v⟩)
      exact noClose h.valid (ih (j+1) (by omega) (by omega) (by omega)) (by omega)
  exact (selfTag (stepMarks31 h f big m le.le line le_rfl le.le)
    (eqBelow h (by omega))).mpr (aux (i-q) q (by omega) le_rfl le)

theorem oddOnly31 (h : EqualC k r p t b) (mark : (2*t+1,d) ∈ b) :
    ∀ v, (2*t+1,v) ∈ b → v=d := by
  intro v m
  have aux (x y : ℕ) (mx : (2*t+1,x) ∈ b) (my : (2*t+1,y) ∈ b) (ne : x ≠ y) : False := by
    have aux (L : Shape) (ord : L.Pairwise before) (m₁ : (2*t+1,x) ∈ L)
        (m₂ : (2*t+1,y) ∈ L) : False := by
      induction L with
      | nil => simp at m₁
      | cons z L ih =>
        obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
        rcases List.mem_cons.mp m₁ with rfl|m1
        · rcases List.mem_cons.mp m₂ with e|m2
          · exact ne (Prod.mk.inj e.symm).2
          have g : (2*t+1)%2=0 := ((head _ m2).2.1 rfl).1
          omega
        rcases List.mem_cons.mp m₂ with rfl|m2
        · have g : (2*t+1)%2=0 := ((head _ m1).2.1 rfl).1
          omega
        exact ih tail m1 m2
    exact aux b h.valid.ordered mx my
  exact Classical.byContradiction (aux v d m mark)

theorem selectFlat31 (_h : EqualC k r p t b) (f : at₂ b p (2*t+4))
    (fam : j=6 ∨ j=8) (s : equalCase p t b j) (gap : ∃ i, hole b p i) :
    D p t b=val₂ b (sInf {i | hole b p i}) := by
  let e := sInf {i | equalCase p t b i}
  have ec : equalCase p t b e := Nat.sInf_mem (s:={i | equalCase p t b i}) ⟨j,s⟩
  have le : e≤j := Nat.sInf_le (s:={i | equalCase p t b i}) s
  have low : ¬e ≤ 5 := by
    intro sm
    have x := f.2.2
    have p₁ := f.1
    interval_cases e
    · exact ec
    · have g : aboveAt b p (2*t+8) := ec
      unfold aboveAt at g
      omega
    · have := ec.1.2.2;omega
    · have := ec.1.2.2;omega
    · have := ec.1.2.2;omega
    obtain ⟨i,m⟩ := gap
    exact m.2 (ec.2.2 _ m.1)
  have lim : e≤8 := by omega
  change divIdx p t b e=_
  simp only [divIdx,low,show e≠9 by omega,show e≠10 by omega,show e≠11 by omega,ite_false]

theorem selectSingle31 (f : at₂ b p (2*t+2))
    (fam : j=9 ∨ j=11) (s : equalCase p t b j) : D p t b=divIdx p t b j := by
  let e := sInf {i | equalCase p t b i}
  have ec : equalCase p t b e := Nat.sInf_mem (s:={i | equalCase p t b i}) ⟨j,s⟩
  have le : e≤j := Nat.sInf_le (s:={i | equalCase p t b i}) s
  have lim : e≤11 := by omega
  have x := f.2.2
  have y := f.1
  have candidates : e=9 ∨ e=11 := by
    interval_cases e
    · exact False.elim ec
    · have g : aboveAt b p (2*t+8) := ec
      unfold aboveAt at g
      omega
    all_goals first | omega | (have := ec.1.2.2; omega)
  have eq : e=j := by
    by_contra bad
    have ev : e=9 := by omega
    have jv : j=11 := by omega
    rw [ev] at ec
    subst j
    obtain ⟨i,m,n,_,r⟩ := s.2
    exact r (ec.2 i m n).2
  exact congrArg (divIdx p t b) eq

def MarkOut31 (b : Shape) (j x : ℕ) :=
  x+2 ∈ parts b ∧ (j=8 → (x+2,2) ∈ b ∧ 2 ≤ (parts b).count (x+2))

theorem tripleLine31 (h : EqualC k r p t b) (f : at₂ b p x) (big : 2*t+2 ≤ x)
    (tg : tag b p=3) (c : chain b p i) :
    (val₂ b i,1) ∈ b := by
  have base := (selfTag f (eqBelow h big)).mp tg
  have ev := topEven f (eqBelow h big)
  obtain ⟨z,n,l,e⟩ := c
  have line := f.2.2
  have aux (m q : ℕ) (eq : p=q+m) (iq : i ≤ q) : (x+4*m,1) ∈ b := by
    induction m generalizing q with
    | zero => simpa using base
    | succ m ih =>
      have mark := ih (q+1) (by omega) (by omega)
      have atq := stepMarks31 h f big z n (by omega) (j:=q) iq (by omega)
      have two := atMem atq
      rw [show x+4*(p-q)=x+4*m+4 by omega] at two
      rw [show x+4*(m+1)=x+4*m+4 by omega]
      exact blockFour h.valid (eqBelow h (by omega)) (by omega)
        (noClose h.valid mark (by omega)) two (by decide) (by decide)
  rw [e,line]
  exact aux (p-i) i (by omega) le_rfl


theorem flatLine31 (h : EqualC k r p t b) (fam : j=6 ∨ j=8) (s : equalCase p t b j) :
    Local28 k r p t (cutD p t b) (D p t b) j b ∧
    D p t b=2*t+4+4*(p-(cutD p t b+1)) ∧
    (∀ i, cutD p t b < i → i ≤ p → at₂ b i (2*t+4+4*(p-i))) ∧
    StripIn28 (MarkOut31 b j) (sepTargets p t j b) (2*t+2) (p-cutD p t b) := by
  obtain ⟨f,tg,mark,gap⟩ := show at₂ b p (2*t+4) ∧ tag b p=3 ∧
      (2*t+1,d28 j) ∈ b ∧ ∃ i, hole b p i from by
    rcases fam with rfl|rfl <;> exact s
  let U := {i | hole b p i}
  have e : D p t b=val₂ b (sInf U) := selectFlat31 h f fam s gap
  have m : hole b p (sInf U) := Nat.sInf_mem (s:=U) gap
  obtain ⟨⟨pos,le,lim,line⟩,no⟩ := m
  have x := f.2.2
  have z : at₂ b (sInf U) (D p t b) := ⟨pos,le.trans lim,e.symm⟩
  have wide : 2*t+4 ≤ D p t b := by omega
  have ix := cutIs31 h z (by omega) rfl
  have sz : D p t b=2*t+4+4*(p-(cutD p t b+1)) := by omega
  have holeD : D p t b+2 ∉ parts b := by rw [e]; exact no
  have run (i) (l : cutD p t b < i) (ip : i≤p) : at₂ b i (2*t+4+4*(p-i)) :=
    stepMarks31 h f (by omega) pos le (by omega) (by omega) ip
  have loc : Local28 k r p t (cutD p t b) (D p t b) j b := by
    refine ⟨h.valid,h.largest,by omega,wide,by omega,⟨mark,oddOnly31 h mark⟩,holeD,
      zone24 h.valid _,?_⟩
    intro i ip il v
    have old : chain b p i := ⟨ip,by omega,lim,by omega⟩
    refine ⟨topMarks31 h z (by omega) holeD ip (by omega) (by omega),?_⟩
    by_contra bad
    have := Nat.sInf_le (s:=U) (m:=i) ⟨old,bad⟩
    omega
  refine ⟨loc,sz,run,?_⟩
  have strips : StripIn28 (MarkOut31 b j) (Audit.A8199.segment (fun i => val₂ b i-2)
      (cutD p t b+1) p) (2*t+2) (p+1-(cutD p t b+1)) := by
    apply stripMake28 (by omega) (by omega)
    intro i g u
    have a := run i g u
    have y := a.2.2
    have one := tripleLine31 h f (by omega) tg (i:=i) ⟨a.1,u,lim,by omega⟩
    refine ⟨by omega,?_⟩
    unfold MarkOut31
    rw [Nat.sub_add_cancel (by omega)]
    have two : (val₂ b i,2) ∈ b := valMem a.1 a.2.1
    exact ⟨inParts.mpr ⟨2,two⟩,fun _ => ⟨two,twoMarks24 one two⟩⟩
  rw [show p+1-(cutD p t b+1)=p-cutD p t b by omega] at strips
  rcases fam with rfl|rfl <;> simpa [sepTargets] using strips

theorem shiftedCap31 (h : EqualC k r p t b) (f : at₂ b p (2*t+2)) (tg : tag b p=2)
    (fam : j=9 ∨ j=11) (s : equalCase p t b j) :
    D p t b+2 ∉ parts b ∧
    ((j=9 ∧ cutD p t b+1=runStart b p) ∨ (j=11 ∧ cutD p t b+1 < runStart b p ∧
      shifted b p (cutD p t b+1) ∧ tag b (cutD p t b+1)=3)) ∧
    D p t b=2*t+4+4*(p-(cutD p t b+1)) ∧
    (∀ i, 0 < i → i≤cutD p t b → val₂ b i=D p t b+4+4*(cutD p t b-i) →
      tag b i=3 ∧ occurs b i) := by
  have sel := selectSingle31 f fam s
  have fx := f.2.2
  have ch : chain b p (runStart b p) :=
    Nat.sInf_mem (s:={i | chain b p i}) ⟨p,f.1,le_rfl,f.2.1,by simp⟩
  obtain ⟨r₀,rp,pn,rx⟩ := ch
  rcases fam with rfl|rfl
  · have e : D p t b=val₂ b (runStart b p)+2 := sel
    have no := runTwoGap h f tg
    have ex : height b (D p t b) = runStart b p-1 := by
      apply heightExact24 (by omega)
      · intro i ip il
        have gap := strideFour h.valid ip (show i < runStart b p by omega)
          (rp.trans pn) (eqBelow h (by omega))
        omega
      intro i ip il
      have := spanGap h.valid r₀ (show runStart b p ≤ i by omega) il
      omega
    have ic : cutD p t b+1=runStart b p := by rw [cutD,ex,Nat.sub_add_cancel r₀]
    refine ⟨by rw [e];exact no,.inl ⟨rfl,ic⟩,by omega,?_⟩
    intro i ip il v
    exact s.2 i (by omega) ⟨ip,by omega,pn,by omega⟩
  let T := {i | shifted b p i ∧ ¬occurs b i}
  obtain ⟨i,lt,sh,_,no⟩ := s.2
  have lm : sInf T ≤ i := Nat.sInf_le (s:=T) ⟨sh,no⟩
  have mm : sInf T ∈ T := Nat.sInf_mem ⟨i,sh,no⟩
  have e : D p t b=val₂ b (sInf T) := sel
  have x : shifted b p (sInf T) := mm.1
  obtain ⟨m,v,_,d⟩ := x
  have ix := cutIs31 h (i:=sInf T) (x:=D p t b) ⟨m,v.trans pn,e.symm⟩ (by omega) rfl
  have sh' : shifted b p (cutD p t b+1) := ix.symm ▸ mm.1
  refine ⟨by rw [e];exact mm.2,.inr ⟨rfl,by omega,sh',
    shiftedThree h f tg (by omega) sh'⟩,by omega,?_⟩
  intro q qp ql y
  have sf : shifted b p q := ⟨qp,by omega,pn,by omega⟩
  refine ⟨shiftedThree h f tg (by omega) sf,?_⟩
  by_contra nq
  have := Nat.sInf_le (s:=T) (m:=q) ⟨sf,nq⟩
  omega

theorem shiftRow31 (h : EqualC k r p t b) (f : at₂ b p (2*t+2))
    (e : shifted b p q) (m : q ≤ i) (n : i < runStart b p) :
    at₂ b i (2*t+2+4*(p-i)+2) := by
  have ch : chain b p (runStart b p) :=
    Nat.sInf_mem (s:={i | chain b p i}) ⟨p,f.1,le_rfl,f.2.1,by simp⟩
  have rp := ch.2.1
  obtain ⟨z,r,pn,v⟩ := e
  have f₁ := f.2.2
  have g := gapTotal h.valid (z.trans_le m) (n.le.trans rp) pn (eqBelow h (by omega))
  have k := gapTotal h.valid z m (by omega) (eqBelow h (by omega))
  have vi := topEven (a:=b) (i:=i) (u:=val₂ b i) ⟨by omega,by omega,rfl⟩ (eqBelow h (by omega))
  have ne : val₂ b i ≠ val₂ b p + 4*(p-i) := by
    intro eq
    have : runStart b p ≤ i := Nat.sInf_le (s:={w | chain b p w}) ⟨by omega,by omega,pn,eq⟩
    omega
  exact ⟨by omega,by omega,by omega⟩

theorem singleLine31 (par : parameters k r) (h : EqualC k r p t b)
    (fam : j=9 ∨ j=11) (s : equalCase p t b j) :
    Single28 k r p t (cutD p t b) (D p t b) j (runStart b p) b := by
  have f : at₂ b p (2*t+2) := by rcases fam with rfl|rfl <;> exact s.1
  have tg : tag b p=2 := by
    rcases edgeTag par h f with e|e
    · exact e
    rcases (prove_claim_8 k r par b h.valid t h.largest).1 _ f with u|u <;> omega
  have mark : (2*t+1,d28 j) ∈ b := by
    obtain ⟨v,m⟩ := inParts.mp h.largest.1
    have y : 0 < v := (h.valid.bounds _ m).2.1
    have := prove_claim_7 k r par b h.valid t v 2 m (atMem f)
    rw [show d28 j=v by unfold d28;split <;> omega]
    exact m
  obtain ⟨gap,cases,size,top⟩ := shiftedCap31 h f tg fam s
  have ch : chain b p (runStart b p) :=
    Nat.sInf_mem (s:={i | chain b p i}) ⟨p,f.1,le_rfl,f.2.1,by simp⟩
  obtain ⟨z,rp,lim,y⟩ := ch
  have x := f.2.2
  have c : cutD p t b+1 ≤ runStart b p := by omega
  have loc : Local28 k r p t (cutD p t b) (D p t b) j b :=
    ⟨h.valid,h.largest,by omega,by omega,by omega,⟨mark,oddOnly31 h mark⟩,gap,
      zone24 h.valid _,top⟩
  have line (i) (m : runStart b p ≤ i) (n : i ≤ p) : at₂ b i (2*t+2+4*(p-i)) :=
    stepMarks31 h f le_rfl z rp (by omega) m n
  refine ⟨loc,?_,size,?_,?_,?_⟩
  · rcases cases with ⟨j,e⟩|⟨j,k,_⟩
    · exact .inl ⟨j,e.symm⟩
    exact .inr ⟨j,k,rp⟩
  · intro i m n
    split
    · next lt =>
      rcases cases with ⟨_,e⟩|⟨_,_,sh,_⟩
      · omega
      exact shiftRow31 h f sh m lt
    · next ge => exact line i (le_of_not_gt ge) n
  · intro i m n
    have l := line i m n
    obtain ⟨pos,le,v⟩ := l
    have t := chainTwo h x.ge tg (i:=i) ⟨pos,n,lim,by omega⟩
    exact (typeTwoMark (i:=i) (u:=val₂ b i) ⟨pos,le,rfl⟩ (eqBelow h (by omega)) t).1
  intro e
  rcases cases with ⟨n,_⟩|⟨_,_,sh,g⟩
  · omega
  have a : at₂ b (cutD p t b+1) (D p t b) :=
    ⟨by omega,by omega,by have := sh.2.2.2;omega⟩
  exact (selfTag a (eqBelow h (by omega))).mp g

theorem singleStrip31 (w : Single28 k r p t l u j (runStart b p) b)
    (cut : cutD p t b=l) :
    StripIn28 (MarkOut31 b j) (sepTargets p t j b) (2*t+2) (p-l) := by
  have lo : l+1 ≤ runStart b p := by rcases w.family with ⟨_,e⟩|⟨_,e,_⟩ <;> omega
  have hi : runStart b p ≤ p := by
    have := w.loc.pos
    rcases w.family with ⟨_,e⟩|⟨_,_,e⟩ <;> omega
  have left : StripIn28 (MarkOut31 b j)
      (Audit.A8199.segment (val₂ b) (runStart b p) p) (2*t+2) (p+1-runStart b p) := by
    apply stripMake28 (by omega) hi
    intro i m n
    have t := (w.line i (by omega) n).2.2
    rw [ite_eq_right (not_lt_of_ge m),Nat.add_zero] at t
    exact ⟨t,inParts.mpr ⟨1,w.plus i m n⟩,fun eq => by rcases w.family with y|y <;> omega⟩
  rcases w.family with ⟨e,g⟩|⟨e,g,_⟩
  · subst j
    rw [show p+1-runStart b p=p-l by omega] at left
    simpa [sepTargets,cut,g] using left
  subst j
  have right : StripIn28 (MarkOut31 b 11)
      (Audit.A8199.segment (fun i => val₂ b i-2) (l+1) (runStart b p-1))
      (2*t+2+4*(p+1-runStart b p)) (runStart b p-1+1-(l+1)) := by
    apply stripMake28 (by omega) (by omega)
    intro i m n
    have t := (w.line i m (by omega))
    have x := t.2.2
    rw [ite_eq_left (by omega : i < runStart b p)] at x
    refine ⟨by omega,?_⟩
    unfold MarkOut31
    rw [Nat.sub_add_cancel (by omega)]
    exact ⟨inParts.mpr ⟨2,valMem t.1 t.2.1⟩,by simp⟩
  have merged := left.merge right rfl
  rw [show p+1-runStart b p+(runStart b p-1+1-(l+1))=p-l by omega] at merged
  simpa [sepTargets,cut] using merged

theorem markOutDone31 (w : Local28 k r p t l u j b)
    (sz : u=2*t+4+4*(p-(l+1))) (st : StripIn28 (MarkOut31 b j) L (2*t+2) (p-l)) :
    Out31 k r t (if j=8 then 0 else p-l) (if j=8 then p-l else 0)
      0 (d28 j) u b L := by
  have p0 := w.pos
  refine ⟨w.valid,w.odd,w.oddmark.1,?_,by decide,?_,?_,w.gap,?_,by simp,?_,st.nd,?_⟩
  · split_ifs <;> omega
  · unfold d28
    split_ifs <;> omega
  · unfold high28
    split_ifs <;> omega
  · intro i m
    exact (st.marks i (by split_ifs at m <;> omega)).1
  · intro i m
    split_ifs at m with k
    · simpa [high28,k] using (st.marks i m).2 k
    omega
  intro x
  rw [st.mem]
  split_ifs <;> simp [low28,high28]

theorem fromFlat31 (par : parameters k r) (h : EqualC k r p t b)
    (s : equalCase p t b j) (fam : j=6 ∨ j=8 ∨ j=9 ∨ j=11) :
    let l := cutD p t b
    let u := D p t b
    Out31 k r t (if j=8 then 0 else p-l) (if j=8 then p-l else 0) 0
      (d28 j) u b (sepTargets p t j b) ∧
    Local28 k r p t l u j b ∧ u=2*t+4+4*(p-(l+1)) ∧
    ((j=6 ∨ j=8) → ∀ i, l < i → i ≤ p → at₂ b i (2*t+4+4*(p-i))) ∧
    ((j=9 ∨ j=11) → Single28 k r p t l u j (runStart b p) b) := by
  by_cases flat : j=6 ∨ j=8
  · obtain ⟨loc,eq,line,str⟩ := flatLine31 h flat s
    exact ⟨markOutDone31 loc eq str,loc,eq,fun _ => line,fun _ => by omega⟩
  have one := singleLine31 par h (by omega) s
  have str := singleStrip31 one rfl
  exact ⟨markOutDone31 one.loc one.size str,one.loc,one.size,fun e => (flat e).elim,
    fun _ => one⟩


-- The chain ending at p+1 has a least singleton. Except in case 7
-- it is already on the chain ending at p.
theorem joinSingleton31 (f : at₂ b p (2*t+6)) (q : at₂ b (p+1) (2*t+2))
    (non : ∃ i, onceIn b p i) :
    IsLeast {i | onceIn b (p+1) i} (singleStart b p) ∧ singleStart b p ≤ p := by
  have m : onceIn b p (singleStart b p) := Nat.sInf_mem (s:={i | onceIn b p i}) non
  have le := m.1.2.1
  refine ⟨⟨⟨(chainAcross f q le).mpr m.1,m.2⟩,?_⟩,le⟩
  intro i hi
  obtain ⟨ci,one⟩ := (show onceIn b (p+1) i from hi)
  by_cases ip : i ≤ p
  · exact Nat.sInf_le (s:={i | onceIn b p i}) ⟨(chainAcross f q ip).mp ci,one⟩
  omega

theorem joinWitness31 (par : parameters k r) (h : EqualC k r p t b)
    (e : equalCase p t b j) (fam : j=7 ∨ j=10 ∨ j=12) :
    let c := if j=7 then p+1 else singleStart b p
    at₂ b p (2*t+6) ∧ at₂ b (p+1) (2*t+2) ∧ IsLeast {i | onceIn b (p+1) i} c ∧
      ∃ i, IsLeast {a | hole b p a} i ∧
        ((j=7 ∧ c=p+1) ∨ (j=10 ∧ c=i) ∨ (j=12 ∧ i < c ∧ c ≤ p)) := by
  have least (m : ℕ) (z : hole b p m) :
      ∃ i, IsLeast {a | hole b p a} i ∧ i ≤ m := by
    let U := {a | hole b p a}
    have non : U.Nonempty := ⟨m,z⟩
    exact ⟨sInf U,⟨Nat.sInf_mem non,fun _ y => Nat.sInf_le y⟩,Nat.sInf_le (s:=U) z⟩
  rcases fam with rfl|rfl|rfl
  · obtain ⟨m,lt,c,no⟩ := e.2.2.2
    obtain ⟨i,hi,_⟩ := least m ⟨(chainAcross e.1 e.2.1 (by omega)).mp c,no⟩
    exact ⟨e.1,e.2.1,e.2.2.1,i,hi,Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨one,le⟩ := joinSingleton31 e.1 e.2.1 e.2.2.1
    have gap := (beforeSingle par h e.1 e.2.1 e.2.2.1
      (fun i lt ci => (e.2.2.2 i lt ci).2)).1
    refine ⟨e.1,e.2.1,one,singleStart b p,⟨⟨(chainAcross e.1 e.2.1 le).mp one.1.1,gap⟩,?_⟩,
      Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    intro i m
    obtain ⟨ci,no⟩ := (show hole b p i from m)
    exact le_of_not_gt fun lt => no (e.2.2.2 i lt ci).2
  · obtain ⟨one,le⟩ := joinSingleton31 e.1 e.2.1 e.2.2.1
    obtain ⟨m,lt,holeM⟩ := e.2.2.2
    obtain ⟨i,hi,im⟩ := least m holeM
    exact ⟨e.1,e.2.1,one,i,hi,Or.inr (Or.inr ⟨rfl,im.trans_lt lt,le⟩)⟩

-- Use the first hole itself as the tentative division value. Joined28.finish
-- will show that it is the value selected by D, even in case 10.
theorem joinAtHole31 (par : parameters k r) (h : EqualC k r p t b)
    (f : at₂ b p (2*t+6)) (q : at₂ b (p+1) (2*t+2))
    (one : IsLeast {a | onceIn b (p+1) a} s) (holeI : IsLeast {a | hole b p a} i)
    (fam : (j=7 ∧ s=p+1) ∨ (j=10 ∧ s=i) ∨ (j=12 ∧ i < s ∧ s ≤ p)) :
    Joined28 k r p t (i-1) (val₂ b i) j s b := by
  have ci : chain b p i := holeI.1.1
  obtain ⟨zi,ip,lim,v⟩ := ci
  have vp := f.2.2
  have big : 2*t+4 ≤ val₂ b i := by omega
  have fi : at₂ b i (val₂ b i) := ⟨zi,ip.trans lim,rfl⟩
  have gap : val₂ b i+2 ∉ parts b := holeI.1.2
  have zone : Zone24 b (i-1) (val₂ b i) := by
    refine ⟨by omega,?_,?_⟩
    · intro x z l
      have := rowGap h.valid z (show x < i by omega) fi.2.1
      omega
    intro x l bnd
    have := spanGap h.valid zi (show i ≤ x by omega) bnd
    omega
  have oddMark (d) (m : (2*t+1,d) ∈ b) : d=d28 j := by
    have lt := prove_claim_7 k r par b h.valid t d 2 m (atMem q)
    have z : 0 < d := (h.valid.bounds _ m).2.1
    unfold d28
    split <;> omega
  obtain ⟨d,md⟩ := inParts.mp h.largest.1
  have loc : Local28 k r p t (i-1) (val₂ b i) j b := by
    refine ⟨h.valid,h.largest,by omega,big,topEven fi (eqBelow h (by omega)),
      ⟨(oddMark d md) ▸ md,oddMark⟩,gap,zone,?_⟩
    intro x z l eq
    refine ⟨topMarks31 h fi (by omega) gap z (by omega) (by omega),?_⟩
    by_contra no
    have ix := holeI.2 (show hole b p x from ⟨⟨z,by omega,lim,by omega⟩,no⟩)
    omega
  have line (x) (lo : i-1 < x) (hi : x ≤ p+1) : at₂ b x (2*t+2+4*(p+1-x)) :=
    stepMarks31 h q le_rfl zi (by omega) (by omega) (by omega) hi
  refine ⟨loc,by omega,by omega,line,one.1.2,?_⟩
  intro x lo lt
  have xs := one.1.1.2.1
  have fx := line x lo (by omega)
  have pos := List.count_pos_iff.mpr (inParts.mpr ⟨2,valMem fx.1 fx.2.1⟩)
  by_contra! low
  have gx := fx.2.2
  have bottom := q.2.2
  have sx := one.2 (show onceIn b (p+1) x from
    ⟨⟨fx.1,by omega,q.2.1,by omega⟩,by unfold singleAt; omega⟩)
  omega

-- Cases 7 and 10 have an empty segment on one side of the singleton.
theorem stripJoin31 {R : ℕ → Prop} {F : ℕ → ℕ} (pos : 0 < i)
    (v : ∀ z, i ≤ z → z ≤ q → F z = x+4*(q-z) ∧ R (F z)) :
    StripIn28 R (Audit.A8199.segment F i q) x (q+1-i) := by
  by_cases le : i ≤ q
  · exact stripMake28 pos le v
  unfold Audit.A8199.segment
  rw [show q+1-i=0 by omega]
  exact stripNil28

theorem Joined28.targets31 (w : Joined28 k r p t l u j s b) (cut : cutD p t b=l) :
    sepTargets p t j b =
      Audit.A8199.segment (val₂ b) (s+1) (p+1) ++
      Audit.A8199.segment (fun i => val₂ b i-2) (l+1) (s-1) := by
  rcases w.family with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,_,le⟩
  · simp [sepTargets,cut,Audit.A8199.segment]
  · simp [sepTargets,cut,Audit.A8199.segment]
  · norm_num [sepTargets,cut,(w.singleIndex le).2]

theorem Joined28.out31 (h : EqualC k r p t b) (w : Joined28 k r p t l u j s b)
    (cut : cutD p t b=l) :
    Out31 k r t (p+1-s) (s-1-l) 1 (d28 j) u b (sepTargets p t j b) := by
  have fam := w.family
  have lp := w.loc.pos
  have fs := w.line s (by omega) (by omega)
  have left : StripIn28 (fun x => x+2 ∈ parts b)
      (Audit.A8199.segment (val₂ b) (s+1) (p+1)) (2*t+2) (p+1-s) := by
    rw [show p+1-s=p+1+1-(s+1) by omega]
    apply stripJoin31 (by omega)
    intro i lo hi
    have fi := w.line i (by omega) hi
    refine ⟨fi.2.2,?_⟩
    by_contra gap
    have eq := fs.2.2
    have tg := topMarks31 h (i:=i) (x:=val₂ b i) ⟨fi.1,fi.2.1,rfl⟩
      (by have := fi.2.2; omega) gap fs.1 (by omega) (by have := fi.2.2; omega)
    exact threeNotOnce h w.ends.2.1 w.leastSingle.1.1 tg w.once
  have right : StripIn28 (fun x => (x+2,2) ∈ b ∧ 2 ≤ (parts b).count (x+2))
      (Audit.A8199.segment (fun i => val₂ b i-2) (l+1) (s-1))
      (2*t+2+4*(p+1-s)+2) (s-1-l) := by
    rw [show s-1-l=s-1+1-(l+1) by omega]
    apply stripJoin31 (by omega)
    intro i lo hi
    have fi := w.line i lo (by omega)
    have eq := fi.2.2
    refine ⟨by omega,?_⟩
    rw [Nat.sub_add_cancel (by omega : 2 ≤ val₂ b i)]
    exact ⟨valMem fi.1 fi.2.1,w.more i lo (by omega)⟩
  rw [w.targets31 cut]
  refine ⟨h.valid,h.largest,w.loc.oddmark.1,by omega,by decide,
    Or.inl ⟨by unfold d28; split <;> omega,by simp⟩,?_,w.loc.gap,left.marks,?_,?_,
    left.disj right (by omega),?_⟩
  · have size := w.size
    unfold high28
    omega
  · intro _
    have cnt := w.once
    unfold singleAt at cnt
    rw [fs.2.2] at cnt
    exact ⟨cnt,atMem fs⟩
  · intro i lt
    simpa only [high28,Nat.mul_one] using right.marks i lt
  · intro x
    rw [List.mem_append,left.mem,right.mem]
    simp only [low28,high28,Nat.mul_one]

theorem fromJoin31 (par : parameters k r) (h : EqualC k r p t b)
    (s : equalCase p t b j) (fam : j=7 ∨ j=10 ∨ j=12) :
    let c := if j=7 then p+1 else singleStart b p
    Out31 k r t (p+1-c) (c-1-cutD p t b) 1 (d28 j) (D p t b) b (sepTargets p t j b) ∧
      Joined28 k r p t (cutD p t b) (D p t b) j c b := by
  obtain ⟨f,q,one,i,gap,kind⟩ := joinWitness31 par h s fam
  have w := joinAtHole31 par h f q one gap kind
  have div := (w.finish par).2.2
  have fi : at₂ b i (val₂ b i) := ⟨gap.1.1.1,gap.1.1.2.1.trans h.limit,rfl⟩
  have idx := cutIs31 h fi (by have := w.loc.wide; omega) div
  have cut : cutD p t b=i-1 := by omega
  dsimp only
  rw [cut,div]
  exact ⟨w.out31 h cut,w⟩


theorem locateR31 (cb : C k r b) (od : belowOdd b (2*t+1)) (zone : Zone24 b l u) (v : ℕ → ℕ) (q : ℕ) (le : l < q)
    (head : v (l+1) ≤ u ∧ u ≤ v (l+1)+4 ∧ (u=v (l+1)+4 → (u,2) ∉ b))
    (step : ∀ i, l < i → i < q → v (i+1)<v i ∧ v i ≤ v (i+1)+6)
    (inside : ∀ i, l < i → i≤q → 2*t+2 ≤ v i ∧ (v i,2) ∈ b)
    (i : ℕ) (ip : l < i) (iq : i ≤ q) : at₂ b i (v i) := by
  induction i, ip using Nat.le_induction with
  | base =>
    obtain ⟨a,e⟩ := inside (l+1) (by omega) le
    obtain ⟨i,g,h,r⟩ := findVal e
    have low : belowOdd b (val₂ b i) := fun z hz y => (od z hz y).trans_le (by omega)
    have g1 : l < i := lt_of_not_ge (fun k => by have := zone.top i g k; omega)
    have g2 : i=l+1 := by
      by_contra n
      have bot := zone.bot (l+1) (by omega) (by omega)
      have miss : u = v (l+1)+4 → val₂ b (l+1) ≠ u := by
        intro eq m
        exact head.2.2 eq (atMem (i:=l+1) ⟨by omega,by omega,m⟩)
      have := strideFour cb (show 0 < l+1 by omega) (show l+1 < i by omega) h low
      omega
    subst i
    exact ⟨g,h,r⟩
  | succ m g ih =>
    obtain ⟨a,e⟩ := inside _ (by omega) iq
    obtain ⟨i,px,lim,r⟩ := findVal e
    obtain ⟨p₀,b₀,z⟩ := ih (by omega)
    have st := step m g iq
    have low : belowOdd b (val₂ b i) := fun z hz y => (od z hz y).trans_le (by omega)
    have g1 : m < i := lt_of_not_ge (fun k => by have := spanGap cb px k b₀; omega)
    have g2 : i=m+1 := by
      have := gapTotal cb p₀ g1.le lim low
      omega
    subst i
    exact ⟨px,lim,r⟩

structure UpperR31 (k r p t l u : ℕ) (a : Shape) : Prop where
  valid : C k r a
  odd : belowOdd a (2*t+1)
  pos : l < p
  wide : 2*t+4 ≤ u
  gap : u+2 ∉ parts a
  zone : Zone24 a l u
  top : ∀ i, 0 < i → i≤l → val₂ a i=u+4+4*(l-i) → tag a i=3 ∧ occurs a i

theorem recoverUpper31 (w : Local28 k r p t l u j b) (f : Feed28 k r t n m g d u a L)
    (o : Output28 t n m g d u a b L) : UpperR31 k r p t l u a := by
  obtain ⟨eq,val⟩ := hSameR28 w.valid f.valid u
    (fun x g => (o.above x g 2 (.inr rfl)).symm)
  have he := heightExact24 w.zone.bound w.zone.top w.zone.bot
  rw [he] at eq val
  have zone : Zone24 a l u := by rw [←eq];exact zone24 f.valid _
  refine ⟨f.valid,f.odd,w.pos,w.wide,f.gap,zone,?_⟩
  intro i x y z
  have vi := val i x y
  rw [vi] at z
  obtain ⟨th,oc⟩ := w.top i x y z
  have mx := w.wide
  have oa : belowOdd a (val₂ b i) := fun z hz m => (f.odd z hz m).trans_le (by omega)
  have ob : belowOdd b (val₂ b i) := fun z hz m => (w.odd.2 z hz m).trans_le (by omega)
  have moved : Moved28 k r t n m g d u a b L := ⟨f,w.valid,o.ex⟩
  have one := (selfTag (i:=i) ⟨x,y.trans w.zone.bound,rfl⟩ ob).mp th
  refine ⟨(selfTag (i:=i) ⟨x,y.trans zone.bound,vi⟩ oa).mpr
    ((o.above _ (by omega) 1 (.inl rfl)).mp one),?_⟩
  unfold occurs at oc ⊢
  rw [vi,←List.count_pos_iff,moved.unchanged _ (.inr (.inl (by omega)))]
  exact List.count_pos_iff.mpr oc

theorem UpperR31.last (w : UpperR31 k r p t l u a) (e : at₂ a l (u+4)) : lastKind false a l 1 := by
  have q := w.wide
  have up : Upper24 k r t l a :=
    ⟨w.valid,w.odd,w.zone.bound,fun i x y => by have := w.zone.top i x y;omega⟩
  obtain ⟨B,lay⟩ := up.layoutR25
  obtain ⟨i,j,d,t',il,lj,jl,bl,_,_⟩ := lay l e.1 le_rfl
  have := le_antisymm jl lj
  subst j
  obtain ⟨⟨ip,_,_,v⟩,g⟩ := bl
  obtain ⟨th,occ⟩ := w.top i ip il (by rw [v,e.2.2])
  refine ⟨e.1,le_rfl,B,lay,?_⟩
  rw [t']
  change d=1
  simp only [Bool.false_eq_true,ite_false] at g
  split at g
  · rfl
  · exact False.elim (g.2.1 occ)
  · exact False.elim (g.2.1 occ)
  · have := (g i le_rfl il).1;omega
  · have := g.1 i le_rfl il;omega
  contradiction


def valueR31 (p t j s i : ℕ) := 2*t+2+4*(p-i)+(if j=6 ∨ j=7 ∨ i<s then 2 else 0)
def typeR31 (j s i : ℕ) : ℤ := if j=6 ∨ (j=11 ∧ i<s) then 1 else
  if j=7 ∨ j=8 ∨ i<s then 2 else 3

structure BandR31 (k r p t l u j s : ℕ) (a : Shape) : Prop where
  up : UpperR31 k r p t l u a
  rangeJ : 6≤j ∧ j≤12
  start : (j≤10 ∧ s=l+1) ∨ (11≤j ∧ l+1<s ∧ s≤p)
  sz : u=2*t+4+4*(p-(l+1))+(if j=7 ∨ j=10 ∨ j=12 then 2 else 0)
  mark : ∀ i, l < i → i≤p →
    (valueR31 p t j s i,2) ∈ a ∧
    (typeR31 j s i=1 → (valueR31 p t j s i-2,1) ∈ a) ∧
    (typeR31 j s i=2 → (valueR31 p t j s i+2,1) ∈ a) ∧
    (typeR31 j s i=3 → (valueR31 p t j s i,1) ∈ a)
  ten : j=10 → (parts a).count u=1 ∧ (u,1) ∈ a
  edge : (2*t,2) ∈ a → j=6
  low : (2*t,1) ∈ a → j=8


theorem BandR31.line (w : BandR31 k r p t l u j s a) (x : l < i) (y : i ≤ p) :
    val₂ a i=valueR31 p t j s i ∧ i ≤ n₂ a := by
  have z := w.start
  have lp := w.up.pos
  have sz := w.sz
  have rg := w.rangeJ
  have head : valueR31 p t j s (l+1) ≤ u ∧ u ≤ valueR31 p t j s (l+1)+4 ∧
      (u=valueR31 p t j s (l+1)+4 → (u,2) ∉ a) := by
    have ten : j=10 → (u,2) ∉ a := by
      intro e b
      obtain ⟨m,f⟩ := w.ten e
      have := twoMarks24 f b
      omega
    refine ⟨?_,?_,fun eq => ten ?_⟩ <;> unfold valueR31 at * <;> split_ifs at * <;> omega
  have e (i) (m : l < i) (n : i < p) : valueR31 p t j s (i+1)<valueR31 p t j s i ∧
      valueR31 p t j s i ≤ valueR31 p t j s (i+1)+6 := by
    unfold valueR31
    split_ifs <;> omega
  have b := locateR31 w.up.valid w.up.odd w.up.zone (valueR31 p t j s) p lp head e
    (fun i g h => ⟨by unfold valueR31;omega,(w.mark i g h).1⟩) i x y
  exact ⟨b.2.2,b.2.1⟩

theorem BandR31.starts (w : BandR31 k r p t l u j s a) (x : l < i) (y : i ≤ p) :
    tag a i=typeR31 j s i := by
  have sz := w.sz
  have rg := w.rangeJ
  have zm := w.start
  have lp := w.up.pos
  have h := w.up
  induction i, x using Nat.le_induction with
  | base =>
    change tag a (l+1) = typeR31 j s (l+1)
    obtain ⟨e,lim⟩ := w.line (by omega : l < l+1) lp
    obtain ⟨m,one,two,three⟩ := w.mark (l+1) (by omega) lp
    let v := valueR31 p t j s (l+1)
    have ev : v%2=0 := by unfold v valueR31;split <;> omega
    have b : 2*t+2 ≤ v := by unfold v valueR31;omega
    have lo : belowOdd a v := fun z hz o => (h.odd _ hz o).trans_le (by omega)
    have first : typeR31 j s (l+1)=1 → v=u := by
      unfold v valueR31 typeR31
      split_ifs at sz ⊢ <;> omega
    have second : typeR31 j s (l+1)=2 → v+2=u := by
      unfold v valueR31 typeR31
      split_ifs at sz ⊢ <;> omega
    by_cases a1 : typeR31 j s (l+1)=1
    · have no : (v,1) ∉ a := by
        intro f
        have := separated h.valid f (one a1) (by unfold v at *;omega)
        unfold v at *
        omega
      have nm : (v-1,1) ∉ a := by
        intro g
        have : v-1 < 2*t+1 := h.odd _ g (by dsimp;omega)
        omega
      have ng : (v+2,1) ∉ a := by rw [first a1];exact fun z => h.gap (inParts.mpr ⟨1,z⟩)
      rw [a1,tag,Audit.A8199.start,e]
      simp only [show valueR31 p t j s (l+1)=v from rfl,lo,not_true_eq_false,ite_false,no,nm,ng,false_and]
    by_cases a2 : typeR31 j s (l+1)=2
    · have f : (v+2,1) ∈ a := two a2
      have no : (v,1) ∉ a := fun y => noClose h.valid y ev f
      have prev : (Audit.A8199.start a l).2 ≠ v+2 := by
        by_cases z : l=0
        · rw [z,Audit.A8199.start];dsimp;omega
        have g := h.zone.top l (by omega) le_rfl
        have lo' : belowOdd a (val₂ a l) := fun z hz o => (h.odd _ hz o).trans_le (by omega)
        have ev' := topEven (i:=l) ⟨by omega,h.zone.bound,rfl⟩ lo'
        have nx : val₂ a l ≠ u+2 := fun e => h.gap (inParts.mpr
          ⟨2,atMem (i:=l) ⟨by omega,h.zone.bound,e⟩⟩)
        have := (matchRange (by omega : 0 < l) lo').1
        have := second a2
        omega
      rw [a2,tag,Audit.A8199.start,e]
      simp only [show valueR31 p t j s (l+1)=v from rfl,lo,not_true_eq_false,ite_false,no,f,true_and,ite_eq_left prev]
    have a3 : typeR31 j s (l+1)=3 := by unfold typeR31 at *;split_ifs at * <;> omega
    rw [a3]
    exact (selfTag (i:=l+1) ⟨by omega,lim,e⟩ lo).mpr (three a3)
  | succ i hi ih =>
    have prev := ih (by omega)
    obtain ⟨e,lim⟩ := w.line (show l < i+1 by omega) y
    have e0 := (w.line hi (by omega)).1
    obtain ⟨m,one,two,three⟩ := w.mark (i+1) (by omega) y
    let v := valueR31 p t j s (i+1)
    have ev : v%2=0 := by unfold v valueR31;split <;> omega
    have b : 2*t+2 ≤ v := by unfold v valueR31;omega
    have lo : belowOdd a v := fun z hz o => (h.odd _ hz o).trans_le (by omega)
    have g := strideFour h.valid (by omega : 0 < i) (by omega : i < i+1) lim
      (show belowOdd a (val₂ a (i+1)) by rw [e];exact lo)
    have old : belowOdd a (val₂ a i) := fun z hz o => (h.odd _ hz o).trans_le
      (by change val₂ a (i+1)=v at e;omega)
    have oneOrTwo (d : ℤ) (hd : d=1 ∨ d=2) (w : typeR31 j s (i+1)=d) :
        tag a i=d ∧ val₂ a i=v+4 := by
      unfold v valueR31
      unfold valueR31 at e0
      unfold typeR31 at prev w
      split_ifs at prev w e0 ⊢ <;> omega
    by_cases a1 : typeR31 j s (i+1)=1
    · obtain ⟨p1,px⟩ := oneOrTwo _ (.inl rfl) a1
      have z := typeOneMatch (i:=i) ⟨by omega,by omega,px⟩
        (show belowOdd a (v+4) by rwa [←px]) p1
      have no : (v,1) ∉ a := by
        intro f
        have := separated h.valid f (show (v-2,1) ∈ a from one a1) (by omega)
        omega
      have nm : (v-1,1) ∉ a := by
        intro g
        have : v-1 < 2*t+1 := h.odd _ g (by dsimp;omega)
        omega
      have eq : (Audit.A8199.start a i).2=v+2 := by omega
      rw [a1,tag,Audit.A8199.start,e]
      simp only [show valueR31 p t j s (i+1)=v from rfl,lo,not_true_eq_false,ite_false,no,nm,eq,ne_eq,and_false]
    by_cases a2 : typeR31 j s (i+1)=2
    · obtain ⟨p2,px⟩ := oneOrTwo _ (.inr rfl) a2
      have f : (v+2,1) ∈ a := two a2
      have no : (v,1) ∉ a := fun y => noClose h.valid y ev f
      have rng := matchRange (show 0 < i by omega) old
      have ne : (Audit.A8199.start a i).2 ≠ v+2 := by omega
      rw [a2,tag,Audit.A8199.start,e]
      simp only [show valueR31 p t j s (i+1)=v from rfl,lo,not_true_eq_false,ite_false,no,f,true_and,ite_eq_left ne]
    have a3 : typeR31 j s (i+1)=3 := by unfold typeR31 at a1 a2 ⊢;split_ifs at * <;> omega
    rw [a3]
    exact (selfTag (i:=i+1) ⟨by omega,lim,e⟩ lo).mpr (three a3)


theorem BandR31.small (w : BandR31 k r p t l u j s a)
    (wt : ∀ i, l < i → i ≤ p → tag a i=typeR31 j s i) : Small k r p t a := by
  have h := w.up
  have pos := h.pos
  have pp : 0 < p := by omega
  obtain ⟨x,lim⟩ := w.line pos le_rfl
  have tagP := wt p pos le_rfl
  have range := w.start
  have xP : val₂ a p=2*t+4 ∧ (j=6 ∨ j=7) ∨ val₂ a p=2*t+2 ∧ j≠6 ∧ j≠7 := by
    unfold valueR31 at x
    split at x <;> omega
  refine ⟨h.valid,h.odd,lim,.inr (by omega),?_,?_,?_⟩
  · by_cases y : p+1 ≤ n₂ a
    · by_contra! bad
      have lo : belowOdd a (val₂ a (p+1)) := fun z m e => (h.odd z m e).trans_le bad
      have := strideFour h.valid pp (show p < p+1 by omega) y lo
      omega
    rw [valOut (by omega : n₂ a < p+1)]
    omega
  · intro atP
    have eq := atP.2.2
    unfold high
    unfold typeR31 at tagP
    split_ifs at tagP <;> omega
  intro next
  have j6 := w.edge (atMem next)
  have lo : belowOdd a (2*t) := by
    intro z m e
    have := h.odd z m e
    omega
  rcases typeEither next lo with low|(two|three)
  · exact low
  · have p1 : tag a p=1 := by simpa [typeR31,j6] using tagP
    have e := typeOneMatch (i:=p) (u:=2*t+4) ⟨pp,lim,by omega⟩
      (fun z m e => (h.odd z m e).trans_le (by omega)) p1
    have bad := (typeTwoMark next lo two).2
    rw [Nat.add_sub_cancel] at bad
    omega
  have := w.low ((selfTag next lo).mp three)
  omega

-- A cluster reaching l+1 cannot cross the cut. Indeed its predecessor
-- would have to be u+4, which has type 3 by the upper boundary condition.
theorem BandR31.firstAtCut {q : ℕ} (w : BandR31 k r p t l u j s a)
    (cl : cluster a q (l+1)) (stop : val₂ a (l+1)=u → tag a q ≠ 3) :
    firstCl a q = l+1 := by
  obtain ⟨_,lq,bq,vq⟩ := cl.1
  have le : firstCl a q ≤ l+1 := Nat.sInf_le (s:={i | cluster a q i}) cl
  by_contra ne
  obtain ⟨⟨z,_,_,v⟩,tags⟩ := topCluster (show at₂ a q (val₂ a q) from ⟨by omega,bq,rfl⟩)
  have low : firstCl a q ≤ l := by omega
  have pos := z.trans_le low
  have above := w.up.zone.top l pos le_rfl
  have below := w.up.zone.bot (l+1) (by omega) (lq.trans bq)
  have big := w.up.wide
  have odd : belowOdd a (val₂ a l) := fun x hx f => (w.up.odd _ hx f).trans_le (by omega)
  have ev := topEven (show at₂ a l (val₂ a l) from ⟨pos,w.up.zone.bound,rfl⟩) odd
  have even : u%2=0 := by rw [w.sz]; split <;> omega
  have gap : val₂ a l ≠ u+2 := fun e =>
    w.up.gap (inParts.mpr ⟨2,atMem (i:=l) ⟨pos,w.up.zone.bound,e⟩⟩)
  have dist := gapTotal w.up.valid z low w.up.zone.bound odd
  have eq : val₂ a l = u+4 := by omega
  have three := (w.up.top l pos le_rfl (by simpa using eq)).1
  exact stop (by omega) ((tags l low (by omega)).symm.trans three)

theorem BandR31.clusters (w : BandR31 k r p t l u j s a)
    (wt : ∀ i, l < i → i ≤ p → tag a i=typeR31 j s i) :
    firstCl a p=s ∧ (11 ≤ j → secondCl a p=l+1) := by
  have lp := w.up.pos
  have range := w.rangeJ
  have st := w.start
  have ls : l < s := by omega
  have sp : s ≤ p := by omega
  obtain ⟨vp,bp⟩ := w.line lp le_rfl
  have size := w.sz
  have cl : cluster a p s := by
    refine ⟨⟨by omega,sp,bp,?_⟩,?_⟩
    · rw [(w.line ls sp).1,vp]
      unfold valueR31
      split_ifs <;> omega
    intro i lo hi
    rw [wt _ (by omega) hi,wt p lp le_rfl]
    unfold typeR31
    split_ifs <;> omega
  have first : firstCl a p=s := by
    by_cases short : j ≤ 10
    · have eq : s=l+1 := by omega
      subst s
      apply w.firstAtCut cl
      rw [(w.line (i:=l+1) (by omega) lp).1,wt _ lp le_rfl]
      unfold valueR31 typeR31
      split_ifs at size ⊢ <;> omega
    have le : firstCl a p ≤ s := Nat.sInf_le (s:={i | cluster a p i}) cl
    by_contra ne
    have tp := (topCluster (show at₂ a p (val₂ a p) from ⟨by omega,bp,rfl⟩)).2
      (s-1) (by omega) (by omega)
    rw [wt _ (by omega) (by omega),wt _ lp le_rfl] at tp
    unfold typeR31 at tp
    split_ifs at tp <;> omega
  refine ⟨first,?_⟩
  intro long
  unfold secondCl
  rw [first]
  have m : l < s-1 := by omega
  have sm : s-1 ≤ p := by omega
  apply w.firstAtCut
  · refine ⟨⟨by omega,m,(w.line m sm).2,?_⟩,?_⟩
    · rw [(w.line (i:=l+1) (by omega) lp).1,(w.line m sm).1]
      unfold valueR31
      split_ifs <;> omega
    intro i lo hi
    rw [wt i lo (by omega),wt _ m sm]
    unfold typeR31
    split_ifs <;> omega
  intro _
  rw [wt _ m sm]
  unfold typeR31
  split_ifs <;> omega

theorem BandR31.case (w : BandR31 k r p t l u j s a)
    (wt : ∀ i, l < i → i ≤ p → tag a i=typeR31 j s i) :
    smallCase p t a j ∧ insIdx p t a j=u := by
  obtain ⟨first,second⟩ := w.clusters wt
  have lp := w.up.pos
  have st := w.start
  obtain ⟨lo,hi⟩ := w.rangeJ
  have idx : insIdx p t a j=u := by
    have size := w.sz
    have top := (w.line (i:=l+1) (by omega) lp).1
    unfold insIdx
    rw [ite_eq_right (by omega : ¬j ≤ 5)]
    by_cases short : j ≤ 10
    · rw [ite_eq_left short,first,show s=l+1 by omega,top]
      unfold valueR31
      split_ifs at size ⊢ <;> omega
    rw [ite_eq_right short,second (by omega),top]
    unfold valueR31
    split_ifs at size ⊢ <;> omega
  refine ⟨?_,idx⟩
  obtain ⟨v,bp⟩ := w.line lp le_rfl
  have rp : at₂ a p (if j=6 ∨ j=7 then 2*t+4 else 2*t+2) := by
    refine ⟨by omega,bp,?_⟩
    rw [v]
    unfold valueR31
    split_ifs <;> omega
  have tp : tag a p = (if j=6 then 1 else if j≤8 then 2 else 3) := by
    rw [wt _ lp le_rfl]
    unfold typeR31
    split_ifs <;> omega
  have prev (long : 11 ≤ j) :
      at₂ a (firstCl a p-1) (val₂ a (firstCl a p)+6) ∧
      tag a (firstCl a p-1) = (if j=11 then 1 else 2) := by
    rw [first]
    have m : l < s-1 := by omega
    have sp : s ≤ p := by omega
    obtain ⟨x,lim⟩ := w.line m (by omega)
    refine ⟨⟨by omega,lim,?_⟩,?_⟩
    · rw [x,(w.line (i:=s) (by omega) sp).1]
      unfold valueR31
      split_ifs <;> omega
    rw [wt _ m (by omega)]
    unfold typeR31
    split_ifs <;> omega
  interval_cases j
  · exact ⟨rp,tp⟩
  · exact ⟨rp,tp⟩
  · exact ⟨rp,tp⟩
  · have pos : val₂ a (firstCl a p)+2=u := idx
    refine ⟨rp,tp,?_⟩
    rw [show val₂ a (firstCl a p)+4=u+2 by omega]
    exact w.up.gap
  · have pos : val₂ a (firstCl a p)+4=u := idx
    refine ⟨rp,tp,?_,?_⟩
    · rw [pos]
      exact inParts.mpr ⟨1,(w.ten rfl).2⟩
    rw [show val₂ a (firstCl a p)+6=u+2 by omega]
    exact w.up.gap
  · exact ⟨rp,tp,prev le_rfl⟩
  · exact ⟨rp,tp,prev (by decide)⟩

theorem recoverFlat31 (fam : j=6 ∨ j=8 ∨ j=9 ∨ j=11) (w : Local28 k r p t l u j b)
    (sz : u=2*t+4+4*(p-(l+1)))
    (ln : (j=6 ∨ j=8) → ∀ i, l < i → i≤p → at₂ b i (2*t+4+4*(p-i)))
    (single : (j=9 ∨ j=11) → Single28 k r p t l u j (runStart b p) b)
    (f : Feed28 k r t (if j=8 then 0 else p-l) (if j=8 then p-l else 0) 0 (d28 j) u a L)
    (o : Output28 t (if j=8 then 0 else p-l) (if j=8 then p-l else 0) 0 (d28 j) u a b L) :
    BandR31 k r p t l u j (if j=11 then runStart b p else l+1) a := by
  have up := recoverUpper31 w f o
  have pos := w.pos
  have range : j=11 → l+1 < runStart b p ∧ runStart b p ≤ p := by
    intro e
    have := (single (.inr e)).family
    omega
  have low : (2*t,1) ∈ a → j=8 := by
    intro m
    rcases f.kind with h|h
    · exact (h.2.2 m).elim
    have e := h.1
    unfold d28 at e
    split at e <;> omega
  have transfer (i) (m : l < i) (n : i ≤ p) (no : j ≠ 8) :
      (low28 t (p-i),1) ∈ a ∧
      ((low28 t (p-i),2) ∈ b ↔ (low28 t (p-i),2) ∈ a) ∧
      ((low28 t (p-i)+2,2) ∈ b ↔ (low28 t (p-i)+2,2) ∈ a) := by
    have lim : p-i < (if j=8 then 0 else p-l) := by rw [ite_eq_right no];omega
    exact ⟨f.base _ lim,(o.base _ lim).2⟩
  have edge : (2*t,2) ∈ a → j=6 := by
    intro m
    by_contra bad
    by_cases e : j=8
    · have y : d28 j=2 := by simp [d28,e]
      rcases f.kind with h|h
      · omega
      exact h.2.2.2.2 m
    have y := single (by omega)
    have px : at₂ b p (2*t+2) := y.last
    have two := (transfer p pos le_rfl e).2.1.mp
    simp only [low28,Nat.sub_self,mul_zero,add_zero] at two
    exact noClose f.valid m (by omega) (two (atMem px))
  refine ⟨up,by omega,?_,?_,?_,by omega,edge,low⟩
  · split <;> omega
  · split <;> omega
  intro i m n
  by_cases e : j=8
  · subst j
    have old := f.tail (p-i) (by simp;omega)
    have v : valueR31 p t 8 (if (8:ℕ)=11 then runStart b p else l+1) i =
        high28 t (if (8:ℕ)=8 then 0 else p-l) 0 (p-i) := by
      simp [valueR31,high28,not_lt_of_ge (show l+1 ≤ i from m)]
    rw [v]
    norm_num [typeR31,not_lt_of_ge (show l+1 ≤ i from m)] at old ⊢
    exact old
  obtain ⟨one,same,grow⟩ := transfer _ m n e
  by_cases a6 : j=6
  · subst j
    have y := atMem (ln (.inl rfl) i m n)
    rw [show 2*t+4+4*(p-i)=low28 t (p-i)+2 by unfold low28;omega] at y
    simpa [typeR31,valueR31,low28] using And.intro (grow.mp y) one
  have old := single (by omega)
  have y := atMem (old.line i m n)
  have r : (if j=11 then runStart b p else l+1) = runStart b p := by
    have := old.family
    split <;> omega
  rw [r]
  by_cases si : i < runStart b p
  · have j11 : j=11 := by have := old.family;omega
    rw [ite_eq_left si] at y
    simpa [typeR31,valueR31,j11,si,low28] using And.intro (grow.mp y) one
  rw [ite_eq_right si,Nat.add_zero] at y
  have nj : j≠7 := by omega
  simpa [typeR31,valueR31,a6,nj,e,si,low28] using And.intro (same.mp y) one


-- The singleton at c disappears from the second row on separation.
-- Above it the old values move back two units. Below it the index shifts by one.
theorem recoverJoined31 {c : ℕ} (fam : j=7 ∨ j=10 ∨ j=12)
    (w : Joined28 k r p t l u j c b)
    (f : Feed28 k r t (p+1-c) (c-1-l) 1 (d28 j) u a L)
    (o : Output28 t (p+1-c) (c-1-l) 1 (d28 j) u a b L) :
    BandR31 k r p t l u j (if j=12 then c else l+1) a := by
  have lp := w.loc.pos
  have cf := w.family
  have eq := w.size
  refine ⟨recoverUpper31 w.loc f o,by omega,?_,?_,?_,?_,?_,?_⟩
  · split <;> omega
  · rw [ite_eq_left fam]
    omega
  · intro i lo hi
    by_cases lt : i < c
    · have src := f.tail (c-1-i) (by omega)
      have val : valueR31 p t j (if j=12 then c else l+1) i =
          high28 t (p+1-c) 1 (c-1-i) := by
        unfold valueR31 high28
        split_ifs <;> omega
      have ty : typeR31 j (if j=12 then c else l+1) i = 2 := by
        unfold typeR31
        split_ifs <;> omega
      rw [val,ty]
      exact ⟨src.1,by norm_num,fun _ => src.2,by norm_num⟩
    · have idx : p-i < p+1-c := by omega
      have val : valueR31 p t j (if j=12 then c else l+1) i = low28 t (p-i) := by
        unfold valueR31 low28
        split_ifs <;> omega
      have ty : typeR31 j (if j=12 then c else l+1) i = 3 := by
        unfold typeR31
        split_ifs <;> omega
      have mark : (low28 t (p-i),2) ∈ b := by
        have mb := atMem (w.line (i+1) (by omega) (by omega))
        rwa [show p+1-(i+1)=p-i by omega] at mb
      rw [val,ty]
      exact ⟨(o.base _ idx).2.1.mp mark,by norm_num,by norm_num,fun _ => f.base _ idx⟩
  · intro hj
    have target : u = low28 t (p+1-c) := by unfold low28; omega
    rw [target]
    exact ⟨(f.join rfl).1,(f.join rfl).2.1⟩
  · intro m
    have mb := (o.below _ le_rfl 2 (Or.inr rfl)).mpr m
    exact (noClose w.loc.valid mb (by omega) (atMem w.ends.2.1)).elim
  · intro m
    rcases f.kind with ⟨_,_,no⟩|⟨_,_,bad,_⟩
    · exact (no m).elim
    omega


theorem BandR31.done (w : BandR31 k r p t l u j s a) :
    Small k r p t a ∧ midCase p t a j ∧ I p t a=u ∧ cutI p t a=l := by
  have wt := fun i (x : l < i) (y : i ≤ p) => w.starts x y
  have h := w.small wt
  obtain ⟨c,ix⟩ := w.case wt
  obtain ⟨lo,hi⟩ := w.rangeJ
  have e := (lateIndex24 h lo hi c).1.trans ix
  have z := w.up.zone
  have cut : cutI p t a=l := by rw [cutI,e,heightExact24 z.bound z.top z.bot]
  have last : at₂ a (cutI p t a) (I p t a+4) → lastKind false a (cutI p t a) 1 := by
    rw [cut,e]
    exact w.up.last
  refine ⟨h,?_,e,cut⟩
  interval_cases j <;> exact ⟨lo,hi,c,last⟩

theorem massR31 (ex : exchange a b L ((2*t+1)::L.map (·+2)))
    (len : L.length+cutD p t b=p) : decSize p t b a := by
  obtain ⟨r,e,g⟩ := ex
  have sum (L : List ℕ) : (L.map (·+2)).sum=L.sum+2*L.length := by
    induction L with
    | nil => simp
    | cons v t ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      omega
  constructor
  · rw [weight,weight,e.sum_eq,g.sum_eq,List.sum_append,List.sum_append,List.sum_cons,sum]
    omega
  have aa := e.length_eq
  have bb := g.length_eq
  simp only [parts,List.length_append,List.length_cons,List.length_map] at aa bb
  omega

theorem backTargetR31 (w : BandR31 k r p t (cutD p t b) (D p t b) j s a)
    (ex : exchange a b (sepTargets p t j b) ((2*t+1)::(sepTargets p t j b).map (·+2)))
    (n : (sepTargets p t j b).length+cutD p t b=p) :
    separateOdd p t j b a ∧ Small k r p t a ∧ midCase p t a j ∧
      I p t a=D p t b ∧ decSize p t b a := by
  obtain ⟨h,s,e,_⟩ := w.done
  refine ⟨?_,h,s,e,massR31 ex n⟩
  obtain ⟨r,f,g⟩ := ex
  exact ⟨r,g,f⟩

theorem separateR31 (par : parameters k r) (h : EqualC k r p t b)
    (lo : 6 ≤ j) (hi : j ≤ 12) (s : equalCase p t b j) :
    ∃ a, separateOdd p t j b a ∧ Small k r p t a ∧ midCase p t a j ∧
       I p t a=D p t b ∧ decSize p t b a := by
  by_cases fam : j=6 ∨ j=8 ∨ j=9 ∨ j=11
  · obtain ⟨out,w,sz,ln,single⟩ := fromFlat31 par h s fam
    obtain ⟨a,f,o⟩ := out.ready par
    have e := recoverFlat31 fam w sz ln single f o
    refine ⟨a,backTargetR31 e o.ex ?_⟩
    have lp := w.pos
    have sup : j=11 → cutD p t b < runStart b p ∧ runStart b p ≤ p := by
      intro x
      have := (single (.inr x)).family
      omega
    rcases fam with ej|ej|ej|ej <;> subst j <;>
      simp [sepTargets,Audit.A8199.segment] <;> omega
  have f' : j=7 ∨ j=10 ∨ j=12 := by omega
  obtain ⟨out,w⟩ := fromJoin31 par h s f'
  obtain ⟨a,f,o⟩ := out.ready par
  have e := recoverJoined31 f' w f o
  refine ⟨a,backTargetR31 e o.ex ?_⟩
  have lp := w.loc.pos
  have ss := w.family
  rcases f' with ej|ej|ej <;> subst j <;>
    simp [sepTargets,Audit.A8199.segment] at ss ⊢ <;> omega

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


theorem splitTop (n : ℕ) (ord : a.Pairwise before) :
    ∃ x y : Shape, a = x ++ y ∧ (∀ z ∈ x, n < z.1) ∧ ∀ z ∈ y, z.1 ≤ n := by
  induction a with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons z a ih =>
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp ord
    by_cases e : n < z.1
    · obtain ⟨x,y,eq,hx,hy⟩ := ih tl
      exact ⟨z::x,y,by simp [eq],by simpa using And.intro e hx,hy⟩
    refine ⟨[],z::a,rfl,by simp,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · omega
    exact (hd w hw).1.trans (by omega)


-- At the boundary, 2t+2 can only have mark 2 and cannot coexist with 2t+4.
structure Window (p t : ℕ) (a : Shape) : Prop where
  left : aboveAt a p (2*t+4)
  only : ∀ v, (2*t+2,v) ∈ a → v=2
  gap : 2*t+2 ∈ parts a → 2*t+4 ∉ parts a

theorem window (par : parameters k r) (h : EqualC k r p t a) (lo : 1 ≤ j) (hi : j ≤ 5)
    (s : equalCase p t a j) : Window p t a := by
  have big : aboveAt a p (2*t+4) := by
    have inc : at₂ a p (2*t+6) → aboveAt a p (2*t+4) :=
      fun f => Or.inr (by have := f.2.2; omega)
    interval_cases j
    · change aboveAt a p (2*t+8) at s
      unfold aboveAt at *
      omega
    · exact inc s.1
    · exact inc s.1
    · exact inc s.1
    exact Or.inr s.1.2.2.ge
  by_cases le : j ≤ 3
  · have g := earlyEqual par h lo le s
    exact ⟨big,(g.2.1 le).1,fun m n => g.1 ⟨m,n⟩⟩
  have no := midEqual par h (by omega) hi s
  exact ⟨big,fun v m => (no (inParts.mpr ⟨v,m⟩)).elim,fun m => (no m).elim⟩

theorem takeSingle (ord : a.Pairwise before)
    (m : (u,v) ∈ a) (only : ∀ n, (u,n) ∈ a → n=v) :
    ∃ x y : Shape, a=x++((u,v)::y) ∧ (∀ z ∈ x, u<z.1) ∧ (∀ z ∈ y, z.1<u) := by
  obtain ⟨x,y,eq⟩ := List.append_of_mem m
  rw [eq] at ord
  obtain ⟨_,tl,lt⟩ := List.pairwise_append.mp ord
  refine ⟨x,y,eq,?_,?_⟩
  · rintro ⟨w,i⟩ hz
    have z := lt _ hz (u,v) (by simp)
    have le : u ≤ w := z.1
    by_contra bad
    have e : w=u := by dsimp at bad; omega
    subst w
    have vi : v < i := (z.2.1 rfl).2
    have := only i (by rw [eq]; simp [hz])
    omega
  rintro ⟨w,i⟩ hz
  have z := (List.pairwise_cons.mp tl).1 _ hz
  have le : w ≤ u := z.1
  by_contra bad
  have e : w=u := by dsimp at bad; omega
  subst w
  have vi : i < v := (z.2.1 rfl).2
  have := only i (by rw [eq]; simp [hz])
  omega

theorem openWindow (h : EqualC k r p t a) (w : Window p t a) :
    ∃ (x y : Shape) (d : ℕ),
      a=x++((if 2*t+2 ∈ parts a then [(2*t+2,2)] else []) ++ ((2*t+1,d)::y)) ∧
      (∀ z ∈ x, 2*t+4 ≤ z.1) ∧ (∀ z ∈ y, z.1 ≤ 2*t) := by
  obtain ⟨d,md⟩ := inParts.mp h.largest.1
  have top : ∃ x z : Shape, a=x++((if 2*t+2 ∈ parts a then [(2*t+2,2)] else []) ++ z)
      ∧ (∀ v ∈ x, 2*t+2 < v.1) ∧ (∀ v ∈ z, v.1 < 2*t+2) := by
    by_cases m : 2*t+2 ∈ parts a
    · obtain ⟨v,hv⟩ := inParts.mp m
      have := w.only v hv
      subst v
      obtain ⟨x,y,eq,hi,lo⟩ := takeSingle h.valid.ordered hv w.only
      exact ⟨x,y,by rw [ite_eq_left m]; exact eq,hi,lo⟩
    obtain ⟨x,y,eq,hi,lo⟩ := splitTop (2*t+2) h.valid.ordered
    refine ⟨x,y,by rw [ite_eq_right m]; exact eq,hi,?_⟩
    rintro ⟨u,v⟩ mem
    have le : u ≤ 2*t+2 := lo _ mem
    change u < 2*t+2
    by_contra bad
    have e : u=2*t+2 := by omega
    subst u
    exact m (inParts.mpr ⟨v,by rw [eq];simp [mem]⟩)
  obtain ⟨x,z,eq,hx,hz⟩ := top
  have high (v) (m : v ∈ x) : 2*t+4 ≤ v.1 := by
    have := hx v m
    by_contra! bad
    have := h.largest.2 v (by rw [eq];simp [m]) (by omega)
    omega
  have mz : (2*t+1,d) ∈ z := by
    have ne : (2*t+1,d) ∉ x := by
      intro f
      have : 2*t+2 < 2*t+1 := hx _ f
      omega
    rw [eq] at md
    by_cases seen : 2*t+2 ∈ parts a <;> simpa [seen,ne] using md
  cases z with
  | nil => simp at mz
  | cons v y =>
    have ord := h.valid.ordered
    rw [eq] at ord
    have first := (List.pairwise_cons.mp
      (List.pairwise_append.mp (List.pairwise_append.mp ord).2.1).2.1).1
    have e : v=(2*t+1,d) := by
      rcases List.mem_cons.mp mz with e|m
      · exact e.symm
      have cmp := first _ m
      have le : 2*t+1 ≤ v.1 := cmp.1
      have := hz v (by simp)
      have : v.1%2=0 := (cmp.2.1 (show 2*t+1=v.1 by omega)).1
      omega
    subst v
    refine ⟨x,y,d,eq,high,?_⟩
    intro v mv
    have cmp := first v mv
    have le : v.1 ≤ 2*t+1 := cmp.1
    have ne : v.1 ≠ 2*t+1 := by
      intro e
      have : (2*t+1)%2=0 := (cmp.2.1 e).1
      omega
    omega


-- Remove the unique largest odd part, restoring the mark on 2t+2 if present.
structure Back (t d : ℕ) (a b : Shape) : Prop where
  perm : (parts a).Perm ((2*t+1) :: parts b)
  ord : b.Pairwise before
  odd : (2*t+1,d) ∈ a
  mem : ∀ v n, (v,n) ∈ b ↔
    (v=2*t+2 ∧ n=1 ∧ 2*t+2 ∈ parts a) ∨ ((v,n) ∈ a ∧ v≠2*t+1 ∧ v≠2*t+2)
  rows : ∃ X Y Z : List ℕ, row a 2=X++Z ∧ row b 2=X++Y ∧
    (∀ z ∈ X, 2*t+4 ≤ z) ∧ (∀ z ∈ Y, z ≤ 2*t) ∧ (∀ z ∈ Z, z ≤ 2*t+2)

theorem makeBack (par : parameters k r) (h : EqualC k r p t a) (w : Window p t a) :
    ∃ d b, Back t d a b := by
  obtain ⟨x,y,d,eq,hx,hy⟩ := openWindow h w
  let b := x ++ ((if 2*t+2 ∈ parts a then [(2*t+2,1)] else []) ++ y)
  let z := (if 2*t+2 ∈ parts a then [(2*t+2,2)] else []) ++ ((2*t+1,d)::y)
  have form : a=x++z := eq
  have odd : (2*t+1,d) ∈ a := by rw [eq];simp
  have xin (v) (m : v ∈ x) : v ∈ a := by rw [eq];simp [m]
  have yin (v) (m : v ∈ y) : v ∈ a := by rw [eq];simp [m]
  have ox := h.valid.ordered
  rw [eq] at ox
  obtain ⟨ox,ot,_⟩ := List.pairwise_append.mp ox
  have oy := (List.pairwise_cons.mp (List.pairwise_append.mp ot).2.1).2
  refine ⟨d,b,?_,?_,odd,?_,?_⟩
  · rw [eq]
    by_cases e : 2*t+2 ∈ parts a
    · simp only [b,e,ite_true]; simp [parts]
      exact (List.Perm.append_left _ (List.Perm.swap _ _ _)).trans List.perm_middle
    simp only [b,e,ite_false]; simp [parts]
  · apply List.pairwise_append.mpr
    refine ⟨ox,?_,?_⟩
    · by_cases e : 2*t+2 ∈ parts a
      · simp only [e,ite_true,List.cons_append,List.nil_append]
        refine List.pairwise_cons.mpr ⟨?_,oy⟩
        obtain ⟨n,m⟩ := inParts.mp e
        have := w.only n m
        have := prove_claim_7 k r par a h.valid t d n odd m
        have : 0 < d := (h.valid.bounds _ odd).2.1
        have ed : d=1 := by omega
        subst d
        rintro ⟨v,i⟩ mv
        have le : v ≤ 2*t := hy _ mv
        dsimp [before]
        refine ⟨by omega,by omega,?_⟩
        intro ei
        subst i
        have := separated h.valid odd (yin _ mv) (by omega)
        omega
      simpa [e] using oy
    intro g mg v mv
    have ge := hx g mg
    rcases List.mem_append.mp mv with mv|mv
    · by_cases e : 2*t+2 ∈ parts a
      · simp [e] at mv
        subst v
        have ne : g.1 ≠ 2*t+4 := by
          intro eg
          apply w.gap e
          rw [←eg]
          exact List.mem_map_of_mem (xin g mg)
        dsimp [before]
        omega
      simp [e] at mv
    have := hy v mv
    unfold before
    omega
  · intro v n
    have above (f : (v,n) ∈ x) : 2*t+4 ≤ v := hx _ f
    have below (f : (v,n) ∈ y) : v ≤ 2*t := hy _ f
    have old : (v,n) ∈ a ∧ v≠2*t+1 ∧ v≠2*t+2 ↔ (v,n) ∈ x ∨ (v,n) ∈ y := by
      constructor
      · rintro ⟨hv,ne,ne'⟩
        rw [eq] at hv
        by_cases e : 2*t+2 ∈ parts a <;> simpa [e,ne,ne'] using hv
      rintro (hv|hv)
      · exact ⟨xin _ hv,by have := above hv; omega⟩
      exact ⟨yin _ hv,by have := below hv; omega⟩
    rw [old]
    by_cases e : 2*t+2 ∈ parts a <;> simp [b,e,or_left_comm]
  refine ⟨row x 2,row y 2,row z 2,?_,?_,fun v m => hx (v,2) (inRow.mp m),
    fun v m => hy (v,2) (inRow.mp m),?_⟩
  · rw [form];simp [row]
  · by_cases e : 2*t+2 ∈ parts a <;> simp [b,e,row]
  intro v m
  have m' := inRow.mp m
  rcases List.mem_append.mp m' with mo|mo
  · by_cases e : 2*t+2 ∈ parts a
    · simp [e] at mo
      omega
    simp [e] at mo
  rcases List.mem_cons.mp mo with eqv|mem
  · have : v=2*t+1 := congrArg Prod.fst eqv
    omega
  have : v ≤ 2*t := hy _ mem
  omega


theorem Back.keep (e : Back t d a b) (m : (v,n) ∈ a) (f : v≠2*t+1) (g : v≠2*t+2) :
    (v,n) ∈ b := (e.mem _ _).mpr (Or.inr ⟨m,f,g⟩)

theorem Back.valid (par : parameters k r) (h : EqualC k r p t a) (w : Window p t a)
    (e : Back t d a b) : C k r b := by
  refine ⟨e.ord,?_,?_⟩
  · rintro ⟨v,n⟩ m
    rcases (e.mem _ _).mp m with ⟨rfl,rfl,_⟩|⟨m,_⟩
    · obtain ⟨_,_⟩ := par
      dsimp
      omega
    exact h.valid.bounds _ m
  rintro ⟨v,n⟩ m i pi li
  change i < n at li
  rcases (e.mem _ _).mp m with ⟨rfl,rfl,_⟩|⟨m,no,ne⟩
  · omega
  obtain ⟨u,mu,l,g⟩ := h.valid.least _ m i pi li
  change u ≤ v at l
  change v < u+2+(1-v%2) at g
  have ev (ge : 2*t+2 ≤ v) : v%2=0 := by
    by_contra ng
    have : v < 2*t+2 := h.largest.2 _ m (by dsimp;omega)
    omega
  refine ⟨u,e.keep mu ?_ ?_,l,g⟩
  · intro eu
    have := ev (by omega)
    omega
  intro eu
  subst u
  have := ev l
  have eq : v=2*t+4 := by omega
  exact w.gap (inParts.mpr ⟨i,mu⟩) (inParts.mpr ⟨n,eq ▸ m⟩)

theorem Back.below (h : EqualC k r p t a) (e : Back t d a b) : belowOdd b (2*t+1) := by
  rintro ⟨v,n⟩ m odd
  change v%2=1 at odd
  change v < 2*t+1
  rcases (e.mem _ _).mp m with ⟨rfl,_⟩|⟨m,ne,_⟩
  · omega
  have : v < 2*t+2 := h.largest.2 _ m odd
  omega

theorem Back.lower (h : EqualC k r p t a) (w : Window p t a) (e : Back t d a b)
    (f : at₂ b (p+1) (2*t)) : low b (p+1) := by
  have m : (2*t,2) ∈ a := by
    rcases (e.mem _ _).mp (atMem f) with ⟨bad,_⟩|⟨m,_⟩
    · omega
    exact m
  have no : (2*t,1) ∉ b := by
    intro seen
    have one : (2*t,1) ∈ a := by
      rcases (e.mem _ _).mp seen with ⟨bad,_⟩|⟨m,_⟩
      · omega
      exact m
    have pos : 0 < d := (h.valid.bounds _ e.odd).2.1
    have := h.mark d e.odd
    have l : d=1 ∨ d=2 := by omega
    rcases l with rfl|rfl
    · have := separated h.valid e.odd one (by omega)
      omega
    have := separated h.valid e.odd m (by omega)
    omega
  have up : (2*t+2,1) ∉ b := by
    intro seen
    rcases (e.mem _ _).mp seen with ⟨_,_,f⟩|⟨_,_,bad⟩
    · obtain ⟨n,mn⟩ := inParts.mp f
      have := w.only n mn
      subst n
      exact noClose h.valid m (by omega) mn
    contradiction
  have lo : belowOdd b (2*t) := by
    intro v mv odd
    have := e.below h v mv odd
    omega
  simp only [low,tag,start,f.2.2,lo,no,up,not_true_eq_false,ite_false,false_and]
  split <;> norm_num

structure Prefix (p t : ℕ) (a b : Shape) : Prop where
  front : ∀ i, 0 < i → i ≤ p → val₂ b i = val₂ a i
  size : height b (2*t+2) = p

structure Ready (p t : ℕ) (a : Shape) : Prop where
  left : aboveAt a p (2*t+4)

theorem frontGet {X Y : List ℕ} (eq : row a 2=X++Y) (z : 0 < i) (le : i ≤ X.length) :
    val₂ a i = X[i-1]'(by omega) := by
  rw [val₂,eq,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
  rfl

theorem Back.small (par : parameters k r) (h : EqualC k r p t a) (w : Window p t a)
    (e : Back t d a b) : Small k r p t b ∧ Ready p t b ∧ Prefix p t a b := by
  obtain ⟨X,Y,Z,ra,rb,hx,hy,hz⟩ := e.rows
  have l : X.length = p := by
    have ll : p ≤ X.length := by
      by_contra! bad
      have big : 2*t+4 ≤ val₂ a p := w.left.resolve_left (by omega)
      have low : val₂ a p ∈ Z := by
        rw [valGet (by omega) h.limit]
        simp only [ra,List.getElem_append_right (show X.length ≤ p-1 by omega)]
        exact List.getElem_mem _
      have := hz _ low
      omega
    by_contra ne
    have big := hx _ (show val₂ a (p+1) ∈ X by
      rw [frontGet ra (by omega) (by omega)]
      exact List.getElem_mem _)
    have := h.right
    omega
  have size : height b (2*t+2) = p := by
    have h₁ : X.filter (2*t+2 < ·) = X := List.filter_eq_self.mpr (by
      intro v m
      simpa using (show 2*t+2 < v by have := hx _ m; omega))
    have h₂ : Y.filter (2*t+2 < ·) = [] := List.filter_eq_nil_iff.mpr (by
      intro v m
      have := hy v m
      simp; omega)
    simp [height,rb,h₁,h₂,l]
  have eq (i) (z : 0 < i) (le : i ≤ p) : val₂ b i = val₂ a i := by
    rw [frontGet ra z (by omega),frontGet rb z (by omega)]
  have big (z : 0 < p) : 2*t+4 ≤ val₂ b p := by
    rw [eq _ z le_rfl]
    exact w.left.resolve_left (by omega)
  refine ⟨⟨e.valid par h w,e.below h,by rw [n₂,rb,List.length_append,l];omega,?_,?_,?_,
    e.lower h w⟩,⟨Or.imp_right big (Nat.eq_zero_or_pos p)⟩,eq,size⟩
  · exact Or.imp_right (fun z => le_trans (by omega) (big z)) (Nat.eq_zero_or_pos p)
  · rw [val₂,rb,List.getElem?_append_right (by omega)]
    rw [Nat.add_sub_cancel,←l,Nat.sub_self]
    cases Y with
    | nil => simp
    | cons y Y =>
      have := hy y (by simp)
      simpa using (show y < 2*t+1 by omega)
  intro f
  have := big f.1
  have := f.2.2
  omega


theorem Ready.big (h : Small k r p t a) (rdy : Ready p t a)
    (z : 0 < i) (l : i ≤ p) : 2*t+4 ≤ val₂ a i := by
  have := spanGap h.valid z l h.limit
  have := rdy.left.resolve_left (show p≠0 by omega)
  omega


theorem chainTag (h : Small k r p t a) (rdy : Ready p t a)
    (top : high a p) (ci : chain a p i) : tag a i = tag a p := by
  have pos := ci.1
  have le := ci.2.1
  have bound := rdy.big h (by omega) (le_refl p)
  have lo (v) (ge : 2*t+1 ≤ v) : belowOdd a v := fun z hz o => (h.odd z hz o).trans_le ge
  have aux (m n : ℕ) (eq : p=n+m) (cn : chain a p n) : tag a n=tag a p := by
    induction m generalizing n with
    | zero => rw [show n=p by omega]
    | succ m ih =>
      obtain ⟨nxt,v⟩ := chainNext h.valid cn (lo _ (by omega)) (by omega)
      have w := ih (n+1) (by omega) nxt
      obtain ⟨z,l,lim,r⟩ := nxt
      have f : at₂ a (n+1) (val₂ a (n+1)) := ⟨z,l.trans lim,rfl⟩
      have g : at₂ a n (val₂ a (n+1)+4) := ⟨cn.1,by omega,v⟩
      have ev : val₂ a (n+1)%2=0 := by
        by_contra bad
        have : val₂ a (n+1)<2*t+1 := h.odd _ (atMem f) (by dsimp;omega)
        omega
      rcases top with two|three
      · rw [two] at w ⊢
        have wt : (val₂ a (n+1)+2,1) ∈ a ∧ (start a n).2 ≠ val₂ a (n+1)+2 := by
          simp only [tag,start,lo (val₂ a (n+1)) (by omega),not_true_eq_false,ite_false] at w
          split_ifs at w with _ eq <;> norm_num at w
          exact eq
        have absent : (val₂ a (n+1)+4,1) ∉ a := by
          intro zz
          have := separated h.valid zz wt.1 (by omega)
          omega
        have no : (val₂ a (n+1)+4-1,1) ∉ a := by
          intro zz
          have : val₂ a (n+1)+4-1 < 2*t+1 := h.odd _ zz (by dsimp;omega)
          omega
        cases n with
        | zero => exact (Nat.lt_irrefl _ g.1).elim
        | succ n =>
          have nm := wt.2
          simp only [tag,start,g.2.2,lo (val₂ a (n+1+1)+4) (by omega),not_true_eq_false,ite_false,absent,no] at nm ⊢
          split_ifs at nm ⊢ <;> norm_num at nm
          omega
      rw [three] at w ⊢
      have x1 := (selfTag f (lo _ (by omega))).mp w
      have absent : (val₂ a (n+1)+2,1) ∉ a := by
        intro zz
        have := separated h.valid zz x1 (by omega)
        omega
      apply (selfTag g (lo _ (by omega))).mpr
      exact blockFour h.valid (lo _ (by omega)) ev absent (atMem g) (by decide) (by decide)
  exact aux (p-i) i (by omega) ci

theorem blockChain (h : Small k r p t a) (rdy : Ready p t a)
    (kind : kindAt false a l p d) (pick : d=1 ∨ d=4) (ci : chain a p i) :
    (d=1 → tag a i=3 ∧ occurs a i) ∧
    (d=4 → tag a i=2 ∧ 2 ≤ (parts a).count (val₂ a i+2)) := by
  obtain ⟨z,lim,B,lay,eq⟩ := kind
  have top := blockProp lay z lim eq
  have hi : high a p := pick.elim (fun e => Or.inr (top.1 e).1) (fun e => Or.inl (top.2.2 e).1)
  have bound := rdy.big h z le_rfl
  have lo : belowOdd a (val₂ a p) := fun w m o => (h.odd w m o).trans_le (by omega)
  have aux (m n : ℕ) (e : p=n+m) (cn : chain a p n) : (B n).2.2=d := by
    induction m generalizing n with
    | zero => rwa [show n=p by omega]
    | succ m ih =>
      obtain ⟨nxt,v⟩ := chainNext h.valid cn lo (by omega)
      have ne := ih (n+1) (by omega) nxt
      have atn := blockProp lay (show 0 < n+1 by omega) (by omega) ne
      have good : Good a (n+1) := pick.elim (fun e => Or.inl (atn.1 e)) (fun e => Or.inr (atn.2.2 e))
      have same := (chainTag h rdy hi cn).trans (chainTag h rdy hi nxt).symm
      obtain ⟨u,j,w,defn,le,bj,_,f,all,best⟩ := lay n cn.1 (by omega)
      rcases bj.eq_or_lt with eqj|lt
      · subst j
        have extend : chainAt a u (n+1) := by
          obtain ⟨pos,_,_,rel⟩ := f.1
          exact ⟨pos,by omega,nxt.2.1.trans h.limit,by omega⟩
        obtain ⟨j',f'⟩ := extendBlock f extend same good
        have bound : n+1 ≤ n := best (n+1) j' (by omega) f'
        omega
      rw [defn]
      rwa [all (n+1) (by omega) lt] at ne
  have here := blockProp lay ci.1 (ci.2.1.trans lim) (aux (p-i) i (by have := ci.2.1;omega) ci)
  exact ⟨here.1,here.2.2⟩



theorem Back.same (e : Back t d a b) (l : 2*t+2 < v) : (v,n) ∈ b ↔ (v,n) ∈ a := by
  rw [e.mem]
  simp [show v≠2*t+1 by omega,show v≠2*t+2 by omega]

theorem Back.fixStart (h : Small k r p t b) (rdy : Ready p t b) (e : Back t d a b)
    (w : EqualC k r p t a) (q : Prefix p t a b) (le : i ≤ p) : start b i = start a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := rdy.big h (by omega) le
    rw [q.front _ (by omega) le] at g
    have top : belowOdd a (val₂ a (i+1)) := fun z hz o => (w.largest.2 z hz o).trans_le (by omega)
    have newTop : belowOdd b (val₂ a (i+1)) :=
      fun z hz o => (h.odd z hz o).trans_le (by omega)
    rw [start,start,q.front _ (by omega) le,ih (by omega)]
    simp only [newTop,top,e.same (n:=1) (v:=val₂ a (i+1)) (by omega),
      e.same (n:=1) (v:=val₂ a (i+1)+2) (by omega),
      e.same (n:=1) (v:=val₂ a (i+1)-1) (by omega)]

theorem Prefix.chainOld (h : EqualC k r p t a) (q : Prefix p t a b)
    (ci : chain b p i) : chain a p i := by
  obtain ⟨z,l,_,e⟩ := ci
  rw [q.front _ z l,q.front _ (by omega) le_rfl] at e
  exact ⟨z,l,h.limit,e⟩

theorem Prefix.chainNew (h : Small k r p t b) (q : Prefix p t a b)
    (ci : chain a p i) : chain b p i := by
  obtain ⟨z,l,_,e⟩ := ci
  exact ⟨z,l,h.limit,by rwa [q.front _ z l,q.front _ (by omega) le_rfl]⟩

theorem Back.count (e : Back t d a b) (q : Prefix p t a b) (h : Small k r p t b)
    (rdy : Ready p t b) (ci : chain b p i) :
    (parts b).count (val₂ b i + 2) = (parts a).count (val₂ a i + 2) := by
  obtain ⟨z,l,_⟩ := ci
  have ge := rdy.big h z l
  rw [q.front _ z l] at ge ⊢
  rw [e.perm.count_eq]
  simp only [List.count_cons,beq_iff_eq,show 2*t+1 ≠ val₂ a i + 2 by omega,ite_false,Nat.add_zero]



-- A new block may start with a singleton unless the previous block must extend.
theorem blockOne (h : Small k r p t a) (w : Ready p t a) (pos : 0 < i) (le : i ≤ p)
    (fresh : 0 < i-1 → tag a (i-1)=1 → val₂ a (i-1)=val₂ a i+4 → tag a i=1 → False) :
    ∃ d, blockKind false a i i d := by
  have ci : chainAt a i i := ⟨pos,le_rfl,le.trans h.limit,by simp⟩
  have ge := w.big h pos le
  have ev : val₂ a i % 2=0 := by
    by_contra bad
    have : val₂ a i < 2*t+1 := h.odd _ (valMem pos (le.trans h.limit)) (by dsimp;omega)
    omega
  have lo : belowOdd a (val₂ a i) := fun z m e => (h.odd z m e).trans_le (by omega)
  have no : (val₂ a i-1,1) ∉ a := by
    intro m
    have : val₂ a i-1 < 2*t+1 := h.odd _ m (by dsimp;omega)
    omega
  have all {P : ℕ → Prop} (q : P i) : intervalAll i i P := by
    intro j l u
    rwa [le_antisymm u l]
  have g : tag a i = 3 ∨ tag a i = 2 ∨
      tag a i=1 := by
    cases i with
    | zero => omega
    | succ i =>
      simp only [tag,start,lo,no,not_true_eq_false,ite_false]
      split_ifs <;> norm_num
  rcases g with z|z|z
  · by_cases m : occurs a i
    · exact ⟨1,ci,all ⟨z,m⟩⟩
    by_cases y : (val₂ a i-4,1) ∈ a
    · exact ⟨3,ci,all z,m,y⟩
    exact ⟨2,ci,all z,m,y⟩
  · by_cases big : 2 ≤ (parts a).count (val₂ a i+2)
    · exact ⟨4,ci,all ⟨z,big⟩⟩
    exact ⟨5,ci,all (Or.inr z),by omega⟩


  have gap : val₂ a i+2 ∉ parts a := by
    intro seen
    obtain ⟨d,m⟩ := inParts.mp seen
    have pos' : 0 < d := (h.valid.bounds _ m).2.1
    have up := forcedMark h.valid (u:=val₂ a i)
      (fun y my o => (h.odd y my o).trans_le (by omega)) ev m (d:=1) (by decide) pos' (by
        intro u
        have := (selfTag (show at₂ a i (val₂ a i) from ⟨pos,le.trans h.limit,rfl⟩) lo).mpr u
        omega)
    have prev : (start a (i-1)).2 = val₂ a i+2 := by
      by_contra free
      have succ : i-1+1=i := by omega
      have g : high a (i-1+1) := upTag (by rwa [succ]) (by rwa [succ]) (by rwa [succ])
      rw [succ] at g
      exact disjointTags (Or.inr z) g
    have pi : 0 < i-1 := by
      by_contra bad
      rw [show i-1=0 by omega,start] at prev
      dsimp at prev
      omega
    have dist := strideFour h.valid pi (show i-1 < i by omega) (le.trans h.limit) lo
    have bound := matchRange (a:=a) pi (fun y my o => (h.odd y my o).trans_le (by omega))
    exact fresh pi (bound.2 (by omega)) (by omega) z
  exact ⟨5,ci,all (Or.inl z),by simp [List.count_eq_zero_of_not_mem gap]⟩


-- An index matched two steps below itself can be forced to continue the previous block.
theorem layoutDown (h : Small k r p t a) (w : Ready p t a) : ∃ B, layout false a p B := by
  let fresh := fun x : ℕ =>
    0 < x → tag a x=1 → val₂ a x=val₂ a (x+1)+4 → tag a (x+1)=1 → False
  have aux (n x) (b : p ≤ x+n) (ok : fresh x) :
      ∃ B : Blocks, ∀ m, x < m → m ≤ p →
        ∃ i j d, B m=(i,j,d) ∧ x < i ∧ i ≤ m ∧ m ≤ j ∧ j ≤ p ∧ blockKind false a i j d ∧
          (intervalAll i j fun r => B r = (i,j,d)) ∧
          ∀ u v, u ≤ p → blockKind false a i u v → u ≤ j := by
    induction n generalizing x with
    | zero => exact ⟨fun _ => (0,0,0),fun m z l => by omega⟩
    | succ n ih =>
      by_cases endp : p ≤ x
      · exact ⟨fun _ => (0,0,0),fun m z l => by omega⟩
      let P := fun j => ∃ d, blockKind false a (x+1) j d
      let j := Nat.findGreatest P p
      have first : P (x+1) := blockOne h w (by omega) (by omega) (by simpa [fresh] using ok)
      have hj : x+1 ≤ j := Nat.le_findGreatest (by omega) first
      have jp : j ≤ p := Nat.findGreatest_le _
      obtain ⟨d,blk⟩ := show P j from Nat.findGreatest_spec (by omega) first
      have best (u v) (up : u ≤ p) (f : blockKind false a (x+1) u v) : u ≤ j :=
        Nat.le_findGreatest up (show P u from ⟨v,f⟩)
      by_cases last : j=p
      · exact ⟨fun _ => (x+1,j,d),fun m z l =>
          ⟨x+1,j,d,rfl,by omega,z,by omega,jp,blk,fun _ _ _ => rfl,best⟩⟩
      have next : fresh j := by
        intro pos one val two
        have dc : d=5 := by
          have info := blk.2
          simp only [Bool.false_eq_true,ite_false] at info
          split at info
          · have := (info j hj le_rfl).1
            omega
          · have := info.1 j hj le_rfl
            omega
          · have := info.1 j hj le_rfl
            omega
          · have := (info j hj le_rfl).1
            omega
          · rfl
          contradiction
        subst d
        have old : intervalAll (x+1) j (fun h => tag a h=1 ∨ tag a h=2) ∧
            (parts a).count (val₂ a (x+1)+2) ≤ 1 := blk.2
        have ch : chainAt a (x+1) (j+1) := by
          have rel := blk.1.2.2.2
          have := h.limit
          exact ⟨by omega,by omega,by omega,by omega⟩
        have absurd := best (j+1) 5 (by omega)
          ⟨ch,intervalStep old.1 (Or.inl two),old.2⟩
        omega
      obtain ⟨B,hb⟩ := ih j (by omega) next
      refine ⟨fun m => if m ≤ j then (x+1,j,d) else B m,?_⟩
      intro m z l
      by_cases up : m ≤ j
      · exact ⟨x+1,j,d,ite_eq_left up,by omega,z,up,jp,blk,fun _ _ le => ite_eq_left le,best⟩
      obtain ⟨u,v,g,eq,ju,um,mv,vp,f,all,maxi⟩ := hb m (by omega) l
      refine ⟨u,v,g,(ite_eq_right up).trans eq,by omega,um,mv,vp,f,?_,maxi⟩
      intro i lo hi
      exact (ite_eq_right (show ¬i ≤ j by omega)).trans (all i lo hi)
  obtain ⟨B,hb⟩ := aux p 0 (by omega) (fun hz => by omega)
  refine ⟨B,?_⟩
  intro m z l
  obtain ⟨i,j,d,eq,_,im,mj,jp,f,all,best⟩ := hb m z l
  exact ⟨i,j,d,eq,im,mj,jp,f,all,best⟩


def K (p t : ℕ) (a : Shape) := kindAt false a (cutI p t a) p

theorem cutTop (q : Prefix p t a b) (early : ∃ j, j ≤ 5 ∧ smallCase p t b j) :
    cutI p t b = p := by
  obtain ⟨j,l,m⟩ := early
  have le : sInf {j | smallCase p t b j} ≤ 5 :=
    (Nat.sInf_le (s:={j | smallCase p t b j}) (m:=j) m).trans l
  rw [cutI,I,insIdx,ite_eq_left le]
  exact q.size

theorem cutSix (q : Prefix p t a b) (f : at₂ b p (2*t+6))
    (seen : 2*t+2 ∈ parts b → tag b p=3) : cutI p t b = p := by
  apply cutTop q
  by_cases first : high b p ∧ ¬many b (2*t+6)
  · exact ⟨1,by decide,Or.inr f.2.2.ge,fun _ => first⟩
  have large (hi : high b p) : many b (2*t+6) := by
    by_contra no
    exact first ⟨hi,no⟩
  by_cases m : 2*t+2 ∈ parts b
  · exact ⟨3,by decide,f,seen m,m,large (Or.inr (seen m))⟩
  exact ⟨2,by decide,f,m,large⟩

-- Read the type of the last block in the greedy layout.
theorem classify (h : Small k r p t a) (w : Ready p t a) (pos : 0 < p) (cut : cutI p t a=p) :
    (K p t a 1 ∧ tag a p=3) ∨
    (K p t a 2 ∧ tag a p=3 ∧ ∃ i, chain a p i ∧ ¬occurs a i) ∨
    (K p t a 3 ∧ tag a p=3 ∧ (val₂ a p-4,1) ∈ a ∧ ∃ i, chain a p i ∧ ¬occurs a i) ∨
    (K p t a 4 ∧ tag a p=2) ∨
    (K p t a 5 ∧ (tag a p=1 ∨ tag a p=2) ∧
      ∃ i, chain a p i ∧ (parts a).count (val₂ a i+2) ≤ 1) := by
  obtain ⟨B,lay⟩ := layoutDown h w
  obtain ⟨i,j,d,eq,l,u,m,f,_⟩ := lay p pos le_rfl
  have ej := le_antisymm m u
  subst j
  have known : K p t a d := by
    unfold K
    rw [cut]
    exact ⟨pos,le_rfl,B,lay,by rw [eq]⟩
  have info := f.2
  simp only [Bool.false_eq_true,ite_false] at info
  split at info
  · exact Or.inl ⟨known,(info p l le_rfl).1⟩
  · exact Or.inr (Or.inl ⟨known,info.1 p l le_rfl,i,f.1,info.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨known,info.1 p l le_rfl,info.2.2,i,f.1,info.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨known,(info p l le_rfl).1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨known,info.1 p l le_rfl,i,f.1,info.2⟩)))
  contradiction

theorem specialA (h : Small k r p t a) (w : Ready p t a) (pos : 0 < p)
    (cut : cutI p t a=p) (tag3 : tag a p=3) (all : ∀ i, chain a p i → occurs a i) :
    K p t a 1 := by
  rcases classify h w pos cut with c|⟨_,_,i,f,n⟩|⟨_,_,_,i,f,n⟩|⟨_,g⟩|⟨_,g,_⟩
  · exact c.1
  · exact (n (all i f)).elim
  · exact (n (all i f)).elim
  · omega
  omega

theorem specialTwo (h : Small k r p t a) (w : Ready p t a) (f : at₂ a p (2*t+6))
    (cut : cutI p t a=p) (no : 2*t+2 ∉ parts a) (hi : high a p)
    (all : tag a p=2 → ∀ i, chain a p i → 2 ≤ (parts a).count (val₂ a i+2)) :
    K p t a 1 ∨ K p t a 2 ∨ K p t a 4 := by
  rcases classify h w f.1 cut with c|c|⟨_,_,mem,_⟩|c|⟨_,g,i,ci,u⟩
  · exact Or.inl c.1
  · exact Or.inr (Or.inl c.1)
  · rw [f.2.2,show 2*t+6-4=2*t+2 by omega] at mem
    exact (no (inParts.mpr ⟨1,mem⟩)).elim
  · exact Or.inr (Or.inr c.1)
  unfold high at hi
  have := all (by omega) i ci
  omega

theorem specialFour (h : Small k r p t a) (w : Ready p t a) (f : at₂ a p (2*t+6))
    (cut : cutI p t a=p) (low : tag a p=1 ∨ tag a p=2)
    (some : tag a p=2 → ∃ i, chain a p i ∧ (parts a).count (val₂ a i+2)=1) :
    K p t a 5 := by
  rcases classify h w f.1 cut with ⟨_,g⟩|⟨_,g,_⟩|⟨_,g,_⟩|⟨knd,g⟩|c
  · omega
  · omega
  · omega
  · obtain ⟨i,ci,one⟩ := some g
    have := ((blockChain h w knd (Or.inr rfl) ci).2 rfl).2
    omega
  exact c.1


theorem backClass (par : parameters k r) (h : EqualC k r p t a) (e : Back t d a b)
    (s : Small k r p t b) (w : Ready p t b) (q : Prefix p t a b)
    (lo : 1 ≤ j) (hi : j ≤ 5) (old : equalCase p t a j) : midCase p t b j := by
  have same : tag b p = tag a p := congrArg Prod.fst (e.fixStart s w h q (le_refl p))
  have go {u} (f : at₂ a p u) : at₂ b p u :=
    ⟨f.1,s.limit,(q.front p f.1 le_rfl).trans f.2.2⟩
  have carry (all : ∀ i, chain a p i → occurs a i) (i) (ci : chain b p i) : occurs b i := by
    apply List.count_pos_iff.mp
    rw [e.count q s w ci]
    exact List.count_pos_iff.mpr (all i (q.chainOld h ci))
  have absent (f : at₂ a p (2*t+6)) (lt : val₂ a (p+1) < 2*t+2) : 2*t+2 ∉ parts b := by
    intro m
    obtain ⟨v,mv⟩ := inParts.mp m
    rcases (e.mem _ _).mp mv with ⟨_,_,seen⟩|⟨_,_,bad⟩
    · have := (edgeAtSix par h (Or.inr f.2.2.ge) seen).2.2
      omega
    contradiction
  interval_cases j
  · change aboveAt a p (2*t+8) at old
    rcases Nat.eq_zero_or_pos p with zp|zp
    · exact Or.inl zp
    exact Or.inr ((old.resolve_left (by omega)).trans_eq (q.front p zp le_rfl).symm)
  · have f := go old.1
    have no := absent old.1 old.2.2.1
    have cut := cutSix q f (fun m => (no m).elim)
    refine ⟨f,specialTwo s w f cut no ?_ ?_,no⟩
    · rw [high,same]
      exact old.2.1
    intro two i ci
    rw [e.count q s w ci]
    exact old.2.2.2 (same.symm.trans two) i (q.chainOld h ci)
  · have f := go old.1
    have tg := same.trans old.2.1
    have cut := cutSix q f (fun _ => tg)
    have m := inParts.mpr ⟨2,atMem old.2.2.1⟩
    exact ⟨f,specialA s w f.1 cut tg (carry old.2.2.2),inParts.mpr
      ⟨1,(e.mem _ _).mpr (Or.inl ⟨rfl,rfl,m⟩)⟩⟩
  · have f := go old.1
    have no := absent old.1 old.2.2.1
    have cut := cutSix q f (fun m => (no m).elim)
    refine ⟨f,specialFour s w f cut ?_ ?_,no⟩
    · rw [same]
      exact old.2.1
    intro two
    obtain ⟨i,ci,one⟩ := old.2.2.2 (same.symm.trans two)
    have cb := q.chainNew s ci
    exact ⟨i,cb,(e.count q s w cb).trans one⟩
  have f := go old.1
  have tg := same.trans old.2.1
  have cut : cutI p t b=p := by
    apply cutTop q
    by_cases m : many b (2*t+4)
    · exact ⟨5,by decide,f,tg,m⟩
    exact ⟨4,by decide,f,tg,m⟩
  exact ⟨f,specialA s w f.1 cut tg (carry old.2.2)⟩

variable {k r p t i j : ℕ} {a b : Shape}

theorem earlyIns32 (par : parameters k r) (h : Small k r p t b)
    (lo : 1 ≤ j) (hi : j ≤ 5) (mid : midCase p t b j) : I p t b=2*t+2 := by
  obtain ⟨_,one,two,three,four,five⟩ := prove_claim_20 k r par p t b h
  have early : ∃ q, q ≤ 5 ∧ smallCase p t b q := by
    interval_cases j
    · exact ⟨1,by decide,one mid⟩
    · rcases two mid with w|w
      · exact ⟨1,by decide,w⟩
      exact ⟨2,by decide,w⟩
    · rcases three mid with w|w
      · exact ⟨1,by decide,w⟩
      exact ⟨3,by decide,w⟩
    · rcases four mid with w|w
      · exact ⟨1,by decide,w⟩
      exact ⟨2,by decide,w⟩
    rcases five mid with w|w
    · exact ⟨4,by decide,w⟩
    exact ⟨5,by decide,w⟩
  obtain ⟨q,q5,z⟩ := early
  have bound : sInf {q | smallCase p t b q} ≤ 5 :=
    (Nat.sInf_le (s:={q | smallCase p t b q}) z).trans q5
  rw [I,insIdx,ite_eq_left bound]

theorem earlyCut32 (h : EqualC k r p t a) (w : Window p t a)
    (hi : j ≤ 5) (old : equalCase p t a j) :
    D p t a=2*t+2 ∧ cutD p t a=p := by
  have bound : sInf {q | equalCase p t a q} ≤ 5 :=
    (Nat.sInf_le (s:={q | equalCase p t a q}) old).trans hi
  have div : D p t a=2*t+2 := by rw [D,divIdx,ite_eq_left bound]
  refine ⟨div,?_⟩
  rw [cutD,div]
  apply heightExact24 h.limit
  · intro i ip le
    have := w.left.resolve_left (by omega)
    have := spanGap h.valid ip le h.limit
    omega
  intro i gt lim
  have := spanGap h.valid (show 0 < p+1 by omega) gt lim
  have := h.right
  omega

theorem earlySep32 (par : parameters k r) (h : EqualC k r p t a)
    (lo : 1 ≤ j) (hi : j ≤ 5) (old : equalCase p t a j) :
    ∃ b, separateOdd p t j a b ∧ Mid k r p t b ∧ I p t b=D p t a ∧ decSize p t a b := by
  have win := window par h lo hi old
  obtain ⟨div,cut⟩ := earlyCut32 h win hi old
  obtain ⟨d,b,e⟩ := makeBack par h win
  obtain ⟨s,w,q⟩ := e.small par h win
  have mid := backClass par h e s w q lo hi old
  refine ⟨b,?_,⟨s,j,⟨lo,by omega⟩,mid⟩,(earlyIns32 par s lo hi mid).trans div.symm,?_,?_⟩
  · simp only [separateOdd,sepTargets,hi,ite_true,List.map_nil]
    exact ⟨parts b,e.perm,List.Perm.refl _⟩
  · rw [cut,weight,weight,e.perm.sum_eq,List.sum_cons]
    omega
  have len := e.perm.length_eq
  simpa [parts] using len.symm

theorem gather32 (q31 : Audit.A8199.claim_31) : Audit.A8199.claim_32 := by
  intro k r par p t a h
  obtain ⟨j,valid,old⟩ := coverEqual par h
  rcases le_or_gt j 5 with early|late
  · obtain ⟨b,sep,mid,eq,sz⟩ := earlySep32 par h valid.1 early old
    exact ⟨b,⟨j,valid,old,sep⟩,mid,eq,sz⟩
  obtain ⟨b,sep,s,mid,eq,sz⟩ := q31 k r par p t j late valid.2 a h old
  exact ⟨b,⟨j,valid,old,sep⟩,⟨s,j,valid,mid⟩,eq,sz⟩


variable {k r p t i j n m g d u x y v : ℕ} {a b : Shape}
structure Ready29 (p t : ℕ) (a : Shape) : Prop where
  left : aboveAt a p (2*t+4)
  only : ∀ v, (2*t+2,v) ∈ a → v=1
  gap : 2*t+2 ∈ parts a → 2*t+4 ∉ parts a
  clear : 2*t+2 ∈ parts a → (2*t,1) ∉ a ∧ (2*t,2) ∉ a

theorem prep29 (par : parameters k r) (h : Small k r p t a) (lo : 1 ≤ j) (hi : j ≤ 5)
    (s : midCase p t a j) : Ready29 p t a := by
  have m : Mid k r p t a := ⟨h,j,⟨lo,by omega⟩,s⟩
  have large : aboveAt a p (2*t+6) ∨
      at₂ a p (2*t+4) ∧ tag a p=3 := by
    interval_cases j
    · change aboveAt a p (2*t+8) at s
      unfold aboveAt at *
      omega
    · exact Or.inl (Or.inr s.1.2.2.ge)
    · exact Or.inl (Or.inr s.1.2.2.ge)
    · exact Or.inl (Or.inr s.1.2.2.ge)
    exact Or.inr ⟨s.1,taggedA s.2⟩
  rcases large with f|⟨f,tag3⟩
  · have only (v) (w : (2*t+2,v) ∈ a) : v=1 := by
      have := (prove_claim_4 k r par p t a h f).1 v w
      have : 0 < v := (h.valid.bounds _ w).2.1
      omega
    refine ⟨by unfold aboveAt at *; omega,only,
      fun z w => prove_claim_5 k r par p t a h f ⟨z,w⟩,?_⟩
    intro seen
    obtain ⟨v,w⟩ := inParts.mp seen
    have ev := only v w
    subst v
    constructor
    · intro g
      have := separated h.valid w g (by omega)
      omega
    intro two
    have e := atNext h f two
    have bl : belowOdd a (val₂ a (p+1)) := by
      rw [e.2.2]
      intro z hz o
      have := h.odd z hz o
      omega
    apply disjointTags (h.down e)
    apply upTag bl
    · rwa [e.2.2]
    rw [e.2.2]
    rcases Nat.eq_zero_or_pos p with z|z
    · simp [z,start]
    have b : 2*t+6 ≤ val₂ a p := f.resolve_left (by omega)
    have := (matchRange (a:=a) z (fun v hv e => (h.odd v hv e).trans_le (by omega))).1
    omega
  have x1 := (selfTag f (fun z hz e => (h.odd z hz e).trans_le (by omega))).mp tag3
  have absent : 2*t+2 ∉ parts a := by
    intro seen
    obtain ⟨v,w⟩ := inParts.mp seen
    have pos : 0 < v := (h.valid.bounds _ w).2.1
    have ne (i) (z : (2*t+4,i) ∈ a) : (2*t+2,i) ∉ a := by
      intro u
      have := separated h.valid z u (by omega)
      omega
    have nv : v ≠ 1 := fun e => ne 1 x1 (e ▸ w)
    have haveLower (i) (pi : 0 < i) (le : i ≤ v) (z : (2*t+4,i) ∈ a) : (2*t,i) ∈ a := by
      rcases le.eq_or_lt with eq|lt
      · exact False.elim (ne i z (eq.symm ▸ w))
      obtain ⟨q,mq,l,g⟩ := h.valid.least _ w i pi lt
      change q ≤ 2*t+2 at l
      change 2*t+2 < q+2+(1-(2*t+2)%2) at g
      have nz : q ≠ 2*t+2 := fun e => ne i z (e ▸ mq)
      have no : q ≠ 2*t+1 := by
        intro e
        have : q < 2*t+1 := h.odd _ mq (by dsimp; omega)
        omega
      rwa [show q=2*t by omega] at mq
    exact prove_claim_26 k r par p t a m (haveLower 1 (by decide) pos x1)
      (haveLower 2 (by decide) (by omega) (atMem f))
  exact ⟨Or.inr f.2.2.ge,fun v w => (absent (inParts.mpr ⟨v,w⟩)).elim,
    fun g => (absent g).elim,fun g => (absent g).elim⟩



theorem splitTop29 (n : ℕ) (ord : a.Pairwise before) :
    ∃ x y : Shape, a = x ++ y ∧ (∀ z ∈ x, n < z.1) ∧ ∀ z ∈ y, z.1 ≤ n := by
  induction a with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons z a ih =>
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp ord
    by_cases e : n < z.1
    · obtain ⟨x,y,eq,hx,hy⟩ := ih tl
      exact ⟨z::x,y,by simp [eq],by simpa using And.intro e hx,hy⟩
    refine ⟨[],z::a,rfl,by simp,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · omega
    exact (hd w hw).1.trans (by omega)

theorem splitShape29 (h : Small k r p t a) (rdy : Ready29 p t a) :
    ∃ x y : Shape, a = x ++ ((if 2*t+2 ∈ parts a then [(2*t+2,1)] else []) ++ y) ∧
      (∀ z ∈ x, 2*t+4 ≤ z.1) ∧ (∀ z ∈ y, z.1 ≤ 2*t) := by
  obtain ⟨x,y,eq,hx,hy⟩ := splitTop29 (2*t+2) h.valid.ordered
  have big (z) (hz : z ∈ x) : 2*t+4 ≤ z.1 := by
    have hz' : z ∈ a := by rw [eq]; simp [hz]
    have := hx z hz
    by_contra! bad
    have := h.odd z hz' (by omega)
    omega
  have sml (z) (hz : z ∈ y) (ne : z.1 ≠ 2*t+2) : z.1 ≤ 2*t := by
    have hz' : z ∈ a := by rw [eq]; simp [hz]
    have := hy z hz
    by_contra! bad
    have := h.odd z hz' (by omega)
    omega
  by_cases e : 2*t+2 ∈ parts a
  · obtain ⟨v,w⟩ := inParts.mp e
    have := rdy.only v w
    subst v
    have wy : (2*t+2,1) ∈ y := by
      rw [eq] at w
      refine (List.mem_append.mp w).resolve_left ?_
      intro m
      have : 2*t+4 ≤ 2*t+2 := big _ m
      omega
    obtain ⟨q,s,defy⟩ := List.append_of_mem wy
    have ord := h.valid.ordered
    rw [eq,defy] at ord
    obtain ⟨_,os,cross⟩ := List.pairwise_append.mp (List.pairwise_append.mp ord).2.1
    have nq : q=[] := by
      by_contra non
      obtain ⟨⟨u,v⟩,m⟩ := List.exists_mem_of_ne_nil _ non
      have lt := cross (u,v) m (2*t+2,1) (by simp)
      have ge : 2*t+2 ≤ u := lt.1
      have le : u ≤ 2*t+2 := hy _ (show (u,v) ∈ y by rw [defy]; simp [m])
      have eu := le_antisymm le ge
      subst u
      have lt' : 1 < v := (lt.2.1 rfl).2
      have := rdy.only v (by rw [eq,defy]; simp [m])
      omega
    subst q
    refine ⟨x,s,by rw [ite_eq_left e,eq,defy]; simp,big,?_⟩
    intro z hz
    apply sml z (by rw [defy]; simp [hz])
    intro ez
    have lt : z.2 < 1 := ((List.pairwise_cons.mp os).1 z hz).2.1 ez |>.2
    have := (h.valid.bounds z (by rw [eq,defy]; simp [hz])).2.1
    omega
  refine ⟨x,y,by rw [ite_eq_right e]; exact eq,big,?_⟩
  rintro ⟨v,i⟩ hz
  apply sml _ hz
  change v ≠ 2*t+2
  intro g
  subst v
  exact e (inParts.mpr ⟨i,by rw [eq]; simp [hz]⟩)

-- The two lists share their high and low parts, in their original order.
structure Edit29 (t d : ℕ) (a b : Shape) : Prop where
  perm : (parts b).Perm ((2*t+1) :: parts a)
  ord : b.Pairwise before
  mem : ∀ v n, (v,n) ∈ b ↔
    (v=2*t+1 ∧ n=d) ∨ (v=2*t+2 ∧ n=2 ∧ 2*t+2 ∈ parts a) ∨ ((v,n) ∈ a ∧ v≠2*t+2)
  rows : ∃ X Y : List ℕ, row a 2=X++Y ∧
    row b 2=X++((if 2*t+2 ∈ parts a then [2*t+2] else if d=2 then [2*t+1] else []) ++ Y) ∧
    (∀ z ∈ X, 2*t+4 ≤ z) ∧ (∀ z ∈ Y, z ≤ 2*t)


structure ChoiceMark29 (t d : ℕ) (a : Shape) : Prop where
  range : d=1 ∨ d=2
  free : (2*t,d) ∉ a
  prev : d=2 → (2*t,1) ∈ a

theorem makeEdit29 (h : Small k r p t a) (rdy : Ready29 p t a) (c : ChoiceMark29 t d a) :
    ∃ b, Edit29 t d a b := by
  obtain ⟨x,y,eq,hx,hy⟩ := splitShape29 h rdy
  let w : Entry := (2*t+1,d)
  let z : Entry := (2*t+2,2)
  let b := x ++ ((if 2*t+2 ∈ parts a then [z] else []) ++ (w::y))
  have ox : x.Pairwise before ∧ y.Pairwise before := by
    have ord := h.valid.ordered
    rw [eq] at ord
    have o := List.pairwise_append.mp ord
    exact ⟨o.1,(List.pairwise_append.mp o.2.1).2.1⟩
  have yin (g) (m : g ∈ y) : g ∈ a := by rw [eq]; simp [m]
  have xin (g) (m : g ∈ x) : g ∈ a := by rw [eq]; simp [m]
  have one (e : 2*t+2 ∈ parts a) : d=1 := c.range.resolve_right (fun hd => (rdy.clear e).1 (c.prev hd))
  have ow : (w::y).Pairwise before := by
    refine List.pairwise_cons.mpr ⟨?_,ox.2⟩
    rintro ⟨g,i⟩ m
    have le : g ≤ 2*t := hy _ m
    have bad : g=2*t → i=d → False := fun e f => c.free (by rw [←e,←f]; exact yin _ m)
    unfold before
    dsimp [w]
    refine ⟨by omega,by omega,?_⟩
    intro e
    have : g ≠ 2*t := fun eq => bad eq e.symm
    omega
  refine ⟨b,?_,?_,?_,?_⟩
  · rw [eq]
    by_cases e : 2*t+2 ∈ parts a
    · simp only [b,e,ite_true]; simp [parts,z,w]
      exact (List.Perm.append_left _ (List.Perm.swap _ _ _)).trans List.perm_middle
    simp only [b,e,ite_false]; simp [parts,w]
  · apply List.pairwise_append.mpr
    refine ⟨ox.1,?_,?_⟩
    · by_cases e : 2*t+2 ∈ parts a
      · simp only [e,ite_true,List.cons_append,List.nil_append]
        refine List.pairwise_cons.mpr ⟨?_,ow⟩
        intro g mg
        rcases List.mem_cons.mp mg with rfl|mg
        · have := one e
          dsimp [before,z,w]
          exact ⟨by omega,by omega,by omega⟩
        obtain ⟨g,i⟩ := g
        have le : g ≤ 2*t := hy _ mg
        have bad : g=2*t → i=2 → False := fun u v =>
          (rdy.clear e).2 (by rw [←u,←v]; exact yin _ mg)
        dsimp [before,z]
        refine ⟨by omega,by omega,?_⟩
        intro eq
        have : g ≠ 2*t := fun f => bad f eq.symm
        omega
      simpa [e] using ow
    intro g mg v mv
    have ge := hx g mg
    rcases List.mem_append.mp mv with mv|mv
    · by_cases e : 2*t+2 ∈ parts a
      · simp [e] at mv
        subst v
        have ne : g.1 ≠ 2*t+4 := by
          intro eg
          apply rdy.gap e
          rw [←eg]
          exact List.mem_map_of_mem (xin g mg)
        dsimp [before,z]
        omega
      simp [e] at mv
    rcases List.mem_cons.mp mv with rfl|mv
    · dsimp [before,w]
      omega
    have := hy v mv
    unfold before
    omega
  · intro v n
    have above (f : (v,n) ∈ x) : 2*t+4 ≤ v := hx _ f
    have below (f : (v,n) ∈ y) : v ≤ 2*t := hy _ f
    have old : (v,n) ∈ a ∧ v≠2*t+2 ↔ (v,n) ∈ x ∨ (v,n) ∈ y := by
      constructor
      · rintro ⟨hv,ne⟩
        rw [eq] at hv
        by_cases e : 2*t+2 ∈ parts a <;> simpa [e,ne] using hv
      rintro (hv|hv)
      · exact ⟨xin _ hv,by have := above hv; omega⟩
      exact ⟨yin _ hv,by have := below hv; omega⟩
    rw [old]
    by_cases e : 2*t+2 ∈ parts a <;> simp [b,e,z,w,or_left_comm]
  refine ⟨row x 2,row y 2,?_,?_,fun v m => hx (v,2) (inRow.mp m),fun v m => hy (v,2) (inRow.mp m)⟩
  · rw [eq]
    by_cases e : 2*t+2 ∈ parts a <;> simp [row,e]
  by_cases e : 2*t+2 ∈ parts a
  · simp [row,b,z,w,e,one e]
  rcases c.range with g|g <;> simp [row,b,w,e,g]


theorem Edit29.keep (e : Edit29 t d a b) (h : (v,n) ∈ a) (ne : v≠2*t+2) : (v,n) ∈ b :=
  (e.mem v n).mpr (Or.inr (Or.inr ⟨h,ne⟩))

theorem Edit29.new (e : Edit29 t d a b) : (2*t+1,d) ∈ b :=
  (e.mem _ _).mpr (Or.inl ⟨rfl,rfl⟩)

theorem Edit29.valid (par : parameters k r) (h : Small k r p t a) (rdy : Ready29 p t a)
    (c : ChoiceMark29 t d a) (e : Edit29 t d a b) : C k r b := by
  refine ⟨e.ord,?_,?_⟩
  · rintro ⟨v,n⟩ m
    rcases (e.mem _ _).mp m with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩|⟨m,_⟩
    · have := c.range
      obtain ⟨_,_⟩ := par
      dsimp
      omega
    · obtain ⟨_,_⟩ := par
      dsimp
      omega
    exact h.valid.bounds _ m
  rintro ⟨v,n⟩ m j pj lj
  change j<n at lj
  rcases (e.mem _ _).mp m with ⟨rfl,rfl⟩|⟨rfl,rfl,seen⟩|⟨m,ne⟩
  · have := c.range
    have eq : j=1 := by omega
    subst j
    exact ⟨2*t,e.keep (c.prev (by omega)) (by omega),by dsimp;omega,by dsimp;omega⟩
  · have one := c.range.resolve_right (fun hd => (rdy.clear seen).1 (c.prev hd))
    have eq : j=d := by omega
    subst j
    exact ⟨2*t+1,e.new,by dsimp;omega,by dsimp;omega⟩
  obtain ⟨u,mu,l,g⟩ := h.valid.least _ m j pj lj
  refine ⟨u,e.keep mu ?_,l,g⟩
  intro eu
  subst u
  change 2*t+2 ≤ v at l
  change v < 2*t+2+2+(1-v%2) at g
  have ev : v%2 = 0 := by
    by_contra ng
    have : v < 2*t+1 := h.odd _ m (by dsimp;omega)
    omega
  have eq : v=2*t+4 := by omega
  exact rdy.gap (inParts.mpr ⟨j,mu⟩) (inParts.mpr ⟨n,eq ▸ m⟩)


structure Prefix29 (p t : ℕ) (a b : Shape) : Prop where
  limit : p ≤ n₂ b
  front : ∀ i, 0 < i → i ≤ p → val₂ b i = val₂ a i
  seen : 2*t+2 ∈ parts a → at₂ b (p+1) (2*t+2)
  absent : 2*t+2 ∉ parts a → val₂ b (p+1) < 2*t+2
  size : height a (2*t+2) = p

theorem frontGet29 {X Y : List ℕ} (eq : row a 2=X++Y) (z : 0 < i) (le : i ≤ X.length) :
    val₂ a i = X[i-1]'(by omega) := by
  rw [val₂,eq,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
  rfl

theorem Edit29.prefixRows (h : Small k r p t a) (rdy : Ready29 p t a) (e : Edit29 t d a b) :
    Prefix29 p t a b := by
  obtain ⟨X,Y,ra,rb,hx,hy⟩ := e.rows
  have l : X.length = p := by
    have ll : p ≤ X.length := by
      by_contra! bad
      have big : 2*t+4 ≤ val₂ a p := rdy.left.resolve_left (by omega)
      have low : val₂ a p ∈ Y := by
        rw [valGet (by omega) h.limit]
        simp only [ra,List.getElem_append_right (show X.length ≤ p-1 by omega)]
        exact List.getElem_mem _
      have := hy _ low
      omega
    by_contra ne
    have big := hx _ (show val₂ a (p+1) ∈ X by
      rw [frontGet29 ra (by omega) (by omega)]
      exact List.getElem_mem _)
    have := h.right
    omega
  have size : height a (2*t+2) = p := by
    have h₁ : X.filter (2*t+2 < ·) = X := List.filter_eq_self.mpr (by
      intro v m
      simpa using (show 2*t+2 < v by have := hx _ m; omega))
    have h₂ : Y.filter (2*t+2 < ·) = [] := List.filter_eq_nil_iff.mpr (by
      intro v m
      have := hy v m
      simp; omega)
    simp [height,ra,h₁,h₂,l]
  refine ⟨by rw [n₂,rb,List.length_append,l];omega,?_,?_,?_,size⟩
  · intro i z le
    rw [frontGet29 ra z (by omega),frontGet29 rb z (by omega)]
  · intro m
    refine ⟨by omega,by simp [n₂,rb,m,l],?_⟩
    rw [val₂,rb,List.getElem?_append_right (by omega)]
    simp [l,m]
  intro no
  rw [val₂,rb,List.getElem?_append_right (by omega)]
  rw [ite_eq_right no,Nat.add_sub_cancel,←l,Nat.sub_self]
  split
  · simp
  cases Y with
  | nil => simp
  | cons y Y =>
    have := hy y (by simp)
    simpa using (show y < 2*t+2 by omega)

theorem Edit29.largest (h : Small k r p t a) (e : Edit29 t d a b) : lastOdd b t := by
  refine ⟨inParts.mpr ⟨d,e.new⟩,?_⟩
  rintro ⟨v,n⟩ m odd
  change v%2=1 at odd
  change v<2*t+2
  rcases (e.mem _ _).mp m with ⟨rfl,_⟩|⟨rfl,_⟩|⟨m,_⟩
  · omega
  · omega
  exact (h.odd _ m odd).trans (by omega)

theorem Edit29.equal (par : parameters k r) (h : Small k r p t a) (rdy : Ready29 p t a)
    (c : ChoiceMark29 t d a) (e : Edit29 t d a b) (q : Prefix29 p t a b) : EqualC k r p t b := by
  have v := e.valid par h rdy c
  have old (n) (m : (2*t+2,n) ∈ b) : n=2 ∧ 2*t+2 ∈ parts a := by
    rcases (e.mem _ _).mp m with ⟨bad,_⟩|⟨_,eq,seen⟩|⟨_,bad⟩
    · omega
    · exact ⟨eq,seen⟩
    contradiction
  have idx (i) (f : at₂ b i (2*t+2)) : i=p+1 ∧ 2*t+2 ∈ parts a := by
    have yes := (old _ (atMem f)).2
    exact ⟨uniqueAtIndex v f (q.seen yes),yes⟩
  refine ⟨v,e.largest h,?_,q.limit,?_,?_,?_,?_,?_⟩
  · intro n m
    rcases (e.mem _ _).mp m with ⟨_,rfl⟩|⟨bad,_⟩|⟨m,_⟩
    · have := c.range
      omega
    · omega
    have : 2*t+1 < 2*t+1 := h.odd _ m (by dsimp;omega)
    omega
  · rcases Nat.eq_zero_or_pos p with z|z
    · exact Or.inl z
    right
    rw [q.front p z le_rfl]
    exact le_trans (by omega) (rdy.left.resolve_left (by omega))
  · by_cases yes : 2*t+2 ∈ parts a
    · exact (q.seen yes).2.2.le
    exact (q.absent yes).le
  · rintro ⟨i,f,_⟩
    obtain ⟨rfl,yes⟩ := idx i f
    refine ⟨f,_,⟨f.1,le_rfl,f.2.1,by simp⟩,?_⟩
    rw [f.2.2]
    have le := oneCopy v.ordered (fun n m => (old n m).1)
    have pos := List.count_pos_iff.mpr (inParts.mpr ⟨2,atMem f⟩)
    omega
  · rintro ⟨i,f,w⟩
    obtain ⟨eq,yes⟩ := idx i f
    have no : (2*t+2+2,1) ∉ b := by
      intro m
      rcases (e.mem _ _).mp m with ⟨bad,_⟩|⟨bad,_⟩|⟨m,_⟩
      · omega
      · omega
      exact rdy.gap yes (inParts.mpr ⟨1,m⟩)
    subst i
    simp only [tag,start,f.2.2,no,false_and,ite_false] at w
    split_ifs at w <;> norm_num at w
  intro seen no
  obtain ⟨n,m⟩ := inParts.mp seen
  have eq := (old n m).1
  exact False.elim (no (eq ▸ m))


theorem Ready29.big (h : Small k r p t a) (rdy : Ready29 p t a)
    (z : 0 < i) (l : i ≤ p) : 2*t+4 ≤ val₂ a i := by
  have := spanGap h.valid z l h.limit
  have := rdy.left.resolve_left (show p≠0 by omega)
  omega

theorem Edit29.same (e : Edit29 t d a b) (l : 2*t+2 < v) : (v,n) ∈ b ↔ (v,n) ∈ a := by
  rw [e.mem]
  simp [show v≠2*t+1 by omega,show v≠2*t+2 by omega]

-- Above 2t+2, the recursion sees the same values and the same possible matches.
theorem Edit29.fixStart (h : Small k r p t a) (rdy : Ready29 p t a) (e : Edit29 t d a b)
    (q : Prefix29 p t a b) (le : i ≤ p) : start b i = start a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := rdy.big h (by omega) le
    have top : belowOdd a (val₂ a (i+1)) := fun z hz o => (h.odd z hz o).trans_le (by omega)
    have newTop : belowOdd b (val₂ a (i+1)) :=
      fun z hz o => ((e.largest h).2 z hz o).trans_le (by omega)
    rw [start,start,q.front _ (by omega) le,ih (by omega)]
    simp only [newTop,top,e.same (n:=1) (v:=val₂ a (i+1)) (by omega),
      e.same (n:=1) (v:=val₂ a (i+1)+2) (by omega),
      e.same (n:=1) (v:=val₂ a (i+1)-1) (by omega)]

theorem Prefix29.chainBack (h : Small k r p t a) (q : Prefix29 p t a b)
    (ci : chain b p i) : chain a p i := by
  obtain ⟨z,l,_,e⟩ := ci
  rw [q.front _ z l,q.front _ (by omega) le_rfl] at e
  exact ⟨z,l,h.limit,e⟩

theorem Prefix29.chainFwd (q : Prefix29 p t a b) (ci : chain a p i) : chain b p i := by
  obtain ⟨z,l,_,e⟩ := ci
  exact ⟨z,l,q.limit,by rwa [q.front _ z l,q.front _ (by omega) le_rfl]⟩

theorem Edit29.count (e : Edit29 t d a b) (q : Prefix29 p t a b) (h : Small k r p t a)
    (rdy : Ready29 p t a) (ci : chain a p i) :
    (parts b).count (val₂ b i + 2) = (parts a).count (val₂ a i + 2) := by
  obtain ⟨z,l,_⟩ := ci
  have := rdy.big h z l
  rw [q.front _ z l,e.perm.count_eq]
  simp only [List.count_cons,beq_iff_eq,show 2*t+1 ≠ val₂ a i + 2 by omega,ite_false,Nat.add_zero]

-- For type C, the first position in the block gives the required singleton.
theorem caseFour29 (par : parameters k r) (h : Small k r p t a) (rdy : Ready29 p t a)
    (q : Prefix29 p t a b) (s : midCase p t a 4) :
    (tag a p=1 ∨ tag a p=2) ∧
      (tag a p=2 → ∃ i, chain a p i ∧ (parts a).count (val₂ a i+2)=1) := by
  have cut : cutI p t a = p := by
    have sub := (prove_claim_20 k r par p t a h).2.2.2.2.1 s
    have le : sInf {j | smallCase p t a j} ≤ 5 := by
      rcases sub with w|w
      · exact (Nat.sInf_le (s:={j | smallCase p t a j}) (m:=1) w).trans (by decide)
      exact (Nat.sInf_le (s:={j | smallCase p t a j}) (m:=2) w).trans (by decide)
    rw [cutI,I,insIdx,ite_eq_left le]
    exact q.size
  have kind : kindAt false a p p 5 := by
    have w := s.2.1
    rwa [cut] at w
  obtain ⟨z,_,B,lay,eq⟩ := kind
  obtain ⟨u,j,d,defn,le,bj,ub,f,_⟩ := lay p z le_rfl
  have eqj := le_antisymm ub bj
  subst j
  rw [defn] at eq
  change d=5 at eq
  subst d
  have w : intervalAll u p (fun i => tag a i=1 ∨ tag a i=2) ∧
      (parts a).count (val₂ a u+2) ≤ 1 := f.2
  refine ⟨w.1 p le le_rfl,?_⟩
  intro two
  have tt := (tagChainR28 h (rdy.big h (lt_of_lt_of_le f.1.1 le) le_rfl) (Or.inl two) f.1).trans two
  have big := rdy.big h f.1.1 le
  have plus : (val₂ a u+2,1) ∈ a := by
    have lo : belowOdd a (val₂ a u) := fun v m o => (h.odd v m o).trans_le (by omega)
    have pos := f.1.1
    cases u with
    | zero => omega
    | succ u =>
      simp only [tag,start,lo,not_true_eq_false,ite_false] at tt
      split_ifs at tt with _ eq <;> norm_num at tt
      exact eq.1
  have := List.count_pos_iff.mpr (inParts.mpr ⟨1,plus⟩)
  exact ⟨u,f.1,by have := w.2;omega⟩

theorem transfer29 (par : parameters k r) (h : Small k r p t a) (rdy : Ready29 p t a)
    (e : Edit29 t d a b) (q : Prefix29 p t a b) (lo : 1 ≤ j) (hi : j ≤ 5)
    (s : midCase p t a j) : equalCase p t b j := by
  have same : tag b p = tag a p := congrArg Prod.fst (e.fixStart h rdy q (le_refl p))
  have go {u} (f : at₂ a p u) : at₂ b p u :=
    ⟨f.1,q.limit,(q.front p f.1 le_rfl).trans f.2.2⟩
  have carry (w : kindAt false a (cutI p t a) p 1) :
      tag b p=3 ∧ ∀ i, chain b p i → occurs b i := by
    refine ⟨same.trans (taggedA w),?_⟩
    intro i ci
    have ca := q.chainBack h ci
    have seen := ((blockChainR28 h (rdy.big h (lt_of_lt_of_le ca.1 ca.2.1) le_rfl) w (Or.inl rfl) ca).1 rfl).2
    apply List.count_pos_iff.mp
    rw [e.count q h rdy ca]
    exact List.count_pos_iff.mpr seen
  interval_cases j
  · change aboveAt a p (2*t+8) at s
    rcases Nat.eq_zero_or_pos p with zp|zp
    · exact Or.inl zp
    exact Or.inr ((s.resolve_left (by omega)).trans_eq (q.front p zp le_rfl).symm)
  · refine ⟨go s.1,?_,q.absent s.2.2,?_⟩
    · rw [high,same]
      rcases s.2.1 with w|w|w
      · exact Or.inr (taggedA w)
      · obtain ⟨z,l,B,lay,eq⟩ := w
        exact Or.inr ((blockProp lay z l eq).2.1 rfl)
      obtain ⟨z,l,B,lay,eq⟩ := w
      exact Or.inl (((blockProp lay z l eq).2.2 rfl).1)
    intro two i ci
    rw [same] at two
    rcases s.2.1 with w|w|w
    · have := taggedA w
      omega
    · obtain ⟨z,l,B,lay,eq⟩ := w
      have := (blockProp lay z l eq).2.1 rfl
      omega
    have ca := q.chainBack h ci
    rw [e.count q h rdy ca]
    exact ((blockChainR28 h (rdy.big h (lt_of_lt_of_le ca.1 ca.2.1) le_rfl) w (Or.inr rfl) ca).2 rfl).2
  · have res := carry s.2.1
    exact ⟨go s.1,res.1,q.seen s.2.2,res.2⟩
  · have res := caseFour29 par h rdy q s
    refine ⟨go s.1,by rw [same];exact res.1,q.absent s.2.2,?_⟩
    intro two
    obtain ⟨i,ca,one⟩ := res.2 (same.symm.trans two)
    exact ⟨i,q.chainFwd ca,(e.count q h rdy ca).trans one⟩
  exact ⟨go s.1,carry s.2⟩

theorem insertEarlyData29 (par : parameters k r) (h : Small k r p t a)
    (lo : 1 ≤ j) (hi : j ≤ 5) (s : midCase p t a j) :
    ∃ b, insertOdd p t j a b ∧ EqualC k r p t b ∧ equalCase p t b j ∧
      weight b = weight a + 2*t+1 ∧ b.length=a.length+1 := by
  have rdy := prep29 par h lo hi s
  have pick : ∃ d, ChoiceMark29 t d a := by
    by_cases present : (2*t,1) ∈ a
    · have m : Mid k r p t a := ⟨h,j,⟨lo,by omega⟩,s⟩
      exact ⟨2,Or.inr rfl,prove_claim_26 k r par p t a m present,fun _ => present⟩
    exact ⟨1,Or.inl rfl,present,by omega⟩
  obtain ⟨d,c⟩ := pick
  obtain ⟨b,e⟩ := makeEdit29 h rdy c
  have q := e.prefixRows h rdy
  refine ⟨b,?_,e.equal par h rdy c q,transfer29 par h rdy e q lo hi s,?_,?_⟩
  · simp only [insertOdd,insertSources,hi,ite_true,List.map_nil]
    exact ⟨parts a,List.Perm.refl _,e.perm⟩
  · rw [weight,weight,e.perm.sum_eq,List.sum_cons]
    omega
  have len := e.perm.length_eq
  simpa [parts] using len

theorem earlyI29 (par : parameters k r) (h : Small k r p t a)
    (lo : 1 ≤ j) (hi : j ≤ 5) (s : midCase p t a j) :
    I p t a = 2*t+2 ∧ cutI p t a = p := by
  have left := (prep29 par h lo hi s).left
  obtain ⟨_,h1,h2,h3,h4,h5⟩ := prove_claim_20 k r par p t a h
  interval_cases j
  · exact cutSmall h (h1 s) (by decide) left
  · rcases h2 s with e|e <;> exact cutSmall h e (by decide) left
  · rcases h3 s with e|e <;> exact cutSmall h e (by decide) left
  · rcases h4 s with e|e <;> exact cutSmall h e (by decide) left
  rcases h5 s with e|e <;> exact cutSmall h e (by decide) left

theorem earlyD29 (hi : j ≤ 5) (e : equalCase p t b j) : D p t b = 2*t+2 := by
  have le := (Nat.sInf_le (s:={i | equalCase p t b i}) (m:=j) e).trans hi
  rw [D,divIdx,ite_eq_left le]

theorem insertedR29 (par : parameters k r) (h : Small k r p t a)
    (v : validCase j) (s : midCase p t a j) :
    ∃ b, insertOdd p t j a b ∧ EqualC k r p t b ∧ equalCase p t b j ∧
      D p t b = I p t a ∧ incSize p t a b := by
  by_cases hi : j ≤ 5
  · obtain ⟨b,ins,eq,ec,mass,len⟩ := insertEarlyData29 par h v.1 hi s
    obtain ⟨idx,cut⟩ := earlyI29 par h v.1 hi s
    exact ⟨b,ins,eq,ec,(earlyD29 hi ec).trans idx.symm,by omega,len⟩
  exact insertedR28 par h (by omega) v.2 s



open Audit.A8199 Finset
open scoped Classical
variable {k r p t i j n m g d u x y v l : ℕ} {a b : Shape} {B : Blocks} {L : List ℕ}
structure Band25 (k r t l u : ℕ) (b : Shape) (B : Blocks) : Prop where
  up : Upper24 k r t l b
  lay : layout false b l B
  mx : 2*t ≤ u
  top : ∀ i, 0 < i → i ≤ l → u+4 ≤ val₂ b i ∧
    (val₂ b i=u+4 → (B i).2.2=1) ∧ (val₂ b i=u+6 → (B i).2.2≠3)
  bot : ∀ i, l < i → i ≤ n₂ b → val₂ b i ≤ u
  even : u%2=0
  edge : ∀ i, 0 < i → i ≤ l → val₂ b i=u+4 → u+2 ∉ parts b

def leaf25 (a : Shape) (i d : ℕ) : Prop :=
  (d=1 → tag a i=3 ∧ many a (val₂ a i)) ∧
  (d=2 → tag a i=1) ∧
  (d=3 → tag a i=2) ∧
  (d=4 → tag a i=2 ∧ many a (val₂ a i)) ∧
  (d=5 → tag a i=3)

noncomputable def point25 (b : Shape) (B : Blocks) (i : ℕ) :=
  if (B i).2.2=1 ∨ (B i).2.2=4 then val₂ b i else val₂ b i-2
noncomputable def list25 (b : Shape) (B : Blocks) (l : ℕ) :=
  Audit.A8199.segment (point25 b B) 1 l

theorem markBack25 (par : parameters k r) (c : C k r b)
    (nd : L.Nodup) (sub : L.map (·+2) ⊆ parts b)
    (ev : ∀ x ∈ L, x%2=0 ∧ 2 < x)
    (margin : ∀ x ∈ L, x-4 ∉ L → width24 x (parts b)+1 < k) :
    ∃ a, C k r a ∧ exchange a b L (L.map (·+2)) := by
  have un : (L.map (·+2)).Nodup := nd.map (fun x y e => Nat.add_right_cancel e)
  obtain ⟨P,hp,sm⟩ := List.subperm_of_subset un sub
  obtain ⟨M,em'⟩ := sm.exists_perm_append
  have em := em'.trans (hp.append_right M)
  have fit := (fits24 par c).perm em
  have newPos (z : ℕ) (hz : z ∈ L ++ M) : 0<z := by
    rcases List.mem_append.mp hz with h|h
    · have := (ev _ h).2
      omega
    exact fit.pos z (List.mem_append_right _ h)
  have newOdd (z : ℕ) (zo : z%2=1) : (L++M).count z ≤ 1 := by
    have v := fit.odd z zo
    have f : L.count z=0 := List.count_eq_zero_of_not_mem (by intro m;have := (ev _ m).1;omega)
    rw [List.count_append] at v ⊢
    omega
  have h (z : ℕ) (zo : z%2=0) : width24 z (L++M) < if z ≤ 2 then r else k := by
    have f := fit.cap z
    have w := widthShift24 (fun x m => (ev x m).1) zo
    rw [widthSplit24] at f ⊢
    by_cases hit : z ∈ L
    · have ct := List.count_eq_one_of_mem nd hit
      by_cases seen : z ∈ L.map (·+4)
      · have z := List.count_pos_iff.mpr seen
        omega
      have om := margin z hit (by
        intro m
        have := (ev _ m).2
        exact seen (List.mem_map.mpr ⟨z-4,m,by omega⟩))
      have ge : width24 z (parts b) = width24 z (L.map (·+2)++M) := (em.filter _).length_eq
      rw [ge,widthSplit24] at om
      rw [ite_eq_right (not_le.mpr (ev _ hit).2)]
      omega
    have missing := List.count_eq_zero_of_not_mem hit
    omega
  have cap (z : ℕ) : width24 z (L++M) < if z ≤ 2 then r else k := by
    rcases Nat.mod_two_eq_zero_or_one z with ze|zo
    · exact h z ze
    have v := h (z+1) (by omega)
    have q := oddWidth24 (L:=L++M) zo
    split_ifs at v ⊢ <;> omega
  obtain ⟨a,ca,e⟩ := mark24 par (L:=L++M) ⟨newPos,newOdd,cap⟩
  exact ⟨a,ca,M,e,em⟩

theorem Band25.kind (w : Band25 k r t l u b B) (p : 0 < i) (q : i ≤ l) :
    1 ≤ (B i).2.2 ∧ (B i).2.2 ≤ 5 ∧ newGroupLay b i (B i).2.2 := by
  obtain ⟨j,v,d,e,s,y,_,f,_⟩ := w.lay i p q
  rw [e]
  change 1 ≤ d ∧ d ≤ 5 ∧ newGroupLay b i d
  have z := f.2
  simp only [Bool.false_eq_true,ite_false] at z
  split at z
  · exact ⟨by decide,by decide,z i s y⟩
  · exact ⟨by decide,by decide,z.1 i s y⟩
  · exact ⟨by decide,by decide,z.1 i s y⟩
  · exact ⟨by decide,by decide,z i s y⟩
  · exact ⟨by decide,by decide,z.1 i s y⟩
  contradiction

theorem Band25.span (w : Band25 k r t l u b B) (p : 0 < i) (q : i ≤ l) :
    u+4 ≤ point25 b B i ∧ point25 b B i % 2 = 0 ∧
    point25 b B i ≤ val₂ b i ∧ val₂ b i ≤ point25 b B i+2 := by
  obtain ⟨lo,edge,_⟩ := w.top i p q
  have ev := w.up.ev p q
  have diff : val₂ b i=u+4 ∨ u+6 ≤ val₂ b i := by
    have := w.even
    omega
  unfold point25
  split <;> omega

def extend25 (b : Shape) (i d : ℕ) :=
  (d=1 → tag b i=3 ∧ occurs b i) ∧
  (d=2 ∨ d=3 → tag b i=3) ∧
  (d=4 → tag b i=2 ∧ 2 ≤ (parts b).count (val₂ b i+2)) ∧
  (d=5 → tag b i=1 ∨ tag b i=2)

theorem interval25 {R : ℕ → Prop} (h : intervalAll i j R) (f : R (j+1)) :
    intervalAll i (j+1) R := by
  intro y p q
  rcases q.eq_or_lt with rfl|lt
  · exact f
  exact h _ p (by omega)

theorem extendBlock25 (f : blockKind false b i j d)
    (e : chainAt b i (j+1)) (h : extend25 b (j+1) d) :
    ∃ v, blockKind false b i (j+1) v := by
  have y := f.2
  simp only [Bool.false_eq_true,ite_false] at y
  have edge (all : intervalAll i j (fun n => tag b n=3)) (no : ¬occurs b i)
      (next : tag b (j+1)=3) : ∃ v, blockKind false b i (j+1) v := by
    have m := interval25 all next
    by_cases p : (val₂ b (j+1)-4,1) ∈ b
    · exact ⟨3,e,m,no,p⟩
    exact ⟨2,e,m,no,p⟩
  split at y
  · exact ⟨1,e,interval25 y (h.1 rfl)⟩
  · exact edge y.1 y.2.1 (h.2.1 (Or.inl rfl))
  · exact edge y.1 y.2.1 (h.2.1 (Or.inr rfl))
  · exact ⟨4,e,interval25 y (h.2.2.1 rfl)⟩
  · exact ⟨5,e,interval25 y.1 (h.2.2.2 rfl),y.2⟩
  contradiction

theorem Band25.link (w : Band25 k r t l u b B) (p : 0 < i) (q : i < l)
    (eq : val₂ b i=val₂ b (i+1)+4) (ok : extend25 b (i+1) (B i).2.2) :
    (B (i+1)).2.2=(B i).2.2 := by
  obtain ⟨s,v,d,e,m,n,_,bl,all,mx⟩ := w.lay i p q.le
  rw [e] at ok ⊢
  rcases n.eq_or_lt with rfl|lt
  · obtain ⟨z,_,_,line⟩ := bl.1
    have ch : chainAt b s (i+1) := ⟨z,by omega,q.trans_le w.up.bound,by omega⟩
    obtain ⟨y,g⟩ := extendBlock25 bl ch ok
    have := mx (i+1) y q g
    omega
  rw [all (i+1) (by omega) lt]

theorem Band25.equalLow (w : Band25 k r t l u b B) (p : 0 < i) (q : i < l)
    (eq : val₂ b i=val₂ b (i+1)+4)
    (diff : (B i).2.2 ≠ 1 ∧ (B i).2.2 ≠ 4)
    (tg : high b (i+1)) : (B (i+1)).2.2=(B i).2.2 := by
  have same := (w.up.backTag (i:=i+1) (j:=i) (by omega) q tg ⟨p,q.le.trans w.up.bound,eq⟩).2
  obtain ⟨_,_,t⟩ := w.kind p q.le
  apply w.link p q eq
  unfold high at tg
  unfold extend25
  unfold newGroupLay at t
  split at t <;> grind only

theorem Band25.apart (w : Band25 k r t l u b B)
    (p : 0 < i) (lt : i < j) (q : j ≤ l) : point25 b B j+4 ≤ point25 b B i := by
  obtain ⟨_,e₁,p₁,g₁⟩ := w.span p (lt.le.trans q)
  obtain ⟨_,e₂,p₂,g₂⟩ := w.span (p.trans lt) q
  have e := w.up.gap p lt q
  by_contra! small
  have line : val₂ b i=val₂ b j+4 := by
    have := w.up.ev p (lt.le.trans q)
    have := w.up.ev (p.trans lt) q
    omega
  have ji := consecutive w.up.valid (i:=i) (j:=j)
    ⟨p,(lt.le.trans q).trans w.up.bound,line⟩ (w.up.val (p.trans lt) q)
    (w.up.lo (by have := w.up.above _ (p.trans lt) q;omega))
  subst j
  have a : ¬((B i).2.2=1 ∨ (B i).2.2=4) := by
    intro yes
    rw [point25,ite_eq_left yes] at small
    omega
  have b₁ : (B (i+1)).2.2=1 ∨ (B (i+1)).2.2=4 := by
    by_contra no
    have : point25 b B (i+1)=val₂ b (i+1)-2 := by rw [point25,ite_eq_right no]
    omega
  have x := (w.kind (by omega : 0 < i+1) q).2.2
  have hi : high b (i+1) := by
    rcases b₁ with d|d
    · rw [d] at x
      exact Or.inr x.1
    rw [d] at x
    exact Or.inl x.1
  have := w.equalLow p q line (not_or.mp a) hi
  omega


def index25 (b : Shape) (B : Blocks) (l x d : ℕ) :=
  ∃ i, 0 < i ∧ i ≤ l ∧ point25 b B i=x ∧ (B i).2.2=d
def O25 (b : Shape) (B : Blocks) (l x : ℕ) := index25 b B l x 2
def P25 (b : Shape) (B : Blocks) (l x : ℕ) :=
  index25 b B l x 3 ∨ index25 b B l x 5

def state25 (a b : Shape) (B : Blocks) (l x : ℕ) :=
  ((x,1) ∈ a ↔ (x,1) ∈ b ∧ ¬O25 b B l (x-2) ∨ O25 b B l x) ∧
  ((x,2) ∈ a ↔ (x,2) ∈ b ∧ ¬P25 b B l (x-2) ∨ P25 b B l x)

structure Shifted25 (k r t l u : ℕ) (a b : Shape) (B : Blocks) : Prop where
  band : Band25 k r t l u b B
  valid : C k r a
  odd : belowOdd a (2*t+1)
  ex : exchange a b (list25 b B l) ((list25 b B l).map (·+2))
  state : ∀ x, state25 a b B l x

theorem Band25.injective (w : Band25 k r t l u b B)
    (p : 0 < i) (q : i ≤ l) (s : 0 < j) (v : j ≤ l) (e : point25 b B i=point25 b B j) :
    i=j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · have := w.apart p lt v
    omega
  · exact eq
  have := w.apart s gt q
  omega

theorem Band25.unique (w : Band25 k r t l u b B) (h : index25 b B l x i)
    (g : index25 b B l x j) : i=j := by
  obtain ⟨m,p,q,e,rfl⟩ := h
  obtain ⟨n,s,v,f,rfl⟩ := g
  rw [w.injective p q s v (e.trans f.symm)]

theorem Band25.spacing (w : Band25 k r t l u b B) (m : x ∈ list25 b B l) :
    x+2 ∉ list25 b B l := by
  intro n
  obtain ⟨i,p,q,e⟩ := inSegment24.mp m
  obtain ⟨j,s,v,f⟩ := inSegment24.mp n
  rcases lt_trichotomy i j with lt|eq|gt
  · have := w.apart p lt v
    omega
  · subst j
    omega
  have := w.apart s gt q
  omega

theorem index25.mem (h : index25 b B l x d) : x ∈ list25 b B l := by
  obtain ⟨i,p,q,e,_⟩ := h
  exact inSegment24.mpr ⟨i,p,q,e⟩

theorem Band25.all (w : Band25 k r t l u b B) (m : index25 b B l x d) :
    u+4 ≤ x ∧ x%2=0 ∧ 1 ≤ d ∧ d ≤ 5 := by
  obtain ⟨i,p,q,rfl,rfl⟩ := m
  have y := w.span p q
  have z := w.kind p q
  exact ⟨y.1,y.2.1,z.1,z.2.1⟩


def profile25 (b : Shape) (x d : ℕ) :=
  (d=1 → (x,1) ∈ b ∧ (x,2) ∈ b ∧ x+2 ∈ parts b) ∧
  (d=4 → (x,1) ∉ b ∧ (x,2) ∈ b ∧ (x+2,1) ∈ b ∧ 2 ≤ (parts b).count (x+2)) ∧
  (d=2 ∨ d=3 → (x+2,1) ∈ b ∧ (x+2,2) ∈ b) ∧
  (d=5 → (x,1) ∈ b ∧ (x+2,2) ∈ b)

theorem Band25.profile (w : Band25 k r t l u b B) (m : index25 b B l x d) :
    profile25 b x d := by
  obtain ⟨i,p,q,rfl,rfl⟩ := m
  have f := w.up.val p q
  have g := atMem f
  have e := w.up.above i p q
  have tag3 := selfTag f (w.up.lo (by omega))
  have th := (w.kind p q).2.2
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    rw [a] at th
    rw [point25,ite_eq_left (Or.inl a)]
    exact ⟨tag3.mp th.1,g,th.2⟩
  · intro a
    rw [a] at th
    rw [point25,ite_eq_left (Or.inr a)]
    obtain ⟨no,up,_⟩ := w.up.twoDataLay p q th.1
    exact ⟨no,g,up,th.2⟩
  · intro d
    rw [point25,ite_eq_right (by omega),Nat.sub_add_cancel (by omega)]
    apply And.intro _ g
    apply tag3.mp
    rcases d with h|h <;> rw [h] at th <;> exact th
  intro d
  rw [point25,ite_eq_right (by omega),Nat.sub_add_cancel (by omega)]
  rw [d] at th
  refine ⟨?_,g⟩
  rcases (show tag b i=1 ∨ tag b i=2 from th) with one|two
  · exact (w.up.base p q one).1
  exact (w.up.twoDataLay p q two).2.2

theorem Band25.lower (w : Band25 k r t l u b B) (p : 0 < i) (q : i ≤ l)
    (big : u+4 < val₂ b i) (z : (val₂ b i-4,2) ∈ b) :
    i < l ∧ val₂ b i=val₂ b (i+1)+4 := by
  obtain ⟨j,f⟩ := findVal z
  have jl : j ≤ l := by
    by_contra! gt
    have := w.bot _ gt f.2.1
    have := f.2.2
    omega
  have hi := w.up.above _ f.1 jl
  have line := f.2.2
  have e := consecutive w.up.valid (i:=i) (j:=j)
    ⟨p,q.trans w.up.bound,by omega⟩ (w.up.val f.1 jl) (w.up.lo (by omega))
  subst j
  omega

theorem Band25.highStop (w : Band25 k r t l u b B) (m : index25 b B l x d)
    (lo : d=1 ∨ d=4) (stop : x-4 ∉ list25 b B l) (g : 2 < v) (z : (x-2,v) ∈ b) : False := by
  obtain ⟨i,p,q,eq,rfl⟩ := m
  rw [point25,ite_eq_left lo] at eq
  subst x
  have bound := (w.top i p q).1
  have big : u+4 < val₂ b i := by
    by_contra! no
    have n := w.edge i p q (by omega)
    exact n (inParts.mpr ⟨v,by rwa [show u+2=val₂ b i-2 by omega]⟩)
  have m := w.mx
  have ev := w.up.ev p q
  have two := atMem (w.up.val p q)
  have miss : (val₂ b i-2,2) ∉ b := by
    intro y
    have := separated w.up.valid two y (by omega)
    omega
  have top (d) (pd : 0 < d) (qd : d ≤ v) (no : (val₂ b i-2,d) ∉ b) :
      (val₂ b i-4,d) ∈ b := by
    have a : blockLow24 b (val₂ b i-2) d :=
      Classical.byContradiction (fun bad => no (forced24 w.up.valid bad z pd qd))
    rw [shortRule24 (w.up.lo (by omega)) (by omega) (by omega)] at a
    exact a
  obtain ⟨lt,line⟩ := w.lower p q big (top 2 (by decide) g.le miss)
  have next : extend25 b (i+1) (B i).2.2 := by
    have far := w.up.above (i+1) (by omega) lt
    have tag3 := selfTag (w.up.val (by omega : 0 < i+1) lt) (w.up.lo (by omega))
    have b₂ := (w.kind p q).2.2
    have prev : val₂ b (i+1)+2=val₂ b i-2 := by omega
    refine ⟨?_,by omega,?_,by omega⟩
    · intro one
      rw [one] at b₂
      have one' := (selfTag (w.up.val p q) (w.up.lo (by omega))).mp b₂.1
      have miss : (val₂ b i-2,1) ∉ b := by
        intro e
        have := separated w.up.valid one' e (by omega)
        omega
      have x := top 1 (by decide) (by omega) miss
      rw [show val₂ b i-4=val₂ b (i+1) by omega] at x
      exact ⟨tag3.mpr x,inParts.mpr ⟨v,by rwa [prev]⟩⟩
    intro four
    rw [four] at b₂
    have one := (w.up.twoDataLay p q b₂.1).2.2
    rw [← prev] at one z
    have high : high b (i+1) := by
      apply upTag (w.up.lo (by omega)) one
      intro used
      have := (matchRange p (w.up.lo (by omega))).2 (by omega)
      have y : tag b i=2 := b₂.1
      omega
    have tg := (w.up.backTag (j:=i) (by omega) lt high ⟨p,q.trans w.up.bound,line⟩).2
    refine ⟨tg.symm.trans b₂.1,?_⟩
    have a := List.count_pos_iff.mpr one
    have z' : 0 < (parts (b.filter fun z => z.2 != 1)).count (val₂ b (i+1)+2) :=
      List.count_pos_iff.mpr (inParts.mpr ⟨v,List.mem_filter.mpr ⟨z,by simp;omega⟩⟩)
    rw [countSplit24 _ 1]
    omega
  have e := w.link p lt line next
  apply stop
  refine inSegment24.mpr ⟨i+1,by omega,lt,?_⟩
  rw [point25,e,ite_eq_left lo]
  omega


theorem Band25.low2 (w : Band25 k r t l u b B) (m : index25 b B l x d)
    (lo : d=2 ∨ d=3) :
    ((x-2,1) ∈ b ↔ d=3 ∨ index25 b B l (x-4) 2) ∧
    (d=3 → (x-2,2) ∈ b → index25 b B l (x-4) 3) := by
  obtain ⟨i,p,q,eq,rfl⟩ := m
  rw [point25,ite_eq_right (by omega)] at eq
  subst x
  have xp := w.up.above _ p q
  obtain ⟨v,j,d,z,vi,ij,jl,bl,all,mx⟩ := w.lay i p q
  rw [z] at lo ⊢
  change d=2 ∨ d=3 at lo
  have pt : (val₂ b i-4,1) ∈ b → (val₂ b i-4,2) ∈ b →
      index25 b B l (val₂ b i-2-4) d := by
    intro one two
    obtain ⟨bb,edge,_⟩ := w.top i p q
    rw [z] at edge
    change val₂ b i=u+4 → d=1 at edge
    obtain ⟨lt,line⟩ := w.lower p q (by omega) two
    have tg : tag b (i+1)=3 := by
      have m := w.up.above _ (by omega : 0 < i+1) lt
      rw [show val₂ b i-4=val₂ b (i+1) by omega] at one
      exact (selfTag (w.up.val (i:=i+1) (by omega) lt) (w.up.lo (by omega))).mpr one
    have nk := w.equalLow p lt line (by rw [z];change d≠1 ∧ d≠4;omega) (Or.inr tg)
    rw [z] at nk
    change (B (i+1)).2.2=d at nk
    refine ⟨i+1,by omega,lt,?_,nk⟩
    rw [point25,nk,ite_eq_right (by omega)]
    omega
  have first (ind : index25 b B l (val₂ b i-2-4) 2) : (val₂ b i-4,1) ∈ b := by
    have lx := (w.profile ind).2.2.1 (Or.inl rfl)
    have := (w.all ind).1
    rw [show val₂ b i-2-4+2=val₂ b i-4 by omega] at lx
    exact lx.1
  rcases ij.eq_or_lt with rfl|lt
  · rcases lo with rfl|rfl
    · have no : (val₂ b i-4,1) ∉ b := bl.2.2.2
      exact ⟨⟨fun h => (no h).elim,fun h => first (h.resolve_left (by simp))⟩,by simp⟩
    have yes : (val₂ b i-4,1) ∈ b := bl.2.2.2
    exact ⟨⟨fun _ => Or.inl rfl,fun _ => yes⟩,fun _ => pt yes⟩
  have eq := w.up.tightLay bl.1 jl vi lt
  have nl := all (i+1) (by omega) lt
  have ind : index25 b B l (val₂ b i-2-4) d := by
    refine ⟨i+1,by omega,lt.trans_le jl,?_,by rw [nl]⟩
    rw [point25,nl]
    change (if d=1 ∨ d=4 then _ else _)=_
    rw [ite_eq_right (by omega)]
    omega
  have yes := ((w.profile ind).2.2.1 lo).1
  have := (w.all ind).1
  rw [show val₂ b i-2-4+2=val₂ b i-4 by omega] at yes
  rcases lo with rfl|rfl
  · exact ⟨⟨fun _ => Or.inr ind,fun _ => yes⟩,by simp⟩
  exact ⟨⟨fun _ => Or.inl rfl,fun _ => yes⟩,fun _ _ => ind⟩

theorem Band25.low5 (w : Band25 k r t l u b B) (m : index25 b B l x 5)
    (two : (x-2,2) ∈ b) : index25 b B l (x-4) 5 := by
  have one := ((w.profile m).2.2.2 rfl).1
  obtain ⟨i,p,q,eq,f⟩ := m
  rw [point25,ite_eq_right (by omega)] at eq
  subst x
  obtain ⟨a1,a2,_⟩ := w.top i p q
  obtain ⟨lt,line⟩ := w.lower p q (by omega) two
  have e := w.up.ev p q
  have big := w.up.above _ (by omega : 0 < i+1) lt
  have ne : tag b (i+1)≠3 := by
    intro tag3
    have x := (selfTag (w.up.val (i:=i+1) (by omega) lt) (w.up.lo (by omega))).mp tag3
    have := separated w.up.valid one x (by omega)
    omega
  have tg := w.up.tagsLay (i:=i+1) (by omega) lt
  have nk := w.link p lt line (by rw [f];unfold extend25;omega)
  rw [f] at nk
  refine ⟨i+1,by omega,lt,?_,nk⟩
  rw [point25,nk,ite_eq_right (by omega)]
  omega



theorem Band25.room (par : parameters k r) (w : Band25 k r t l u b B)
    (m : index25 b B l x d) (stop : x-4 ∉ list25 b B l) : width24 x (parts b) + 1 < k := by
  obtain ⟨big,ev,d₁,d₂⟩ := w.all m
  have cap := par.1.trans par.2
  have hi := w.profile m
  have mx := w.mx
  have gap (j : ℕ) (p : 0 < j) (q : j < k)
      (y : (x,j) ∉ b) (z : (x-2,j) ∉ b) : width24 x (parts b)+1 < k := by
    apply margin24 w.up.valid p q
    intro hit
    obtain ⟨v,e,r,l⟩ := forbMem24.mp hit
    have ve : v%2=0 := by
      by_contra bad
      have : v < 2*t+1 := w.up.odd _ e (by dsimp;omega)
      omega
    rcases show v=x ∨ v=x-2 by omega with rfl|rfl
    · exact y e
    exact z e
  by_cases opt : d=1 ∨ d=4
  · have two : (x,2) ∈ b := opt.elim (fun h => (hi.1 h).2.1) (fun h => (hi.2.1 h).2.1)
    have no : (x+2,2) ∉ b := by
      intro hit
      have := separated w.up.valid hit two (by omega)
      omega
    have ex : ∃ v, 2 < v ∧ (x+2,v) ∈ b := by
      rcases opt with e|e
      · obtain ⟨one,_,pos⟩ := hi.1 e
        obtain ⟨v,g⟩ := inParts.mp pos
        have p : 0 < v := (w.up.valid.bounds _ g).2.1
        have ne : v ≠ 2 := fun h => no (h ▸ g)
        have nv : v ≠ 1 := by
          rintro rfl
          have := separated w.up.valid g one (by omega)
          omega
        exact ⟨v,by omega,g⟩
      have y := (hi.2.1 e).2.2.2
      by_contra! none
      have uniq (v : ℕ) (g : (x+2,v) ∈ b) : v=1 := by
        have p : 0 < v := (w.up.valid.bounds _ g).2.1
        have ne : v ≠ 2 := fun h => no (h ▸ g)
        have q : ¬2 < v := fun h => none _ h g
        omega
      have := oneCopy w.up.valid.ordered uniq
      omega
    obtain ⟨v,g,hit⟩ := ex
    apply gap v (by omega) (w.up.valid.bounds _ hit).2.2.1 _ (w.highStop m opt stop g)
    intro r
    have := separated w.up.valid hit r (by omega)
    omega
  by_cases e : d=2
  · refine gap 1 (by decide) (by omega) ?_ ?_
    · intro g
      have := separated w.up.valid ((hi.2.2.1 (Or.inl e)).1) g (by omega)
      omega
    intro g
    exact stop (((w.low2 m (Or.inl e)).1.mp g).resolve_left (by omega)).mem
  refine gap 2 (by decide) (by omega) ?_ ?_
  · have t : (x+2,2) ∈ b := by
      by_cases s : d=5
      · exact (hi.2.2.2 s).2
      exact (hi.2.2.1 (by omega)).2
    intro z
    have := separated w.up.valid t z (by omega)
    omega
  intro g
  rcases show d=3 ∨ d=5 by omega with rfl|rfl
  · exact stop ((w.low2 m (Or.inr rfl)).2 rfl g).mem
  exact stop (w.low5 m g).mem

theorem Band25.uniqueList (w : Band25 k r t l u b B) : (list25 b B l).Nodup := by
  unfold list25 Audit.A8199.segment
  apply List.Nodup.map_on _ (List.nodup_range' 1 (by decide))
  intro i pi j pj e
  obtain ⟨ip,iq⟩ := (sourceRange24 _ _).mp pi
  obtain ⟨jp,jq⟩ := (sourceRange24 _ _).mp pj
  exact w.injective ip iq jp jq e

theorem Band25.points (w : Band25 k r t l u b B) (m : x ∈ list25 b B l) :
    u+4 ≤ x ∧ x%2=0 ∧ ∃ d, index25 b B l x d := by
  obtain ⟨i,p,q,rfl⟩ := inSegment24.mp m
  exact ⟨(w.span p q).1,(w.span p q).2.1,_,i,p,q,rfl,rfl⟩

theorem Band25.marked (par : parameters k r) (w : Band25 k r t l u b B) :
    ∃ a, C k r a ∧ exchange a b (list25 b B l) ((list25 b B l).map (·+2)) := by
  apply markBack25 par w.up.valid w.uniqueList
  · intro z hz
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hz
    obtain ⟨_,_,d,cell⟩ := w.points m
    obtain ⟨_,_,p,q⟩ := w.all cell
    have f := w.profile cell
    change x+2 ∈ parts b
    interval_cases d
    · exact (f.1 rfl).2.2
    · exact inParts.mpr ⟨2,(f.2.2.1 (Or.inl rfl)).2⟩
    · exact inParts.mpr ⟨2,(f.2.2.1 (Or.inr rfl)).2⟩
    · exact inParts.mpr ⟨1,(f.2.1 rfl).2.2.1⟩
    exact inParts.mpr ⟨2,(f.2.2.2 rfl).2⟩
  · intro x m
    obtain ⟨a,b,_⟩ := w.points m
    exact ⟨b,by omega⟩
  intro x m
  obtain ⟨_,_,d,h⟩ := w.points m
  exact w.room par h


theorem hold25 {M N P Q M' N' P' Q' H J : Prop} {m : ℕ}
    (f : local24 M N P Q m) (g : local24 M' N' P' Q' m)
    (r : M' ↔ M ∧ ¬H) (s : N' ↔ N ∧ ¬J)
    (a : H → m=0) (b : J → m=0 ∨ (m≤1 ∧ ¬M)) :
    (P' ↔ P) ∧ (Q' ↔ Q) := by
  unfold local24 at *
  grind only

theorem take25 {M N P Q M' N' P' Q' H J : Prop} {m : ℕ}
    (f : local24 M N P Q (m+1)) (g : local24 M' N' P' Q' m)
    (r : M' ↔ M ∨ H) (s : N' ↔ N ∨ J)
    (a : (M ∧ N) ∨ (N ∧ P ∧ 2 ≤ m+1) ∨ (H ∧ P ∧ Q) ∨ (J ∧ P ∧ Q) ∨ (J ∧ M ∧ Q)) :
    (P' ↔ P ∧ ¬H) ∧ (Q' ↔ Q ∧ ¬J) := by
  unfold local24 at *
  grind only

theorem add25 {M N P Q M' N' P' Q' H J D E : Prop} {m : ℕ}
    (f : local24 M N P Q m) (g : local24 M' N' P' Q' (m+1))
    (r : M' ↔ M ∧ ¬D) (s : N' ↔ N ∧ ¬E)
    (a : (Q ∧ ¬D) ∨ (H ∧ (M → D) ∧ (D → ¬E) ∧ ¬P) ∨
      (J ∧ M ∧ ¬D ∧ (N → E)) ∨ (J ∧ P ∧ (N → E)))
    (b : H → ¬Q) (c : ¬(H ∧ J)) :
    (P' ↔ P ∨ H) ∧ (Q' ↔ Q ∨ J) := by
  unfold local24 at *
  grind only

theorem Band25.downData (w : Band25 k r t l u b B) (m : index25 b B l x d) :
    ((x,1) ∈ b ∧ (x,2) ∈ b) ∨
    ((x,2) ∈ b ∧ (x+2,1) ∈ b ∧ 2 ≤ (parts b).count (x+2)) ∨
    (O25 b B l x ∧ (x+2,1) ∈ b ∧ (x+2,2) ∈ b) ∨
    (P25 b B l x ∧ (x+2,1) ∈ b ∧ (x+2,2) ∈ b) ∨
    (P25 b B l x ∧ (x,1) ∈ b ∧ (x+2,2) ∈ b) := by
  have h := w.profile m
  obtain ⟨_,_,p,q⟩ := w.all m
  interval_cases d
  · exact Or.inl ⟨(h.1 rfl).1,(h.1 rfl).2.1⟩
  · exact Or.inr (Or.inr (Or.inl ⟨m,h.2.2.1 (Or.inl rfl)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl m,h.2.2.1 (Or.inr rfl)⟩)))
  · exact Or.inr (Or.inl (h.2.1 rfl).2)
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr m,h.2.2.2 rfl⟩)))

theorem Band25.op (w : Band25 k r t l u b B) (o : O25 b B l x) (p : P25 b B l x) : False := by
  rcases p with p|p <;> have := w.unique o p <;> omega

theorem Band25.upData (w : Band25 k r t l u b B) (m : index25 b B l x d) :
    ((x,2) ∈ b ∧ ¬O25 b B l (x-4)) ∨
    (O25 b B l x ∧ ((x-2,1) ∈ b → O25 b B l (x-4)) ∧
     (O25 b B l (x-4) → ¬P25 b B l (x-4)) ∧ (x,1) ∉ b) ∨
    (P25 b B l x ∧ (x-2,1) ∈ b ∧ ¬O25 b B l (x-4) ∧ ((x-2,2) ∈ b → P25 b B l (x-4))) ∨
    (P25 b B l x ∧ (x,1) ∈ b ∧ ((x-2,2) ∈ b → P25 b B l (x-4))) := by
  have h := w.profile m
  obtain ⟨big,ev,p,q⟩ := w.all m
  have prev (o : O25 b B l (x-4)) : (x-2,2) ∈ b := by
    have z := ((w.profile o).2.2.1 (Or.inl rfl)).2
    rwa [show x-4+2=x-2 by omega] at z
  by_cases same : d=1 ∨ d=4
  · have two := same.elim (fun h' => (h.1 h').2.1) (fun h' => (h.2.1 h').2.1)
    left
    refine ⟨two,fun o => ?_⟩
    have := separated w.up.valid two (prev o) (by omega)
    omega
  right
  rcases show d=2 ∨ d=3 ∨ d=5 by omega with rfl|rfl|rfl
  · left
    refine ⟨m,fun g => ((w.low2 m (Or.inl rfl)).1.mp g).resolve_left (by decide),
      fun a => w.op a,?_⟩
    intro z
    have := separated w.up.valid ((h.2.2.1 (Or.inl rfl)).1) z (by omega)
    omega
  · right;left
    obtain ⟨t,z⟩ := w.low2 m (Or.inr rfl)
    refine ⟨Or.inl m,t.mpr (Or.inl rfl),?_,fun g => Or.inl (z rfl g)⟩
    intro o
    exact w.op o (Or.inl (z rfl (prev o)))
  exact Or.inr (Or.inr ⟨Or.inr m,(h.2.2.2 rfl).1,fun g => Or.inr (w.low5 m g)⟩)


theorem Band25.topHold (w : Band25 k r t l u b B) (m : index25 b B l x d)
    (dd : d=2 ∨ d=3 ∨ d=5) (stop : x+4 ∉ list25 b B l) :
    (parts b).count (x+4) = 0 ∨ (d=5 ∧ (parts b).count (x+4) ≤ 1 ∧ (x+2,1) ∉ b) := by
  have hi := w.profile m
  have ev := (w.all m).2.1
  obtain ⟨i,p,q,e,rfl⟩ := m
  obtain ⟨s,j,d,eq,m,n,l',bl,all,_⟩ := w.lay i p q
  rw [point25,ite_eq_right (by omega)] at e
  have b1 := w.up.above _ p q
  have line : x+4=val₂ b i+2 := by omega
  rw [eq] at dd hi ⊢
  change d=2 ∨ d=3 ∨ d=5 at dd
  change profile25 b x d at hi
  rcases m.eq_or_lt with si|lt
  · subst s
    rcases dd with rfl|rfl|rfl
    · have no : ¬occurs b i := bl.2.2.1
      exact Or.inl (List.count_eq_zero_of_not_mem (by rw [line];exact no))
    · have no : ¬occurs b i := bl.2.2.1
      exact Or.inl (List.count_eq_zero_of_not_mem (by rw [line];exact no))
    right
    have ct : (parts b).count (val₂ b i+2) ≤ 1 := bl.2.2
    refine ⟨rfl,line.symm ▸ ct,?_⟩
    intro t
    have := separated w.up.valid t (hi.2.2.2 rfl).1 (by omega)
    omega
  have rel := w.up.tightLay bl.1 l' (j:=i-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel p] at rel
  have sp := bl.1.1
  have yi := all (i-1) (by omega) (by omega)
  exfalso
  apply stop
  refine inSegment24.mpr ⟨i-1,by omega,by omega,?_⟩
  rw [point25,yi]
  change (if d=1 ∨ d=4 then _ else _) = _
  rw [ite_eq_right (by omega)]
  omega

theorem Band25.noMove (_w : Band25 k r t l u b B) (stop : x ∉ list25 b B l) :
    ¬O25 b B l x ∧ ¬P25 b B l x := by
  exact ⟨fun o => stop (index25.mem o),fun p => stop (p.elim index25.mem index25.mem)⟩

theorem Band25.grow (w : Band25 k r t l u b B)
    (f : local24 ((x-2,1) ∈ b) ((x-2,2) ∈ b) ((x,1) ∈ b) ((x,2) ∈ b) ((parts b).count x))
    (g : local24 ((x-2,1) ∈ a) ((x-2,2) ∈ a) ((x,1) ∈ a) ((x,2) ∈ a) ((parts a).count x))
    (p : 2 ≤ x)
    (n : (parts a).count x + (list25 b B l).count (x-2) =
      (parts b).count x + (list25 b B l).count x)
    (ih : state25 a b B l (x-2)) : state25 a b B l x := by
  unfold state25 at *
  rw [Nat.sub_sub] at ih
  change ((x-2,1) ∈ a ↔ (x-2,1) ∈ b ∧ ¬O25 b B l (x-4) ∨ O25 b B l (x-2)) ∧
    ((x-2,2) ∈ a ↔ (x-2,2) ∈ b ∧ ¬P25 b B l (x-4) ∨ P25 b B l (x-2)) at ih
  by_cases z : x-2 ∈ list25 b B l
  · have u4 : x-4 ∉ list25 b B l := by
      intro bad
      have := (w.points bad).1
      exact w.spacing bad (by rwa [show x-4+2=x-2 by omega])
    have e := Nat.sub_add_cancel p
    have out : x ∉ list25 b B l := by simpa only [e] using w.spacing z
    obtain ⟨z₁,z₂⟩ := w.noMove out
    obtain ⟨a₁,a₂⟩ := w.noMove u4
    simp only [a₁,a₂,not_false_eq_true,and_true] at ih
    simp only [z₁,z₂,or_false]
    rw [List.count_eq_one_of_mem w.uniqueList z,List.count_eq_zero_of_not_mem out,add_zero] at n
    rw [← n] at f
    obtain ⟨_,_,d,m⟩ := w.points z
    have data := w.downData m
    rw [e,n.symm] at data
    exact take25 f g ih.1 ih.2 data
  obtain ⟨a₁,a₂⟩ := w.noMove z
  simp only [a₁,a₂,not_false_eq_true,and_true,or_false] at ih ⊢
  rw [List.count_eq_zero_of_not_mem z,add_zero] at n
  by_cases m : x ∈ list25 b B l
  · rw [List.count_eq_one_of_mem w.uniqueList m] at n
    rw [n] at g
    obtain ⟨big,ev,d,h⟩ := w.points m
    refine add25 f g ih.1 ih.2 (w.upData h) ?_ (fun z => w.op z.1 z.2)
    intro o two
    have := separated w.up.valid ((w.profile o).2.2.1 (Or.inl rfl)).2 two (by omega)
    omega
  obtain ⟨z₁,z₂⟩ := w.noMove m
  simp only [z₁,z₂,or_false]
  rw [List.count_eq_zero_of_not_mem m,add_zero] at n
  rw [n] at g
  have stop (d) (e : index25 b B l (x-4) d) (g : d=2 ∨ d=3 ∨ d=5) :
      (parts b).count x=0 ∨ (d=5 ∧ (parts b).count x ≤ 1 ∧ (x-2,1) ∉ b) := by
    have := (w.all e).1
    have eq : x-4+4=x := by omega
    have d' := w.topHold e g (by rwa [eq])
    rwa [eq,show x-4+2=x-2 by omega] at d'
  refine hold25 f g ih.1 ih.2 ?_ ?_
  · intro o
    exact (stop _ o (Or.inl rfl)).resolve_right (by simp)
  intro P
  rcases P with v|v
  · exact (stop _ v (Or.inr (Or.inl rfl))).imp_right And.right
  exact (stop _ v (Or.inr (Or.inr rfl))).imp_right And.right


theorem Band25.ready (par : parameters k r) (w : Band25 k r t l u b B) :
    ∃ a, Shifted25 k r t l u a b B := by
  obtain ⟨a,c,ex⟩ := w.marked par
  have mx := w.mx
  have eq (x) (p : x < 2*t+2 ∨ x%2=1) : (parts a).count x=(parts b).count x := by
    have n : x ∉ list25 b B l := by
      intro m
      obtain ⟨z,y,_⟩ := w.points m
      omega
    have g : ((list25 b B l).map (·+2)).count x = 0 := by
      apply countShift24
      intro v h
      obtain ⟨z,y,_⟩ := w.points h
      omega
    have f := shiftCounts24 ex x
    rwa [List.count_eq_zero_of_not_mem n,g,add_zero,add_zero] at f
  have od : belowOdd a (2*t+1) := by
    intro z hz o
    have m : 0 < (parts a).count z.1 :=
      List.count_pos_iff.mpr (List.mem_map_of_mem (f:=Prod.fst) hz)
    rw [eq _ (Or.inr o)] at m
    obtain ⟨d,hd⟩ := inParts.mp (List.count_pos_iff.mp m)
    exact w.up.odd (z.1,d) hd o
  refine ⟨a,w,c,od,ex,?_⟩
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases small : x < 2*t+2
    · have no : x ∉ list25 b B l := by intro m;have := (w.points m).1;omega
      have no' : x-2 ∉ list25 b B l := by intro m;have := (w.points m).1;omega
      obtain ⟨a₁,a₂⟩ := w.noMove no
      obtain ⟨b₁,b₂⟩ := w.noMove no'
      have e := sameRow24 (u:=x) w.up.valid c (fun y l => (eq y (Or.inl (by omega))).symm)
      simpa only [state25,a₁,a₂,b₁,b₂,not_false_eq_true,and_true,or_false] using e
    rcases Nat.mod_two_eq_zero_or_one x with ev|ev
    · have old := rowLocal24 (u:=x) w.up.valid (w.up.lo (by omega)) ev (by omega)
      have new := rowLocal24 (u:=x) c (fun z m p => (od z m p).trans_le (by omega)) ev (by omega)
      refine w.grow old new (by omega) ?_ (ih _ (by omega))
      have ct : ((list25 b B l).map (·+2)).count x = (list25 b B l).count (x-2) := by
        simpa only [Nat.sub_add_cancel (by omega : 2 ≤ x)] using
          List.count_map_of_injective (list25 b B l) (·+2)
            (fun i j e => by change i+2=j+2 at e;omega) (x-2)
      simpa only [ct] using shiftCounts24 ex x
    have no : x ∉ list25 b B l := by intro m;have := (w.points m).2.1;omega
    have no' : x-2 ∉ list25 b B l := by intro m;have := (w.points m).2.1;omega
    obtain ⟨a₁,a₂⟩ := w.noMove no
    obtain ⟨b₁,b₂⟩ := w.noMove no'
    have y (d : ℕ) : (x,d) ∉ a := by
      intro m
      have : x < 2*t+1 := od _ m ev
      omega
    have z (d : ℕ) : (x,d) ∉ b := by
      intro m
      have : x < 2*t+1 := w.up.odd _ m ev
      omega
    simp [state25,a₁,a₂,b₁,b₂,y,z]


theorem earlyBandR25 (par : parameters k r) (h : Small k r p t b) (z : 1≤j) (q : j≤5)
    (s : midCase p t b j) :
    cutI p t b=p ∧ ∃ B, Band25 k r t p (2*t) b B ∧
      (j=2 → ((B p).2.2=1 ∨ (B p).2.2=2 ∨ (B p).2.2=4)) ∧
      (j=3 → (B p).2.2=1) ∧ (j=4 → (B p).2.2=5) ∧ (j=5 → (B p).2.2=1) := by
  have left : aboveAt b p (2*t+6) ∨ (at₂ b p (2*t+4) ∧ tag b p=3) := by
    interval_cases j
    · have up : aboveAt b p (2*t+8) := s
      unfold aboveAt at *
      omega
    · exact .inl (.inr s.1.2.2.ge)
    · exact .inl (.inr s.1.2.2.ge)
    · exact .inl (.inr s.1.2.2.ge)
    exact .inr ⟨s.1,taggedA s.2⟩
  have cut := earlierCut24 par h left
  have up : Upper24 k r t p b := by
    refine ⟨h.valid,h.odd,h.limit,?_⟩
    intro i m n
    have := spanGap h.valid m n h.limit
    unfold aboveAt at left
    unfold at₂ at left
    omega
  have byKind (d) (e : kindAt false b (cutI p t b) p d) :
      ∃ B, layout false b p B ∧ (B p).2.2=d := by
    rw [cut] at e
    exact e.2.2
  have ex : ∃ B, layout false b p B ∧
      (j=2 → ((B p).2.2=1 ∨ (B p).2.2=2 ∨ (B p).2.2=4)) ∧
      (j=3 → (B p).2.2=1) ∧ (j=4 → (B p).2.2=5) ∧ (j=5 → (B p).2.2=1) := by
    interval_cases j
    · obtain ⟨B,lay⟩ := up.layoutR25
      exact ⟨B,lay,by simp⟩
    · rcases s.2.1 with g | g | g
      · obtain ⟨B,lay,e⟩ := byKind 1 g
        exact ⟨B,lay,by simp [e]⟩
      · obtain ⟨B,lay,e⟩ := byKind 2 g
        exact ⟨B,lay,by simp [e]⟩
      obtain ⟨B,lay,e⟩ := byKind 4 g
      exact ⟨B,lay,by simp [e]⟩
    · obtain ⟨B,lay,e⟩ := byKind 1 s.2.1
      exact ⟨B,lay,by simp [e]⟩
    · obtain ⟨B,lay,e⟩ := byKind 5 s.2.1
      exact ⟨B,lay,by simp [e]⟩
    obtain ⟨B,lay,e⟩ := byKind 1 s.2
    exact ⟨B,lay,by simp [e]⟩
  obtain ⟨B,lay,f⟩ := ex
  refine ⟨cut,B,⟨up,lay,le_rfl,?_,?_,by omega,?_⟩,f⟩
  · intro i m n
    have y := up.above i m n
    refine ⟨y,?_⟩
    rcases n.eq_or_lt with rfl|lt
    · interval_cases j
      · have g : aboveAt b i (2*t+8) := s
        unfold aboveAt at g
        omega
      · have := s.1.2.2
        omega
      · have := s.1.2.2
        omega
      · have := s.1.2.2
        omega
      have := s.1.2.2
      omega
    have := up.gap m lt le_rfl
    have := up.above p (m.trans lt) le_rfl
    omega
  · intro i m n
    have := spanGap h.valid (show 0 < p+1 by omega) m n
    have := h.right
    omega
  intro i m n e
  have := spanGap h.valid m n h.limit
  rcases left with w|w
  · unfold aboveAt at w
    omega
  exact smallMissing h w.1 w.2

theorem lateBandR25 (h : Small k r p t b) (z : 6≤j) (q : j≤12)
    (s : midCase p t b j) : ∃ B, Band25 k r t (cutI p t b) (I p t b) b B := by
  obtain ⟨small,last⟩ := show smallCase p t b j ∧
      (at₂ b (cutI p t b) (I p t b+4) → lastKind false b (cutI p t b) 1) from by
    interval_cases j <;> exact s.2.2
  have ev := (lateIndex24 h z q small).2.2
  have band := lateBandR24 h z q small ev
  have no := (selectedLate h z q small).2
  have ex : ∃ B, layout false b (cutI p t b) B ∧
      (at₂ b (cutI p t b) (I p t b+4) → (B (cutI p t b)).2.2=1) := by
    by_cases e : at₂ b (cutI p t b) (I p t b+4)
    · obtain ⟨B,lay,t⟩ := (last e).2.2
      exact ⟨B,lay,fun _ => t⟩
    obtain ⟨B,lay⟩ := band.upper.layoutR25
    exact ⟨B,lay,fun y => (e y).elim⟩
  obtain ⟨B,lay,tg⟩ := ex
  refine ⟨B,band.upper,lay,band.mx,?_,band.bot,ev,fun _ _ _ _ => no⟩
  intro i m n
  refine ⟨(band.top i m n).1,?_⟩
  rcases n.eq_or_lt with eq|lt
  · subst i
    refine ⟨fun k => tg ⟨m,band.upper.bound,k⟩,?_⟩
    intro e y
    obtain ⟨x,v,d,g,_,w,le,bl,_⟩ := lay _ m le_rfl
    have := le_antisymm le w
    subst v
    rw [g] at y
    change d=3 at y
    subst d
    have r : (val₂ b (cutI p t b)-4,1) ∈ b := bl.2.2.2
    rw [e,show I p t b+6-4=I p t b+2 by omega] at r
    exact no (inParts.mpr ⟨1,r⟩)
  have := band.upper.gap m lt le_rfl
  have := (band.top _ (m.trans lt) le_rfl).1
  omega



noncomputable def dropR25 (b : Shape) (l : ℕ) (B : Blocks) (x : ℕ) :=
  if P25 b B l (x-2) then x-2 else x

theorem Band25.twoR (w : Band25 k r t l u b B) :
    P25 b B l x ↔ ∃ i, 0 < i ∧ i≤l ∧ val₂ b i=x+2 ∧ ((B i).2.2=3 ∨ (B i).2.2=5) := by
  constructor
  · intro m
    have f : ∃ i, 0 < i ∧ i≤l ∧ point25 b B i=x ∧ ((B i).2.2=3 ∨ (B i).2.2=5) := by
      rcases m with ⟨i,p,q,e,d⟩|⟨i,p,q,e,d⟩
      · exact ⟨i,p,q,e,.inl d⟩
      exact ⟨i,p,q,e,.inr d⟩
    obtain ⟨i,p,q,e,d⟩ := f
    have := (w.top i p q).1
    rw [point25,ite_eq_right (by omega)] at e
    exact ⟨i,p,q,by omega,d⟩
  rintro ⟨i,p,q,e,d⟩
  have v : point25 b B i=x := by
    rw [point25,ite_eq_right (by omega),e,Nat.add_sub_cancel]
  rcases d with m|m
  · exact .inl ⟨i,p,q,v,m⟩
  exact .inr ⟨i,p,q,v,m⟩

theorem Shifted25.listR (w : Shifted25 k r t l u a b B) :
    row a 2 = (row b 2).map (dropR25 b l B) := by
  have big (x) (h : P25 b B l x) : u+4 ≤ x ∧ (x+2,2) ∈ b ∧ x%2=0 := by
    obtain ⟨i,p,q,v,d⟩ := w.band.twoR.mp h
    obtain ⟨hi,ev,_⟩ := w.band.span p q
    rw [point25,ite_eq_right (by omega)] at hi ev
    exact ⟨by omega,atMem (i:=i) ⟨p,q.trans w.band.up.bound,v⟩,by omega⟩
  have ord : ((row b 2).map (dropR25 b l B)).Pairwise (· > ·) := by
    rw [List.pairwise_map]
    apply (rowOrdered24 w.band.up.valid).imp_of_mem
    intro x y hx hy xy
    have down : dropR25 b l B y ≤ y := by unfold dropR25;split <;> omega
    apply lt_of_le_of_lt down
    unfold dropR25
    split
    · rename_i mv
      obtain ⟨lo,_,ev⟩ := big _ mv
      have := separated w.band.up.valid (inRow.mp hx) (inRow.mp hy) xy
      omega
    exact xy
  apply List.Pairwise.eq_of_mem_iff (rowOrdered24 w.valid) ord
  intro x
  rw [inRow,(w.state x).2,List.mem_map]
  constructor
  · rintro (⟨m,no⟩|prev)
    · exact ⟨x,inRow.mpr m,by rw [dropR25,ite_eq_right no]⟩
    exact ⟨x+2,inRow.mpr (big _ prev).2.1,by rw [dropR25,Nat.add_sub_cancel,ite_eq_left prev]⟩
  rintro ⟨y,m,rfl⟩
  rw [dropR25]
  split
  · rename_i prev
    exact Or.inr prev
  rename_i no
  exact Or.inl ⟨inRow.mp m,no⟩

theorem Shifted25.order (w : Shifted25 k r t l u a b B) :
    Upper24 k r t l a ∧ n₂ b=n₂ a ∧
    (∀ i, 0 < i → i≤l → val₂ b i=val₂ a i+moveBy24 B i) ∧
    (∀ i, l < i → i≤n₂ a → val₂ b i=val₂ a i) := by
  have eq := w.listR
  have c := w.band.up
  have size : n₂ b=n₂ a := by rw [n₂,n₂,eq,List.length_map]
  have get (i) (p : 0 < i) (q : i ≤ n₂ b) :
      val₂ a i = dropR25 b l B (val₂ b i) := by
    rw [valGet p (q.trans size.le),valGet p q]
    simp only [eq,List.getElem_map]
  have inv (i) (p : 0 < i) (q : i ≤ n₂ b) : P25 b B l (val₂ b i-2) →
      i ≤ l ∧ ((B i).2.2=3 ∨ (B i).2.2=5) := by
    intro m
    obtain ⟨j,jp,jq,e,g⟩ := w.band.twoR.mp m
    have := c.above j jp jq
    have y : val₂ b j=val₂ b i := by omega
    have s := uniqueAtIndex c.valid (i:=i) (j:=j) ⟨p,q,rfl⟩ ⟨jp,jq.trans c.bound,y⟩
    rw [s]; exact ⟨jq,g⟩
  have shift (i) (p : 0 < i) (q : i ≤ l) :
      val₂ b i=val₂ a i+moveBy24 B i := by
    have z := q.trans c.bound
    have f := c.above i p q
    have iff : P25 b B l (val₂ b i-2) ↔ (B i).2.2=3 ∨ (B i).2.2=5 :=
      ⟨fun h => (inv i p z h).2,fun m => w.band.twoR.mpr ⟨i,p,q,by omega,m⟩⟩
    rw [get i p z,dropR25,moveBy24,iff]
    split <;> omega
  refine ⟨⟨w.valid,w.odd,c.bound.trans size.le,?_⟩,size,shift,?_⟩
  · intro i p q
    have m := shift i p q
    have a := w.band.mx
    obtain ⟨lo,edge,_⟩ := w.band.top i p q
    have := c.ev p q
    have := w.band.even
    unfold moveBy24 at m
    split at m <;> omega
  intro i z q
  rw [←size] at q
  have p : 0 < i := by omega
  have no : ¬P25 b B l (val₂ b i-2) := fun m => z.not_ge (inv i p q m).1
  rw [get _ p q,dropR25,ite_eq_right no]

theorem reverseRowR25 (D : ℕ → Prop) (vt : ∀ v, D v → 2 ≤ v ∧ (v,d) ∉ b ∧ (v+2,d) ∈ b)
    (q : (x,d) ∈ a ↔ (x,d) ∈ b ∧ ¬D (x-2) ∨ D x) :
    (x,d) ∈ b ↔ (x,d) ∈ a ∧ ¬D x ∨ D (x-2) := by
  have n (p : D x) : (x,d) ∉ b := (vt x p).2.1
  have y (p : D (x-2)) : (x,d) ∈ b := by
    obtain ⟨e,_,f⟩ := vt _ p
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ x)] at f
  tauto

theorem Shifted25.tracker (w : Shifted25 k r t l u a b B)
    (leaf : ∀ i, 0 < i → i ≤ l → leaf25 a i (B i).2.2) : Tracked24 a b l B := by
  obtain ⟨h,size,first,rest⟩ := w.order
  have m := w.band
  have tags (i) (p : 0 < i) (q : i ≤ l) : tag a i=1 ↔ (B i).2.2=2 := by
    obtain ⟨a1,a2,a3,a4,a5⟩ := leaf i p q
    obtain ⟨lo,hi,_⟩ := m.kind p q
    exact ⟨fun e => by omega,a2⟩
  have pts (i) (p : 0 < i) (q : i ≤ l) : source24 a i=point25 b B i := by
    simp only [source24,tags i p q,point25,first i p q,moveBy24]
    obtain ⟨lo,hi,_⟩ := m.kind p q
    split_ifs <;> omega
  have S : S24 a l=list25 b B l := by
    unfold S24 list25 Audit.A8199.segment
    apply List.map_congr_left
    intro i hi
    obtain ⟨p,q⟩ := (sourceRange24 _ _).mp hi
    exact pts i p q
  have o : O24 a l=O25 b B l := by
    funext v
    apply propext
    constructor
    · rintro ⟨f,y⟩
      obtain ⟨i,p,q,rfl⟩ := inSegment24.mp f
      exact ⟨i,p,q,(pts i p q).symm,(tags i p q).mp ((h.oddSrc p q).mp y)⟩
    rintro ⟨i,p,q,rfl,d⟩
    rw [← pts i p q]
    exact ⟨inSegment24.mpr ⟨i,p,q,rfl⟩,(h.oddSrc p q).mpr ((tags i p q).mpr d)⟩
  have g : P24 a l B=P25 b B l := by
    funext v
    apply propext
    rw [m.twoR]
    constructor
    · rintro ⟨i,p,q,rfl,d⟩
      exact ⟨i,p,q,by rw [first i p q,moveBy24,ite_eq_left d],d⟩
    rintro ⟨i,p,q,e,d⟩
    rw [first i p q,moveBy24,ite_eq_left d] at e
    exact ⟨i,p,q,Nat.add_right_cancel e,d⟩
  have vx (v) (j : O25 b B l v) : 2≤v ∧ (v,1) ∉ b ∧ (v+2,1) ∈ b := by
    obtain ⟨x,ev,_⟩ := m.all j
    have f := ((m.profile j).2.2.1 (.inl rfl)).1
    exact ⟨by omega,fun n => by have := separated m.up.valid f n (by omega); omega,f⟩
  have vy (v) (j : P25 b B l v) : 2≤v ∧ (v,2) ∉ b ∧ (v+2,2) ∈ b := by
    obtain ⟨i,p,q,e,_⟩ := m.twoR.mp j
    have x := (m.top i p q).1
    have y := m.up.ev p q
    have f := atMem (i:=i) ⟨p,q.trans m.up.bound,e⟩
    exact ⟨by omega,fun n => by have := separated m.up.valid f n (by omega); omega,f⟩
  refine ⟨by rw [S];exact w.ex,?_,size,first,rest⟩
  intro v
  rw [o,g]
  exact ⟨reverseRowR25 _ vx (w.state v).1,reverseRowR25 _ vy (w.state v).2⟩

structure Recovered25 (k r t l u : ℕ) (a b : Shape) (B : Blocks) : Prop where
  w : Shifted25 k r t l u a b B
  up : Upper24 k r t l a
  ord : ∀ i, 0 < i → i ≤ l → val₂ b i=val₂ a i+moveBy24 B i

theorem Recovered25.index (z : Recovered25 k r t l u a b B) (p : 0 < i) (q : i ≤ l)
    (e : (B i).2.2=d) (nd : d≠2) : index25 b B l (val₂ a i) d := by
  refine ⟨i,p,q,?_,e⟩
  obtain ⟨_,_,r,s⟩ := z.w.band.all (d:=(B i).2.2) ⟨i,p,q,rfl,rfl⟩
  rw [point25,z.ord _ p q,moveBy24]
  split_ifs <;> omega

theorem Recovered25.gain (z : Recovered25 k r t l u a b B)
    (p : 0 < i) (q : i ≤ l) (nd : (B i).2.2≠2) :
    (parts a).count (val₂ a i) = (parts b).count (val₂ a i)+1 := by
  have ndp : (list25 b B l).Nodup := by
    unfold list25 Audit.A8199.segment
    apply List.Nodup.map_on _ (List.nodup_range' 1 (by decide))
    intro i m j n e
    obtain ⟨mi,ni⟩ := (sourceRange24 _ _).mp m
    obtain ⟨mj,nj⟩ := (sourceRange24 _ _).mp n
    exact z.w.band.injective mi ni mj nj e
  have m := (z.index p q rfl nd).mem
  have n : val₂ a i ∉ (list25 b B l).map (·+2) := by
    intro g
    obtain ⟨x,y,e⟩ := List.mem_map.mp g
    exact z.w.band.spacing y (e.symm ▸ m)
  have t := shiftCounts24 z.w.ex (val₂ a i)
  rw [List.count_eq_one_of_mem ndp m,List.count_eq_zero_of_not_mem n] at t
  omega

theorem Recovered25.tagThree (z : Recovered25 k r t l u a b B)
    (p : 0 < i) (q : i ≤ l) (e : (B i).2.2=1 ∨ (B i).2.2=5) : tag a i=3 := by
  have g := z.up.above _ p q
  apply (selfTag (z.up.val p q) (z.up.lo (by omega))).mpr
  have m := z.index p q rfl (by omega)
  apply (z.w.state _).1.mpr
  left
  have f := z.w.band.profile m
  constructor
  · rcases e with e|e
    · exact (f.1 e).1
    exact (f.2.2.2 e).1
  intro n
  exact z.w.band.spacing n.mem (by rw [Nat.sub_add_cancel (by omega)];exact m.mem)

theorem Recovered25.tagTwoHigh (z : Recovered25 k r t l u a b B)
    (p : 0 < i) (q : i ≤ l) (e : (B i).2.2=3 ∨ (B i).2.2=4) :
    (val₂ a i+2,1) ∈ a := by
  have m := z.index p q rfl (by omega)
  have f := z.w.band.profile m
  apply (z.w.state _).1.mpr
  left
  constructor
  · rcases e with e|e
    · exact (f.2.2.1 (Or.inr e)).1
    exact (f.2.1 e).2.2.1
  rw [Nat.add_sub_cancel]
  intro g
  have := z.w.band.unique m g
  omega

theorem Recovered25.noPrev (z : Recovered25 k r t l u a b B)
    (p : 0 < i) (q : i+1 ≤ l) (e : (B (i+1)).2.2=3 ∨ (B (i+1)).2.2=4)
    (g : val₂ a i=val₂ a (i+1)+4) : (B i).2.2≠2 := by
  intro prev
  have x := z.ord i p (by omega)
  have y := z.ord (i+1) (by omega) q
  rw [moveBy24,prev] at x
  norm_num at x
  rw [moveBy24] at y
  have gap := z.w.band.up.gap p (show i < i+1 by omega) q
  have t : (B (i+1)).2.2=4 := by
    split at y <;> omega
  have hgrp := (z.w.band.kind (by omega : 0 < i+1) q).2.2
  rw [t] at hgrp
  have hi : high b (i+1) := Or.inl hgrp.1
  have := z.w.band.equalLow p q (by omega) (by omega) hi
  omega

theorem Recovered25.tagTwo (z : Recovered25 k r t l u a b B)
    (p : 0 < i) (q : i ≤ l) (e : (B i).2.2=3 ∨ (B i).2.2=4) : tag a i=2 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have m := z.tagTwoHigh p q e
    have g := z.up.above _ p q
    have ev := z.up.ev p q
    have lo : belowOdd a (val₂ a (i+1)) := z.up.lo (by omega)
    have free : (start a i).2 ≠ val₂ a (i+1)+2 := by
      intro y
      by_cases ip : 0 < i
      · have x := z.up.gap ip (show i < i+1 by omega) q
        have step := matchRange ip (z.up.lo (u:=val₂ a i) (by omega))
        have one := step.2 (by omega)
        have n := z.noPrev ip q e (by omega)
        have rg := z.w.band.kind ip (by omega)
        by_cases old : (B i).2.2=3 ∨ (B i).2.2=4
        · have := ih ip (by omega) old
          omega
        have := z.tagThree ip (by omega) (by omega)
        omega
      rw [show i=0 by omega,start] at y
      dsimp at y
      omega
    refine (upTag lo m free).resolve_right ?_
    intro t
    have := (selfTag (z.up.val p q) lo).mp t
    exact noClose z.up.valid this ev m

theorem Band25.noTwoUpLeaf (w : Band25 k r t l u b B)
    (p : 0 < i) (q : i ≤ l) (e : (B i).2.2=2) : (val₂ b i+2,1) ∉ b := by
  obtain ⟨j,v,d,f,m,n,r,bl,_,_⟩ := w.lay i p q
  rw [f] at e
  change d=2 at e
  subst d
  rcases m.eq_or_lt with eq|lt
  · subst j
    have no : ¬occurs b i := bl.2.2.1
    exact fun y => no (inParts.mpr ⟨1,y⟩)
  have ix : i-1+1=i := by omega
  have y := w.up.tightLay (j:=i-1) bl.1 r (by omega) (by omega)
  rw [ix] at y
  have f : tag b (i-1)=3 := bl.2.1 _ (by omega) (by omega)
  have big := w.up.above _ p q
  have m := (selfTag (w.up.val (show 0 < i-1 by have := bl.1.1;omega) (by omega))
    (w.up.lo (by omega))).mp f
  rw [y] at m
  intro x
  have := separated w.up.valid m x (by omega)
  have := w.up.ev p q
  omega

theorem Recovered25.tagOne (z : Recovered25 k r t l u a b B)
    (p : 0 < i) (q : i ≤ l) (e : (B i).2.2=2) : tag a i=1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have v := z.ord (i+1) p q
    rw [moveBy24,e] at v
    norm_num at v
    have no := z.w.band.noTwoUpLeaf p q e
    rw [v] at no
    have old : O25 b B l (val₂ a (i+1)-2) := by
      exact ⟨i+1,p,q,by rw [point25,v,ite_eq_right (by omega)],e⟩
    have g := z.up.above _ p q
    have lo : belowOdd a (val₂ a (i+1)) := z.up.lo (by omega)
    have n : (val₂ a (i+1),1) ∉ a := by
      intro t
      rcases (z.w.state _).1.mp t with t|t
      · exact t.2 old
      exact z.w.band.spacing old.mem (by rw [Nat.sub_add_cancel (by omega)];exact t.mem)
    have c : ¬((val₂ a (i+1)+2,1) ∈ a ∧ (start a i).2 ≠ val₂ a (i+1)+2) := by
      rintro ⟨x,f⟩
      rcases (z.w.state _).1.mp x with t|t
      · exact no t.1
      obtain ⟨j,m,s,k,d⟩ := t
      rw [point25,ite_eq_right (by omega)] at k
      have bnd := z.w.band.up.above _ m s
      have prior := consecutive z.w.band.up.valid (i:=j) (j:=i+1)
        ⟨m,s.trans z.w.band.up.bound,by omega⟩ (z.w.band.up.val p q)
        (z.w.band.up.lo (by omega))
      have eq : j=i := by omega
      subst j
      have y := z.ord i m s
      rw [moveBy24,d] at y
      norm_num at y
      have used := (z.up.base m s (ih m s d)).2.2
      omega
    have nt : tag a (i+1)≠2 := by
      simp only [tag,start,lo,not_true_eq_false,ite_false,n,c]
      split <;> norm_num
    have ns := (selfTag (z.up.val p q) lo).not.mpr n
    have := z.up.tagsLay p q
    omega

theorem Recovered25.full (z : Recovered25 k r t l u a b B)
    (p : 0 < i) (q : i ≤ l) : leaf25 a i (B i).2.2 := by
  refine ⟨?_,z.tagOne p q,fun e => z.tagTwo p q (Or.inl e),?_,fun e => z.tagThree p q (Or.inr e)⟩
  · intro e
    have g := z.tagThree p q (.inl e)
    refine ⟨g,(z.up.threeLay p q g).2.mpr ?_⟩
    have m := (z.w.band.profile (z.index p q e (by decide))).1 rfl
    have := twoMarks24 m.1 m.2.1
    rw [z.gain p q (by omega)]
    omega
  intro e
  refine ⟨z.tagTwo p q (.inr e),?_⟩
  by_contra bad
  have m := (z.w.band.profile (z.index p q e (by decide))).2.1 rfl
  have n := List.count_pos_iff.mpr (inParts.mpr ⟨2,m.2.1⟩)
  have g := z.gain p q (by omega)
  have no := (z.up.twoDataLay p q (z.tagTwo p q (.inr e))).1
  have sub : (marksLay a (val₂ a i)).toFinset ⊆ {2} := by
    intro d hd
    have md := memLay.mp (List.mem_toFinset.mp hd)
    have dl : 0 < d := (z.up.valid.bounds _ md).2.1
    have ne : d≠1 := fun t => no (t ▸ md)
    have low : ¬ 2 < d := fun x => bad ⟨d,x,md⟩
    exact mem_singleton.mpr (by omega)
  have := card_le_card sub
  rw [countLay z.up.valid,card_singleton] at this
  omega

theorem Recovered25.last (z : Recovered25 k r t l u a b B)
    (p : 0 < l) (e : (B l).2.2=3 ∨ (B l).2.2=5) :
    ¬many a (val₂ a l) := by
  have m := z.index p le_rfl rfl (by omega)
  obtain ⟨g,ev,_⟩ := z.w.band.all m
  have v := z.ord l p le_rfl
  rw [moveBy24,ite_eq_left e] at v
  have noTwo : (val₂ a l,2) ∉ b := by
    intro f
    have := separated z.w.band.up.valid (atMem (z.w.band.up.val p le_rfl)) f (by omega)
    omega
  have prev : (val₂ a l-2,2) ∉ b := by
    intro f
    obtain ⟨i,c⟩ := findVal f
    rcases le_or_gt i l with le|lt
    · have := spanGap z.w.band.up.valid c.1 le z.w.band.up.bound
      have := c.2.2
      omega
    have := z.w.band.bot _ lt c.2.1
    have := c.2.2
    omega
  have h := z.w.band.mx
  have r := (rowLocal24 z.w.band.up.valid
    (z.w.band.up.lo (u:=val₂ a l-1) (by omega)) ev (by omega)).2
  have cnt : (parts b).count (val₂ a l) ≤ 1 := by
    by_contra! large
    exact noTwo (r.mpr ⟨by omega,prev,fun _ => large⟩)
  have gain := z.gain p le_rfl (by omega)
  intro bad
  rcases e with d|d
  · have up := ((z.w.band.profile m).2.2.1 (.inr d)).1
    have absent : (val₂ a l,1) ∉ b := fun f => noClose z.w.band.up.valid f ev up
    obtain ⟨d,hi,mark⟩ := bad
    have := countOther z.up.valid (atMem (z.up.val p le_rfl)) d hi.ne' mark
    exact noTwo (r.mpr ⟨by omega,prev,fun x => (absent x).elim⟩)
  have := (z.up.threeLay p le_rfl (z.tagThree p le_rfl (Or.inr d))).2.mp bad
  omega

theorem Shifted25.leaf (w : Shifted25 k r t l u a b B) (up : Upper24 k r t l a)
    (ord : ∀ i, 0 < i → i ≤ l → val₂ b i=val₂ a i+moveBy24 B i) :
    (∀ i, 0 < i → i ≤ l → leaf25 a i (B i).2.2) ∧
    (0 < l → ((B l).2.2=3 ∨ (B l).2.2=5) → ¬many a (val₂ a l)) := by
  have z : Recovered25 k r t l u a b B := ⟨w,up,ord⟩
  exact ⟨fun _ => z.full,z.last⟩


theorem earlyOut25 (h : Small k r p t b) (z : 1≤j) (q : j≤5) (s : midCase p t b j)
    (ha : Small k r p t a) (w : Band25 k r t p (2*t) b B)
    (types : (j=2 → ((B p).2.2=1 ∨ (B p).2.2=2 ∨ (B p).2.2=4)) ∧
      (j=3 → (B p).2.2=1) ∧ (j=4 → (B p).2.2=5) ∧ (j=5 → (B p).2.2=1))
    (tr : Tracked24 a b p B) (mem : 2*t+2 ∈ parts b ↔ 2*t+2 ∈ parts a)
    (leaf : ∀ i, 0 < i → i ≤ p → leaf25 a i (B i).2.2)
    (last : 0 < p → ((B p).2.2=3 ∨ (B p).2.2=5) → ¬many a (val₂ a p)) :
    smallCase p t a j := by
  have atOld (u) (m : at₂ b p u)
      (r : (B p).2.2=1 ∨ (B p).2.2=2 ∨ (B p).2.2=4) : at₂ a p u :=
    ⟨m.1,h.limit.trans tr.size.le,(tr.stays m.1 r).symm.trans m.2.2⟩
  interval_cases j
  · have big : aboveAt b p (2*t+8) := s
    have inc (x : 0 < p) : val₂ b p ≤ val₂ a p+2 := by
      rw [tr.first p x le_rfl,moveBy24]
      split <;> omega
    change aboveAt a p (2*t+6) ∧ (at₂ a p (2*t+6) → high a p ∧ ¬many a (2*t+6))
    constructor
    · by_cases zero : p=0
      · exact Or.inl zero
      have := inc (by omega)
      unfold aboveAt at big
      exact Or.inr (by omega)
    intro f
    have jump : (B p).2.2=3 ∨ (B p).2.2=5 := by
      by_contra bad
      have e := tr.first p f.1 le_rfl
      rw [moveBy24,ite_eq_right bad] at e
      obtain ⟨p1,_,px⟩ := f
      unfold aboveAt at big
      omega
    refine ⟨?_,by rw [← f.2.2];exact last f.1 jump⟩
    have info := leaf _ f.1 le_rfl
    exact Or.imp info.2.2.1 info.2.2.2.2 jump
  · have code := types.1 rfl
    have f := atOld (2*t+6) s.1 code
    refine ⟨f,fun m => s.2.2 (mem.mpr m),?_⟩
    intro high
    have info := leaf _ f.1 le_rfl
    change many a (2*t+6)
    rw [← f.2.2]
    rcases code with d|d|d
    · exact (info.1 d).2
    · exact (disjointTags (Or.inr (info.2.1 d)) high).elim
    exact (info.2.2.2.1 d).2
  · have code := types.2.1 rfl
    have f := atOld (2*t+6) s.1 (.inl code)
    have info := (leaf _ f.1 le_rfl).1 code
    exact ⟨f,info.1,mem.mp s.2.2,by rw [f.2.2] at info;exact info.2⟩
  · have code := types.2.2.1 rfl
    have f : at₂ b p (2*t+6) := s.1
    have old : val₂ a p=2*t+4 := by
      have := tr.leaps f.1 (.inr code)
      have := f.2.2
      omega
    have no := last f.1 (.inr code)
    rw [old] at no
    exact ⟨⟨f.1,ha.limit,old⟩,(leaf _ f.1 le_rfl).2.2.2.2 code,no⟩
  have f : at₂ b p (2*t+4) := s.1
  have code := (w.top _ f.1 le_rfl).2.1 f.2.2
  have old := atOld _ f (.inl code)
  have info := (leaf _ f.1 le_rfl).1 code
  rw [old.2.2] at info
  exact ⟨old,info⟩



theorem Shifted25.getSourceR (w : Shifted25 k r t l u a b B)
    (leaf : ∀ i, 0 < i → i ≤ l → leaf25 a i (B i).2.2) :
    S24 a l=list25 b B l := by
  obtain ⟨h,size,first,rest⟩ := w.order
  have m := w.band
  have tags (i) (p : 0 < i) (q : i ≤ l) : tag a i=1 ↔ (B i).2.2=2 := by
    obtain ⟨a1,a2,a3,a4,a5⟩ := leaf i p q
    obtain ⟨lo,hi,_⟩ := m.kind p q
    exact ⟨fun e => by omega,a2⟩
  have pts (i) (p : 0 < i) (q : i ≤ l) : source24 a i=point25 b B i := by
    simp only [source24,tags i p q,point25,first i p q,moveBy24]
    obtain ⟨lo,hi,_⟩ := m.kind p q
    split_ifs <;> omega
  have S : S24 a l=list25 b B l := by
    unfold S24 list25 Audit.A8199.segment
    apply List.map_congr_left
    intro i hi
    obtain ⟨p,q⟩ := (sourceRange24 _ _).mp hi
    exact pts i p q
  exact S

structure RestoredR25 (k r p t l u : ℕ) (a b : Shape) (B : Blocks) : Prop where
  sm : Small k r p t a
  band : Band25 k r t l u b B
  tr : Tracked24 a b l B
  src : S24 a l=list25 b B l
  top : ∀ i, 0 < i → i≤l → u+4 ≤ val₂ a i ∧ (val₂ a i=u+4 → tag a i=3)
  tags : ∀ i, l < i → i≤n₂ a → tag b i=tag a i
  mem : ∀ v, v ≤ u+2 → (v∈parts b ↔ v∈parts a)
  leaf : ∀ i, 0 < i → i ≤ l → leaf25 a i (B i).2.2
  last : 0 < l → ((B l).2.2=3 ∨ (B l).2.2=5) → ¬many a (val₂ a l)

theorem RestoredR25.red (z : RestoredR25 k r p t l u a b B) : reduction b a l := by
  obtain ⟨r,e,g⟩ := z.tr.ex
  rw [z.src] at e g
  exact ⟨B,z.band.lay,r,g,e⟩

theorem Band25.restore (par : parameters k r) (w : Band25 k r t l u b B)
    (h : Small k r p t b) (lp : l≤p) : ∃ a, RestoredR25 k r p t l u a b B := by
  obtain ⟨a,W⟩ := w.ready par
  obtain ⟨up,sz,ord,rest⟩ := W.order
  obtain ⟨leaf,last⟩ := W.leaf up ord
  have tr := W.tracker leaf
  have top (i) (x : 0 < i) (y : i≤l) :
      u+4 ≤ val₂ a i ∧ (val₂ a i=u+4 → tag a i=3) := by
    obtain ⟨m,m1,m2⟩ := w.top i x y
    have f := leaf i x y
    have g := ord i x y
    have e := w.up.ev x y
    have := w.even
    unfold leaf25 at f
    unfold moveBy24 at g
    split at g <;> omega
  have bot (i) (x : l < i) (y : i≤n₂ a) : val₂ a i ≤ u := by
    rw [← rest i x y]
    exact w.bot i x (y.trans sz.ge)
  obtain ⟨tags,mem,_⟩ := belowTrack24 up h.valid h.odd tr top bot w.mx
  have lim := h.limit
  have eq : val₂ a (p+1)=val₂ b (p+1) := by
    by_cases v : p+1 ≤ n₂ a
    · exact (rest _ (by omega) v).symm
    rw [valOut (by omega : n₂ a < p+1),valOut (by omega : n₂ b < p+1)]
  refine ⟨a,⟨W.valid,W.odd,by omega,?_,eq.trans_lt h.right,?_,?_⟩,w,tr,
    W.getSourceR leaf,top,tags,mem,leaf,last⟩
  · rcases h.left with z|big
    · exact .inl z
    by_cases z : p=0
    · exact .inl z
    right
    by_cases e : p≤l
    · have := up.above p (by omega) e
      omega
    rw [← rest p (by omega) (by omega)]
    exact big
  · rintro ⟨pos,pb,v⟩
    have le : l < p := by
      by_contra! g
      have := up.above p pos g
      omega
    rw [high,←tags p le pb]
    exact h.up ⟨pos,lim,(rest p le pb).trans v⟩
  rintro ⟨pos,bc,v⟩
  rw [low,←tags (p+1) (by omega) bc]
  exact h.down ⟨pos,by omega,eq.symm.trans v⟩

theorem returnLateR25 (h : Small k r p t b) (z : 6 ≤ j) (q : j ≤ 12)
    (s : smallCase p t b j)
    (w : RestoredR25 k r p t (cutI p t b) (I p t b) a b B) :
    smallCase p t a j ∧ cutI p t a=cutI p t b := by
  have fl : Zone24 b (cutI p t b) (I p t b) := zone24 h.valid _
  have keep (i) (x : 0 < i) (y : i≤n₂ b) (g : val₂ b i ≤ I p t b) :
      val₂ a i=val₂ b i ∧ tag a i=tag b i := by
    have m : cutI p t b < i := lt_of_not_ge (fun v => (fl.top i x v).not_ge g)
    have y' := y.trans w.tr.size.le
    exact ⟨(w.tr.rest i m y').symm,(w.tags i m y').symm⟩
  have grow (i) (x : 0 < i) (y : i≤n₂ b) (g : I p t b < val₂ b i) :
      I p t b+4 ≤ val₂ a i :=
    (w.top i x (le_of_not_gt (fun v => g.not_ge (fl.bot i v y)))).1
  have ed (i) (x : 0 < i) (y : i≤n₂ b) (g : val₂ a i=I p t b+4) : tag a i=3 := by
    rcases le_or_gt i (cutI p t b) with r|r
    · exact (w.top i x r).2 g
    have f := fl.bot i r y
    rw [w.tr.rest i r (y.trans w.tr.size.le)] at f
    omega
  obtain ⟨sa,e⟩ := lateKeep24 h w.sm z q s w.tr.size.symm keep grow
    (fun v hv => (w.mem v hv).symm) ed
  refine ⟨sa,?_⟩
  rw [cutI,e]
  refine heightExact24 (fl.bound.trans w.tr.size.le) ?_ ?_
  · intro i x y
    have := (w.top i x y).1
    omega
  intro i x y
  rw [←w.tr.rest i x y]
  exact fl.bot i x (y.trans w.tr.size.ge)

theorem roundTrip25 (par : parameters k r) (h : Small k r p t b)
    (v : validCase j) (s : midCase p t b j) :
    ∃ a, Small k r p t a ∧ smallCase p t a j ∧ cutI p t a=cutI p t b ∧
      ∃ B, layout false b (cutI p t b) B ∧ Tracked24 a b (cutI p t b) B ∧
        S24 a (cutI p t b)=list25 b B (cutI p t b) ∧ reduction b a (cutI p t b) := by
  obtain ⟨z,q⟩ := v
  rcases le_or_gt j 5 with e|e
  · obtain ⟨cut,B,w,types⟩ := earlyBandR25 par h z e s
    obtain ⟨a,y⟩ := w.restore par h le_rfl
    have sa := earlyOut25 h z e s y.sm w types y.tr (y.mem _ le_rfl) y.leaf y.last
    rw [cut]
    exact ⟨a,y.sm,sa,(earlyBand24 y.sm z e sa).1,B,w.lay,y.tr,y.src,y.red⟩
  have sa : smallCase p t b j := by interval_cases j <;> exact s.2.2.1
  have lp := (lateBandR24 h e q sa (lateIndex24 h e q sa).2.2).lp
  obtain ⟨B,band⟩ := lateBandR25 h e q s
  obtain ⟨a,y⟩ := band.restore par h lp
  obtain ⟨sx,eq⟩ := returnLateR25 h e q sa y
  exact ⟨a,y.sm,sx,eq,B,band.lay,y.tr,y.src,y.red⟩


theorem BandR24.run (par : parameters k r) (w : BandR24 k r p t l u a) :
    ∃ b B, dilation a b l ∧ Small k r p t b ∧ layout true a l B ∧ layout false b l B ∧
      Tracked24 a b l B ∧ (∀ i, l < i → i≤n₂ a → tag b i=tag a i) ∧
      (∀ v, v ≤ u+2 → (v∈parts b ↔ v∈parts a)) ∧
      (∀ i, 0 < i → i≤l → val₂ b i=u+4 → tag b i=3) := by
  obtain ⟨B,lay⟩ := layoutUp w.small l w.upper.bound
    (fun i ip il => le_trans (by omega) (w.upper.above i ip il))
  obtain ⟨b,f,lo,dl,tr⟩ := w.upper.forward par lay w.bn
  obtain ⟨tags,mem,edge⟩ := belowTrack24 w.upper f lo tr w.top w.bot w.mx
  exact ⟨b,B,dl,w.smallB f lo tr tags,lay,w.upper.downLay lay w.bn f lo tr,tr,tags,mem,edge⟩

theorem finishLate24 (h : Small k r p t a) (z : 6 ≤ j) (q : j ≤ 12)
    (s : smallCase p t a j) (w : BandR24 k r p t l (I p t a) a) (hb : Small k r p t b)
    (lay : layout true a l B) (back : layout false b l B) (tr : Tracked24 a b l B)
    (tags : ∀ i, l < i → i≤n₂ a → tag b i=tag a i)
    (mem : ∀ v, v ≤ I p t a+2 → (v∈parts b ↔ v∈parts a))
    (edge : ∀ i, 0 < i → i≤l → val₂ b i=I p t a+4 → tag b i=3) :
    midCase p t b j := by
  have fl : Zone24 a l (I p t a) :=
    ⟨w.upper.bound,fun i x y => by have := (w.top i x y).1; omega,w.bot⟩
  have keep (i) (x : 0 < i) (y : i≤n₂ a) (g : val₂ a i ≤ I p t a) :
      val₂ b i=val₂ a i ∧ tag b i=tag a i := by
    have r : l < i := lt_of_not_ge (fun z => (fl.top i x z).not_ge g)
    exact ⟨tr.rest i r y,tags i r y⟩
  have grow (i) (x : 0 < i) (y : i≤n₂ a) (g : I p t a < val₂ a i) :
      I p t a+4 ≤ val₂ b i := by
    have r : i ≤ l := le_of_not_gt (fun z => g.not_ge (w.bot i z y))
    exact le_trans (w.top i x r).1 (tr.increases x r)
  have ed (i) (x : 0 < i) (y : i≤n₂ a) (g : val₂ b i=I p t a+4) : tag b i=3 := by
    rcases le_or_gt i l with r|r
    · exact edge _ x r g
    have := w.bot i r y
    rw [tr.rest i r y] at g
    omega
  obtain ⟨s',e⟩ := lateKeep24 h hb z q s tr.size keep grow mem ed
  have eq : cutI p t b=l := by rw [cutI,e,fl.moved tr]
  have last (v : at₂ b l (I p t a+4)) : lastKind false b l 1 := by
    have g := v.2.2
    have m := v.1
    have x := tr.increases m le_rfl
    obtain ⟨y,z⟩ := w.top l m le_rfl
    have three := z (by omega)
    obtain ⟨a1,_,_,_,a5⟩ := w.upper.lastLay lay m
    have mu := w.upper.threeLay m le_rfl three
    by_cases ma : many a (val₂ a l)
    · exact atLastR24 back m (a1.mpr ⟨three,ma⟩)
    have nm := mt mu.2.mpr ma
    have n := mu.1
    have five := a5.mpr ⟨three,by omega⟩
    have := tr.leaps m (.inr five)
    omega
  have fin : at₂ b (cutI p t b) (I p t b+4) → lastKind false b (cutI p t b) 1 := by
    rw [eq,e]
    exact last
  interval_cases j <;> exact ⟨z,q,s',fin⟩


-- A smaller mark blocking a tail entry cannot come from the head.
-- At equal part sizes, every mark in the tail is smaller than the head mark.
theorem tailValid21 {z : Entry} (h : C k r (z::a)) : C k r a := by
  obtain ⟨hd,tl⟩ := List.pairwise_cons.mp h.ordered
  refine ⟨tl,fun w hw => h.bounds w (List.mem_cons_of_mem _ hw),?_⟩
  intro w hw j jp lt
  obtain ⟨y,m,le,near⟩ := h.least w (List.mem_cons_of_mem _ hw) j jp lt
  rcases List.mem_cons.mp m with rfl|m
  · have rel := hd w hw
    have smaller : w.2 < j := (rel.2.1 (le_antisymm rel.1 le)).2
    omega
  exact ⟨y,m,le,near⟩

theorem headMarkLE21 (h : C k r ((u,d)::a)) (g : C k r ((u,v)::a)) : d ≤ v := by
  by_contra! lt
  have pos : 0 < v := (g.bounds _ List.mem_cons_self).2.1
  obtain ⟨y,m,_,near⟩ := h.least _ List.mem_cons_self v pos lt
  rcases List.mem_cons.mp m with e|m
  · exact lt.ne (congrArg Prod.snd e)
  exact near.not_ge (((List.pairwise_cons.mp g.ordered).1 _ m).2.2 rfl)

theorem fixedOrder21 (h : C k r a) (g : C k r b) (e : (parts a).Perm (parts b)) : a=b := by
  have sorted (x : Shape) (c : C k r x) : (parts x).Pairwise (· ≥ ·) := by
    rw [parts,List.pairwise_map]
    exact c.ordered.imp fun rel => rel.1
  have eq : parts a = parts b := List.Perm.eq_of_pairwise
    (fun _ _ _ _ ge le => le_antisymm le ge) (sorted a h) (sorted b g) e
  clear e
  induction a generalizing b with
  | nil => simpa [parts] using eq.symm
  | cons x a ih =>
    cases b with
    | nil => simp [parts] at eq
    | cons y b =>
      obtain ⟨u,d⟩ := x
      obtain ⟨v,j⟩ := y
      obtain ⟨rfl,tl⟩ := List.cons.inj (show u :: parts a = v :: parts b from eq)
      have rest := ih (tailValid21 h) (tailValid21 g) tl
      subst b
      rw [le_antisymm (headMarkLE21 h g) (headMarkLE21 g h)]

theorem exchangeUnique21 {x : Shape} {src dst : List ℕ} (h : C k r a) (g : C k r b)
    (p : exchange x a src dst) (q : exchange x b src dst) : a=b := by
  obtain ⟨l,pl,pa⟩ := p
  obtain ⟨m,qm,qb⟩ := q
  have rest := (List.perm_append_left_iff src).mp (pl.symm.trans qm)
  exact fixedOrder21 h g (pa.trans ((rest.append_left dst).trans qb.symm))

-- For a reduction block with known endpoints its type is determined
-- by the left tag, the next even part and the last one-marked test.
theorem backType21 (h : blockKind false b i j d) :
    (if tag b i=3 then
       if occurs b i then 1 else if (val₂ b j-4,1) ∈ b then 3 else 2
     else if 2 ≤ (parts b).count (val₂ b i+2) then 4 else 5) = d := by
  have le := h.1.2.1
  have w := h.2
  simp only [Bool.false_eq_true,ite_false] at w
  split at w
  · obtain ⟨tg,m⟩ := w i le_rfl le
    simp [tg,m]
  · simp [w.1 i le_rfl le,w.2.1,w.2.2]
  · simp [w.1 i le_rfl le,w.2.1,w.2.2]
  · obtain ⟨tg,m⟩ := w i le_rfl le
    norm_num [tg,m]
  · have tg : tag b i ≠ 3 := by have := w.1 i le_rfl le; omega
    have ct : ¬2 ≤ (parts b).count (val₂ b i+2) := by have := w.2; omega
    simp [tg,ct]
  contradiction

theorem backExtend21 {G : Blocks} (g : layout false b l G) (p : 0 < i) (q : i+1 ≤ l)
    (e : G i=(u,v,d)) (le : i+1 ≤ v) : G (i+1)=(u,v,d) := by
  obtain ⟨x,y,c,r,lo,_,_,_,all,_⟩ := g i p (by omega)
  have same := r.symm.trans e
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  exact all _ (by omega) le

theorem backUnique21 {B G : Blocks} (f : layout false b l B) (g : layout false b l G)
    (p : 0 < i) (q : i ≤ l) : B i=G i := by
  induction i with
  | zero => omega
  | succ i ih =>
    obtain ⟨x,y,c,e,xi,iy,yl,h,ab,mf⟩ := f _ p q
    obtain ⟨u,v,d,r,ui,iv,vl,w,ag,mg⟩ := g _ p q
    have left : x=u := by
      by_cases lx : x ≤ i
      · have pos := h.1.1.trans_le lx
        have prev := (ih pos (by omega)).symm.trans (ab i lx (by omega))
        exact congrArg Prod.fst ((backExtend21 g pos q prev iy).symm.trans r)
      by_cases lu : u ≤ i
      · have pos := w.1.1.trans_le lu
        have prev := (ih pos (by omega)).trans (ag i lu (by omega))
        exact congrArg Prod.fst (e.symm.trans (backExtend21 f pos q prev iv))
      omega
    subst u
    have right := le_antisymm (mg y c yl h) (mf v d vl w)
    subst v
    rw [e,r,(backType21 h).symm.trans (backType21 w)]

def Rel21 (k r p t : ℕ) (a b : Shape) : Prop :=
  Small k r p t a ∧ Mid k r p t b ∧ cutI p t a = cutI p t b ∧
    ∃ B, layout false b (cutI p t b) B ∧ Tracked24 a b (cutI p t a) B ∧
      S24 a (cutI p t a) = list25 b B (cutI p t b)

theorem Rel21.sameOutput {c : Shape} (h : Rel21 k r p t a b) (g : Rel21 k r p t a c) :
    b = c := by
  obtain ⟨_,hb,_,_,_,tr,_⟩ := h
  obtain ⟨_,hc,_,_,_,ts,_⟩ := g
  exact exchangeUnique21 hb.1.valid hc.1.valid tr.ex ts.ex

theorem Rel21.sameInput {c : Shape} (h : Rel21 k r p t a b) (g : Rel21 k r p t c b) :
    a = c := by
  obtain ⟨ha,_,_,B,lb,tr,ea⟩ := h
  obtain ⟨hc,_,_,G,lg,ts,ec⟩ := g
  -- Only entries up to the cut are specified by a layout.
  have same : list25 b B (cutI p t b) = list25 b G (cutI p t b) := by
    unfold list25 Audit.A8199.segment
    apply List.map_congr_left
    intro i hi
    obtain ⟨pos,le⟩ := (sourceRange24 _ _).mp hi
    unfold point25
    rw [backUnique21 lb lg pos le]
  have eq := ea.trans (same.trans ec.symm)
  have back {u v : Shape} {s d : List ℕ} (e : exchange u v s d) : exchange v u d s := by
    obtain ⟨rest,x,y⟩ := e
    exact ⟨rest,y,x⟩
  have e := tr.ex
  rw [eq] at e
  exact exchangeUnique21 ha.valid hc.valid (back e) (back ts.ex)

theorem bij21
    (ex : ∀ k r, parameters k r → ∀ p t a, Small k r p t a → ∃ b, Rel21 k r p t a b)
    (rev : ∀ k r, parameters k r → ∀ p t b, Mid k r p t b → ∃ a, Rel21 k r p t a b) :
    Audit.A8199.claim_21 := by
  intro k r par p t
  choose! f hf using ex k r par p t
  refine ⟨f,⟨fun a ha => (hf a ha).2.1,?_,?_⟩,?_⟩
  · intro a ha c hc e
    have h := hf a ha
    rw [e] at h
    exact h.sameInput (hf c hc)
  · intro b hb
    obtain ⟨a,h⟩ := rev k r par p t b hb
    exact ⟨a,h.1,(hf a h.1).sameOutput h⟩
  · intro a ha
    obtain ⟨_,_,_,_,_,tr,_⟩ := hf a ha
    exact tr.mass

theorem Tracked24.listF21 (tr : Tracked24 a b l B) (lay : layout true a l B) :
    S24 a l=list25 b B l := by
  unfold S24 list25 Audit.A8199.segment
  apply List.map_congr_left
  intro i m
  obtain ⟨p,q⟩ := (sourceRange24 _ _).mp m
  obtain ⟨x,y,d,e,_,_,_,bl,_⟩ := lay i p q
  have rg := rangeLay bl
  have ht := sourceTag24 lay p q
  rw [source24,point25,tr.first _ p q,moveBy24]
  rw [e] at ht ⊢
  dsimp only at ht ⊢
  split_ifs <;> omega

theorem lateCutF21 (h : Small k r p t a) (z : 6 ≤ j) (q : j ≤ 12)
    (s : smallCase p t a j) (w : BandR24 k r p t l (I p t a) a) (hb : Small k r p t b)
    (tr : Tracked24 a b l B)
    (tags : ∀ i, l < i → i≤n₂ a → tag b i=tag a i)
    (mem : ∀ v, v ≤ I p t a+2 → (v∈parts b ↔ v∈parts a))
    (edge : ∀ i, 0 < i → i≤l → val₂ b i=I p t a+4 → tag b i=3) :
    cutI p t b=l := by
  have fl : Zone24 a l (I p t a) :=
    ⟨w.upper.bound,fun i x y => by have := (w.top i x y).1; omega,w.bot⟩
  have keep (i) (x : 0 < i) (y : i≤n₂ a) (g : val₂ a i ≤ I p t a) :
      val₂ b i=val₂ a i ∧ tag b i=tag a i := by
    have r : l < i := lt_of_not_ge (fun z => (fl.top i x z).not_ge g)
    exact ⟨tr.rest i r y,tags i r y⟩
  have grow (i) (x : 0 < i) (y : i≤n₂ a) (g : I p t a < val₂ a i) :
      I p t a+4 ≤ val₂ b i := by
    have r : i ≤ l := le_of_not_gt (fun z => g.not_ge (w.bot i z y))
    exact le_trans (w.top i x r).1 (tr.increases x r)
  have ed (i) (x : 0 < i) (y : i≤n₂ a) (g : val₂ b i=I p t a+4) : tag b i=3 := by
    rcases le_or_gt i l with r|r
    · exact edge _ x r g
    have := w.bot i r y
    rw [tr.rest i r y] at g
    omega
  have eq := (lateKeep24 h hb z q s tr.size keep grow mem ed).2
  rw [cutI,eq,fl.moved tr]

theorem forward21 : ∀ k r, parameters k r → ∀ p t a, Small k r p t a →
    ∃ b, Rel21 k r p t a b := by
  intro k r par p t a h
  obtain ⟨j,⟨z,q⟩,s⟩ := smallCaseCover par h
  rcases le_or_gt j 5 with e|e
  · obtain ⟨cut,w⟩ := earlyBand24 h z e s
    obtain ⟨b,B,_,hb,lay,back,tr,_,mem,edge⟩ := w.run par
    have mid := earlyMidR24 par h z e s hb lay back tr (mem _ le_rfl)
      (fun ip => edge p ip le_rfl)
    have cut' := (earlyBandR25 par hb z e mid).1
    refine ⟨b,h,⟨hb,j,⟨z,q⟩,mid⟩,cut.trans cut'.symm,B,?_⟩
    rw [cut,cut']
    exact ⟨back,tr,tr.listF21 lay⟩
  have w := lateBandR24 h e q s (lateIndex24 h e q s).2.2
  obtain ⟨b,B,_,hb,lay,back,tr,tags,mem,edge⟩ := w.run par
  have mid := finishLate24 h e q s w hb lay back tr tags mem edge
  have cut := lateCutF21 h e q s w hb tr tags mem edge
  refine ⟨b,h,⟨hb,j,⟨z,q⟩,mid⟩,cut.symm,B,?_⟩
  rw [cut]
  exact ⟨back,tr,tr.listF21 lay⟩



theorem reverse21 : ∀ k r, parameters k r → ∀ p t b, Mid k r p t b → ∃ a, Rel21 k r p t a b := by
  rintro k r par p t b ⟨h,j,v,s⟩
  obtain ⟨a,ha,_,eq,B,lay,tr,src,_⟩ := roundTrip25 par h v s
  exact ⟨a,ha,⟨h,j,v,s⟩,eq,B,lay,by rw [eq];exact tr,by rw [eq];exact src⟩




theorem samePerm22 {L M : List ℕ} (nl : L.Nodup) (nm : M.Nodup)
    (em : ∀ x, x ∈ L ↔ x ∈ M)
    (ex : exchange a b L ((2*t+1)::L.map (·+2))) :
    exchange a b M ((2*t+1)::M.map (·+2)) := by
  have perm := (List.perm_ext_iff_of_nodup nl nm).mpr em
  obtain ⟨z,p,q⟩ := ex
  exact ⟨z,p.trans (perm.append_right _),q.trans (((perm.map (·+2)).cons _).append_right _)⟩

theorem sameFeed22 {L M : List ℕ} (f : Feed28 k r t n m g d u a L)
    (e : Feed28 k r t n m g d u a M) (ex : exchange a b L ((2*t+1)::L.map (·+2))) :
    exchange a b M ((2*t+1)::M.map (·+2)) :=
  samePerm22 f.nodup e.nodup (fun x => (f.mem x).trans (e.mem x).symm) ex

theorem sameOut22 {L M : List ℕ} (f : Feed28 k r t n m g d u a L)
    (e : Out31 k r t n m g d u b M) (ex : exchange a b L ((2*t+1)::L.map (·+2))) :
    exchange a b M ((2*t+1)::M.map (·+2)) :=
  samePerm22 f.nodup e.nodup (fun x => (f.mem x).trans (e.mem x).symm) ex


-- Distinct early middle cases can select different small cases, but every
-- such selection gives the empty source list.
theorem midPick22 (par : parameters k r) (h : Small k r p t a)
    (vj : validCase j) (sj : midCase p t a j) :
    insertSources p j a = insertSources p (sInf {m | smallCase p t a m}) a := by
  obtain ⟨z,hi⟩ := vj
  by_cases early : j ≤ 5
  · obtain ⟨_,one,two,three,four,five⟩ := prove_claim_20 k r par p t a h
    have sm : ∃ m, m ≤ 5 ∧ smallCase p t a m := by
      clear hi
      interval_cases j
      · exact ⟨1,by decide,one sj⟩
      · rcases two sj with s | s
        · exact ⟨1,by decide,s⟩
        exact ⟨2,by decide,s⟩
      · rcases three sj with s | s
        · exact ⟨1,by decide,s⟩
        exact ⟨3,by decide,s⟩
      · rcases four sj with s | s
        · exact ⟨1,by decide,s⟩
        exact ⟨2,by decide,s⟩
      rcases five sj with s | s
      · exact ⟨4,by decide,s⟩
      exact ⟨5,by decide,s⟩
    obtain ⟨m,le,s⟩ := sm
    have low := (Nat.sInf_le (s:={m | smallCase p t a m}) s).trans le
    simp only [insertSources,early,low,ite_true]
  have lo : 6 ≤ j := by omega
  have s : smallCase p t a j := by
    clear z
    interval_cases j <;> exact sj.2.2.1
  obtain ⟨f,_,mx⟩ := lateBase24 lo hi s
  let c := sInf {i | smallCase p t a i}
  have w : smallCase p t a c := Nat.sInf_mem (s:={i | smallCase p t a i}) ⟨j,s⟩
  have le : c ≤ j := Nat.sInf_le (s:={i | smallCase p t a i}) s
  have eq := (lateClass24 h f.1 mx hi s).symm.trans (lateClass24 h f.1 mx (le.trans hi) w)
  exact congrArg (fun n => insertSources p n a) eq

theorem midSource22 (par : parameters k r) (h : Small k r p t a)
    (vj : validCase j) (sj : midCase p t a j) (vi : validCase i) (si : midCase p t a i) :
    insertSources p j a = insertSources p i a :=
  (midPick22 par h vj sj).trans (midPick22 par h vi si).symm

-- Cases 6 and 8 both use the same segment. A hole rules out every early
-- choice with the same last two-marked part.
theorem equalPick22 (par : parameters k r) (h : EqualC k r p t b)
    (vj : validCase j) (sj : equalCase p t b j) :
    sepTargets p t j b = sepTargets p t (sInf {m | equalCase p t b m}) b := by
  let e := sInf {m | equalCase p t b m}
  have le : e ≤ j := Nat.sInf_le (s:={m | equalCase p t b m}) sj
  change sepTargets p t j b = sepTargets p t e b
  by_cases early : j ≤ 5
  · simp only [sepTargets,early,le.trans early,ite_true]
  by_cases flat : j=6 ∨ j=8
  · have data : at₂ b p (2*t+4) ∧ ∃ i, hole b p i := by
      rcases flat with rfl|rfl <;> exact ⟨sj.1,sj.2.2.2⟩
    obtain ⟨⟨pos,_,val⟩,m,line,no⟩ := data
    have ec : equalCase p t b e := Nat.sInf_mem (s:={m | equalCase p t b m}) ⟨j,sj⟩
    have low : ¬e ≤ 5 := by
      intro sm
      interval_cases e
      · exact ec
      · have g : aboveAt b p (2*t+8) := ec
        unfold aboveAt at g
        omega
      · have := ec.1.2.2
        omega
      · have := ec.1.2.2
        omega
      · have := ec.1.2.2
        omega
      exact no (ec.2.2 m line)
    have hi : j ≤ 8 := by omega
    simp only [sepTargets,early,low,hi,le.trans hi,ite_false,ite_true]
  have eq : e=j := by
    by_cases single : j=9 ∨ j=11
    · exact (singleLine31 par h single sj).selected
    have fam : j=7 ∨ j=10 ∨ j=12 := by unfold validCase at vj; omega
    obtain ⟨f,q,one,i,gap,kind⟩ := joinWitness31 par h sj fam
    exact (joinAtHole31 par h f q one gap kind).selected
  exact congrArg (fun n => sepTargets p t n b) eq.symm

theorem equalTarget22 (par : parameters k r) (h : EqualC k r p t b)
    (vj : validCase j) (sj : equalCase p t b j) (vi : validCase i) (si : equalCase p t b i) :
    sepTargets p t j b = sepTargets p t i b :=
  (equalPick22 par h vj sj).trans (equalPick22 par h vi si).symm


-- The singleton after insertion is at p+1-n.  In case 12,
-- Joined28.targets31 identifies this position with singleStart.
theorem forward22 (par : parameters k r) (h : Small k r p t a)
    (lo : 6 ≤ j) (hi : j ≤ 12) (s : midCase p t a j) :
    ∃ b, EqualC k r p t b ∧ equalCase p t b j ∧ insertOdd p t j a b ∧
      separateOdd p t j b a ∧ incSize p t a b := by
  have sc : smallCase p t a j := by interval_cases j <;> exact s.2.2.1
  have f := input28 h lo hi sc s
  have len := lengthIn28 h lo hi sc
  obtain ⟨b,cb,o⟩ := f.ready par
  have w := makeLocalR28 h sc s lo hi f len cb o
  have cut (idx : D p t b = I p t a) : cutD p t b = cutI p t a := by
    rw [cutD,idx]
    exact heightExact24 w.zone.bound w.zone.top w.zone.bot
  have out : EqualC k r p t b ∧ equalCase p t b j ∧
      Out31 k r t (nl28 p t j a) (nh28 p t j a) (g28 j) (d28 j)
        (I p t a) b (sepTargets p t j b) := by
    by_cases fam : j=7 ∨ j=10 ∨ j=12
    · have join : g28 j=1 := ite_eq_left fam
      obtain ⟨family,base⟩ := joinedBand28 h sc fam
      have endEq := f.endEq
      unfold high28 at endEq
      have joined := joinedOutput28 w o join len (by omega) base family
      obtain ⟨eq,ec,idx⟩ := joined.finish par
      have rev := joined.out31 eq (cut idx)
      have lp := w.pos
      rw [show p+1-(p+1-nl28 p t j a)=nl28 p t j a by omega,
          show p+1-nl28 p t j a-1-cutI p t a=nh28 p t j a by omega] at rev
      rw [join]
      exact ⟨eq,ec,rev⟩
    have result : EqualC k r p t b ∧ equalCase p t b j ∧ D p t b=I p t a := by
      by_cases z : j=6 ∨ j=8
      · exact mkFlat28 par h sc z w f o
      exact Single28.finish par (mkSingle28 h sc (by omega) w f o)
    obtain ⟨eq,ec,idx⟩ := result
    have flat : j=6 ∨ j=8 ∨ j=9 ∨ j=11 := by omega
    have rev := (fromFlat31 par eq ec flat).1
    rw [cut idx,idx] at rev
    refine ⟨eq,ec,?_⟩
    rcases flat with rfl|rfl|rfl|rfl <;> exact rev
  obtain ⟨eq,ec,rev⟩ := out
  obtain ⟨rest,src,dst⟩ := sameOut22 f rev o.ex
  exact ⟨b,eq,ec,o.ex,⟨rest,dst,src⟩,massIn28 h lo hi sc o.ex⟩


variable {k r p t j l u s n m g : ℕ} {a b : Shape}

theorem BandR31.inverse22 (w : BandR31 k r p t l u j s a)
    (f : Feed28 k r t n m g (d28 j) u a (sepTargets p t j b))
    (o : Output28 t n m g (d28 j) u a b (sepTargets p t j b))
    (sizes : (if j=7 ∨ j=8 then 0 else if j=12 then p+1-s else p-l)=n ∧
      (if j=7 ∨ j=8 then p-l else if j=12 then s-1-l else 0)=m ∧ g28 j=g) :
    Small k r p t a ∧ midCase p t a j ∧ insertOdd p t j a b ∧
      separateOdd p t j b a ∧ incSize p t a b := by
  have wt := fun i (x : l < i) (y : i ≤ p) => w.starts x y
  obtain ⟨sm,mid,ix,cut⟩ := w.done
  obtain ⟨lo,hi⟩ := w.rangeJ
  have first := (w.clusters wt).1
  have cl := (w.case wt).1
  have back := input28 sm lo hi cl mid
  rw [nl28,nh28,first,cut,sizes.1,sizes.2.1,sizes.2.2,ix] at back
  have ins : insertOdd p t j a b := sameFeed22 f back o.ex
  refine ⟨sm,mid,ins,?_,massIn28 sm lo hi cl ins⟩
  obtain ⟨r,e,x⟩ := o.ex
  exact ⟨r,x,e⟩

theorem reverse22 (par : parameters k r) (h : EqualC k r p t b)
    (lo : 6 ≤ j) (hi : j ≤ 12) (s : equalCase p t b j) :
    ∃ a, Small k r p t a ∧ midCase p t a j ∧ insertOdd p t j a b ∧
      separateOdd p t j b a ∧ incSize p t a b := by
  by_cases fam : j=6 ∨ j=8 ∨ j=9 ∨ j=11
  · obtain ⟨out,w,sz,ln,single⟩ := fromFlat31 par h s fam
    obtain ⟨a,f,o⟩ := out.ready par
    have e := recoverFlat31 fam w sz ln single f o
    refine ⟨a,e.inverse22 f o ?_⟩
    unfold g28
    split_ifs <;> omega
  have join : j=7 ∨ j=10 ∨ j=12 := by omega
  obtain ⟨out,w⟩ := fromJoin31 par h s join
  obtain ⟨a,f,o⟩ := out.ready par
  have e := recoverJoined31 join w f o
  refine ⟨a,e.inverse22 f o ?_⟩
  have cf := w.family
  unfold g28
  split_ifs at cf ⊢ <;> omega



variable {k r p t i j : ℕ} {a b : Shape}

def Rel22 (k r p t : ℕ) (a b : Shape) : Prop :=
  Small k r p t a ∧ EqualC k r p t b ∧ incSize p t a b ∧
    ∃ j, validCase j ∧ midCase p t a j ∧ equalCase p t b j ∧
       insertOdd p t j a b ∧ separateOdd p t j b a

theorem Rel22.sameOutput {c : Shape} (par : parameters k r)
    (h : Rel22 k r p t a b) (g : Rel22 k r p t a c) : b=c := by
  obtain ⟨ha,hb,_,j,v,s,_,ia,_⟩ := h
  obtain ⟨_,hc,_,i,u,r,_,ib,_⟩ := g
  unfold insertOdd at ia ib
  rw [midSource22 par ha v s u r] at ia
  exact exchangeUnique21 hb.valid hc.valid ia ib

theorem Rel22.sameInput {c : Shape} (par : parameters k r)
    (h : Rel22 k r p t a b) (g : Rel22 k r p t c b) : a=c := by
  obtain ⟨ha,hb,_,j,v,_,s,_,ia⟩ := h
  obtain ⟨hc,_,_,i,u,_,r,_,ib⟩ := g
  unfold separateOdd at ia ib
  rw [equalTarget22 par hb v s u r] at ia
  exact exchangeUnique21 ha.valid hc.valid ia ib

theorem mapMid22 (par : parameters k r) (p t : ℕ) :
    ∀ a, Mid k r p t a → ∃ b, Rel22 k r p t a b := by
  rintro a ⟨h,j,v,s⟩
  rcases le_or_gt j 5 with hi|lo
  · obtain ⟨b,ins,eq,ec,_,sz⟩ := insertedR29 par h v s
    refine ⟨b,h,eq,sz,j,v,s,ec,ins,?_⟩
    simp only [insertOdd,separateOdd,sepTargets,insertSources,hi,ite_true,List.map_nil] at ins ⊢
    obtain ⟨r,e,g⟩ := ins
    exact ⟨r,g,e⟩
  obtain ⟨b,eq,ec,ins,sep,sz⟩ := forward22 par h lo v.2 s
  exact ⟨b,h,eq,sz,j,v,s,ec,ins,sep⟩

theorem mapEqual22 (par : parameters k r) (h : EqualC k r p t b) :
    ∃ a, Rel22 k r p t a b := by
  obtain ⟨j,v,s⟩ := coverEqual par h
  rcases le_or_gt j 5 with hi|lo
  · have win := window par h v.1 hi s
    obtain ⟨d,a,e⟩ := makeBack par h win
    obtain ⟨sm,w,q⟩ := e.small par h win
    have mid := backClass par h e sm w q v.1 hi s
    have cut := (earlyI29 par sm v.1 hi mid).2
    refine ⟨a,sm,h,⟨?_,?_⟩,j,v,mid,s,?_,?_⟩
    · rw [cut,weight,weight,e.perm.sum_eq,List.sum_cons]
      omega
    · simpa [parts] using e.perm.length_eq
    · simp only [insertOdd,insertSources,hi,ite_true,List.map_nil]
      exact ⟨parts a,List.Perm.refl _,e.perm⟩
    · simp only [separateOdd,sepTargets,hi,ite_true,List.map_nil]
      exact ⟨parts a,e.perm,List.Perm.refl _⟩
  obtain ⟨a,sm,mid,ins,sep,sz⟩ := reverse22 par h lo v.2 s
  exact ⟨a,sm,h,sz,j,v,mid,s,ins,sep⟩

-- [REPAIR] PROOF_COMPLETION L1574-1575: For each of the twelve classes we verify that reversing insertion recovers the identical multiset and that the greedy marking determines a unique partition in either direction.
theorem prove_claim_22 : Audit.A8199.claim_22 := by
  intro k r par p t
  choose! f hf using mapMid22 par p t
  refine ⟨f,⟨fun a ha => (hf a ha).2.1,?_,?_⟩,fun a ha => (hf a ha).2.2.1⟩
  · intro a ha c hc e
    have h := hf a ha
    rw [e] at h
    exact h.sameInput par (hf c hc)
  intro b hb
  obtain ⟨a,h⟩ := mapEqual22 par hb
  obtain ⟨j,v,s,_⟩ := h.2.2.2
  have m : Mid k r p t a := ⟨h.1,j,v,s⟩
  exact ⟨a,m,(hf a m).sameOutput par h⟩

-- [REPAIR] PROOF_COMPLETION L776-792: We prove that dilation preserves the cut at the insertion index in every case, so both weight increments combine with the very same cut.
theorem prove_claim_1 : Audit.A8199.claim_1 := by
  intro k r par p t
  choose! f hf using forward21 k r par p t
  have bij : Set.BijOn f {a | Small k r p t a} {a | Mid k r p t a} := by
    refine ⟨fun a ha => (hf a ha).2.1,?_,?_⟩
    · intro a ha c hc e
      have h := hf a ha
      rw [e] at h
      exact h.sameInput (hf c hc)
    intro b hb
    obtain ⟨a,h⟩ := reverse21 k r par p t b hb
    exact ⟨a,h.1,(hf a h.1).sameOutput h⟩
  obtain ⟨g,hg,mg⟩ := prove_claim_22 k r par p t
  refine ⟨g ∘ f,hg.comp bij,?_⟩
  intro a ha
  obtain ⟨_,hm,eq,_,_,tr,_⟩ := hf a ha
  obtain ⟨w,l⟩ := tr.mass
  obtain ⟨z,y⟩ := mg (f a) hm
  simp only [Function.comp_apply]
  omega

end Sub.S10436
