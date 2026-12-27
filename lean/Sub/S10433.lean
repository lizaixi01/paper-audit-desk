import Mathlib
import Audit.A8199

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10433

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

-- [REPAIR] DOMAIN_CLARIFICATION L1106,L1136,L1174,L1201,L1228,L1255,L1284-1286: Equal copies have the same value after the prescribed replacements. The exchange uses each specified source once, inserts one odd part, and the output has its own sorted greedy marking.
-- [REPAIR] PROOF_COMPLETION L1329-1380: We verify admissibility and locate the second row parts from their separations and the unchanged upper portion. This supplies the common argument and all seven cases without assuming intermediate claims.
theorem prove_claim_28 : Audit.A8199.claim_28 := by
  intro k r par p t j lo hi a h mid
  exact insertedR28 par h lo hi mid

end Sub.S10433
