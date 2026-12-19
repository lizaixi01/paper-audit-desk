import Mathlib
import Audit.A5169
import Audit.A5169s46

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8405

open Audit.A5169
open Audit.A5169s46 (leD inc spanD seg routesLo routesHi written point)
open scoped Classical

def lowPath : Fin 5 → Finset (Fin 20) :=
  ![{0,1,8,9,10},{0,2,3,8,9,10},{0,4,5,8,9,10},{0,2,7,10},{0,4,6,10}]
def highPath : Fin 4 → Finset (Fin 20) :=
  ![{10,11,15,17,18,19},{10,13,14,15,17,18,19},{10,13,16,18,19},{10,12,19}]
def through (r s : Fin 20) :=
  (r ≤ 10 ∧ 10 ≤ s) ∨ (∃ k, r ∈ lowPath k ∧ s ∈ lowPath k) ∨
    (∃ k, r ∈ highPath k ∧ s ∈ highPath k)

theorem pathOrder : ∀ r s : Tag32, r ≤ s ↔ r.id ≤ s.id ∧ through r.id s.id := by
  unfold through
  decide +kernel

def here (t : Fin 20) (x : ℝ) := inside32 ⟨t⟩ ((x-4)*100)
theorem coordinate (x : Point32) : label32 x=x.num/100+4 := rfl
theorem hasTag (x : Point32) (t : Fin 20) :
    here t (label32 x) ↔ t=x.tag.id := by
  have e : (label32 x-4)*100=x.num := by rw [coordinate];ring
  unfold here
  rw [e]
  constructor
  · intro h
    have eq : (⟨⟨t⟩,x.num,h⟩ : Point32)=x := numInj32 rfl
    exact congrArg (fun z => z.tag.id) eq
  intro h
  subst t
  exact x.legal

theorem lowTest (x : ℝ) : routesLo x 0 ↔ ∃ t ∈ lowPath 0, here t x := by
  simp only [lowPath,routesLo,Matrix.cons_val_zero,Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left]
  norm_num [seg,here,inside32,lo32,hi32,leftOpen,rightOpen]
  grind

theorem lowTest1 (x : ℝ) : routesLo x 1 ↔ ∃ t ∈ lowPath 1, here t x := by
  rw [show lowPath 1={0,2,3,8,9,10} by rfl]
  simp only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left]
  norm_num [routesLo,seg,here,inside32,lo32,hi32,leftOpen,rightOpen]
  grind

theorem lowTest2 (x : ℝ) : routesLo x 2 ↔ ∃ t ∈ lowPath 2, here t x := by
  rw [show lowPath 2={0,4,5,8,9,10} by rfl]
  simp only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left]
  norm_num [routesLo,seg,here,inside32,lo32,hi32,leftOpen,rightOpen]
  grind

theorem lowTest3 (x : ℝ) : routesLo x 3 ↔ ∃ t ∈ lowPath 3, here t x := by
  rw [show lowPath 3={0,2,7,10} by rfl]
  simp only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left]
  norm_num [routesLo,seg,here,inside32,lo32,hi32,leftOpen,rightOpen]
  grind

theorem lowTest4 (x : ℝ) : routesLo x 4 ↔ ∃ t ∈ lowPath 4, here t x := by
  rw [show lowPath 4={0,4,6,10} by rfl]
  simp only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left]
  norm_num [routesLo,seg,here,inside32,lo32,hi32,leftOpen,rightOpen]
  grind

theorem highTest0 (x : ℝ) : routesHi x 0 ↔ ∃ t ∈ highPath 0, here t x := by
  rw [show highPath 0={10,11,15,17,18,19} by rfl]
  simp only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left]
  norm_num [routesHi,seg,here,inside32,lo32,hi32,leftOpen,rightOpen]
  grind

theorem highTest1 (x : ℝ) : routesHi x 1 ↔ ∃ t ∈ highPath 1, here t x := by
  rw [show highPath 1={10,13,14,15,17,18,19} by rfl]
  simp only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left]
  norm_num [routesHi,seg,here,inside32,lo32,hi32,leftOpen,rightOpen]
  grind

theorem highTest2 (x : ℝ) : routesHi x 2 ↔ ∃ t ∈ highPath 2, here t x := by
  rw [show highPath 2={10,13,16,18,19} by rfl]
  simp only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left]
  norm_num [routesHi,seg,here,inside32,lo32,hi32,leftOpen,rightOpen]
  grind

theorem highTest3 (x : ℝ) : routesHi x 3 ↔ ∃ t ∈ highPath 3, here t x := by
  rw [show highPath 3={10,12,19} by rfl]
  simp only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left]
  norm_num [routesHi,seg,here,inside32,lo32,hi32,leftOpen,rightOpen]
  grind

theorem lowRoute (x : ℝ) (k : Fin 5) :
    routesLo x k ↔ ∃ t ∈ lowPath k, here t x := by
  fin_cases k
  · exact lowTest x
  · exact lowTest1 x
  · exact lowTest2 x
  · exact lowTest3 x
  · exact lowTest4 x

theorem highRoute (x : ℝ) (k : Fin 4) :
    routesHi x k ↔ ∃ t ∈ highPath k, here t x := by
  fin_cases k
  · exact highTest0 x
  · exact highTest1 x
  · exact highTest2 x
  · exact highTest3 x

theorem pointLabel (p : Point32) : point (label32 p) := by
  have u : ∀ i : Fin 20, (∃ k, i ∈ lowPath k) ∨ ∃ k, i ∈ highPath k := by decide +kernel
  unfold point
  simp only [lowRoute,highRoute,hasTag]
  simpa only [exists_eq_right] using u p.tag.id

theorem labelPoint {t : ℝ} (p : point t) : ∃ z, label32 z=t := by
  have e : ∃ i, here i t := by
    unfold point at p
    simp only [lowRoute,highRoute] at p
    rcases p with ⟨_,i,_,h⟩ | ⟨_,i,_,h⟩ <;> exact ⟨i,h⟩
  obtain ⟨i,h⟩ := e
  exact ⟨⟨⟨i⟩,(t-4)*100,h⟩,by rw [coordinate];dsimp;ring⟩

theorem label_unique : Function.Injective label32 := by
  intro x y h
  apply numInj32
  rw [coordinate,coordinate] at h;linarith

theorem tagLe {x y : Point32} (l : label32 x ≤ label32 y) : x.tag.id ≤ y.tag.id := by
  by_contra! t
  rw [coordinate,coordinate] at l
  linarith [tagOrder32 t]

theorem labelLe {x y : Point32} (l : x ≤ y) : label32 x ≤ label32 y := by
  rw [coordinate,coordinate]
  have u : x.num ≤ y.num := l.2
  linarith
theorem atB : label32 b32=4 := by norm_num [coordinate,b32,dot32]
theorem atA : label32 a32=7 := by norm_num [coordinate,a32,dot32]
theorem atC : label32 c32=9 := by norm_num [coordinate,c32,dot32]

theorem halfOrder (x : Point32) :
    (label32 x ≤ 5 ↔ x.tag.id ≤ 10) ∧ (5 ≤ label32 x ↔ 10 ≤ x.tag.id) := by
  have a : label32 p50=5 := by norm_num [coordinate,p50,dot32]
  have z : p50.tag.id=10 := rfl
  have e (x y : Point32) (t : x.tag.id=y.tag.id) (r : y=p50 ∨ x=p50) : x=y := by
    have both (u : Point32) (h : u.tag.id=10) : label32 u=5 := by
      have f := (hasTag u 10).mpr h.symm
      norm_num [here,inside32,lo32,hi32,leftOpen,rightOpen] at f
      grind
    have g : x.tag.id=10 := by
      rcases r with r|r
      · exact t.trans (by rw [r,z])
      · rw [r,z]
    exact label_unique ((both x g).trans (both y (t.symm.trans g)).symm)
  rw [←a,←z]
  constructor
  · refine ⟨tagLe,fun t => ?_⟩
    rcases t.eq_or_lt with b|b
    · rw [e _ _ b (Or.inl rfl)]
    · rw [coordinate,coordinate];linarith [tagOrder32 b]
  refine ⟨tagLe,fun t => ?_⟩
  rcases t.eq_or_lt with b|b
  · rw [e _ _ b (Or.inr rfl)]
  rw [coordinate,coordinate];linarith [tagOrder32 b]

theorem orderMatch (x y : Point32) : leD (label32 x) (label32 y) ↔ x ≤ y := by
  have lo (x : Point32) (k) : routesLo (label32 x) k ↔ x.tag.id ∈ lowPath k := by
    rw [lowRoute]
    simp only [hasTag,exists_eq_right]
  have hi (x : Point32) (k) : routesHi (label32 x) k ↔ x.tag.id ∈ highPath k := by
    rw [highRoute]
    simp only [hasTag,exists_eq_right]
  simp only [leD,(halfOrder x).1,(halfOrder y).2,lo,hi]
  exact ⟨fun ⟨p,q⟩ => ⟨(pathOrder _ _).mpr ⟨tagLe p,q⟩,by
    rw [coordinate,coordinate] at p;linarith⟩,fun p => ⟨labelLe p,((pathOrder _ _).mp p.1).2⟩⟩

theorem highChain (x y : Point32) (h : a32 ≤ x) (k : a32 ≤ y) : related x y := by
  have chk : ∀ a b : Tag32, 17 ≤ a.id → a.id ≤ b.id → a ≤ b := by decide +kernel
  have yes (r s : Point32) (q : a32 ≤ r) (z : label32 r ≤ label32 s) : r ≤ s := by
    have a : (17 : Fin 20) ≤ r.tag.id := tagLe (labelLe q)
    rw [coordinate,coordinate] at z
    exact ⟨chk _ _ a (tagLe (by rw [coordinate,coordinate];exact z)),by linarith⟩
  exact (le_total (label32 x) (label32 y)).imp (yes _ _ h) (yes _ _ k)

theorem minRelated (x y : Point32) (h : rowMin32 x y) : related x y := by
  rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact highChain x y u.1 v.1
  · exact Or.inl (u.le.trans v)
  exact Or.inr (v.le.trans u)

theorem maxRelated (x y : Point32) (h : rowMax32 x y) : related x y := by
  have k : a32 ≤ c32 := by
    change a32.tag ≤ c32.tag ∧ a32.num ≤ c32.num
    exact ⟨by decide +kernel,by norm_num [a32,c32,dot32]⟩
  rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact highChain x y (k.trans u) (k.trans v)
  · exact Or.inr (v.2.trans u.le)
  exact Or.inl (u.2.trans v.le)

theorem minMatch (x y z : Point32) (h : related x y) :
    ((x ≤ y ∧ z=x) ∨ (y ≤ x ∧ z=y)) ↔ label32 z=min (label32 x) (label32 y) := by
  constructor
  · rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact (min_eq_left (labelLe p)).symm
    exact (min_eq_right (labelLe p)).symm
  intro e
  rcases h with h|h
  · exact Or.inl ⟨h,label_unique (e.trans (min_eq_left (labelLe h)))⟩
  exact Or.inr ⟨h,label_unique (e.trans (min_eq_right (labelLe h)))⟩

theorem maxMatch (x y z : Point32) (h : related x y) :
    ((y ≤ x ∧ z=x) ∨ (x ≤ y ∧ z=y)) ↔ label32 z=max (label32 x) (label32 y) := by
  constructor
  · rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact (max_eq_left (labelLe p)).symm
    exact (max_eq_right (labelLe p)).symm
  intro e
  rcases h with h|h
  · exact Or.inr ⟨h,label_unique (e.trans (max_eq_right (labelLe h)))⟩
  exact Or.inl ⟨h,label_unique (e.trans (max_eq_left (labelLe h)))⟩

theorem toLower (x : Point32) :
    (leD (label32 x) 4 ∨ inc (label32 x) 4) ↔ lowerEx32 x := by
  rw [←atB]
  simp only [inc,orderMatch,lowerEx32,related,not_or]

theorem inMiddle (x : Point32) :
    spanD 4 7 (label32 x) ↔ x ∈ Set.Icc b32 a32 := by
  rw [←atB,←atA]
  simp only [spanD,orderMatch,Set.mem_Icc]

theorem minClause (x y : Point32) :
    (spanD 7 9 (label32 x) ∧ spanD 7 9 (label32 y) ∨
      (leD (label32 x) 4 ∧ label32 x ≠ 4) ∧ leD 4 (label32 y) ∨
      (leD (label32 y) 4 ∧ label32 y ≠ 4) ∧ leD 4 (label32 x)) ↔ rowMin32 x y := by
  rw [←atA,←atB,←atC]
  simp only [spanD,orderMatch,ne_eq,label_unique.eq_iff,rowMin32,Set.mem_Icc,lt_iff_le_and_ne]
  tauto

theorem maxClause (x y : Point32) :
    (leD 9 (label32 x) ∧ leD 9 (label32 y) ∨
      (leD 9 (label32 x) ∧ label32 x ≠ 9) ∧ (spanD 7 9 (label32 y) ∧ label32 y ≠ 7) ∨
      (leD 9 (label32 y) ∧ label32 y ≠ 9) ∧ (spanD 7 9 (label32 x) ∧ label32 x ≠ 7)) ↔
    rowMax32 x y := by
  rw [←atA,←atC]
  simp only [spanD,orderMatch,ne_eq,label_unique.eq_iff,rowMax32,Set.mem_Ioc,
    lt_iff_le_and_ne,ne_comm]
  grind

theorem tableMatch (op : Bin Point32) :
    printed32 op ↔ ∀ x y, label32 (op x y)=written (label32 x) (label32 y) := by
  unfold printed32
  refine forall_congr' fun x => forall_congr' fun y => ?_
  simp only [written,toLower,inMiddle,minClause,maxClause]
  split
  · rfl
  split
  · rfl
  split
  · exact minMatch x y _ (minRelated x y (by assumption))
  split
  · exact maxMatch x y _ (maxRelated x y (by assumption))
  rw [←atA,label_unique.eq_iff]

theorem axiomMatch (op : Bin Point32)
    (e : ∀ x y, label32 (op x y)=written (label32 x) (label32 y)) :
    twoAt op b32 a32 c32 ↔ Audit.A5169s46.claim_1 := by
  constructor
  · rintro ⟨⟨c,a,l,r⟩,_,_,f,g⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro u v p q
      obtain ⟨x,rfl⟩ := labelPoint p
      obtain ⟨y,rfl⟩ := labelPoint q
      rw [←e,←e,c]
      exact ⟨pointLabel _,rfl⟩
    · intro u v w p q s
      obtain ⟨x,rfl⟩ := labelPoint p
      obtain ⟨y,rfl⟩ := labelPoint q
      obtain ⟨z,rfl⟩ := labelPoint s
      rw [←e,←e,←e,←e,a]
    · intro u v w p q s t
      obtain ⟨x,rfl⟩ := labelPoint p
      obtain ⟨y,rfl⟩ := labelPoint q
      obtain ⟨z,rfl⟩ := labelPoint s
      simp only [←e,orderMatch] at t ⊢
      exact ⟨l _ _ _ t,r _ _ _ t⟩
    intro u p
    obtain ⟨x,rfl⟩ := labelPoint p
    rw [←atA,←atB,←atC,←e,←e,orderMatch,orderMatch]
    exact ⟨fun t => congrArg _ (f _ t),fun t => congrArg _ (g _ t)⟩
  rintro ⟨c,a,l,u⟩
  have m (x y z : Point32) (t : x ≤ y) := l _ _ _ (pointLabel x) (pointLabel y) (pointLabel z)
    ((orderMatch _ _).mpr t)
  have ord {x y : Point32} (t : x.tag ≤ y.tag) (v : x.num ≤ y.num) : x ≤ y := ⟨t,v⟩
  refine ⟨⟨?_,?_,?_,?_⟩,ord (by decide +kernel) (by norm_num [b32,a32,dot32]),
    ord (by decide +kernel) (by norm_num [a32,c32,dot32]),?_,?_⟩
  · intro x y
    apply label_unique
    rw [e,e]
    exact (c _ _ (pointLabel x) (pointLabel y)).2
  · intro x y z
    apply label_unique
    simp only [e]
    exact a _ _ _ (pointLabel x) (pointLabel y) (pointLabel z)
  · intro x y z t
    rw [←orderMatch,e,e];exact (m _ _ z t).1
  · intro x y z t
    rw [←orderMatch,e,e];exact (m _ _ z t).2
  · intro x t
    apply label_unique
    rw [e,atB]
    exact (u _ (pointLabel x)).1 (by rw [←atA,orderMatch];exact t)
  intro x t
  apply label_unique
  rw [e,atC]
  exact (u _ (pointLabel x)).2 (by rw [←atA,orderMatch];exact t)

theorem solution : Audit.A5169.claim_46 ↔ Audit.A5169s46.claim_1 := by
  constructor
  · rintro ⟨op,h,t⟩
    exact (axiomMatch op ((tableMatch op).mp h)).mp t
  intro h
  choose op e using fun x y => labelPoint (h.1 _ _ (pointLabel x) (pointLabel y)).1
  exact ⟨op,(tableMatch _).mpr e,(axiomMatch _ e).mpr h⟩

end Sub.S8405
