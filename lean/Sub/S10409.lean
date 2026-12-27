import Mathlib
import Audit.A8278

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10409

open Audit.A8278 Finset Filter
open scoped Classical Topology

variable {n : ℕ} {G : Graph n} {v : Vec n} {x i j : Fin n}

theorem fanSingle (G : Graph n) (x : Fin n) : (G.induce {x}).Connected := by
  refine ⟨fun a b => ?_⟩
  have e : a = b := Subtype.ext ((show a.val = x from a.property).trans
    (show b.val = x from b.property).symm)
  subst b
  exact SimpleGraph.Reachable.rfl

def fanTouches (G : Graph n) (A B : Set (Fin n)) :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

theorem fanFlip {A B : Set (Fin n)} (h : fanTouches G A B) : fanTouches G B A := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  exact ⟨b,hb,a,ha,e.symm⟩

def noFourAt (G : Graph n) (R : Finset (Fin n)) :=
  ¬ ∃ F : Fin 4 → Set (Fin n), (∀ i, F i ⊆ ↑R) ∧
    Pairwise (fun i j => Disjoint (F i) (F j)) ∧ (∀ i, (G.induce (F i)).Connected) ∧
    ∀ i j, i≠j → fanTouches G (F i) (F j)

theorem fanNoFour {R : Finset (Fin n)} (o : noFourAt G R) (A B C D : Set (Fin n))
    (ar : A ⊆ ↑R) (br : B ⊆ ↑R) (cr : C ⊆ ↑R) (dr : D ⊆ ↑R)
    (a : (G.induce A).Connected) (b : (G.induce B).Connected)
    (c : (G.induce C).Connected) (d : (G.induce D).Connected)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D)
    (e : fanTouches G A B) (f : fanTouches G A C) (g : fanTouches G A D)
    (h : fanTouches G B C) (k : fanTouches G B D) (l : fanTouches G C D) : False := by
  apply o
  let F : Fin 4 → Set (Fin n) := ![A,B,C,D]
  refine ⟨F,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact ar | exact br | exact cr | exact dr
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact ab | exact ac | exact ad | exact bc | exact bd | exact cd | exact ab.symm | exact ac.symm | exact ad.symm | exact bc.symm | exact bd.symm | exact cd.symm
  · intro i
    fin_cases i <;> first | exact a | exact b | exact c | exact d
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact e | exact f | exact g | exact h | exact k | exact l | exact fanFlip e | exact fanFlip f | exact fanFlip g | exact fanFlip h | exact fanFlip k | exact fanFlip l

theorem fanGrow {A : Finset (Fin n)} (a : (G.induce ↑A).Connected)
    (h : ∃ z ∈ A, G.Adj x z) : (G.induce ↑(insert x A)).Connected := by
  obtain ⟨z,hz,adj⟩ := h
  rw [coe_insert,←Set.singleton_union]
  exact SimpleGraph.connected_induce_union (fanSingle G x).preconnected a.preconnected
    rfl hz adj

-- Every nonempty set of vertices on the boundary of a connected set has a leaf.
-- Extend a connected C with a marked outside vertex which has one neighbour in C.
theorem fanLeaf {R : Finset (Fin n)} (o : noFourAt G R) (U B : Finset (Fin n))
    (ur : U ⊆ R) (br : B ⊆ R) (cc : (G.induce ↑U).Connected)
    (nb : B.Nonempty) (dis : Disjoint U B) (touch : ∀ y ∈ B, ∃ z ∈ U, G.Adj y z) :
    ∃ x ∈ B, (links G x ∩ B).card ≤ 1 := by
  by_cases h : ∃ x ∈ B, (links G x ∩ B).card ≤ 1
  · exact h
  push Not at h
  let P (C : Finset (Fin n)) := C ⊆ B ∧ (G.induce ↑C).Connected ∧
    ∃ x ∈ B, x ∉ C ∧ ∃ y ∈ C, G.Adj x y ∧ ∀ z ∈ C, G.Adj x z → z = y
  let M := B.powerset.filter P
  have ne : M.Nonempty := by
    obtain ⟨x,hx⟩ := nb
    obtain ⟨y,hy⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (h x hx))
    obtain ⟨ey,my⟩ := mem_inter.mp hy
    have e := linkedIff.mp ey
    have s : ({y} : Finset (Fin n)) ⊆ B := singleton_subset_iff.mpr my
    exact ⟨{y},mem_filter.mpr ⟨mem_powerset.mpr s,s,by rw [coe_singleton]; exact fanSingle G y,
      x,hx,by simpa using e.ne,y,by simp,e,fun z hz _ => mem_singleton.mp hz⟩⟩
  obtain ⟨C,mem,best⟩ := exists_max_image M card ne
  obtain ⟨s,c,x,hx,nx,y,hy,ex,one⟩ := (mem_filter.mp mem).2
  refine ⟨x,hx,card_le_one.mpr ?_⟩
  have uniq (z : Fin n) (hz : z ∈ links G x ∩ B) : z = y := by
    obtain ⟨az,mz⟩ := mem_inter.mp hz
    have ez := linkedIff.mp az
    by_cases zc : z ∈ C
    · exact one z zc ez
    have only (w) (hw : w ∈ insert x C) (ew : G.Adj z w) : w=x := by
      rcases mem_insert.mp hw with eq|wc
      · exact eq
      have du (j) (hj : j ∈ B) : Disjoint (U : Set (Fin n)) {j} :=
        Set.disjoint_singleton_right.mpr (fun hj' => disjoint_left.mp dis hj' hj)
      have tu (j) (hj : j ∈ B) : fanTouches G (↑U) {j} := by
        obtain ⟨a,ma,ea⟩ := touch j hj
        exact ⟨a,ma,j,rfl,ea.symm⟩
      obtain ⟨a,ma,ea⟩ := touch y (s hy)
      exact (fanNoFour o ↑U ↑C {x} {z}
        (fun _ h => ur h) (fun _ h => br (s h)) (Set.singleton_subset_iff.mpr (br hx))
        (Set.singleton_subset_iff.mpr (br mz)) cc c (fanSingle G x) (fanSingle G z)
        (Set.disjoint_left.mpr fun _ u v => disjoint_left.mp dis u (s v))
        (du _ hx) (du _ mz) (Set.disjoint_singleton_right.mpr nx)
        (Set.disjoint_singleton_right.mpr zc) (Set.disjoint_singleton_left.mpr ez.ne)
        ⟨a,ma,y,hy,ea.symm⟩ (tu _ hx) (tu _ mz) ⟨y,hy,x,rfl,ex.symm⟩
        ⟨w,wc,z,rfl,ew.symm⟩ ⟨x,rfl,z,rfl,ez⟩).elim
    have sub := insert_subset hx s
    have m : insert x C ∈ M := mem_filter.mpr ⟨mem_powerset.mpr sub,sub,
      fanGrow c ⟨y,hy,ex⟩,z,mz,by simp [zc,ez.ne.symm],x,mem_insert_self ..,ez.symm,only⟩
    have b := best _ m
    rw [card_insert_of_notMem nx] at b
    omega
  exact fun a ha b hb => (uniq a ha).trans (uniq b hb).symm


def planPeel (G : Graph n) (R : Finset (Fin n)) (k : ℕ) :=
  ∀ U B : Finset (Fin n), U ⊆ R → B ⊆ R → (G.induce ↑U).Connected →
    B.Nonempty → Disjoint U B → (∀ y ∈ B, ∃ z ∈ U, G.Adj y z) →
      ∃ x ∈ B, (links G x ∩ B).card ≤ k

def fanFront (G : Graph n) (R W B : Finset (Fin n)) :=
  B ⊆ W ∧ (B = ∅ ∨ ∃ U : Finset (Fin n), U ⊆ R ∧ (G.induce ↑U).Connected ∧
    Disjoint U W ∧ ∀ y ∈ B, ∃ z ∈ U, G.Adj y z)

theorem fanStep {R : Finset (Fin n)} {k : ℕ} (o : planPeel G R k)
    {W B : Finset (Fin n)} (wr : W ⊆ R) (w : W.Nonempty)
    (f : fanFront G R W B) :
    ∃ x ∈ W, ∃ D, fanFront G R (W.erase x) D ∧
      (links G x ∩ W).card + B.card ≤ D.card + (k+1) := by
  rcases B.eq_empty_or_nonempty with empty|nb
  · obtain ⟨x,hx⟩ := w
    subst B
    refine ⟨x,hx,links G x ∩ W,⟨?_,Or.inr ⟨{x},singleton_subset_iff.mpr (wr hx),?_,?_,?_⟩⟩,by simp⟩
    · intro i hi
      obtain ⟨a,b⟩ := mem_inter.mp hi
      exact mem_erase.mpr ⟨(linkedIff.mp a).ne.symm,b⟩
    · rw [coe_singleton]; exact fanSingle G x
    · simp
    · intro i hi
      exact ⟨x,mem_singleton_self _,(linkedIff.mp (mem_inter.mp hi).1).symm⟩
  have s := f.1
  obtain ⟨U,ur,c,d,t⟩ := f.2.resolve_left nb.ne_empty
  obtain ⟨x,hx,small⟩ := o U B ur (s.trans wr) c nb (Disjoint.mono_right s d) t
  let A := links G x ∩ W
  refine ⟨x,s hx,(A ∪ B).erase x,⟨erase_subset_erase x (union_subset inter_subset_right s),
    Or.inr ⟨insert x U,insert_subset (wr (s hx)) ur,fanGrow c (t x hx),?_,?_⟩⟩,?_⟩
  · refine disjoint_left.mpr ?_
    intro i vi wi
    rcases mem_insert.mp vi with eq|u
    · exact (mem_erase.mp wi).1 eq
    · exact disjoint_left.mp d u (mem_erase.mp wi).2
  · intro i hi
    rcases mem_union.mp (mem_erase.mp hi).2 with m|m
    · exact ⟨x,mem_insert_self ..,(linkedIff.mp (mem_inter.mp m).1).symm⟩
    obtain ⟨j,hj,e⟩ := t i m
    exact ⟨j,mem_insert_of_mem hj,e⟩
  change A.card + B.card ≤ _
  have e := card_union_add_card_inter A B
  have r := card_erase_add_one (mem_union_right A hx)
  have q : (A ∩ B).card ≤ k :=
    (card_le_card (inter_subset_inter_right inter_subset_left)).trans small
  omega

theorem fanDrop (G : Graph n) {W : Finset (Fin n)} (hx : x ∈ W) :
    ∑ i ∈ W, (links G i ∩ W).card =
      (∑ i ∈ W.erase x, (links G i ∩ W.erase x).card) + 2 * (links G x ∩ W).card := by
  have step (i) :
      (links G i ∩ W).card =
      (links G i ∩ W.erase x).card + if G.Adj x i then 1 else 0 := by
    have e : links G i ∩ W.erase x = (links G i ∩ W).erase x := by ext; simp; tauto
    rw [e]
    by_cases h : G.Adj x i
    · rw [ite_eq_left h,card_erase_add_one (mem_inter.mpr ⟨linkedIff.mpr h.symm,hx⟩)]
    · rw [ite_eq_right h,erase_eq_of_notMem (by simp [linkedIff,SimpleGraph.adj_comm,h]),add_zero]
  have s : (W.erase x).filter (G.Adj x) = links G x ∩ W := by
    ext i
    simp only [mem_filter,mem_erase,mem_inter,linkedIff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.ne.symm,h.2⟩,h.1⟩⟩
  rw [←sum_erase_add _ _ hx]
  conv_lhs => lhs; arg 2; ext i; rw [step]
  rw [sum_add_distrib,←sum_filter,s,sum_const,smul_eq_mul,mul_one]
  omega

theorem fanCount {R : Finset (Fin n)} {k : ℕ} (o : planPeel G R k)
    (W : Finset (Fin n)) : W ⊆ R →
    ∀ B, fanFront G R W B →
     (∑ i ∈ W, (links G i ∩ W).card) + 2*B.card ≤ 2*(k+1)*W.card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro wr B b
    rcases W.eq_empty_or_nonempty with e|w
    · have f := b.1
      subst W
      simp at f
      simp [f]
    obtain ⟨x,hx,D,d,k⟩ := fanStep o wr w b
    have h := ih _ (erase_ssubset hx) ((erase_subset _ _).trans wr) D d
    have r := card_erase_add_one hx
    rw [fanDrop G hx,←r,Nat.mul_add,Nat.mul_one]
    omega




-- A K4 minor entirely in the boundary, together with U, gives a K5 minor.
theorem planBoundary (o : planar G) {U B : Finset (Fin n)}
    (c : (G.induce ↑U).Connected) (d : Disjoint U B)
    (t : ∀ y ∈ B, ∃ z ∈ U, G.Adj y z) : noFourAt G B := by
  rintro ⟨F,sub,pair,cc,edge⟩
  apply o.1
  let H : Fin 5 → Set (Fin n) := Fin.cases (motive:=fun _ => Set (Fin n)) (↑U) F
  have hs (j : Fin 4) : H j.succ = F j := Fin.cases_succ j
  have hz : H 0 = ↑U := Fin.cases_zero
  have du (j) : Disjoint (U : Set (Fin n)) (F j) :=
    Set.disjoint_left.mpr fun _ u b => disjoint_left.mp d u (sub j b)
  have tu (j) : fanTouches G ↑U (F j) := by
    obtain ⟨a⟩ := (cc j).nonempty
    obtain ⟨y,m,e⟩ := t _ (sub j a.property)
    exact ⟨y,m,a.val,a.property,e.symm⟩
  refine ⟨H,?_,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [hz,hs]
    · exact fun h => (h rfl).elim
    · exact fun _ => du _
    · exact fun _ => (du _).symm
    · exact fun h => pair (fun eq => h (congrArg Fin.succ eq))
  · intro i
    cases i using Fin.cases
    · rw [hz]; exact c
    · rw [hs]; exact cc _
  intro i j
  change i ≠ j → fanTouches G (H i) (H j)
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [hz,hs]
  · exact fun h => (h rfl).elim
  · exact fun _ => tu _
  · exact fun _ => fanFlip (tu _)
  · exact fun h => edge _ _ (fun eq => h (congrArg Fin.succ eq))

theorem planFourBound {R : Finset (Fin n)} (h : noFourAt G R) (w : R.Nonempty) :
    (∑ i ∈ R, (links G i ∩ R).card) < 4 * R.card := by
  obtain ⟨x,hx⟩ := w
  have peel : planPeel G R 1 := fanLeaf h
  have f : fanFront G R (R.erase x) (links G x ∩ R) := by
    refine ⟨?_,Or.inr ⟨{x},singleton_subset_iff.mpr hx,?_,?_,?_⟩⟩
    · intro i hi
      obtain ⟨a,b⟩ := mem_inter.mp hi
      exact mem_erase.mpr ⟨(linkedIff.mp a).ne.symm,b⟩
    · rw [coe_singleton]; exact fanSingle G x
    · simp
    · intro i hi
      exact ⟨x,mem_singleton_self _,(linkedIff.mp (mem_inter.mp hi).1).symm⟩
  have k := fanCount peel _ (erase_subset _ _) _ f
  rw [fanDrop G hx]
  have := card_erase_add_one hx
  omega

theorem planPeelThree (o : planar G) : planPeel G univ 3 := by
  intro U B _ _ c w d t
  have h := planFourBound (planBoundary o c d t) w
  by_contra! bad
  have b : ∑ _i ∈ B, 4 ≤ ∑ i ∈ B, (links G i ∩ B).card :=
    sum_le_sum fun i hi => bad i hi
  rw [sum_const,smul_eq_mul,mul_comm] at b
  exact h.not_ge b

theorem planSparse (o : planar G) : total G ≤ 8*n := by
  have h := fanCount (planPeelThree o) univ (subset_refl _) ∅ ⟨empty_subset _,Or.inl rfl⟩
  simp at h
  unfold total deg
  exact_mod_cast h



-- Complete join of a single edge and an independent set.
def pairHub (x y : Fin n) : Graph n where
  Adj i j := i ≠ j ∧ (i=x ∨ i=y ∨ j=x ∨ j=y)
  symm := by constructor; intros; grind
  loopless := by constructor; simp

theorem pairNoMinor {V : Type} [Nonempty V] {H : SimpleGraph V} (x y : Fin n)
    (edge : ∀ i j, ∃ a b, a≠i ∧ b≠i ∧ a≠j ∧ b≠j ∧ H.Adj a b) :
    ¬modelOf H (pairHub x y) := by
  rintro ⟨B,dis,_,join⟩
  have avoid (u : Fin n) : ∃ t, ∀ i, i≠t → u ∉ B i := by
    by_cases q : ∃ t, u ∈ B t
    · obtain ⟨t,mt⟩ := q
      exact ⟨t,fun _ ne w => Set.disjoint_left.mp (dis ne) w mt⟩
    push Not at q
    exact ⟨Classical.arbitrary _,fun i _ => q i⟩
  obtain ⟨i,mi⟩ := avoid x
  obtain ⟨j,mj⟩ := avoid y
  obtain ⟨a,b,ai,bi,aj,bj,e⟩ := edge i j
  obtain ⟨u,hu,v,hv,h⟩ := join _ _ e
  rcases h.2 with eq|eq|eq|eq
  · exact mi a ai (eq ▸ hu)
  · exact mj a aj (eq ▸ hu)
  · exact mi b bi (eq ▸ hv)
  · exact mj b bj (eq ▸ hv)

theorem pairPlanar (x y : Fin n) : planar (pairHub x y) := by
  constructor
  · apply pairNoMinor
    change ∀ i j : Fin 5, ∃ a b, a≠i ∧ b≠i ∧ a≠j ∧ b≠j ∧ a≠b
    decide
  apply pairNoMinor
  simp only [completeBipartiteGraph_adj]
  decide

theorem planLower (m : bestIn planar G) (hn : 3 ≤ n) :
    Real.sqrt (2*(n:ℝ)-4) < radius G := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  let F := pairHub x y
  let t := Real.sqrt (2*(n:ℝ)-4)
  let v := fun i : Fin n => if i=x ∨ i=y then t else (2:ℝ)
  have ne : x ≠ y := by simp [x,y,Fin.ext_iff]
  have nr : (3:ℝ) ≤ n := by exact_mod_cast hn
  have tp : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have sqt : t ^ 2 = 2*n-4 := Real.sq_sqrt (by linarith)
  have vp (i) : 0 < v i := by unfold v; split <;> linarith
  have vx : v x = t := by simp [v]
  have vy : v y = t := by simp [v]
  have all : ∑ j, v j = 2*(n:ℝ) + 2*(t-2) := by
    have e (j) : v j = 2 + (if j=x then t-2 else 0) + (if j=y then t-2 else 0) := by
      unfold v
      split_ifs <;> first | ring1 | grind
    simp only [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_ite_eq',mem_univ,ite_true]
    ring
  have hub (i) (hi : i=x ∨ i=y) : t * v i < act F v i := by
    have li : links F i = univ.erase i := by
      ext j
      rw [linkedIff,mem_erase]
      exact ⟨fun a => ⟨a.ne.symm,mem_univ _⟩,fun a =>
        ⟨a.1.symm,by rcases hi with e|e; exact Or.inl e; exact Or.inr (Or.inl e)⟩⟩
    rw [act,li,show v i=t from ite_eq_left hi]
    have q := sum_erase_add univ v (mem_univ i)
    rw [show v i=t from ite_eq_left hi,all] at q
    linarith
  have le (i) : t * v i ≤ act F v i := by
    by_cases hi : i=x ∨ i=y
    · exact (hub i hi).le
    obtain ⟨ix,iy⟩ := not_or.mp hi
    have sub : ({x,y} : Finset (Fin n)) ⊆ links F i := by
      intro j hj
      rcases mem_insert.mp hj with eq|u
      · subst j; exact linkedIff.mpr ⟨ix,by simp⟩
      obtain rfl := mem_singleton.mp u
      exact linkedIff.mpr ⟨iy,by simp⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (vp j).le))
    rw [sum_pair ne,vx,vy,show v i=2 from ite_eq_right hi]
    linarith
  have gt : t * mass v < formA F v := by
    rw [mass,mul_sum,formA]
    simp_rw [show ∀ i, t*v i^2 = v i*(t*v i) from fun i => by ring]
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le _) (vp i).le)
      ⟨x,mem_univ _,mul_lt_mul_of_pos_left (hub x (Or.inl rfl)) (vp x)⟩
  apply lt_of_lt_of_le _ (m.2 F (pairPlanar x y))
  exact lt_of_mul_lt_mul_right (gt.trans_le (testVector F v))
    (sum_nonneg fun _ _ => sq_nonneg _)


theorem fanWalks (G : Graph n) (v : Vec n) (i : Fin n) :
    (∑ j ∈ links G i, act G v j) =
      ∑ z, ((links G i ∩ links G z).card : ℝ) * v z := by
  have h (j) : act G v j = ∑ z, if G.Adj z j then v z else 0 := by
    simp only [act,links,sum_filter,G.adj_comm]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [←nsmul_eq_mul,←sum_const,←sum_filter]
  congr 1
  ext
  simp [linkedIff]


structure TopPeak (G : Graph n) (v : Vec n) (x : Fin n) : Prop where
  nn : ∀ i, 0 ≤ v i
  le : ∀ i, v i ≤ 1
  peak : v x=1
  eqn : ∀ i, act G v i=radius G*v i

theorem topBox (p : TopPeak G v x) : v ∈ unitBox n :=
  ⟨fun i => ⟨p.nn i,p.le i⟩,x,p.peak⟩

variable {w : Fin n} {ε : ℝ}

noncomputable def fanBlock (G : Graph n) (v : Vec n) (S T : Finset (Fin n)) :=
  ∑ i ∈ S, ∑ j ∈ T, if G.Adj i j then v i * v j else 0

theorem fanBlockSwap (G : Graph n) (v : Vec n) (S T : Finset (Fin n)) :
    fanBlock G v S T = fanBlock G v T S := by
  unfold fanBlock
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.adj_comm,mul_comm]

theorem fanBlockRows (G : Graph n) (v : Vec n) (S : Finset (Fin n)) :
    fanBlock G v S univ = ∑ i ∈ S, v i * act G v i := by
  unfold fanBlock
  refine sum_congr rfl fun i _ => ?_
  rw [act,mul_sum,links,sum_filter]


theorem planDelete (G : Graph n) (v : Vec n) {S : Finset (Fin n)} (h : i ∈ S) :
    fanBlock G v S S = fanBlock G v (S.erase i) (S.erase i) +
      2 * v i * (∑ j ∈ links G i ∩ S, v j) := by
  have row (T : Finset (Fin n)) : fanBlock G v S T =
      fanBlock G v (S.erase i) T + v i * (∑ j ∈ links G i ∩ T, v j) := by
    unfold fanBlock
    rw [←sum_erase_add _ _ h, mul_sum,
      show links G i ∩ T = T.filter (G.Adj i) by ext; simp [linkedIff,and_comm],sum_filter]
  have erase : links G i ∩ S.erase i = links G i ∩ S := by
    ext j
    simp only [mem_inter,linkedIff,mem_erase]
    exact ⟨fun m => ⟨m.1,m.2.2⟩,fun m => ⟨m.1,m.1.ne.symm,m.2⟩⟩
  rw [row S,fanBlockSwap G v (S.erase i),row,erase]
  ring

theorem planEnergy (o : planar G) (p : TopPeak G v x) (S : Finset (Fin n))
    {M : ℝ} (lo : 0 ≤ M) : (∀ i ∈ S, v i ≤ M) →
    fanBlock G v S S ≤ 16 * M * ∑ i ∈ S, v i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro bnd
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e,fanBlock]
    have d := fanCount (planPeelThree o) S (subset_univ _) ∅ ⟨empty_subset _,Or.inl rfl⟩
    have leaf : ∃ i ∈ S, (links G i ∩ S).card ≤ 8 := by
      by_contra! fail
      have b : ∑ _i ∈ S, 8 < ∑ i ∈ S, (links G i ∩ S).card :=
        sum_lt_sum_of_nonempty ne fail
      rw [sum_const,smul_eq_mul,mul_comm] at b
      simp only [card_empty,mul_zero,add_zero] at d
      exact b.not_ge d
    obtain ⟨i,mi,small⟩ := leaf
    have k : ∑ j ∈ links G i ∩ S, v j ≤ 8*M := by
      apply le_trans (sum_le_sum (g:=fun _ => M) fun j h => bnd j (mem_inter.mp h).2)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) lo
    rw [planDelete G v mi,←sum_erase_add S v mi]
    linarith [mul_le_mul_of_nonneg_left k (p.nn i),ih _ (erase_ssubset mi) (fun j hj => bnd j (mem_erase.mp hj).2)]

theorem planRadiusSq (m : bestIn planar G) (hn : 4 ≤ n) :
    2*(n:ℝ)-4 < radius G ^ 2 ∧ (n:ℝ) ≤ radius G ^ 2 := by
  have b := planLower m (by omega)
  have r : (4:ℝ) ≤ n := by exact_mod_cast hn
  have q := Real.sq_sqrt (show 0 ≤ 2*(n:ℝ)-4 by linarith)
  have a := Real.sqrt_nonneg (2*(n:ℝ)-4)
  constructor <;> nlinarith

theorem planMass (m : bestIn planar G) (p : TopPeak G v x) (hn : 4 ≤ n) :
    mass v ≤ 128 := by
  have a := planEnergy m.1 p univ zero_le_one (fun i _ => p.le i)
  rw [mul_one,fanBlockRows] at a
  change formA G v ≤ _ at a
  rw [eigenForm G v p.eqn] at a
  have b : radius G * ∑ i, v i ≤ 8*n := by
    rw [mul_sum]
    refine (sum_le_sum ?_).trans (planSparse m.1)
    intro i _
    rw [←p.eqn]
    exact actBound _ p.le i
  have u := mul_le_mul_of_nonneg_left a (radiusNonneg G (by omega))
  have k := mul_le_mul_of_nonneg_right (planRadiusSq m hn).2 (massPositive (topBox p)).le
  apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0<n by omega) : (0:ℝ) < n)
  linarith

theorem planBig (m : bestIn planar G) (p : TopPeak G v x) (hn : 4 ≤ n)
    {ε : ℝ} (ep : 0 < ε) : ((big v ε).card:ℝ) ≤ 128 / ε^2 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (planMass m p hn)
  rw [←nsmul_eq_mul,←sum_const]
  unfold mass
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => sq_nonneg _))
  intro i hi
  exact pow_le_pow_left₀ ep.le (mem_filter.mp hi).2.le _

theorem planTriple {k : Fin n} (o : planar G) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    (links G i ∩ links G j ∩ links G k).card ≤ 2 := by
  by_contra! h
  let S := links G i ∩ links G j ∩ links G k
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe]; exact h)
  let f : Fin 3 → Fin n := ![i,j,k]
  let u : Fin 3 ⊕ Fin 3 → Fin n := Sum.elim f fun b => (t b).val
  have edges : ∀ a b, G.Adj (f a) (t b).val := by
    intro a b
    have p := mem_inter.mp (t b).property
    fin_cases a
    · exact linkedIff.mp (mem_inter.mp p.1).1
    · exact linkedIff.mp (mem_inter.mp p.1).2
    · exact linkedIff.mp p.2
  have inj : Function.Injective u := by
    rintro (a|a) (b|b) h'
    · fin_cases a <;> fin_cases b <;> simp [u,f,ij,ij.symm,jk,jk.symm,ik,ik.symm] at h' ⊢
    · exact ((edges a b).ne h').elim
    · exact ((edges b a).ne h'.symm).elim
    · rw [t.injective (Subtype.ext h' : t a=t b)]
  apply o.2
  refine ⟨fun a => {u a},?_,fun a => fanSingle G _,?_⟩
  · intro a b d
    exact Set.disjoint_singleton_left.mpr (fun w => d (inj w))
  rintro (a|a) (b|b) e
  · simp [completeBipartiteGraph_adj] at e
  · exact ⟨_,rfl,_,rfl,edges a b⟩
  · exact ⟨_,rfl,_,rfl,(edges b a).symm⟩
  · simp [completeBipartiteGraph_adj] at e


theorem planOverlap (o : planar G) (i : Fin n) (A : Finset (Fin n)) (out : i ∉ A) :
    (∑ j ∈ A, (links G i ∩ links G j).card) ≤ n + A.card^2 := by
  let f := fun j => links G i ∩ links G j
  have bound : ∑ j ∈ A, (f j).card ≤ (A.biUnion f).card + A.card^2 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert j A m ih =>
      have ij : i ≠ j := fun e => out (mem_insert.mpr (Or.inl e))
      have miss : i ∉ A := fun mem => out (mem_insert_of_mem mem)
      have h : (f j ∩ A.biUnion f).card ≤ A.card*2 := by
        rw [inter_biUnion]
        apply card_biUnion_le.trans
        rw [←smul_eq_mul,←sum_const]
        refine sum_le_sum fun k mk => ?_
        have e : f j ∩ f k = links G i ∩ links G j ∩ links G k := by
          ext; simp [f]; tauto
        rw [e]
        exact planTriple o ij (fun d => m (d.symm ▸ mk)) (fun d => miss (d.symm ▸ mk))
      have r := card_union_add_card_inter (f j) (A.biUnion f)
      rw [sum_insert m,biUnion_insert,card_insert_of_notMem m]
      nlinarith [ih miss]
  exact bound.trans (Nat.add_le_add_right (by simpa using card_le_univ (A.biUnion f)) _)

theorem planBoundSq (p : TopPeak G v x) (m : bestIn planar G) (hn : 4 ≤ n)
    (i : Fin n) : (n:ℝ) * v i ^ 2 ≤ deg G i * 128 := by
  have b := sum_mul_sq_le_sq_mul_sq (links G i) (fun _ => (1:ℝ)) v
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at b
  have e : ∑ j ∈ links G i, v j = radius G*v i := p.eqn _
  rw [e,mul_pow] at b
  refine (mul_le_mul_of_nonneg_right (planRadiusSq m hn).2 (sq_nonneg _)).trans (b.trans ?_)
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun j _ _ => sq_nonneg (v j))).trans (planMass m p hn)) (Nat.cast_nonneg _)


def planLarge (n : ℕ) (ε : ℝ) := 4 ≤ n ∧ 4 + (128/ε^2)^2 ≤ ε*n

theorem planEventually {ε : ℝ} (ep : 0 < ε) : ∀ᶠ n : ℕ in atTop, planLarge n ε := by
  have cv : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,
    cv.eventually (eventually_ge_atTop ((4 + (128/ε^2)^2)/ε))] with n hn l
  exact ⟨hn,by rw [mul_comm]; exact (div_le_iff₀ ep).mp l⟩

theorem planDegrees (G : Graph n) (i : Fin n) : deg G i ≤ n := by
  unfold deg
  exact_mod_cast (show (links G i).card ≤ n by simpa using card_le_univ (links G i))

-- Split the two-step walks at their endpoints. Heavy endpoints have bounded
-- total overlap in N(i), and the remaining weights are all at most ε.
theorem planTwo {ε M : ℝ} (ep : 0 < ε) (hn : planLarge n ε)
    (m : bestIn planar G) (p : TopPeak G v x) (i : Fin n)
    (lo : 0 ≤ M) (hi : M ≤ 1) (top : ∀ j, j≠i → v j ≤ M) :
    2*n*v i ≤ deg G i + M*n + 9*ε*n := by
  let A := (big v ε).erase i
  let S := (univ : Finset (Fin n)).erase i
  let c := fun j => ((links G i ∩ links G j).card:ℝ)
  let f := fun j => c j * v j
  have e : radius G ^ 2 * v i = deg G i * v i + ∑ j ∈ S, f j := by
    have t := fanWalks G v i
    simp_rw [p.eqn,←mul_sum] at t
    rw [←show act G v i=∑ j ∈ links G i, v j from rfl,p.eqn,←mul_assoc,←sq,
      ←add_sum_erase _ _ (mem_univ i),inter_self] at t
    exact t
  have ca : ∑ j ∈ A, c j ≤ (n:ℝ) + (128/ε^2)^2 := by
    have k : (A.card:ℝ) ≤ 128/ε^2 := (show (A.card:ℝ) ≤ (big v ε).card by
      exact_mod_cast card_le_card (erase_subset i (big v ε))).trans (planBig m p hn.1 ep)
    refine le_trans ?_ (add_le_add_right (pow_le_pow_left₀ (Nat.cast_nonneg _) k 2) _)
    unfold c
    exact_mod_cast planOverlap m.1 i A (notMem_erase _ _)
  have bigBound : ∑ j ∈ A, f j ≤ (n:ℝ)*M + (128/ε^2)^2 := by
    calc
      _ ≤ ∑ j ∈ A, c j*M := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (top _ (mem_erase.mp hj).1) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [←sum_mul]
        linarith [mul_le_mul_of_nonneg_right ca lo,
          mul_le_of_le_one_right (sq_nonneg (128/ε^2)) hi]
  have littleBound : ∑ j ∈ S \ A, f j ≤ 8*ε*n := by
    have small (j) (hj : j ∈ S \ A) : v j ≤ ε := by
      by_contra! gt
      exact (mem_sdiff.mp hj).2 (mem_erase.mpr
        ⟨(mem_erase.mp (mem_sdiff.mp hj).1).1,mem_filter.mpr ⟨mem_univ _,gt⟩⟩)
    calc
      _ ≤ ∑ j ∈ S \ A, deg G j*ε := sum_le_sum fun j hj =>
        mul_le_mul (by unfold c deg; exact_mod_cast card_le_card inter_subset_right)
          (small _ hj) (p.nn j) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [←sum_mul]
        have h : ∑ j ∈ S \ A, deg G j ≤ total G :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
        linarith [mul_le_mul_of_nonneg_right (h.trans (planSparse m.1)) ep.le]
  have split := sum_sdiff (f:=f) (show A ⊆ S from erase_subset_erase _ (subset_univ _))
  have up := mul_le_of_le_one_right (show 0 ≤ deg G i from Nat.cast_nonneg _) (p.le i)
  have b := mul_le_mul_of_nonneg_right (planRadiusSq m hn.1).1.le (p.nn i)
  linarith [p.le i,hn.2]

theorem planHigh {ε : ℝ} (ep : 0 < ε) (hn : planLarge n ε)
    (m : bestIn planar G) (p : TopPeak G v x) (i : Fin n)
    (h : 1 - 24*ε < v i) : (n:ℝ) - 57*ε*n < deg G i := by
  have b := planTwo ep hn m p i zero_le_one le_rfl (fun j _ => p.le j)
  have z : (0:ℝ) < n := by exact_mod_cast (show 0<n by have := hn.1; omega)
  linarith [mul_lt_mul_of_pos_left h z]


theorem planSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1/1000000000 :=
  (show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num)))

theorem secondPeak (ep : 0 < ε) (es : ε < 1/1000000000) (hn : planLarge n ε)
    (m : bestIn planar G) (p : TopPeak G v x) : ∃ w, partner G v ε x w := by
  have wEx : ∃ w, w≠x ∧ 1-24*ε < v w := by
    by_contra! e
    have t := planTwo ep hn m p x (M:=1-24*ε) (by linarith) (by linarith) e
    rw [p.peak] at t
    have z : (0:ℝ) < n := by exact_mod_cast (show 0<n by have := hn.1; omega)
    linarith [planDegrees G x,mul_pos ep z]
  obtain ⟨w,ne,h⟩ := wEx
  refine ⟨w,mem_filter.mpr ⟨mem_univ _,by linarith⟩,ne,h,?_⟩
  have high := planHigh ep hn m p w h
  have b : ((little v ε \ links G w).card:ℝ) + deg G w ≤ n := by
    have a := card_le_card (sdiff_subset_sdiff (subset_univ (little v ε)) (subset_refl (links G w)))
    have k := card_sdiff_add_card_eq_card (subset_univ (links G w))
    rw [card_univ,Fintype.card_fin] at k
    unfold deg
    exact_mod_cast (show (little v ε \ links G w).card + (links G w).card ≤ n by omega)
  linarith [mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem planThird {y w : Fin n} (o : planar G) (wx : w≠x) (yx : y≠x) (yw : y≠w) :
    deg G x + deg G w + deg G y ≤ 2*n + 2 := by
  have two (A B : Finset (Fin n)) : A.card+B.card ≤ n + (A ∩ B).card := by
    have h := card_le_univ (A ∪ B)
    rw [Fintype.card_fin] at h
    have k := card_union_add_card_inter A B
    omega
  have a := two (links G x) (links G w)
  have b := two (links G x ∩ links G w) (links G y)
  have c := planTriple o wx.symm yw.symm yx.symm
  unfold deg
  exact_mod_cast (show (links G x).card + (links G w).card + (links G y).card ≤ 2*n + 2 by omega)

theorem thirdSmall (ep : 0 < ε) (es : ε < 1/1000000000) (hn : planLarge n ε)
    (m : bestIn planar G) (p : TopPeak G v x) (h : partner G v ε x w) :
    ∀ y, y≠x → y≠w → v y ≤ 1/100 := by
  intro y yx yw
  have a := planHigh ep hn m p x (by rw [p.peak]; linarith)
  have b := planHigh ep hn m p w h.2.2.1
  have c := planThird m.1 h.2.1 yx yw
  have d : (4:ℝ) ≤ ε*n := by linarith [hn.2,sq_nonneg (128/ε^2)]
  have e : deg G y ≤ 115*ε*n := by linarith
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by have := hn.1; omega)
  have z := planBoundSq p m hn.1 y
  by_contra! bad
  have t : (1:ℝ)/10000 ≤ v y ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left t n0.le,mul_lt_mul_of_pos_right es n0]


def pairBy (x w : Fin n) (r : Fin n → ℕ) : Graph n where
  Adj i j := i ≠ j ∧ ((i=x ∨ i=w) ∨ (j=x ∨ j=w) ∨ r i+1=r j ∨ r j+1=r i)
  symm := by constructor; intros; grind
  loopless := by constructor; simp

theorem pairByJoin {r : Fin n → ℕ} (inj : Function.Injective r)
    (bd : ∀ i, r i < n) (rx : r x = 0) (rw : r w = 1) :
    fanJoin 2 (pairBy x w r) := by
  have h := bd w
  rw [rw] at h
  let f : Fin n → Fin n := fun i => ⟨r i,bd i⟩
  have fi : Function.Injective f := fun _ _ h => inj (congrArg Fin.val h)
  let e := Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩
  have val (i) : r (e.symm i) = i.val := congrArg Fin.val (e.apply_symm_apply i)
  have hub (i) : (e.symm i = x ∨ e.symm i = w) ↔ i.val < 2 := by
    rw [←inj.eq_iff,←inj.eq_iff (a:=e.symm i) (b:=w),val,rx,rw]; omega
  exact ⟨h,e.symm,fun i j => by simp only [pairBy,ne_eq,e.symm.injective.eq_iff,hub,val]⟩

theorem pairRank (g : fanJoin 2 G) :
    ∃ (x w : Fin n) (r : Fin n → ℕ), Function.Injective r ∧ G=pairBy x w r := by
  obtain ⟨h,e,a⟩ := g
  let x := e ⟨0,by omega⟩
  let w := e ⟨1,by omega⟩
  let r := fun i => (e.symm i).val
  have val (i) : r (e i) = i.val := by simp [r]
  have hub (i) : (e i=x ∨ e i=w) ↔ i.val < 2 := by
    simp only [x,w,e.injective.eq_iff,Fin.ext_iff]
    omega
  refine ⟨x,w,r,fun _ _ eq => e.symm.injective (Fin.ext eq),?_⟩
  apply SimpleGraph.ext
  funext i j
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  apply propext
  simp only [a,pairBy,hub,val,ne_eq,e.injective.eq_iff]


-- Outside the hub, a connected branch cannot cross any missing rank.
theorem pairCut {r : Fin n → ℕ} (inj : Function.Injective r) {S : Set (Fin n)}
    (out : x ∉ S ∧ w ∉ S) (conn : ((pairBy x w r).induce S).Connected)
    {y a b : Fin n} (miss : y ∉ S) (ma : a ∈ S) (mb : b ∈ S)
    (lt : r a < r y) : r b < r y := by
  have same (u v : S) (walk : ((pairBy x w r).induce S).Walk u v) :
      r u.val < r y → r v.val < r y := by
    induction walk with
    | nil => exact id
    | @cons i j k e tail ih =>
      intro h
      apply ih
      have no (z : S) : ¬(z.val=x ∨ z.val=w) := by
        rintro (d|d)
        · exact out.1 (d ▸ z.property)
        · exact out.2 (d ▸ z.property)
      have ne : r j.val ≠ r y := fun d => miss (inj d ▸ j.property)
      have d := (((SimpleGraph.induce_adj.mp e).2).resolve_left (no i)).resolve_left (no j)
      omega
  obtain ⟨w⟩ := conn.preconnected ⟨a,ma⟩ ⟨b,mb⟩
  exact same _ _ w lt

theorem pairApart {r : Fin n → ℕ} (inj : Function.Injective r) {S T : Set (Fin n)}
    (s : x ∉ S ∧ w ∉ S) (t : x ∉ T ∧ w ∉ T) (sc : ((pairBy x w r).induce S).Connected)
    (tc : ((pairBy x w r).induce T).Connected) (d : Disjoint S T)
    {a b : Fin n} (ma : a ∈ S) (mb : b ∈ T) (e : r a + 1 = r b) :
    (∀ u ∈ S, r u ≤ r a) ∧ ∀ z ∈ T, r b ≤ r z := by
  constructor
  · intro u hu
    have h := pairCut inj s sc (Set.disjoint_right.mp d mb) ma hu (by omega)
    omega
  intro z hz
  have ne : r z ≠ r a := fun h => Set.disjoint_left.mp d ma (inj h ▸ hz)
  by_contra! bad
  have h := pairCut inj t tc (Set.disjoint_left.mp d ma) hz mb (by omega)
  omega

-- Any minor model in a fan gives disjoint intervals when the hub branch
-- is discarded. Edges between remaining branches join consecutive intervals.
theorem pairIntervals {V : Type} [Nonempty V] {H : SimpleGraph V}
    {r : Fin n → ℕ} (inj : Function.Injective r) (h : modelOf H (pairBy x w r)) :
    ∃ (t s : V) (lo hi : V → ℕ), Function.Injective lo ∧ Function.Injective hi ∧
      (∀ i, lo i ≤ hi i) ∧ ∀ i j, (i ≠ t ∧ i ≠ s) → (j ≠ t ∧ j ≠ s) → H.Adj i j →
        hi i + 1 = lo j ∨ hi j + 1 = lo i := by
  obtain ⟨B,dis,conn,edge⟩ := h
  have avoid (u : Fin n) : ∃ t, ∀ i, i≠t → u ∉ B i := by
    by_cases q : ∃ t, u ∈ B t
    · obtain ⟨t,mt⟩ := q
      exact ⟨t,fun _ ne w => Set.disjoint_left.mp (dis ne) w mt⟩
    push Not at q
    exact ⟨Classical.arbitrary _,fun i _ => q i⟩
  obtain ⟨t,ox⟩ := avoid x
  obtain ⟨s,ow⟩ := avoid w
  have out (i) (h : i ≠ t ∧ i ≠ s) := And.intro (ox i h.1) (ow i h.2)
  have ne (i) : (B i).Nonempty := by
    obtain ⟨w⟩ := (conn i).nonempty
    exact ⟨w.val,w.property⟩
  choose l ml small using fun i => Set.exists_min_image (B i) r (Set.toFinite _) (ne i)
  choose u mu large using fun i => Set.exists_max_image (B i) r (Set.toFinite _) (ne i)
  have sep (f : V → Fin n) (hf : ∀ i, f i ∈ B i) : Function.Injective (fun i => r (f i)) := by
    intro i j eq
    by_contra a
    exact Set.disjoint_left.mp (dis a) (hf i) (inj eq ▸ hf j)
  refine ⟨t,s,fun i => r (l i),fun i => r (u i),sep l ml,sep u mu,fun i => small _ _ (mu i),?_⟩
  intro i j it jt adj
  dsimp only
  obtain ⟨a,ma,b,mb,e⟩ := edge i j adj
  have aa : ¬(a=x ∨ a=w) := by
    rintro (d|d)
    · exact ox _ it.1 (d ▸ ma)
    · exact ow _ it.2 (d ▸ ma)
  have bb : ¬(b=x ∨ b=w) := by
    rintro (d|d)
    · exact ox _ jt.1 (d ▸ mb)
    · exact ow _ jt.2 (d ▸ mb)
  rcases (e.2.resolve_left aa).resolve_left bb with q|q
  · obtain ⟨m,n⟩ := pairApart inj (out _ it) (out _ jt) (conn i) (conn j) (dis adj.ne) ma mb q
    exact Or.inl (by rw [le_antisymm (m _ (mu i)) (large _ _ ma),
      le_antisymm (small _ _ mb) (n _ (ml j)),q])
  obtain ⟨m,n⟩ := pairApart inj (out _ jt) (out _ it) (conn j) (conn i) (dis adj.ne.symm) mb ma q
  exact Or.inr (by rw [le_antisymm (m _ (mu j)) (large _ _ mb),
    le_antisymm (small _ _ ma) (n _ (ml i)),q])


theorem pairByPlanar (g : fanJoin 2 G) : planar G := by
  obtain ⟨x,w,r,inj,rfl⟩ := pairRank g
  constructor
  · intro h
    obtain ⟨t,s,L,U,l,u,b,e⟩ := pairIntervals inj h
    have three : ∀ t s : Fin 5, ∃ i j k, (i≠t ∧ i≠s) ∧ (j≠t ∧ j≠s) ∧
        (k≠t ∧ k≠s) ∧ i≠j ∧ j≠k ∧ k≠i := by decide
    obtain ⟨i,j,k,hi,hj,hk,ij,jk,ki⟩ := three t s
    have a := e i j hi hj ij
    have c := e j k hj hk jk
    have d := e k i hk hi ki
    have := b i
    have := b j
    have := b k
    have := l.ne ij
    have := l.ne jk
    have := l.ne ki
    omega
  intro h
  obtain ⟨t,s,L,U,l,u,b,e⟩ := pairIntervals inj h
  let V := Fin 3 ⊕ Fin 3
  let H := completeBipartiteGraph (Fin 3) (Fin 3)
  let good := fun i : V => i ≠ t ∧ i ≠ s
  have fork (i : V) (hi : good i) (z : Fin 3 → V) (injz : Function.Injective z)
      (ok : ∀ j, good (z j)) (adj : ∀ j, H.Adj i (z j)) : False := by
    have c (j) := e i (z j) hi (ok j) (adj j)
    have := c 0
    have := c 1
    have := c 2
    have := l.ne (injz.ne (show (0:Fin 3) ≠ 1 by decide))
    have := l.ne (injz.ne (show (1:Fin 3) ≠ 2 by decide))
    have := l.ne (injz.ne (show (2:Fin 3) ≠ 0 by decide))
    have := u.ne (injz.ne (show (0:Fin 3) ≠ 1 by decide))
    have := u.ne (injz.ne (show (1:Fin 3) ≠ 2 by decide))
    have := u.ne (injz.ne (show (2:Fin 3) ≠ 0 by decide))
    omega
  have rect (t' s' : Fin 3) (a : ∀ i, i≠t' → good (.inl i))
      (d : ∀ i, i≠s' → good (.inr i)) : False := by
    have two : ∀ t : Fin 3, ∃ j k, j≠t ∧ k≠t ∧ j≠k := by decide
    obtain ⟨i,j,p,q,ne⟩ := two t'
    obtain ⟨k,r,v,w,dk⟩ := two s'
    have cross (i j) (z : i≠t') (y : j≠s') :=
      e (.inl i) (.inr j) (a i z) (d j y) (by simp [completeBipartiteGraph_adj])
    have := cross i k p v
    have := cross i r p w
    have := cross j k q v
    have := cross j r q w
    have := b (.inl i)
    have := b (.inl j)
    have := b (.inr k)
    have := b (.inr r)
    have := l.ne (Sum.inl_injective.ne ne)
    have := u.ne (Sum.inl_injective.ne ne)
    have := l.ne (Sum.inr_injective.ne dk)
    have := u.ne (Sum.inr_injective.ne dk)
    omega
  have third : ∀ t s : Fin 3, ∃ i, i≠t ∧ i≠s := by decide
  rcases t with t|t <;> rcases s with s|s
  · obtain ⟨i,hi⟩ := third t s
    exact fork (.inl i) (by simpa [good,V] using hi) Sum.inr Sum.inr_injective
      (by simp [good,V]) (by simp [H,completeBipartiteGraph_adj])
  · exact rect t s (by simp [good,V]) (by simp [good,V])
  · exact rect s t (by simp [good,V]) (by simp [good,V])
  obtain ⟨i,hi⟩ := third t s
  exact fork (.inr i) (by simpa [good,V] using hi) Sum.inl Sum.inl_injective
    (by simp [good,V]) (by simp [H,completeBipartiteGraph_adj])

-- Number a degree-at-most-two forest starting at any specified leaf.
theorem fanOrder (H : Graph n) (d : ∀ i, (links H i).card ≤ 2)
    (leaf : ∀ S : Finset (Fin n), S.Nonempty → ∃ i ∈ S, (links H i ∩ S).card ≤ 1)
    (S : Finset (Fin n)) :
    ∀ a ∈ S, (links H a ∩ S).card ≤ 1 →
    ∃ r : Fin n → ℕ, r a = 0 ∧ (∀ i ∈ S, r i < S.card) ∧
      (∀ i ∈ S, ∀ j ∈ S, r i = r j → i = j) ∧
      (∀ i ∈ S, ∀ j ∈ S, H.Adj i j → r i+1=r j ∨ r j+1=r i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a ha da
    let T := S.erase a
    have k : T.card + 1 = S.card := card_erase_add_one ha
    rcases T.eq_empty_or_nonempty with e|ne
    · have eq : S = {a} := by rw [←insert_erase ha,show S.erase a=∅ from e]; rfl
      subst S
      exact ⟨fun _ => 0,by simp⟩
    have next : ∃ b ∈ T, (links H b ∩ T).card ≤ 1 ∧ ∀ j ∈ T, H.Adj a j → j=b := by
      by_cases h : ∃ b ∈ T, H.Adj a b
      · obtain ⟨b,hb,ab⟩ := h
        have u : links H b ∩ T ⊆ (links H b).erase a := fun j hj =>
          mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hj).2).1,(mem_inter.mp hj).1⟩
        refine ⟨b,hb,(card_le_card u).trans ?_,?_⟩
        · rw [card_erase_of_mem (linkedIff.mpr ab.symm)]
          have := d b
          omega
        intro j hj aj
        exact card_le_one.mp da j (mem_inter.mpr ⟨linkedIff.mpr aj,(mem_erase.mp hj).2⟩)
          b (mem_inter.mpr ⟨linkedIff.mpr ab,(mem_erase.mp hb).2⟩)
      obtain ⟨b,hb,db⟩ := leaf T ne
      exact ⟨b,hb,db,fun j hj aj => (h ⟨j,hj,aj⟩).elim⟩
    obtain ⟨b,hb,db,one⟩ := next
    obtain ⟨r,rb,small,inj,line⟩ := ih T (erase_ssubset ha) b hb db
    let f (i) := if i=a then 0 else r i+1
    have fa : f a = 0 := by simp [f]
    have key (j) (hj : j ∈ S) (adj : H.Adj a j) : f a + 1 = f j := by
      have z : j ∈ T := mem_erase.mpr ⟨adj.ne.symm,hj⟩
      rw [fa,show f j=r j+1 from ite_eq_right adj.ne.symm,one j z adj,rb]
    refine ⟨f,fa,?_,?_,?_⟩
    · intro i hi
      by_cases ia : i=a
      · subst i; rw [fa]; omega
      rw [show f i=r i+1 from ite_eq_right ia,←k]
      exact Nat.succ_lt_succ (small i (mem_erase.mpr ⟨ia,hi⟩))
    · intro i hi j hj eq
      by_cases ia : i=a
      · subst i; by_contra na; simp [f,Ne.symm na] at eq
      by_cases ja : j=a
      · subst j; simp [f,ia] at eq
      exact inj i (mem_erase.mpr ⟨ia,hi⟩) j (mem_erase.mpr ⟨ja,hj⟩) (by simpa [f,ia,ja] using eq)
    intro i hi j hj adj
    by_cases ia : i=a
    · subst i; exact Or.inl (key j hj adj)
    by_cases ja : j=a
    · subst j; exact Or.inr (key i hi adj.symm)
    have u := line i (mem_erase.mpr ⟨ia,hi⟩) j (mem_erase.mpr ⟨ja,hj⟩) adj
    simp only [f,ite_eq_right ia,ite_eq_right ja]
    omega

def interior (G : Graph n) (R : Finset (Fin n)) : Graph n where
  Adj i j := i ∈ R ∧ j ∈ R ∧ G.Adj i j
  symm := by
    constructor
    exact fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := by constructor; simp

def twoHubs (F : Graph n) (x w : Fin n) :=
  (∀ i, i≠x → F.Adj i x) ∧ (∀ i, i≠w → F.Adj i w)

theorem pairOrder (H : Graph n) (d : ∀ i, (links H i).card ≤ 2)
    (leaf : ∀ S : Finset (Fin n), S.Nonempty → ∃ i ∈ S, (links H i ∩ S).card ≤ 1)
    (wx : w≠x) (empty : links H w = ∅) :
    ∃ F : Graph n, fanJoin 2 F ∧ twoHubs F x w ∧ ∀ i j, H.Adj i j → F.Adj i j := by
  let S := (univ : Finset (Fin n)).erase x
  have ws : w ∈ S := mem_erase.mpr ⟨wx,mem_univ _⟩
  obtain ⟨f,fw,b,inj,line⟩ := fanOrder H d leaf S w ws (by simp [empty])
  let r (i) := if i=x then 0 else f i + 1
  have rx : r x = 0 := by simp [r]
  have rw : r w = 1 := by simp [r,wx,fw]
  have ir : Function.Injective r := by
    intro i j eq
    by_cases ix : i=x
    · subst i; by_contra h; simp [r,Ne.symm h] at eq
    by_cases jx : j=x
    · subst j; simp [r,ix] at eq
    exact inj i (mem_erase.mpr ⟨ix,mem_univ _⟩) j (mem_erase.mpr ⟨jx,mem_univ _⟩)
      (by simpa [r,ix,jx] using eq)
  have bound (i) : r i < n := by
    by_cases ix : i=x
    · subst i; rw [rx]; have := x.isLt; omega
    have cs : S.card + 1 = n := by
      rw [show S.card+1 = _ from card_erase_add_one (mem_univ x),card_univ,Fintype.card_fin]
    have k := b i (mem_erase.mpr ⟨ix,mem_univ _⟩)
    rw [show r i=f i+1 from ite_eq_right ix]
    omega
  refine ⟨pairBy x w r,pairByJoin ir bound rx rw,⟨fun _ h => ⟨h,by simp⟩,
    fun _ h => ⟨h,by simp⟩⟩,?_⟩
  intro i j a
  refine ⟨a.ne,?_⟩
  by_cases ix : i=x
  · exact Or.inl (Or.inl ix)
  by_cases jx : j=x
  · exact Or.inr (Or.inl (Or.inl jx))
  have k := line i (mem_erase.mpr ⟨ix,mem_univ _⟩) j (mem_erase.mpr ⟨jx,mem_univ _⟩) a
  refine Or.inr (Or.inr ?_)
  simp only [r,ite_eq_right ix,ite_eq_right jx]
  omega

theorem pairCountLinks (o : planar G) (wx : w≠x) (ix : i≠x) (iw : i≠w) :
    (links G i ∩ (links G x ∩ links G w)).card ≤ 2 := by
  rw [←inter_assoc]
  exact planTriple o ix wx.symm iw

theorem pairComplete (o : planar G) (wx : w≠x) {R U : Finset (Fin n)}
    (sub : R ⊆ links G x ∩ links G w)
    (conn : (G.induce ↑U).Connected) (dis : Disjoint U (insert w R))
    (mx : x ∈ U) (av : ∃ j ∈ U, G.Adj w j) :
    ∃ F : Graph n, fanJoin 2 F ∧ twoHubs F x w ∧
      ∀ i ∈ R, ∀ j ∈ R, G.Adj i j → F.Adj i j := by
  have no : noFourAt G (insert w R) := by
    apply planBoundary o conn dis
    intro i hi
    rcases mem_insert.mp hi with h|h
    · subst i; exact av
    exact ⟨x,mx,(linkedIff.mp (mem_inter.mp (sub h)).1).symm⟩
  have nw : w ∉ R := fun m => (linkedIff.mp (mem_inter.mp (sub m)).2).ne rfl
  let H := interior G R
  have le (i) : links H i ⊆ links G i ∩ (links G x ∩ links G w) := by
    intro j hj
    obtain ⟨_,a,b⟩ := linkedIff.mp hj
    exact mem_inter.mpr ⟨linkedIff.mpr b,sub a⟩
  have empty (i) (ni : i ∉ R) : links H i = ∅ := by
    ext j
    simp [H,linkedIff,interior,ni]
  have d (i) : (links H i).card ≤ 2 := by
    by_cases h : i ∈ R
    · have m := mem_inter.mp (sub h)
      exact (card_le_card (le i)).trans (pairCountLinks o wx
        (linkedIff.mp m.1).ne.symm (linkedIff.mp m.2).ne.symm)
    simp [empty i h]
  have l (S : Finset (Fin n)) (ne : S.Nonempty) : ∃ i ∈ S, (links H i ∩ S).card ≤ 1 := by
    by_cases a : S ⊆ R
    · obtain ⟨i,hi,k⟩ := fanLeaf no {w} S (singleton_subset_iff.mpr (mem_insert_self ..))
        (a.trans (subset_insert _ _)) (by rw [coe_singleton]; exact fanSingle G w)
        ne (by simpa using (show w ∉ S from fun m => nw (a m)))
        (fun i hi => ⟨w,mem_singleton_self _,(linkedIff.mp (mem_inter.mp (sub (a hi))).2).symm⟩)
      exact ⟨i,hi,(card_le_card (inter_subset_inter_right
        ((le i).trans inter_subset_left))).trans k⟩
    obtain ⟨i,hi,ni⟩ := not_subset.mp a
    exact ⟨i,hi,by simp [empty i ni]⟩
  obtain ⟨F,join,hub,e⟩ := pairOrder H d l wx (empty w nw)
  exact ⟨F,join,hub,fun i hi j hj adj => e i j ⟨hi,hj,adj⟩⟩


noncomputable def joint (G : Graph n) (x w : Fin n) := links G x ∩ links G w
def restPair (x w : Fin n) := univ \ ({x,w} : Finset (Fin n))
noncomputable def lone (G : Graph n) (x w : Fin n) := restPair x w \ joint G x w

theorem jointSub : joint G x w ⊆ restPair x w := by
  intro i hi
  have a := (linkedIff.mp (mem_inter.mp hi).1).ne.symm
  have b := (linkedIff.mp (mem_inter.mp hi).2).ne.symm
  simp [restPair,a,b]

theorem pairSplit (G : Graph n) (v : Vec n) {S T : Finset (Fin n)} (h : T ⊆ S) :
    fanBlock G v S S = fanBlock G v T T + 2*fanBlock G v (S \ T) T +
      fanBlock G v (S \ T) (S \ T) := by
  have e (U) : fanBlock G v (S \ T) U + fanBlock G v T U = fanBlock G v S U :=
    sum_sdiff h
  have a := e S
  have b := e T
  have c := e (S \ T)
  rw [fanBlockSwap G v S T] at b
  rw [fanBlockSwap G v S (S \ T),fanBlockSwap G v T (S \ T)] at c
  linarith

theorem pairMono (p : TopPeak G v x) {F : Graph n} {S : Finset (Fin n)}
    (cover : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → F.Adj i j) :
    fanBlock G v S S ≤ fanBlock F v S S := by
  unfold fanBlock
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  by_cases e : G.Adj i j
  · rw [ite_eq_left e,ite_eq_left (cover _ hi _ hj e)]
  rw [ite_eq_right e]
  split
  · exact mul_nonneg (p.nn i) (p.nn j)
  · exact le_rfl

theorem pairMore (p : TopPeak G v x) (F : Graph n) {S T : Finset (Fin n)}
    (h : S ⊆ T) : fanBlock F v S S ≤ fanBlock F v T T := by
  have nn (i j) : 0 ≤ (if F.Adj i j then v i * v j else 0) := by
    split
    · exact mul_nonneg (p.nn i) (p.nn j)
    · exact le_rfl
  unfold fanBlock
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg h
    (fun i _ _ => sum_nonneg fun j _ => nn i j))
  exact fun i _ => sum_le_sum_of_subset_of_nonneg h fun j _ _ => nn i j

theorem pairLight (o : planar G) (wx : w≠x)
    (small : ∀ i, i≠x → i≠w → v i ≤ 1/100) (hi : i ∈ restPair x w) :
    ∑ j ∈ links G i ∩ joint G x w, v j ≤ 2/100 := by
  obtain ⟨ix,iw⟩ : i≠x ∧ i≠w := by simpa [restPair] using hi
  calc
    _ ≤ ∑ _j ∈ links G i ∩ joint G x w, (1/100:ℝ) := by
      refine sum_le_sum fun j hj => ?_
      have u := mem_inter.mp (mem_inter.mp hj).2
      exact small j (linkedIff.mp u.1).ne.symm (linkedIff.mp u.2).ne.symm
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have r : ((links G i ∩ joint G x w).card:ℝ) ≤ 2 := by
        exact_mod_cast pairCountLinks o wx ix iw
      linarith

theorem pairReady (o : planar G) (p : TopPeak G v x) (wx : w≠x)
    (small : ∀ i, i≠x → i≠w → v i ≤ 1/100) (ne : (joint G x w).Nonempty) :
    ∃ F : Graph n, fanJoin 2 F ∧ twoHubs F x w ∧
      (G.Adj x w → ∀ i ∈ joint G x w, ∀ j ∈ joint G x w, G.Adj i j → F.Adj i j) ∧
      fanBlock G v (joint G x w) (joint G x w) ≤
        fanBlock F v (restPair x w) (restPair x w) + if G.Adj x w then 0 else 1/10 := by
  let B := joint G x w
  have nx : x ∉ B := fun a => (linkedIff.mp (mem_inter.mp a).1).ne rfl
  by_cases adj : G.Adj x w
  · have d : Disjoint ({x} : Finset (Fin n)) (insert w B) := by simp [wx.symm,nx]
    obtain ⟨F,a,b,c⟩ := pairComplete o wx (R:=B) (subset_refl _)
      (by rw [coe_singleton]; exact fanSingle G x) d (mem_singleton_self x)
      ⟨x,mem_singleton_self _,adj.symm⟩
    refine ⟨F,a,b,fun _ => c,?_⟩
    rw [ite_eq_left adj,add_zero]
    exact (pairMono p c).trans (pairMore p F jointSub)
  obtain ⟨z,hz⟩ := ne
  have zx := (linkedIff.mp (mem_inter.mp hz).1).ne.symm
  have zw := (linkedIff.mp (mem_inter.mp hz).2).ne.symm
  have d : Disjoint ({z,x} : Finset (Fin n)) (insert w (B.erase z)) := by
    simp [zw.symm,wx,nx]
  have cc : (G.induce ↑({z,x} : Finset (Fin n))).Connected :=
    fanGrow (by rw [coe_singleton]; exact fanSingle G x)
      ⟨x,mem_singleton_self _,(linkedIff.mp (mem_inter.mp hz).1).symm⟩
  obtain ⟨F,a,b,c⟩ := pairComplete o wx (R:=B.erase z) (erase_subset _ _) cc d
    (by simp) ⟨z,by simp,linkedIff.mp (mem_inter.mp hz).2⟩
  have k := (pairMono p c).trans (pairMore p F ((erase_subset _ _).trans jointSub))
  refine ⟨F,a,b,fun e => (adj e).elim,?_⟩
  rw [ite_eq_right adj,planDelete G v hz]
  have le := pairLight o wx small (jointSub hz)
  unfold B at k
  linarith [mul_le_mul_of_nonneg_left le (p.nn z),small z zx zw]


theorem pairWaste (o : planar G) (p : TopPeak G v x) (wx : w≠x)
    (small : ∀ i, i≠x → i≠w → v i ≤ 1/100) :
    fanBlock G v (restPair x w) (restPair x w) ≤
      fanBlock G v (joint G x w) (joint G x w) + 1/2 * ∑ i ∈ lone G x w, v i := by
  let A := lone G x w
  let B := joint G x w
  have smallA (i) (hi : i ∈ A) : v i ≤ 1/100 := by
    obtain ⟨a,b⟩ : i≠x ∧ i≠w := by simpa [restPair] using (mem_sdiff.mp hi).1
    exact small i a b
  have aa := planEnergy o p A (M:=1/100) (by norm_num) smallA
  have ab : fanBlock G v A B ≤ 2/100 * ∑ i ∈ A, v i := by
    rw [fanBlock,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have eq : B.filter (G.Adj i) = links G i ∩ B := by ext; simp [linkedIff,and_comm]
    rw [←sum_filter,eq,←mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (pairLight o wx small (mem_sdiff.mp hi).1) (p.nn i)
  have parts := pairSplit G v (jointSub (G:=G) (x:=x) (w:=w))
  change fanBlock G v (restPair x w) (restPair x w) =
    fanBlock G v B B + 2*fanBlock G v A B + fanBlock G v A A at parts
  change _ ≤ fanBlock G v B B + 1/2 * ∑ i ∈ A, v i
  have z : 0 ≤ ∑ i ∈ A, v i := sum_nonneg (fun i _ => p.nn i)
  linarith

theorem pairGain (p : TopPeak G v x) (wx : w≠x) (vw : 1/2 ≤ v w)
    {F : Graph n} (hub : twoHubs F x w) :
    fanBlock G v (restPair x w) {x,w} + 1/2 * (∑ i ∈ lone G x w, v i) ≤
      fanBlock F v (restPair x w) {x,w} := by
  let Q := restPair x w
  let A := lone G x w
  have s : A ⊆ Q := sdiff_subset
  have t : (∑ i ∈ Q, if i ∈ A then v i else (0:ℝ)) = ∑ i ∈ A, v i := by
    rw [sum_ite_mem,inter_eq_right.mpr s]
  change fanBlock G v Q {x,w} + 1/2 * (∑ i ∈ A, v i) ≤ _
  rw [←t,mul_sum,fanBlock,fanBlock,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨a,b⟩ : i≠x ∧ i≠w := by simpa [Q,restPair] using hi
  rw [sum_pair wx.symm,sum_pair wx.symm,ite_eq_left (hub.1 _ a),
    ite_eq_left (hub.2 _ b),p.peak]
  have iv := p.nn i
  have low := mul_le_mul_of_nonneg_left vw iv
  have mem : i ∈ A ↔ ¬(G.Adj i x ∧ G.Adj i w) := by
    constructor
    · intro q h
      exact (mem_sdiff.mp q).2 (mem_inter.mpr ⟨linkedIff.mpr h.1.symm,linkedIff.mpr h.2.symm⟩)
    intro h
    exact mem_sdiff.mpr ⟨hi,fun t => h ⟨(linkedIff.mp (mem_inter.mp t).1).symm,
      (linkedIff.mp (mem_inter.mp t).2).symm⟩⟩
  by_cases ix : G.Adj i x <;> by_cases iw : G.Adj i w <;> simp [mem,ix,iw] <;> linarith

theorem pairHubValue (p : TopPeak G v x) (wx : w≠x) (H : Graph n) :
    fanBlock H v {x,w} {x,w} = if H.Adj x w then 2*v w else 0 := by
  simp only [fanBlock,sum_pair wx.symm]
  by_cases a : H.Adj x w
  · simp [a,a.symm,p.peak]; ring
  simp [a,mt SimpleGraph.Adj.symm a]

theorem jointNonempty (ep : 0 < ε) (es : ε < 1/1000000000) (hn : planLarge n ε)
    (m : bestIn planar G) (p : TopPeak G v x) (h : partner G v ε x w) :
    (joint G x w).Nonempty := by
  have a := planHigh ep hn m p x (by rw [p.peak]; linarith)
  have b := planHigh ep hn m p w h.2.2.1
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by have := hn.1; omega)
  have r : (n:ℝ) < deg G x + deg G w := by linarith [mul_lt_mul_of_pos_right es n0]
  unfold deg at r
  have s : n < (links G x).card + (links G w).card := by exact_mod_cast r
  have le := card_le_univ (links G x ∪ links G w)
  rw [Fintype.card_fin] at le
  have eq := card_union_add_card_inter (links G x) (links G w)
  unfold joint
  exact card_pos.mp (by omega)


theorem pairForm (G : Graph n) (v : Vec n) (x w : Fin n) :
    formA G v = fanBlock G v {x,w} {x,w} +
      2 * fanBlock G v (restPair x w) {x,w} +
      fanBlock G v (restPair x w) (restPair x w) := by
  have h := pairSplit G v (subset_univ ({x,w} : Finset (Fin n)))
  rw [fanBlockRows] at h
  exact h

theorem pairRigidity (ep : 0 < ε) (es : ε < 1/1000000000) (hn : planLarge n ε)
    (m : bestIn planar G) (p : TopPeak G v x) (h : partner G v ε x w) :
    G.Adj x w ∧ lone G x w = ∅ ∧ fanJoin 2 G := by
  have wx := h.2.1
  have vw : 1/2 ≤ v w := by linarith [h.2.2.1]
  have small := thirdSmall ep es hn m p h
  obtain ⟨F,join,hub,keep,cost⟩ := pairReady m.1 p wx small (jointNonempty ep es hn m p h)
  have a := pairWaste m.1 p wx small
  have b := pairGain p wx vw hub
  have e := pairForm G v x w
  have f := pairForm F v x w
  rw [pairHubValue p wx G] at e
  rw [pairHubValue p wx F,ite_eq_left (hub.2 x wx.symm)] at f
  have pos := massPositive (topBox p)
  have best := m.2 F (pairByPlanar join)
  have le : formA F v ≤ formA G v := by
    rw [eigenForm G v p.eqn]
    exact (testVector F v).trans (mul_le_mul_of_nonneg_right best pos.le)
  have z : 0 ≤ ∑ i ∈ lone G x w, v i := sum_nonneg fun i _ => p.nn i
  have edge : G.Adj x w := by
    by_contra ne
    rw [ite_eq_right ne] at cost e
    linarith only [a,b,cost,e,f,le,z,vw]
  rw [ite_eq_left edge] at cost e
  have eq : formA F v = formA G v := by linarith only [a,b,cost,e,f,le,z]
  have zero : ∑ i ∈ lone G x w, v i = 0 := by linarith only [a,b,cost,e,f,le,z]
  have same : radius G = radius F := by
    refine le_antisymm (le_of_mul_le_mul_right ?_ pos) best
    rw [←eigenForm G v p.eqn,←eq]
    exact testVector F v
  have rf : rq F v = radius F := by
    rw [rq,div_eq_iff pos.ne',eq,eigenForm G v p.eqn,same]
  have actEq (i) : act G v i = act F v i := by rw [p.eqn,same,perronEquation (topBox p) rf]
  have pv (i) : 0 < v i := by
    by_cases ne : i=x
    · rw [ne,p.peak]; norm_num
    have gt : 0 < act F v i := sum_pos' (fun j _ => p.nn j)
      ⟨x,linkedIff.mpr (hub.1 _ ne),by rw [p.peak]; norm_num⟩
    rw [←actEq,p.eqn] at gt
    exact pos_of_mul_pos_right gt (radiusNonneg _ (by have := hn.1; omega))
  have void : lone G x w = ∅ := by
    by_contra ne
    exact (sum_pos (fun i _ => pv i) (nonempty_of_ne_empty ne)).ne' zero
  have inside (i) (ix : i≠x) (iw : i≠w) : i ∈ joint G x w := by
    by_contra miss
    have l : i ∈ lone G x w := mem_sdiff.mpr ⟨by simp [restPair,ix,iw],miss⟩
    simp [void] at l
  have sub (i) : links G i ⊆ links F i := by
    intro j hj
    have ij := linkedIff.mp hj
    apply linkedIff.mpr
    by_cases ix : i=x
    · subst i; exact (hub.1 _ ij.ne.symm).symm
    by_cases iw : i=w
    · subst i; exact (hub.2 _ ij.ne.symm).symm
    by_cases jx : j=x
    · subst j; exact hub.1 _ ix
    by_cases jw : j=w
    · subst j; exact hub.2 _ iw
    exact keep edge _ (inside i ix iw) _ (inside j jx jw) ij
  have finalEq : G=F := by
    apply SimpleGraph.ext
    funext i j
    apply propext
    rw [←linkedIff,←linkedIff]
    refine ⟨fun hj => sub i hj,fun hj => ?_⟩
    by_contra notin
    have t : 0 < ∑ k ∈ links F i \ links G i, v k :=
      sum_pos (fun k _ => pv k) ⟨j,mem_sdiff.mpr ⟨hj,notin⟩⟩
    have r := sum_sdiff (f:=v) (sub i)
    have q := actEq i
    unfold act at q
    linarith only [r,q,t]
  exact ⟨edge,void,finalEq.symm ▸ join⟩

theorem toTop (p : Principal G v x) : TopPeak G v x :=
  ⟨fun i => (p.pos i).le,p.le,p.peak,p.eqn⟩

-- [REPAIR] TYPO_FIX L418: L indexes vertices z with v_z > ε, since S is its vertex complement at L420 and L495 counts nonneighbors. The small positive ε regime precedes sufficiently large n as in L321,415-416,553.
theorem prove_claim_13 : Audit.A8278.claim_13 := by
  filter_upwards [planSmall] with ε he
  filter_upwards [planEventually he.1] with n hn
  intro G m v x p w h
  exact (pairRigidity he.1 he.2 hn m (toTop p) h).1

theorem prove_claim_14 : Audit.A8278.claim_14 := by
  filter_upwards [planSmall] with ε he
  filter_upwards [planEventually he.1] with n hn
  intro G m v x p w h
  have q := (pairRigidity he.1 he.2 hn m (toTop p) h).2.1
  rw [←q]
  ext i
  simp [lone,restPair,joint]
  tauto


theorem maxPair (ep : 0 < ε) (es : ε < 1/1000000000) (hn : planLarge n ε)
    (m : bestIn planar G) : fanJoin 2 G := by
  obtain ⟨v,box,ev⟩ := peakExists G (by have := hn.1; omega)
  obtain ⟨x,hx⟩ := box.2
  have p : TopPeak G v x := ⟨fun i => (box.1 i).1,fun i => (box.1 i).2,hx,ev⟩
  obtain ⟨w,h⟩ := secondPeak ep es hn m p
  exact (pairRigidity ep es hn m p h).2.2

theorem pairSameRadius {F : Graph n} (a : fanJoin 2 G) (b : fanJoin 2 F) :
    radius G ≤ radius F := by
  obtain ⟨hn,g,hg⟩ := a
  obtain ⟨_,f,hf⟩ := b
  obtain ⟨v,box,max,_⟩ := radiusPeak G (by omega)
  let u : Vec n := fun i => v (g (f.symm i))
  have e (i) : u (f i) = v (g i) := by simp [u]
  have massEq : mass u = mass v := by
    unfold mass
    rw [←Equiv.sum_comp f,←Equiv.sum_comp g (fun j => v j^2)]
    simp only [e]
  have step (i) : act F u (f i) = act G v (g i) := by
    simp only [act,links,sum_filter]
    rw [←Equiv.sum_comp f,←Equiv.sum_comp g (fun j => if G.Adj (g i) j then v j else 0)]
    simp only [hg,hf,e]
  have forms : formA F u = formA G v := by
    unfold formA
    rw [←Equiv.sum_comp f,←Equiv.sum_comp g (fun j => v j * act G v j)]
    simp only [step,e]
  have test := testVector F u
  rw [forms,massEq] at test
  rw [←max,rq]
  exact (div_le_iff₀ (massPositive box)).mpr test

theorem prove_claim_15 : Audit.A8278.claim_15 := by
  let ε : ℝ := 1/2000000000
  have ep : 0 < ε := by norm_num [ε]
  have es : ε < 1/1000000000 := by norm_num [ε]
  filter_upwards [planEventually ep] with n hn
  intro G
  refine ⟨maxPair ep es hn,?_⟩
  intro j
  have g := pairByPlanar j
  let P := (univ : Finset (Graph n)).filter planar
  have ne : P.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  obtain ⟨F,mem,best⟩ := exists_max_image P radius ne
  have m : bestIn planar F :=
    ⟨(mem_filter.mp mem).2,fun H h => best H (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  exact ⟨g,fun H h => (m.2 H h).trans (pairSameRadius (maxPair ep es hn m) j)⟩

end Sub.S10409
