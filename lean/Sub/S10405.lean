import Mathlib
import Audit.A8278

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10405

open Audit.A8278 Finset Filter
open scoped Classical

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

theorem planNeighbours (o : planar G) (x : Fin n) :
    (∑ i ∈ links G x, ((links G i ∩ links G x).card:ℝ)) < 4 * n := by
  have hn : 0 < n := by have := x.isLt; omega
  rcases (links G x).eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty]; positivity
  have h : noFourAt G (links G x) := planBoundary o
    (U:={x}) (by rw [coe_singleton]; exact fanSingle G x)
    (by simp [linkedIff]) (fun i hi => ⟨x,mem_singleton_self _,(linkedIff.mp hi).symm⟩)
  have a := card_le_univ (links G x)
  rw [Fintype.card_fin] at a
  exact_mod_cast (planFourBound h ne).trans_le (Nat.mul_le_mul_left 4 a)


noncomputable def planInc (G : Graph n) (S T : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ((links G i ∩ T).card:ℝ)

theorem planIncSwap (G : Graph n) (S T : Finset (Fin n)) :
    planInc G S T = planInc G T S := by
  have e (S T : Finset (Fin n)) :
      planInc G S T = ∑ i ∈ S, ∑ j ∈ T, if G.Adj i j then (1:ℝ) else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [show links G i ∩ T = T.filter (G.Adj i) by ext; simp [linkedIff,and_comm]]
  rw [e,e,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.adj_comm]

theorem planSquare (o : planar G) (x : Fin n) :
    ∑ i ∈ links G x, deg G i < 6*n := by
  let A := links G x
  let B := univ \ A
  have sub (i) : (links G i ∩ A).card ≤ (links G i).card :=
    card_le_card inter_subset_left
  have k : planInc G B A ≤ ∑ i ∈ B, deg G i :=
    sum_le_sum fun i _ => by unfold deg; exact_mod_cast sub i
  have totalEq : (∑ i ∈ B, deg G i) + (∑ i ∈ A, deg G i) = total G :=
    sum_sdiff (subset_univ A)
  have cut : planInc G B A + planInc G A A = ∑ i ∈ A, deg G i := by
    have h : planInc G B A + planInc G A A = planInc G univ A := sum_sdiff (subset_univ A)
    rw [h,planIncSwap]
    simp [planInc,deg]
  have q : planInc G A A < 4*n := planNeighbours o x
  change ∑ i ∈ A, deg G i < 6*n
  linarith [planSparse o]

theorem planUpper (o : planar G) (hn : 0 < n) : radius G < Real.sqrt (6*n) := by
  obtain ⟨v,h,e⟩ := peakExists G hn
  obtain ⟨x,hx⟩ := h.2
  have le := sum_le_sum (s:=links G x) fun i _ => actBound G (v:=v) (fun i => (h.1 i).2) i
  rw [twoSteps e hx] at le
  exact (Real.lt_sqrt (radiusNonneg G hn)).mpr (le.trans_lt (planSquare o x))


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

theorem prove_claim_8 : Audit.A8278.claim_8 := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  intro G m
  exact ⟨planUpper m.1 (by omega),planLower m hn⟩


-- A pendant vertex cannot represent a whole branch of a minor of minimum
-- degree two. If it occurs, its unique neighbour belongs to the same branch.
theorem planPendant {z : Fin n} (G : Graph n) (x : Fin n) {w : Fin n}
    (e : (modifyG G z {x}).Adj z w) : w=x := by
  simpa [modifyG] using e.2

theorem planBranch {V : Type} {H : SimpleGraph V} {z x : Fin n}
    (two : ∀ i, ∃ j k, j≠k ∧ H.Adj i j ∧ H.Adj i k)
    (B : V → Set (Fin n)) (dis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (conn : ∀ i, ((modifyG G z {x}).induce (B i)).Connected)
    (edge : ∀ i j, H.Adj i j → fanTouches (modifyG G z {x}) (B i) (B j))
    (i : V) (zi : z ∈ B i) : x ∈ B i := by
  obtain ⟨j,k,d,a,b⟩ := two i
  obtain ⟨p,hp,u,hu,e⟩ := edge i j a
  obtain ⟨q,hq,v,hv,f⟩ := edge i k b
  have diff : ∃ w ∈ B i, z ≠ w := by
    by_cases zp : z = p
    · subst p
      by_cases zq : z = q
      · subst q
        have hx : x ∈ B j := planPendant G x e ▸ hu
        have hy : x ∈ B k := planPendant G x f ▸ hv
        exact (Set.disjoint_left.mp (dis d) hx hy).elim
      exact ⟨q,hq,zq⟩
    exact ⟨p,hp,zp⟩
  obtain ⟨w,mw,dw⟩ := diff
  have start (a b : B i) (walk : ((modifyG G z {x}).induce (B i)).Walk a b)
      (az : a.val=z) (bz : z≠b.val) : x ∈ B i := by
    cases walk with
    | nil => exact (bz az.symm).elim
    | @cons a j b h _ =>
      have adj := SimpleGraph.induce_adj.mp h
      rw [az] at adj
      exact planPendant G x adj ▸ j.property
  obtain ⟨wlk⟩ := (conn i).preconnected ⟨z,zi⟩ ⟨w,mw⟩
  exact start _ _ wlk rfl dw

theorem planEraseConnected {z x : Fin n} (ne : z ≠ x) (B : Set (Fin n))
    (h : z ∈ B → x ∈ B) (conn : ((modifyG G z {x}).induce B).Connected) :
    (G.induce {i | i ∈ B ∧ i ≠ z}).Connected := by
  let C := {i | i ∈ B ∧ i ≠ z}
  let f : B → C := fun u =>
    if e : u.val=z then ⟨x,h (e ▸ u.property),ne.symm⟩ else ⟨u.val,u.property,e⟩
  have fix (u : B) (e : u.val≠z) : (f u).val=u.val := by simp [f,e]
  have send (u : B) (e : u.val=z) : (f u).val=x := by simp [f,e]
  have step (u v : B) (e : ((modifyG G z {x}).induce B).Adj u v) :
      (G.induce C).Reachable (f u) (f v) := by
    have a := SimpleGraph.induce_adj.mp e
    by_cases uz : u.val=z
    · rw [uz] at a
      have vx := planPendant G x a
      have eq : f u = f v := Subtype.ext (by
        rw [send _ uz,fix _ (vx ▸ ne.symm),vx])
      rw [eq]
    by_cases vz : v.val=z
    · rw [vz] at a
      have ux := planPendant G x a.symm
      have eq : f u = f v := Subtype.ext (by rw [fix _ uz,send _ vz,ux])
      rw [eq]
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj,fix _ uz,fix _ vz]
    simpa [modifyG,uz,vz] using a.2
  have chain (u v : B) (p : ((modifyG G z {x}).induce B).Walk u v) :
      (G.induce C).Reachable (f u) (f v) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons e _ ih => exact (step _ _ e).trans ih
  obtain ⟨b⟩ := conn.nonempty
  have : Nonempty C := ⟨f b⟩
  change (G.induce C).Connected
  refine ⟨fun u v => ?_⟩
  let g : C → B := fun i => ⟨i.val,i.property.1⟩
  have inv (w : C) : f (g w) = w := Subtype.ext (fix _ w.property.2)
  obtain ⟨p⟩ := conn.preconnected (g u) (g v)
  simpa only [inv] using chain _ _ p


theorem planNoNewMinor {V : Type} {H : SimpleGraph V} {z x : Fin n} (ne : z ≠ x)
    (two : ∀ i, ∃ j k, j≠k ∧ H.Adj i j ∧ H.Adj i k) (no : ¬modelOf H G) :
    ¬modelOf H (modifyG G z {x}) := by
  rintro ⟨B,d,c,e⟩
  have stays := planBranch (G:=G) (z:=z) (x:=x) two B d c e
  apply no
  refine ⟨fun i => {w | w ∈ B i ∧ w ≠ z},?_,
    fun i => planEraseConnected ne (B i) (stays i) (c i),?_⟩
  · intro i j ij
    exact Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp (d ij) a.1 b.1
  intro i j a
  obtain ⟨u,mu,v,mv,f⟩ := e i j a
  have uv := Set.disjoint_left.mp (d a.ne)
  have uz : u ≠ z := by
    rintro rfl
    exact uv (stays i mu) (planPendant G x f ▸ mv)
  have vz : v ≠ z := by
    rintro rfl
    exact uv (planPendant G x f.symm ▸ mu) (stays j mv)
  exact ⟨u,⟨mu,uz⟩,v,⟨mv,vz⟩,by simpa [modifyG,uz,vz] using f.2⟩

theorem planEdit (o : planar G) {z x : Fin n} (ne : z ≠ x) :
    planar (modifyG G z {x}) := by
  refine ⟨planNoNewMinor ne ?_ o.1,planNoNewMinor ne ?_ o.2⟩
  · change ∀ i : Fin 5, ∃ j k, j≠k ∧ i≠j ∧ i≠k
    decide
  simp only [completeBipartiteGraph_adj]
  decide

theorem prove_claim_10 : Audit.A8278.claim_10 := by
  filter_upwards [eventually_ge_atTop 3,prove_claim_8] with n hn b
  intro G m v x p z
  have le := (b G m).1
  have root : 0 < Real.sqrt (6*n) := by
    have : 0 < n := by omega
    positivity
  have big : 1 ≤ act G v z := by
    by_cases ne : z=x
    · subst z
      rw [p.eqn,p.peak,mul_one]
      have h : (3:ℝ) ≤ n := by exact_mod_cast hn
      apply le_trans _ (b G m).2.le
      exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    let F := modifyG G z {x}
    have cmp : formA F v ≤ formA G v := by
      rw [eigenForm G v p.eqn]
      exact (testVector F v).trans (mul_le_mul_of_nonneg_right
        (m.2 _ (planEdit m.1 ne)) (massPositive (proBox p)).le)
    unfold F at cmp
    rw [formEdit (show z ∉ ({x} : Finset (Fin n)) by simpa using ne),
      sum_singleton,p.peak] at cmp
    by_contra! h
    have u := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (p.pos z)) (sub_pos.mpr h)
    linarith
  rw [p.eqn] at big
  rw [div_lt_iff₀ root,mul_comm]
  exact big.trans_lt (mul_lt_mul_of_pos_right le (p.pos z))

end Sub.S10405
