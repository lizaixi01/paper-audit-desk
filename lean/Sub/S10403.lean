import Mathlib
import Audit.A8278

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10403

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

theorem fanNoFour (o : outer G) (A B C D : Set (Fin n))
    (a : (G.induce A).Connected) (b : (G.induce B).Connected)
    (c : (G.induce C).Connected) (d : (G.induce D).Connected)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D)
    (e : fanTouches G A B) (f : fanTouches G A C) (g : fanTouches G A D)
    (h : fanTouches G B C) (k : fanTouches G B D) (l : fanTouches G C D) : False := by
  apply o.1
  let F : Fin 4 → Set (Fin n) := ![A,B,C,D]
  refine ⟨F,?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact ab | exact ac | exact ad | exact bc | exact bd | exact cd | exact ab.symm | exact ac.symm | exact ad.symm | exact bc.symm | exact bd.symm | exact cd.symm
  · intro i
    fin_cases i <;> first | exact a | exact b | exact c | exact d
  intro i j hij
  change i ≠ j at hij
  change fanTouches G (F i) (F j)
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact e | exact f | exact g | exact h | exact k | exact l | exact fanFlip e | exact fanFlip f | exact fanFlip g | exact fanFlip h | exact fanFlip k | exact fanFlip l

theorem fanGrow {A : Finset (Fin n)} (a : (G.induce ↑A).Connected)
    (h : ∃ z ∈ A, G.Adj x z) : (G.induce ↑(insert x A)).Connected := by
  obtain ⟨z,hz,adj⟩ := h
  rw [coe_insert,←Set.singleton_union]
  exact SimpleGraph.connected_induce_union (fanSingle G x).preconnected a.preconnected
    rfl hz adj

theorem fanCommon (o : outer G) (ne : i ≠ j) : (links G i ∩ links G j).card ≤ 2 := by
  by_contra! h
  let S := links G i ∩ links G j
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe]; exact h)
  let f : Fin 2 → Fin n := ![i,j]
  let u : Fin 2 ⊕ Fin 3 → Fin n := Sum.elim f fun b => (t b).val
  have edges : ∀ a b, G.Adj (f a) (t b).val := by
    intro a b
    have p := mem_inter.mp (t b).property
    fin_cases a
    · exact linkedIff.mp p.1
    · exact linkedIff.mp p.2
  have inj : Function.Injective u := by
    rintro (a|a) (b|b) h'
    · fin_cases a <;> fin_cases b <;> simp [u,f,ne,ne.symm] at h' ⊢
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

-- Every nonempty set of vertices on the boundary of a connected set has a leaf.
-- Extend a connected C with a marked outside vertex which has one neighbour in C.
theorem fanLeaf (o : outer G) (U B : Finset (Fin n)) (cc : (G.induce ↑U).Connected)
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
      exact (fanNoFour o ↑U ↑C {x} {z} cc c (fanSingle G x) (fanSingle G z)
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

def fanFront (G : Graph n) (W B : Finset (Fin n)) :=
  B ⊆ W ∧ (B = ∅ ∨ ∃ U : Finset (Fin n), (G.induce ↑U).Connected ∧
    Disjoint U W ∧ ∀ y ∈ B, ∃ z ∈ U, G.Adj y z)

theorem fanStep (o : outer G) {W B : Finset (Fin n)} (w : W.Nonempty)
    (f : fanFront G W B) :
    ∃ x ∈ W, ∃ D, fanFront G (W.erase x) D ∧
      (links G x ∩ W).card + B.card ≤ D.card + 2 := by
  rcases B.eq_empty_or_nonempty with empty|nb
  · obtain ⟨x,hx⟩ := w
    subst B
    refine ⟨x,hx,links G x ∩ W,⟨?_,Or.inr ⟨{x},?_,?_,?_⟩⟩,by simp⟩
    · intro i hi
      obtain ⟨a,b⟩ := mem_inter.mp hi
      exact mem_erase.mpr ⟨(linkedIff.mp a).ne.symm,b⟩
    · rw [coe_singleton]; exact fanSingle G x
    · simp
    · intro i hi
      exact ⟨x,mem_singleton_self _,(linkedIff.mp (mem_inter.mp hi).1).symm⟩
  have s := f.1
  obtain ⟨U,c,d,t⟩ := f.2.resolve_left nb.ne_empty
  obtain ⟨x,hx,small⟩ := fanLeaf o U B c nb (Disjoint.mono_right s d) t
  let A := links G x ∩ W
  refine ⟨x,s hx,(A ∪ B).erase x,⟨erase_subset_erase x (union_subset inter_subset_right s),
    Or.inr ⟨insert x U,fanGrow c (t x hx),?_,?_⟩⟩,?_⟩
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
  have q : (A ∩ B).card ≤ 1 :=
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

theorem fanCount (o : outer G) (W : Finset (Fin n)) :
    ∀ B, fanFront G W B →
     (∑ i ∈ W, (links G i ∩ W).card) + 2*B.card ≤ 4*W.card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro B b
    rcases W.eq_empty_or_nonempty with e|w
    · have f := b.1
      subst W
      simp at f
      simp [f]
    obtain ⟨x,hx,D,d,k⟩ := fanStep o w b
    have h := ih _ (erase_ssubset hx) D d
    rw [fanDrop G hx]
    have r := card_erase_add_one hx
    omega


theorem fanSparse (o : outer G) (W : Finset (Fin n)) :
    ∑ i ∈ W, ((links G i ∩ W).card : ℝ) ≤ 4*W.card := by
  have h := fanCount o W ∅ ⟨empty_subset _,Or.inl rfl⟩
  simp only [card_empty,mul_zero,add_zero] at h
  exact_mod_cast h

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

-- Use nonnegativity here. Connectivity of an extremal graph is not assumed.
structure FanPeak (G : Graph n) (v : Vec n) (x : Fin n) : Prop where
  nonneg : ∀ i, 0 ≤ v i
  le : ∀ i, v i ≤ 1
  peak : v x=1
  eqn : ∀ i, act G v i=radius G*v i

theorem fanWalkBound (o : outer G) (p : FanPeak G v x) (i : Fin n) :
    radius G ^ 2 * v i ≤ deg G i + 2 * (∑ z, v z) := by
  have e : radius G ^ 2 * v i = ∑ j ∈ links G i, act G v j := by
    simp_rw [p.eqn, ←mul_sum]
    rw [sq,mul_assoc,←p.eqn i]
    rfl
  rw [e,fanWalks,←sum_erase_add _ _ (mem_univ i),inter_self]
  have k : ∑ z ∈ univ.erase i, ((links G i ∩ links G z).card : ℝ)*v z ≤
      2 * ∑ z, v z := by
    rw [mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
      (erase_subset i univ) fun z _ _ => mul_nonneg (by norm_num) (p.nonneg z))
    intro z hz
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fanCommon o (mem_erase.mp hz).1.symm) (p.nonneg z)
  unfold deg
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (links G i).card) (p.le i)]

theorem fanRoot (hn : (9:ℝ) ≤ n) (h : Real.sqrt ((n:ℝ)-1) < radius G) :
    3 ≤ Real.sqrt n ∧ 4*Real.sqrt n < 5*radius G ∧ (n:ℝ)-1 < radius G^2 := by
  have a := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have b := Real.sq_sqrt (show 0 ≤ (n:ℝ)-1 by linarith)
  have s := Real.sqrt_nonneg (n:ℝ)
  have t := Real.sqrt_nonneg ((n:ℝ)-1)
  refine ⟨by nlinarith,?_,by nlinarith⟩
  have z : 4*Real.sqrt n < 5*Real.sqrt ((n:ℝ)-1) := by
    nlinarith [sq_nonneg (4*Real.sqrt n - 5*Real.sqrt ((n:ℝ)-1))]
  linarith

theorem fanDegree (hn : 9 ≤ n) (l : Real.sqrt ((n:ℝ)-1) < radius G)
    (m : bestIn outer G) (p : FanPeak G v x) (i : Fin n) :
    v i*n - 11*Real.sqrt n < deg G i := by
  obtain ⟨s,r,b⟩ := fanRoot (by exact_mod_cast hn : (9:ℝ) ≤ n) l
  have edges : total G ≤ 4*n := by simpa [total,deg] using fanSparse m.1 univ
  have a : radius G * (∑ z, v z) ≤ total G := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => by rw [←p.eqn]; exact actBound G p.le _
  have small : ∑ z, v z < 5 * Real.sqrt n := by
    have u := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
    have z : 0 < radius G := by linarith
    apply lt_of_mul_lt_mul_left _ z.le
    nlinarith [mul_lt_mul_of_pos_right r (by linarith : 0 < Real.sqrt n)]
  linarith [fanWalkBound m.1 p i,mul_le_mul_of_nonneg_right b.le (p.nonneg i),p.le i]


theorem fanEntries (hn : 9 ≤ n) (l : Real.sqrt ((n:ℝ)-1) < radius G)
    (m : bestIn outer G) (p : FanPeak G v x) :
    (n:ℝ) - 11*Real.sqrt n < deg G x ∧ ∀ i, i ≠ x → v i < 23/Real.sqrt n := by
  have dx := fanDegree hn l m p x
  rw [p.peak,one_mul] at dx
  refine ⟨dx,?_⟩
  intro i ne
  have g := card_le_univ (links G i ∪ links G x)
  rw [Fintype.card_fin] at g
  have u := card_union_add_card_inter (links G i) (links G x)
  have c := fanCommon m.1 ne
  have edges : deg G i + deg G x ≤ (n:ℝ) + 2 := by
    unfold deg
    exact_mod_cast (show (links G i).card + (links G x).card ≤ n + 2 by omega)
  have s : 3 ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by
      norm_num
      exact_mod_cast hn)
  have t : 0 < Real.sqrt n := by linarith
  rw [lt_div_iff₀ t]
  apply lt_of_mul_lt_mul_right _ t.le
  rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  linarith [fanDegree hn l m p i]


theorem fanRestDegrees (o : outer G) (x : Fin n) :
    let B := univ \ insert x (links G x)
    ∑ i ∈ B, deg G i ≤ 6 * (B.card:ℝ) := by
  intro B
  have part (i) (hi : i ∈ B) : deg G i ≤ ((links G i ∩ B).card:ℝ) + 2 := by
    have no := (mem_sdiff.mp hi).2
    obtain ⟨ne,a⟩ : i ≠ x ∧ ¬G.Adj x i := by simpa [linkedIff] using no
    have sub : links G i ⊆ (links G i ∩ B) ∪ (links G i ∩ links G x) := by
      intro j hj
      by_cases e : j ∈ links G x
      · exact mem_union_right _ (mem_inter.mpr ⟨hj,e⟩)
      have n : j ≠ x := by rintro rfl; exact a (linkedIff.mp hj).symm
      exact mem_union_left _ (mem_inter.mpr ⟨hj,mem_sdiff.mpr
        ⟨mem_univ _,by simp [n,e]⟩⟩)
    have b := (card_le_card sub).trans (card_union_le ..)
    unfold deg
    exact_mod_cast b.trans (Nat.add_le_add_left (fanCommon o ne) _)
  apply (sum_le_sum part).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith [fanSparse o B]

theorem fanRest (hn : 9 ≤ n) (l : Real.sqrt ((n:ℝ)-1) < radius G)
    (m : bestIn outer G) (p : FanPeak G v x) :
    ∑ i ∈ univ \ insert x (links G x), v i < 2300/Real.sqrt n := by
  let C : ℝ := 23
  have cp : 0 < C := by norm_num [C]
  have ⟨dx,small⟩ := fanEntries hn l m p
  obtain ⟨s,r,_⟩ := fanRoot (by exact_mod_cast hn : (9:ℝ) ≤ n) l
  have t : 0 < Real.sqrt n := by linarith
  let B := univ \ insert x (links G x)
  have bs : (B.card:ℝ) < 11*Real.sqrt n := by
    have g : (insert x (links G x)).card + B.card = n := by
      rw [add_comm,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
    have nt : x ∉ links G x := by simp [linkedIff]
    rw [card_insert_of_notMem nt] at g
    have w : deg G x + 1 + (B.card:ℝ) = n := by unfold deg; exact_mod_cast g
    linarith
  have step (i) (hi : i ∈ B) : act G v i ≤ C/Real.sqrt n * deg G i := by
    calc
      _ ≤ ∑ _ ∈ links G i, (C/Real.sqrt n) := by
        refine sum_le_sum fun j hj => (small j ?_).le
        rintro rfl
        exact (mem_sdiff.mp hi).2 (mem_insert_of_mem (linkedIff.mpr (linkedIff.mp hj).symm))
      _ = _ := by simp [deg,mul_comm]
  have upper : radius G * ∑ i ∈ B, v i < 66*C := by
    rw [mul_sum]
    simp_rw [←p.eqn]
    have a := sum_le_sum step
    rw [←mul_sum] at a
    apply a.trans_lt
    have ds : ∑ i ∈ B, deg G i < 66 * Real.sqrt n := by
      have q : ∑ i ∈ B, deg G i ≤ 6 * (B.card:ℝ) := fanRestDegrees m.1 x
      linarith
    exact (mul_lt_mul_of_pos_left ds (div_pos cp t)).trans_eq (by field_simp)
  rw [show (2300:ℝ) = 100*C by norm_num [C], lt_div_iff₀ t]
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ radius G)
  rw [←mul_assoc]
  nlinarith [mul_lt_mul_of_pos_right upper t,mul_lt_mul_of_pos_right r cp,mul_pos cp t]




-- The neighbours of x induce a linear forest. Keep the other vertices as isolates.
def fanInner (G : Graph n) (x : Fin n) : Graph n where
  Adj i j := G.Adj x i ∧ G.Adj x j ∧ G.Adj i j
  symm := by
    constructor
    exact fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := by constructor; simp

theorem fanInnerLeaf (o : outer G) (x : Fin n) (S : Finset (Fin n)) (h : S.Nonempty) :
    ∃ i ∈ S, (links (fanInner G x) i ∩ S).card ≤ 1 := by
  by_cases sub : S ⊆ links G x
  · have out : x ∉ S := fun hx => (linkedIff.mp (sub hx)).ne rfl
    obtain ⟨i,m,d⟩ := fanLeaf o {x} S (by rw [coe_singleton]; exact fanSingle G x) h
      (by simpa using out) (fun i mi => ⟨x,mem_singleton_self _,(linkedIff.mp (sub mi)).symm⟩)
    refine ⟨i,m,(card_le_card (inter_subset_inter_right ?_)).trans d⟩
    exact fun j hj => linkedIff.mpr (linkedIff.mp hj).2.2
  obtain ⟨i,hi,ne⟩ := not_subset.mp sub
  have empty : links (fanInner G x) i = ∅ := by
    ext j
    simp [linkedIff,fanInner,mt linkedIff.mpr ne]
  exact ⟨i,hi,by simp [empty]⟩

theorem fanInnerDegree (o : outer G) (x i : Fin n) :
    (links (fanInner G x) i).card ≤ 2 := by
  by_cases ne : i = x
  · subst i
    simp [links,fanInner]
  refine (card_le_card ?_).trans (fanCommon o ne)
  intro j hj
  obtain ⟨_,a,b⟩ := linkedIff.mp hj
  exact mem_inter.mpr ⟨linkedIff.mpr b,linkedIff.mpr a⟩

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


def fanBy (x : Fin n) (r : Fin n → ℕ) : Graph n where
  Adj i j := i ≠ j ∧ (i=x ∨ j=x ∨ r i+1=r j ∨ r j+1=r i)
  symm := by constructor; intros; grind
  loopless := by constructor; simp

theorem fanCover (o : outer G) (x : Fin n) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ fanJoin 1 (fanBy x r) ∧
    ∀ i ∈ insert x (links G x), ∀ j ∈ insert x (links G x),
      G.Adj i j → (fanBy x r).Adj i j := by
  obtain ⟨r,rx,small,inj,line⟩ :=
    fanOrder _ (fanInnerDegree o x) (fanInnerLeaf o x) univ x (mem_univ _)
      (by simp [links,fanInner])
  have ir : Function.Injective r := fun _ _ => inj _ (mem_univ _) _ (mem_univ _)
  refine ⟨r,ir,⟨x.isLt.trans_le' (Nat.zero_le x.val),?_⟩,?_⟩
  · let f : Fin n → Fin n := fun i => ⟨r i,by simpa using small i (mem_univ i)⟩
    have fi : Function.Injective f := fun _ _ h => ir (congrArg Fin.val h)
    let e := Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩
    have val (i) : r (e.symm i) = i.val := congrArg Fin.val (e.apply_symm_apply i)
    have hub (i) : e.symm i = x ↔ i.val < 1 := by
      rw [←ir.eq_iff,val,rx]; omega
    exact ⟨e.symm,fun i j => by simp only [fanBy,ne_eq,e.symm.injective.eq_iff,hub,val]⟩
  intro i hi j hj a
  refine ⟨a.ne,?_⟩
  rcases mem_insert.mp hi with h|h
  · exact Or.inl h
  rcases mem_insert.mp hj with k|k
  · exact Or.inr (Or.inl k)
  exact Or.inr (Or.inr (line i (mem_univ _) j (mem_univ _)
    ⟨linkedIff.mp h,linkedIff.mp k,a⟩))


-- Outside the hub, a connected branch cannot cross any missing rank.
theorem fanCut {r : Fin n → ℕ} (inj : Function.Injective r) {S : Set (Fin n)}
    (out : x ∉ S) (conn : ((fanBy x r).induce S).Connected)
    {y a b : Fin n} (miss : y ∉ S) (ma : a ∈ S) (mb : b ∈ S)
    (lt : r a < r y) : r b < r y := by
  have same (u v : S) (w : ((fanBy x r).induce S).Walk u v) :
      r u.val < r y → r v.val < r y := by
    induction w with
    | nil => exact id
    | @cons i j k e w ih =>
      intro h
      apply ih
      have no (z : S) : z.val ≠ x := fun d => out (d ▸ z.property)
      have ne : r j.val ≠ r y := fun d => miss (inj d ▸ j.property)
      have d := (((SimpleGraph.induce_adj.mp e).2).resolve_left (no i)).resolve_left (no j)
      omega
  obtain ⟨w⟩ := conn.preconnected ⟨a,ma⟩ ⟨b,mb⟩
  exact same _ _ w lt

theorem fanApart {r : Fin n → ℕ} (inj : Function.Injective r) {S T : Set (Fin n)}
    (s : x ∉ S) (t : x ∉ T) (sc : ((fanBy x r).induce S).Connected)
    (tc : ((fanBy x r).induce T).Connected) (d : Disjoint S T)
    {a b : Fin n} (ma : a ∈ S) (mb : b ∈ T) (e : r a + 1 = r b) :
    (∀ u ∈ S, r u ≤ r a) ∧ ∀ z ∈ T, r b ≤ r z := by
  constructor
  · intro u hu
    have h := fanCut inj s sc (Set.disjoint_right.mp d mb) ma hu (by omega)
    omega
  intro z hz
  have ne : r z ≠ r a := fun h => Set.disjoint_left.mp d ma (inj h ▸ hz)
  by_contra! bad
  have h := fanCut inj t tc (Set.disjoint_left.mp d ma) hz mb (by omega)
  omega

-- Any minor model in a fan gives disjoint intervals when the hub branch
-- is discarded. Edges between remaining branches join consecutive intervals.
theorem fanIntervals {V : Type} [Nonempty V] {H : SimpleGraph V}
    {r : Fin n → ℕ} (inj : Function.Injective r) (h : modelOf H (fanBy x r)) :
    ∃ (t : V) (lo hi : V → ℕ), Function.Injective lo ∧ Function.Injective hi ∧
      (∀ i, lo i ≤ hi i) ∧ ∀ i j, i ≠ t → j ≠ t → H.Adj i j →
        hi i + 1 = lo j ∨ hi j + 1 = lo i := by
  obtain ⟨B,dis,conn,edge⟩ := h
  have avoid : ∃ t, ∀ i, i≠t → x ∉ B i := by
    by_cases q : ∃ t, x ∈ B t
    · obtain ⟨t,mt⟩ := q
      exact ⟨t,fun _ ne w => Set.disjoint_left.mp (dis ne) w mt⟩
    push Not at q
    exact ⟨Classical.arbitrary _,fun i _ => q i⟩
  obtain ⟨t,out⟩ := avoid
  have ne (i) : (B i).Nonempty := by
    obtain ⟨w⟩ := (conn i).nonempty
    exact ⟨w.val,w.property⟩
  choose l ml small using fun i => Set.exists_min_image (B i) r (Set.toFinite _) (ne i)
  choose u mu large using fun i => Set.exists_max_image (B i) r (Set.toFinite _) (ne i)
  have sep (f : V → Fin n) (hf : ∀ i, f i ∈ B i) : Function.Injective (fun i => r (f i)) := by
    intro i j eq
    by_contra a
    exact Set.disjoint_left.mp (dis a) (hf i) (inj eq ▸ hf j)
  refine ⟨t,fun i => r (l i),fun i => r (u i),sep l ml,sep u mu,fun i => small _ _ (mu i),?_⟩
  intro i j it jt adj
  dsimp only
  obtain ⟨a,ma,b,mb,e⟩ := edge i j adj
  have aa : a ≠ x := fun d => out _ it (d ▸ ma)
  have bb : b ≠ x := fun d => out _ jt (d ▸ mb)
  rcases (e.2.resolve_left aa).resolve_left bb with q|q
  · obtain ⟨m,n⟩ := fanApart inj (out _ it) (out _ jt) (conn i) (conn j) (dis adj.ne) ma mb q
    exact Or.inl (by rw [le_antisymm (m _ (mu i)) (large _ _ ma),
      le_antisymm (small _ _ mb) (n _ (ml j)),q])
  obtain ⟨m,n⟩ := fanApart inj (out _ jt) (out _ it) (conn j) (conn i) (dis adj.ne.symm) mb ma q
  exact Or.inr (by rw [le_antisymm (m _ (mu j)) (large _ _ mb),
    le_antisymm (small _ _ ma) (n _ (ml i)),q])


theorem fanOuter {r : Fin n → ℕ} (x : Fin n) (inj : Function.Injective r) :
    outer (fanBy x r) := by
  constructor
  · intro h
    obtain ⟨t,L,U,l,u,b,e⟩ := fanIntervals inj h
    obtain ⟨i,j,k,hi,hj,hk,ij,jk,ki⟩ :=
      (show ∀ t : Fin 4, ∃ i j k, i≠t ∧ j≠t ∧ k≠t ∧ i≠j ∧ j≠k ∧ k≠i by decide) t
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
  obtain ⟨t,L,U,l,u,b,e⟩ := fanIntervals inj h
  let a := fun i : Fin 2 => Sum.inl (β:=Fin 3) i
  let z := fun j : Fin 3 => Sum.inr (α:=Fin 2) j
  have cross (i : Fin 2) (j : Fin 3) (p : a i ≠ t) (q : z j ≠ t) :=
    e (a i) (z j) p q (by simp [a,z,completeBipartiteGraph_adj])
  rcases t with t|t
  · obtain ⟨i,p⟩ := (show ∀ t : Fin 2, ∃ i, i≠t by decide) t
    have w : a i ≠ Sum.inl t := by simpa [a] using p
    have c (j) := cross i j w (by simp [z])
    have := c 0
    have := c 1
    have := c 2
    have := l.ne (show z 0 ≠ z 1 by decide)
    have := l.ne (show z 1 ≠ z 2 by decide)
    have := l.ne (show z 2 ≠ z 0 by decide)
    have := u.ne (show z 0 ≠ z 1 by decide)
    have := u.ne (show z 1 ≠ z 2 by decide)
    have := u.ne (show z 2 ≠ z 0 by decide)
    omega
  obtain ⟨j,k,p,q,d⟩ := (show ∀ t : Fin 3, ∃ j k, j≠t ∧ k≠t ∧ j≠k by decide) t
  have c (i) := cross i j (by simp [a]) (by simpa [z] using p)
  have f (i) := cross i k (by simp [a]) (by simpa [z] using q)
  have := c 0
  have := c 1
  have := f 0
  have := f 1
  have := b (a 0)
  have := b (a 1)
  have := b (z j)
  have := b (z k)
  have := l.ne (show a 0 ≠ a 1 by decide)
  have := u.ne (show a 0 ≠ a 1 by decide)
  have := l.ne (show z j ≠ z k by simpa [z] using d)
  have := u.ne (show z j ≠ z k by simpa [z] using d)
  omega


-- A non-neighbour of x has small total neighbour weight.
theorem fanSmallRows (hn : 25000000 ≤ n) (l : Real.sqrt ((n:ℝ)-1) < radius G)
    (m : bestIn outer G) (p : FanPeak G v x)
    (hi : i ∈ univ \ insert x (links G x)) : act G v i < 1/2 := by
  let B := univ \ insert x (links G x)
  let A := links G i ∩ links G x
  have n9 : 9 ≤ n := by omega
  have sm := (fanEntries n9 l m p).2
  have b : ∑ j ∈ B, v j < 2300/Real.sqrt n := fanRest n9 l m p
  have s : 5000 ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num; exact hn)
  have r : 0 < Real.sqrt n := by linarith
  have nx := (mem_sdiff.mp hi).2
  have ne : i ≠ x := fun eq => nx (mem_insert.mpr (Or.inl eq))
  have a : ∑ j ∈ A, v j ≤ 2 * (23/Real.sqrt n) := by
    calc
      _ ≤ ∑ _ ∈ A, 23/Real.sqrt n := sum_le_sum fun j hj =>
        (sm j (linkedIff.mp (mem_inter.mp hj).2).ne.symm).le
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast fanCommon m.1 ne) (by positivity)
  have d : Disjoint B A := disjoint_left.mpr fun _ bj aj =>
    (mem_sdiff.mp bj).2 (mem_insert_of_mem (mem_inter.mp aj).2)
  have sub : links G i ⊆ B ∪ A := by
    intro j hj
    by_cases aj : j ∈ links G x
    · exact mem_union_right _ (mem_inter.mpr ⟨hj,aj⟩)
    have jx : j ≠ x := by
      rintro rfl
      exact nx (mem_insert_of_mem (linkedIff.mpr (linkedIff.mp hj).symm))
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,by simp [jx,aj]⟩)
  apply (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => p.nonneg j)).trans_lt
  rw [sum_union d]
  apply (add_lt_add_of_lt_of_le b a).trans
  field_simp
  linarith

-- The four blocks of the adjacency quadratic form.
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

theorem fanBlockSplit (G : Graph n) (v : Vec n) (S T : Finset (Fin n)) :
    fanBlock G v (univ \ S) T + fanBlock G v S T = fanBlock G v univ T :=
  sum_sdiff (subset_univ S)

theorem fanBlockNonneg (p : ∀ i, 0 ≤ v i) (G : Graph n) (S T : Finset (Fin n)) :
    0 ≤ fanBlock G v S T :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split
    · exact mul_nonneg (p i) (p j)
    · exact le_rfl

theorem fanBlockBound (p : ∀ i, 0 ≤ v i) (G : Graph n) (S : Finset (Fin n)) :
    fanBlock G v S S + (∑ i ∈ univ \ S, v i * act G v i) ≤ formA G v ∧
    formA G v ≤ fanBlock G v S S + 2 * (∑ i ∈ univ \ S, v i * act G v i) := by
  have a := fanBlockSplit G v S univ
  have b := fanBlockSplit G v S S
  have c := fanBlockSplit G v S (univ \ S)
  rw [fanBlockSwap G v univ S] at b
  rw [fanBlockSwap G v univ (univ \ S),fanBlockSwap G v S (univ \ S)] at c
  unfold formA
  rw [←fanBlockRows,←fanBlockRows]
  constructor <;> linarith [fanBlockNonneg p G (univ \ S) S,
    fanBlockNonneg p G (univ \ S) (univ \ S)]

theorem fanDominates (p : FanPeak G v x) {F : Graph n}
    (cover : ∀ i ∈ insert x (links G x), ∀ j ∈ insert x (links G x),
      G.Adj i j → F.Adj i j)
    (hub : ∀ i, i ≠ x → F.Adj i x)
    (sm : ∀ i ∈ univ \ insert x (links G x), act G v i < 1/2) :
    formA G v ≤ formA F v := by
  let S := insert x (links G x)
  refine (fanBlockBound p.nonneg G S).2.trans (le_trans ?_ (fanBlockBound p.nonneg F S).1)
  apply add_le_add
  · unfold fanBlock
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    by_cases e : G.Adj i j
    · rw [ite_eq_left e,ite_eq_left (cover _ hi _ hj e)]
    rw [ite_eq_right e]
    split
    · exact mul_nonneg (p.nonneg i) (p.nonneg j)
    · exact le_rfl
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have ne : i ≠ x := fun eq => (mem_sdiff.mp hi).2 (mem_insert.mpr (Or.inl eq))
  have u : 1 ≤ act F v i := by
    rw [←p.peak]
    exact single_le_sum (f:=v) (fun j _ => p.nonneg j) (linkedIff.mpr (hub _ ne))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [sm i hi]) (p.nonneg i)


-- Equality in the Rayleigh bound gives the same eigenvector equation on F.
-- Its hub forces all coordinates positive, even if G was not known connected.
theorem fanExact (m : bestIn outer G) (p : FanPeak G v x) {F : Graph n}
    (outerF : outer F) (hub : ∀ i, i ≠ x → F.Adj i x)
    (cover : ∀ i ∈ insert x (links G x), ∀ j ∈ insert x (links G x),
      G.Adj i j → F.Adj i j)
    (sm : ∀ i ∈ univ \ insert x (links G x), act G v i < 1/2) : G = F := by
  have box : v ∈ unitBox n := ⟨fun i => ⟨p.nonneg i,p.le i⟩,x,p.peak⟩
  have pos := massPositive box
  have ge := fanDominates p cover hub sm
  have e := eigenForm G v p.eqn
  have same : radius G = radius F :=
    le_antisymm (le_of_mul_le_mul_right (e.ge.trans (ge.trans (testVector F v))) pos)
      (m.2 F outerF)
  have maxF : rq F v = radius F := by
    rw [rq,div_eq_iff pos.ne']
    rw [same] at e
    exact le_antisymm (testVector F v) (e.ge.trans ge)
  have eq (i) : act G v i = act F v i := by
    rw [p.eqn,same,perronEquation box maxF]
  have large (i) (ne : i ≠ x) : 1 ≤ act F v i := by
    rw [←p.peak]
    exact single_le_sum (f:=v) (fun j _ => p.nonneg j) (linkedIff.mpr (hub _ ne))
  have pv (i) : 0 < v i := by
    by_cases ne : i=x
    · rw [ne,p.peak]; norm_num
    have t := large i ne
    rw [perronEquation box maxF] at t
    exact pos_of_mul_pos_right (zero_lt_one.trans_le t)
      (radiusNonneg F (show 0 < n by have := i.isLt; omega))
  have full (i) : i ∈ insert x (links G x) := by
    by_contra h
    have ne : i ≠ x := fun z => h (mem_insert.mpr (Or.inl z))
    have u := sm i (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    rw [eq] at u
    linarith [large i ne]
  have sub (i) : links G i ⊆ links F i := fun j hj =>
    linkedIff.mpr (cover i (full i) j (full j) (linkedIff.mp hj))
  apply SimpleGraph.ext
  funext i j
  apply propext
  rw [←linkedIff,←linkedIff]
  refine ⟨fun hj => sub i hj,fun hj => ?_⟩
  by_contra notin
  have t : 0 < ∑ k ∈ links F i \ links G i, v k :=
    sum_pos (fun k _ => pv k) ⟨j,mem_sdiff.mpr ⟨hj,notin⟩⟩
  have z := sum_sdiff (f:=v) (sub i)
  have a := eq i
  unfold act at a
  linarith

theorem prove_claim_7 : Audit.A8278.claim_7 := by
  filter_upwards [eventually_ge_atTop 25000000,prove_claim_3] with n hn l
  intro G m
  obtain ⟨v,box,ev⟩ := peakExists G (by omega)
  obtain ⟨x,hx⟩ := box.2
  have p : FanPeak G v x := ⟨fun i => (box.1 i).1,fun i => (box.1 i).2,hx,ev⟩
  obtain ⟨r,inj,join,cover⟩ := fanCover m.1 x
  have hub (i) (ne : i ≠ x) : (fanBy x r).Adj i x := ⟨ne,Or.inr (Or.inl rfl)⟩
  have eq := fanExact m p (fanOuter x inj) hub cover
    (fun _ hi => fanSmallRows hn (l G m) m p hi)
  rw [eq]
  exact join

end Sub.S10403
