import Mathlib
import Audit.A8278

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10390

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

theorem fanWalkBound (o : outer G) (p : Principal G v x) (i : Fin n) :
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
      (erase_subset i univ) fun z _ _ => mul_nonneg (by norm_num) (p.pos z).le)
    intro z hz
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fanCommon o (mem_erase.mp hz).1.symm) (p.pos z).le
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

theorem prove_claim_4 : Audit.A8278.claim_4 := by
  filter_upwards [eventually_ge_atTop 9,prove_claim_3] with n hn l
  intro G m v x p i
  obtain ⟨s,r,b⟩ := fanRoot (by exact_mod_cast hn : (9:ℝ) ≤ n) (l G m)
  have edges : total G ≤ 4*n := by simpa [total,deg] using fanSparse m.1 univ
  have a : radius G * (∑ z, v z) ≤ total G := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => by rw [←p.eqn]; exact actBound G p.le _
  have small : ∑ z, v z < 5 * Real.sqrt n := by
    have u := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
    have z : 0 < radius G := by linarith
    apply lt_of_mul_lt_mul_left _ z.le
    nlinarith [mul_lt_mul_of_pos_right r (by linarith : 0 < Real.sqrt n)]
  linarith [fanWalkBound m.1 p i,mul_lt_mul_of_pos_right b (p.pos i),p.le i]


theorem prove_claim_5 : Audit.A8278.claim_5 := by
  refine ⟨23,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 9,prove_claim_4] with n hn d
  intro G m v x p
  have dx := d G m v x p x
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
  linarith [d G m v x p i]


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

theorem prove_claim_6 : Audit.A8278.claim_6 := by
  obtain ⟨C,cp,h⟩ := prove_claim_5
  refine ⟨100*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 9,prove_claim_3,h] with n hn l d
  intro G m v x p
  have ⟨dx,small⟩ := d G m v x p
  obtain ⟨s,r,_⟩ := fanRoot (by exact_mod_cast hn : (9:ℝ) ≤ n) (l G m)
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
  rw [lt_div_iff₀ t]
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ radius G)
  rw [←mul_assoc]
  nlinarith [mul_lt_mul_of_pos_right upper t,mul_lt_mul_of_pos_right r cp,mul_pos cp t]

end Sub.S10390
