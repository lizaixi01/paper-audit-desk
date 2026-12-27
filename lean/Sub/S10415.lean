import Mathlib
import Audit.A8428

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10415

open Audit.A8428 Finset Filter SimpleGraph
open scoped Classical Topology

variable {n r h C a : ℕ} {F : Graph h} {G : Graph n} {f : Division n r}
  {x : Vec (Fin n)} {eps theta : ℝ}

theorem byGroups (f : Division n r) (v : Vec (Fin n)) :
    ∑ i, ∑ j ∈ groupAt f i, v j = ∑ j, v j := by
  simp only [groupAt,sum_filter]
  rw [sum_comm]
  simp

theorem across (f : Division n r) (hr : 2 ≤ r) (v : Vec (Fin n)) :
    energy (adjM (skeleton f)) v ≤ (1-1/(r:ℝ))*(∑ j, v j)^2 := by
  let b := fun i => ∑ j ∈ groupAt f i, v j
  let t := ∑ j, v j
  have h (i) : act (adjM (skeleton f)) v i = t - b (f i) := by
    unfold t b act groupAt
    rw [sum_filter,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases eq : f i = f j
    · simp [adjM,skeleton,eq]
    simp [adjM,skeleton,eq,Ne.symm eq]
  have eq : energy (adjM (skeleton f)) v = t^2 - ∑ i, b i^2 := by
    unfold energy
    simp_rw [h,mul_sub]
    rw [sum_sub_distrib,←sum_mul,←byGroups f (fun i => v i*b (f i))]
    congr 1
    · exact (sq t).symm
    exact sum_congr rfl fun i _ => by
      rw [sq,show b i*b i=(∑ j ∈ groupAt f i,v j*b i) by rw [←sum_mul]]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  have s := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) b
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at s
  have z : ∑ i, b i = t := byGroups f v
  rw [z] at s
  have p : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [eq]
  change _ ≤ (1-1/(r:ℝ))*t^2
  field_simp
  linarith

theorem shellBound (f : Division n r) (hr : 2 ≤ r) :
    2*(edges (skeleton f):ℝ) ≤ (1-1/(r:ℝ))*n^2 := by
  simpa [energy,act,degRow,handshake] using across f hr (fun _ => 1)




structure Peak (G : Graph n) (x : Vec (Fin n)) : Prop where
  pos : ∀ i, 0 < x i
  le : ∀ i, x i ≤ 1
  peak : ∃ i, x i=1
  eqn : eigen (adjM G) (rad G) x

theorem getPeak (c : G.Connected) : ∃ x, Peak G x := by
  have : Nonempty (Fin n) := c.nonempty
  obtain ⟨x,u,g,_⟩ := boxSet (graphNN G)
  obtain ⟨z,hz⟩ := u.2
  obtain ⟨e,p⟩ := perronStrict (graphNN G) (graphIrred c) (fun j => (u.1 j).1)
    ⟨z,by rw [hz]; exact one_pos⟩ g
  exact ⟨x,p,fun i => (u.1 i).2,⟨z,hz⟩,e⟩

theorem totalAdj (G : Graph n) : (∑ i, ∑ j, adjM G i j) = 2*edges G := by
  simp_rw [degRow]
  exact handshake G

theorem eigenEnergy (p : Peak G x) : energy (adjM G) x = rad G * mass x := by
  unfold energy mass
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [p.eqn]; ring

theorem weightedBound (hr : 2 ≤ r) (p : Peak G x) (f : Division n r) :
    2*n*mass x*(rad G*mass x) ≤
      (n:ℝ)^2*((1-1/(r:ℝ))*mass x^2) + mass x^2*(2*crossing G f)
      + 2*n*mass x*(2*edges G-2*crossing G f) := by
  let K := skeleton f
  let B := G ⊓ K
  let v (i) := x i^2
  have sub : energy (adjM K) v ≤ (1-1/(r:ℝ))*mass x^2 := across f hr v
  refine le_trans ?_ (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left sub (sq_nonneg (n:ℝ))) _) _)
  change _ ≤ _ + mass x ^ 2 * (2*edges B) + 2*n*mass x*(2*edges G-2*edges B)
  rw [←eigenEnergy p,←totalAdj B,←totalAdj G]
  unfold energy act
  rw [←sum_sub_distrib,mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have nn : 0 ≤ mass x := sum_nonneg fun _ _ => sq_nonneg _
  have b : x i*x j ≤ 1 := (mul_le_of_le_one_right (p.pos _).le (p.le _)).trans (p.le _)
  by_cases g : G.Adj i j <;> by_cases k : K.Adj i j <;>
    simp [B,v,adjM,g,k] <;>
    first | linarith only [sq_nonneg ((n:ℝ)*x i*x j - mass x)] |
      linarith only [mul_le_of_le_one_right (show 0 ≤ 2*(n:ℝ)*mass x by positivity) b] |
      positivity

theorem massBound (p : Peak G x) (hn : 0 < n) (k : (n:ℝ)/4 ≤ rad G) :
    (n:ℝ) ≤ 16*mass x := by
  obtain ⟨z,hz⟩ := p.peak
  have b : (n:ℝ)/4 ≤ ∑ i, x i := by
    apply k.trans
    rw [←mul_one (rad G),←hz,←p.eqn]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (p.pos _).le
      (by unfold adjM; split <;> norm_num)
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) x
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  unfold mass
  linarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n/4) b 2]

theorem sizesMono {H : Graph n} (s : H ≤ G) : edges H ≤ edges G :=
  card_le_card (edgeFinset_mono s)

theorem cutBound (hr : 2 ≤ r) (hn : 4+r ≤ n) (big : 1 ≤ eps*n)
    (b : added F r n a) (m : maxRad F G) (p : Peak G x) (q : nearEq G f eps) :
    2*(edges (skeleton f):ℝ) - 2*crossing G f ≤ 66*eps*n^2 := by
  have k := q.2.1
  have e : crossing G f ≤ edges G := sizesMono inf_le_left
  rw [Nat.cast_sub e] at k
  have nr : (4:ℝ)+r ≤ n := by exact_mod_cast hn
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have np : (0:ℝ) < n := by linarith
  have low : (1-1/(r:ℝ))*n - 1 ≤ rad G := by
    apply le_trans _ (lowerBound hr (by omega) b m)
    have u : (r:ℝ)/(4*n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith [show 0 ≤ 2*(a:ℝ)/n by positivity]
  have v : (n:ℝ)/4 ≤ rad G := by
    have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) rr
    linarith [mul_le_mul_of_nonneg_right t np.le]
  have ma := massBound p (by omega) v
  have pm : 0 < mass x := by linarith
  have ep : 0 < eps := pos_of_mul_pos_left (by linarith : 0 < eps*n) np.le
  have w := weightedBound hr p f
  apply le_of_mul_le_mul_left _ (by positivity : 0 < mass x^2)
  linarith only [w,
    mul_le_mul_of_nonneg_left (shellBound f hr) (sq_nonneg (mass x)),
    mul_le_mul_of_nonneg_left k (show 0 ≤ 4*n*mass x by positivity),
    mul_le_mul_of_nonneg_left low (show 0 ≤ 2*n*mass x^2 by positivity),
    mul_le_mul_of_nonneg_left big (show 0 ≤ 2*n*mass x^2 by positivity),
    mul_le_mul_of_nonneg_left ma (show 0 ≤ 4*eps*n^2*mass x by positivity)]


noncomputable def loss (G : Graph n) (f : Division n r) (z : Fin n) :=
  (skeleton f).neighborFinset z \ G.neighborFinset z
noncomputable def hits (G : Graph n) (f : Division n r) (z : Fin n) (i : Fin r) :=
  G.neighborFinset z ∩ groupAt f i

variable {z y : Fin n} {i : Fin r} {t : ℝ}

theorem inGroup : z ∈ groupAt f i ↔ f z=i := by simp [groupAt]
theorem inLoss : y ∈ loss G f z ↔ f z ≠ f y ∧ ¬G.Adj z y := by simp only [loss,Finset.mem_sdiff,mem_neighborFinset]; rfl
theorem inHits : y ∈ hits G f z i ↔ G.Adj z y ∧ f y=i := by simp [hits,inGroup]

theorem lossEq (G : Graph n) (f : Division n r) (z) :
    ((loss G f z).card:ℝ) = (skeleton f).degree z - ((G ⊓ skeleton f).degree z:ℝ) := by
  let K := skeleton f
  have a := card_sdiff_add_card_inter (K.neighborFinset z) (G.neighborFinset z)
  have eq : K.neighborFinset z ∩ G.neighborFinset z = (G ⊓ K).neighborFinset z :=
    by ext; simp [and_comm]
  rw [eq,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at a
  rw [eq_sub_iff_add_eq]
  exact_mod_cast a

theorem crossHits (G : Graph n) (f : Division n r) (z) :
    (G ⊓ skeleton f).degree z + (hits G f z (f z)).card = G.degree z := by
  have eq : (G ⊓ skeleton f).neighborFinset z =
      G.neighborFinset z \ groupAt f (f z) := by ext; simp only [mem_neighborFinset,inf_adj,Finset.mem_sdiff,inGroup]; simp [skeleton,ne_comm]
  have a := card_sdiff_add_card_inter (G.neighborFinset z) (groupAt f (f z))
  rw [←eq,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at a
  exact a

theorem degreeDeficit (G : Graph n) (f : Division n r) (z) :
    (loss G f z).card + G.degree z + (groupAt f (f z)).card =
      n + (hits G f z (f z)).card := by
  have eq : (skeleton f).neighborFinset z = univ \ groupAt f (f z) :=
    by ext; simp only [mem_neighborFinset,Finset.mem_sdiff,inGroup]; simp [skeleton,ne_comm]
  have a : (loss G f z).card + (G ⊓ skeleton f).degree z = (skeleton f).degree z := by
    exact_mod_cast (eq_sub_iff_add_eq.mp (lossEq G f z))
  have b := card_sdiff_add_card_eq_card (subset_univ (groupAt f (f z)))
  rw [←eq,card_neighborFinset_eq_degree,card_univ,Fintype.card_fin] at b
  have := crossHits G f z
  omega

noncomputable def badSet (G : Graph n) (f : Division n r) (t : ℝ) :=
  univ.filter (fun z => t*n < ((loss G f z).card:ℝ))

theorem badBound (hr : 2 ≤ r) (hn : 4+r ≤ n) (big : 1 ≤ eps*n)
    (b : added F r n a) (m : maxRad F G) (p : Peak G x) (q : nearEq G f eps)
    (ep : 0 < eps) :
    ((badSet G f (Real.sqrt eps)).card:ℝ) ≤ 66*Real.sqrt eps*n := by
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let B := badSet G f (Real.sqrt eps)
  have e : (∑ z, ((loss G f z).card:ℝ)) ≤ 66*eps*n^2 := by
    simp only [lossEq,sum_sub_distrib,handshake]
    have u : (∑ i, ((G ⊓ skeleton f).degree i:ℝ)) = 2*crossing G f := by
      convert handshake (G ⊓ skeleton f) using 1
      congr 2
      funext i
      congr 2
      exact Subsingleton.elim _ _
      rfl
    rw [u]
    exact cutBound hr hn big b m p q
  have s : (∑ _z ∈ B, Real.sqrt eps*n) ≤ ∑ z, ((loss G f z).card:ℝ) :=
    (sum_le_sum (fun z hz => (mem_filter.mp hz).2.le)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => Nat.cast_nonneg _)
  rw [sum_const,nsmul_eq_mul] at s
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt eps*n)
  change (B.card:ℝ)*(Real.sqrt eps*n) ≤ _
  linarith only [s,e,congrArg (fun u => u*(n:ℝ)^2) (Real.sq_sqrt ep.le)]


theorem rowEnergy {H : Graph n} (z : Fin n) (x : Vec (Fin n))
    (off : ∀ i j, i≠z → j≠z → (G.Adj i j ↔ H.Adj i j)) :
    energy (adjM G) x - energy (adjM H) x =
      2*x z*(act (adjM G) x z - act (adjM H) x z) := by
  let D (i) := adjM G z i - adjM H z i
  have sub (i) : x i * act (adjM G) x i - x i * act (adjM H) x i =
      (if i=z then x z*(act (adjM G) x z - act (adjM H) x z) else 0)
        + x z*(D i*x i) := by
    by_cases ne : i=z
    · subst i; simp [D,adjM,mul_sub]
    rw [ite_eq_right ne,zero_add,←mul_sub,act,act,←sum_sub_distrib,sum_eq_single z]
    · rw [graphSym G i,graphSym H i]
      unfold D; ring
    · intro j _ h
      simp [adjM,off i j ne h]
    · simp
  have row : ∑ i, D i*x i = act (adjM G) x z - act (adjM H) x z :=
    by simp [D,sub_mul,sum_sub_distrib,act]
  rw [energy,energy,←sum_sub_distrib]
  simp_rw [sub]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ z),←mul_sum,row]
  ring

theorem cutRow (G : Graph n) (f : Division n r) (z) :
    act (adjM (G ⊓ skeleton f)) (fun _ => 1) z =
    (G.degree z:ℝ)-(hits G f z (f z)).card := by
  rw [act]
  simp only [mul_one]
  have e : ∑ j, adjM (G ⊓ skeleton f) z j = ((G ⊓ skeleton f).degree z:ℝ) := by
    convert degRow (G ⊓ skeleton f) z using 1
    congr 2
    exact Subsingleton.elim _ _
  rw [e,eq_sub_iff_add_eq]
  exact_mod_cast crossHits G f z

theorem hitMin (k : bestCut G f) (z : Fin n) (i : Fin r) :
    (hits G f z (f z)).card ≤ (hits G f z i).card := by
  by_cases m : (hits G f z (f z)).Nonempty
  · obtain ⟨y,my⟩ := m
    obtain ⟨zy,fy⟩ := inHits.mp my
    let g := Function.update f z i
    have keep (u) (ne : u≠z) : g u=f u := Function.update_of_ne ne ..
    have gz : g z=i := Function.update_self ..
    have surj : Function.Surjective g := by
      intro j
      obtain ⟨u,rfl⟩ := k.1 j
      by_cases e : u=z
      · subst u; exact ⟨y,(keep _ zy.ne.symm).trans fy⟩
      exact ⟨u,keep _ e⟩
    have changeRow : hits G g z (g z) = hits G f z i := by
      ext u
      by_cases uz : u=z
      · subst u; simp [inHits]
      simp [inHits,keep _ uz,gz]
    have t := rowEnergy (G:=G ⊓ skeleton g) (H:=G ⊓ skeleton f) z (fun _ => 1)
      (by intro a b aa bb; simp [skeleton,keep _ aa,keep _ bb])
    have eq (u : Division n r) : energy (adjM (G ⊓ skeleton u)) (fun _ => 1) =
        2*(crossing G u:ℝ) := by
      simpa only [energy,act,one_mul,mul_one,crossing] using totalAdj (G ⊓ skeleton u)
    rw [eq,eq,cutRow,cutRow,changeRow] at t
    have b : (crossing G g:ℝ) ≤ crossing G f := by exact_mod_cast k.2 g surj
    exact_mod_cast (show ((hits G f z (f z)).card:ℝ) ≤ (hits G f z i).card by linarith)
  simp [not_nonempty_iff_eq_empty.mp m]


-- Avoid the already assigned vertices, the exceptional set, and all missing
-- cross-edges of the regular vertices already used.
def reserve (h : ℕ) (u : ℝ) := (h:ℝ) + (66+h)*u

theorem pickFresh (A S : Finset (Fin n)) (hs : S.card ≤ h)
    (ht : 0 ≤ t*n)
    (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n)
    (ha : reserve h (t*n) < A.card) :
    ∃ z ∈ A, z ∉ S ∧ z ∉ badSet G f t ∧
      ∀ y ∈ S, y ∉ badSet G f t → f y ≠ f z → G.Adj y z := by
  let D := badSet G f t
  let U := (S \ D).biUnion (loss G f)
  have le : (U.card:ℝ) ≤ h*(t*n) := by
    calc
      _ ≤ ∑ i ∈ S \ D, ((loss G f i).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ S \ D, t*n := by
        refine sum_le_sum fun i hi => le_of_not_gt (fun gt => ?_)
        exact (Finset.mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,gt⟩)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast
          (card_le_card (show S \ D ⊆ S from sdiff_subset)).trans hs) ht
  have c : (S ∪ D ∪ U).card < A.card := by
    have b : ((S ∪ D ∪ U).card:ℝ) ≤ S.card+D.card+(U.card:ℝ) := by
      exact_mod_cast ((card_union_le (S ∪ D) U).trans (Nat.add_le_add_right (card_union_le S D) _))
    unfold reserve at ha
    have g : (S.card:ℝ) ≤ h := by exact_mod_cast hs
    change (D.card:ℝ) ≤ _ at hb
    exact_mod_cast (show ((S ∪ D ∪ U).card:ℝ) < A.card by linarith)
  obtain ⟨z,m,nz⟩ := exists_mem_notMem_of_card_lt_card c
  refine ⟨z,m,fun u => nz (mem_union_left _ (mem_union_left _ u)),
    fun u => nz (mem_union_left _ (mem_union_right _ u)),?_⟩
  intro y my d e
  by_contra no
  exact nz (mem_union_right _ (mem_biUnion.mpr
    ⟨y,Finset.mem_sdiff.mpr ⟨my,d⟩,inLoss.mpr ⟨e,no⟩⟩))

theorem growCopy (f : Division n r) (ht : 0 ≤ t*n)
    (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n)
    (M : Finset (Fin h)) (g : Fin h → Fin n) (A : Fin h → Finset (Fin n))
    (size : ∀ i ∉ M, reserve h (t*n) < (A i).card)
    (initial : ∀ i ∈ M, ∀ j ∈ M,
      (g i=g j → i=j) ∧ (F.Adj i j → G.Adj (g i) (g j)))
    (fixed : ∀ i ∈ M, ∀ j ∉ M, F.Adj i j → ∀ z ∈ A j,
      G.Adj (g i) z ∨ (g i ∉ badSet G f t ∧ f (g i) ≠ f z))
    (cross : ∀ i ∉ M, ∀ j ∉ M, F.Adj i j → ∀ u ∈ A i, ∀ z ∈ A j, f u ≠ f z) :
    F.IsContained G := by
  let fit (u : Fin h → Fin n) (S : Finset (Fin h)) :=
    (∀ i ∈ M, u i=g i) ∧ (∀ i ∈ S, i ∉ M → u i ∈ A i ∧ u i ∉ badSet G f t) ∧
      ∀ i ∈ S, ∀ j ∈ S, (u i=u j → i=j) ∧ (F.Adj i j → G.Adj (u i) (u j))
  have step (T : Finset (Fin h)) : ∃ u, fit u (M ∪ T) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [union_empty]
      exact ⟨g,fun _ _ => rfl,fun _ h n => (n h).elim,initial⟩
    | @insert i T ni ih =>
      obtain ⟨u,old,new,pair⟩ := ih
      by_cases mi : i ∈ M
      · rw [union_insert,insert_eq_of_mem (mem_union_left _ mi)]
        exact ⟨u,old,new,pair⟩
      let S := M ∪ T
      have no : i ∉ S := by simp [S,mi,ni]
      have cs : (S.image u).card ≤ h := card_image_le.trans (by simpa using card_le_univ S)
      obtain ⟨z,mz,uz,dz,good⟩ := pickFresh (A i) _ cs ht hb (size i mi)
      let v := Function.update u i z
      have atI : v i = z := Function.update_self ..
      have keep (j) (mj : j ∈ S) : v j=u j :=
        Function.update_of_ne (show j ≠ i from fun e => no (e ▸ mj)) ..
      have one (j) (mj : j ∈ S) : z ≠ u j := fun e => uz (mem_image.mpr ⟨j,mj,e.symm⟩)
      have adj (j) (mj : j ∈ S) (a : F.Adj j i) : G.Adj (u j) z := by
        by_cases m : j ∈ M
        · rw [old j m]
          rcases fixed j m i mi a z mz with e|⟨d,k⟩
          · exact e
          exact good _ (mem_image.mpr ⟨j,mj,old _ m⟩) d k
        have e := new _ mj m
        exact good _ (mem_image.mpr ⟨j,mj,rfl⟩) e.2 (cross j m i mi a _ e.1 z mz)
      rw [union_insert]
      refine ⟨v,fun j m => (keep j (mem_union_left _ m)).trans (old j m),?_,?_⟩
      · intro j hj jm
        rcases mem_insert.mp hj with e|s
        · subst j; rw [atI]; exact ⟨mz,dz⟩
        rw [keep _ s]; exact new _ s jm
      intro j hj k hk
      rcases mem_insert.mp hj with e|sj <;> rcases mem_insert.mp hk with q|sk
      · subst j; subst k; simp
      · subst j; rw [atI,keep _ sk]
        exact ⟨fun q => (one _ sk q).elim,fun a => (adj k sk a.symm).symm⟩
      · subst k; rw [atI,keep _ sj]
        exact ⟨fun q => (one _ sj q.symm).elim,adj j sj⟩
      rw [keep _ sj,keep _ sk]
      exact pair _ sj _ sk
  obtain ⟨u,_,_,all⟩ := step univ
  rw [union_eq_right.mpr (subset_univ M)] at all
  exact ⟨⟨⟨u,fun {i j} a => (all i (mem_univ _) j (mem_univ _)).2 a⟩,
    fun i j eq => (all i (mem_univ _) j (mem_univ _)).1 eq⟩⟩


theorem addedCap (b : added F r n a) {H : Graph n} (free : F.Free H)
    (sub : turanGraph n r ≤ H) : (H.edgeFinset \ (turanGraph n r).edgeFinset).card ≤ a := by
  obtain ⟨Q,k⟩ := b.1
  obtain ⟨T,z,_,e⟩ := b.2 Q k
  rw [edgeTuran z] at e
  have le := k.2 H free
  rw [e,edgeCount] at le
  rw [card_sdiff_of_subset (edgeFinset_mono sub)]
  exact Nat.sub_le_iff_le_add'.mpr le

def starTest (r : ℕ) (z : Fin n) : Graph n where
  Adj i j := (turanGraph n r).Adj i j ∨ i≠j ∧ (i=z ∨ j=z)
  symm := by
    constructor
    rintro i j (a|⟨ne,b⟩)
    · exact Or.inl a.symm
    exact Or.inr ⟨ne.symm,b.symm⟩
  loopless := by constructor; simp

theorem starForces (hr : 2 ≤ r) (hn : (a+1)*r < n) (b : added F r n a) :
    ∃ M : Finset (Fin h), M.card ≤ 1 ∧ ∃ col : Fin h → Fin r,
      ∀ i ∉ M, ∀ j ∉ M, F.Adj i j → col i ≠ col j := by
  let z : Fin n := ⟨0,by omega⟩
  let H := starTest r z
  have rp : 0 < r := by omega
  have contains : F.IsContained H := by
    by_contra free
    have hcap := addedCap b (H:=H) free (fun _ _ q => Or.inl q)
    let y : Fin (a+1) → Fin n := fun i => ⟨(i.val+1)*r,lt_of_le_of_lt
      (Nat.mul_le_mul_right r i.isLt) hn⟩
    have pos (i) : z ≠ y i := by
      intro e
      have k : 0 = (i.val+1)*r := congrArg Fin.val e
      exact (Nat.mul_pos (Nat.succ_pos i.val) rp).ne k
    have g : (univ : Finset (Fin (a+1))).card ≤
        (H.edgeFinset \ (turanGraph n r).edgeFinset).card := by
      refine card_le_card_of_injOn (fun i => s(z,y i)) ?_ ?_
      · intro i _
        apply Finset.mem_sdiff.mpr
        constructor
        · exact mem_edgeFinset.mpr ((H.mem_edgeSet).mpr
            (Or.inr ⟨pos i,Or.inl rfl⟩))
        rw [mem_edgeFinset,mem_edgeSet,turanGraph_adj]
        simp [y,z]
      intro i _ j _ eq
      have k : y i=y j := ((Sym2.eq_iff.mp eq).resolve_right
        (fun s => pos j s.1)).2
      exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right rp (congrArg Fin.val k)))
    rw [card_univ,Fintype.card_fin] at g
    omega
  obtain ⟨c⟩ := contains
  let M := univ.filter fun i => c i=z
  refine ⟨M,card_le_one.mpr ?_,fun i => ⟨(c i).val % r,Nat.mod_lt _ rp⟩,?_⟩
  · intro i mi j mj
    exact c.injective' ((mem_filter.mp mi).2.trans (mem_filter.mp mj).2.symm)
  intro i ni j nj a eq
  have k : H.Adj (c i) (c j) := c.toHom.map_rel a
  rcases k with e|⟨_,d|d⟩
  · exact (turanGraph_adj.mp e) (congrArg Fin.val eq)
  · exact ni (mem_filter.mpr ⟨mem_univ _,d⟩)
  · exact nj (mem_filter.mpr ⟨mem_univ _,d⟩)

theorem innerBound (hr : 2 ≤ r) (hn : (a+1)*r < n) (b : added F r n a)
    (free : F.Free G) (k : bestCut G f)
    (ht : 0 ≤ t*n) (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n) (z : Fin n) :
    (innerDeg G f z:ℝ) ≤ reserve h (t*n) := by
  by_contra! large
  obtain ⟨M,c,col,co⟩ := starForces hr hn b
  apply free
  refine growCopy f ht hb M (fun _ => z) (fun i => hits G f z (col i)) ?_ ?_ ?_ ?_
  · intro i _
    exact large.trans_le (by exact_mod_cast hitMin k z (col i))
  · intro i hi j hj
    have e := card_le_one.mp c i hi j hj
    exact ⟨fun _ => e,fun a => (a.ne e).elim⟩
  · intro i hi j hj _ u hu
    exact Or.inl (inHits.mp hu).1
  intro i hi j hj a u hu v hv
  rw [(inHits.mp hu).2,(inHits.mp hv).2]
  exact co _ hi _ hj a


-- Give y all permitted neighbours outside class i, avoiding the exceptional
-- vertices. Any forbidden copy could replace y inside class i in G itself.
def patchRow (G : Graph n) (y : Fin n) (S : Finset (Fin n)) : Graph n where
  Adj u v := u≠v ∧ (if u=y then v ∈ S else if v=y then u ∈ S else G.Adj u v)
  symm := by
    constructor
    rintro u v ⟨ne,h⟩
    refine ⟨ne.symm,?_⟩
    split_ifs at h ⊢ <;> first | assumption | exact SimpleGraph.Adj.symm h | grind
  loopless := by constructor; simp

theorem patchFree (free : F.Free G) (ht : 0 ≤ t*n)
    (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n)
    (size : reserve h (t*n) < (groupAt f i).card) {S : Finset (Fin n)}
    (good : ∀ u ∈ S, u ∉ badSet G f t ∧ f u≠i) (y : Fin n) :
    F.Free (patchRow G y S) := by
  rintro ⟨c⟩
  have cs : (univ.image c).card ≤ h := card_image_le.trans (by simp)
  obtain ⟨z,mz,nz,_,keep⟩ := pickFresh _ _ cs ht hb size
  have no (j) : c j ≠ z := fun e => nz (mem_image.mpr ⟨j,mem_univ _,e⟩)
  let g (j) := if c j=y then z else c j
  have inj : Function.Injective g := by
    intro j k e
    apply c.injective'
    change c j=c k
    unfold g at e
    split at e <;> split at e <;> grind
  have hit (j) (h : c j ∈ S) : G.Adj (c j) z :=
    keep _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩) (good _ h).1
      (by rw [inGroup.mp mz]; exact (good _ h).2)
  have edge (j k) (a : F.Adj j k) : G.Adj (g j) (g k) := by
    have u : (patchRow G y S).Adj (c j) (c k) := c.toHom.map_rel a
    obtain ⟨ne,w⟩ := u
    unfold g
    split_ifs at w ⊢ <;> first | exact hit _ w | exact (hit _ w).symm | assumption | grind
  exact free ⟨⟨⟨g,fun {j k} => edge j k⟩,inj⟩⟩

theorem rowMax (m : maxRad F G) (p : Peak G x) {H : Graph n}
    (free : F.Free H) (y : Fin n)
    (off : ∀ i j, i≠y → j≠y → (G.Adj i j ↔ H.Adj i j)) :
    act (adjM H) x y ≤ act (adjM G) x y := by
  have : Nonempty (Fin n) := ⟨y⟩
  have pm : 0 < mass x := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨y,mem_univ _,sq_pos_of_pos (p.pos _)⟩
  have k : energy (adjM H) x ≤ energy (adjM G) x := by
    rw [eigenEnergy p]
    exact (rayleigh (graphNN H) (graphSym H) (fun i => (p.pos i).le) pm).trans
      (mul_le_mul_of_nonneg_right (m.2 H free) pm.le)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((rowEnergy y x off) ▸ sub_nonneg.mpr k) (by linarith [p.pos y] : 0 < 2*x y))

theorem rowSum (G : Graph n) (x : Vec (Fin n)) (z : Fin n) :
    act (adjM G) x z = ∑ j ∈ G.neighborFinset z, x j := by
  rw [show G.neighborFinset z = univ.filter (G.Adj z) by ext; simp]
  simp [act,adjM,sum_filter,ite_mul]

theorem useRow (m : maxRad F G) (p : Peak G x) (ht : 0 ≤ t*n)
    (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n)
    (size : reserve h (t*n) < (groupAt f i).card) {S : Finset (Fin n)}
    (good : ∀ u ∈ S, u ∉ badSet G f t ∧ f u≠i) (out : y ∉ S) :
    ∑ j ∈ S, x j ≤ act (adjM G) x y := by
  let H := patchRow G y S
  have k := rowMax m p (patchFree m.1 ht hb size good y) y (by
    intro a b na nb
    change G.Adj a b ↔ _ ∧ _
    simp only [ite_eq_right na,ite_eq_right nb]
    exact ⟨fun a => ⟨a.ne,a⟩,And.right⟩)
  have e : H.neighborFinset y = S := by
    ext j
    rw [mem_neighborFinset]
    simp only [H,patchRow,ite_true]
    exact ⟨And.right,fun h => ⟨fun eq => out (eq.symm ▸ h),h⟩⟩
  rw [rowSum,e] at k
  exact k


theorem rowDegree (p : Peak G x) (z : Fin n) : act (adjM G) x z ≤ G.degree z := by
  rw [rowSum]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun j _ => p.le j) ?_
  simp

theorem degreeLower (m : maxRad F G) (p : Peak G x) (ht : 0 ≤ t*n)
    (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n)
    (size : ∀ i, reserve h (t*n) < (groupAt f i).card)
    (localB : ∀ z, (innerDeg G f z:ℝ) ≤ reserve h (t*n)) (y : Fin n) :
    rad G ≤ (G.degree y:ℝ) + reserve h (t*n) + 66*t*n + 1 := by
  obtain ⟨z,hz⟩ := p.peak
  let U := hits G f z (f z) ∪ badSet G f t ∪ {y}
  let S := G.neighborFinset z \ U
  have good : ∀ u ∈ S, u ∉ badSet G f t ∧ f u≠f z := by
    intro u hu
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hu
    exact ⟨fun e => b (mem_union_left _ (mem_union_right _ e)),fun e =>
      b (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨a,inGroup.mpr e⟩)))⟩
  have out : y ∉ S := fun e => (Finset.mem_sdiff.mp e).2
    (mem_union_right _ (mem_singleton_self _))
  have k := (useRow m p ht hb (size _) good out).trans (rowDegree p y)
  have cap : (U.card:ℝ) ≤ reserve h (t*n) + 66*t*n + 1 := by
    have u : U.card ≤ (hits G f z (f z)).card + (badSet G f t).card + 1 := by
      have e := card_union_le (hits G f z (f z) ∪ badSet G f t) ({y} : Finset (Fin n))
      rw [card_singleton] at e
      exact e.trans (Nat.add_le_add_right (card_union_le _ _) _)
    refine (show (U.card:ℝ) ≤ (hits G f z (f z)).card + ((badSet G f t).card:ℝ) + 1 from
      by exact_mod_cast u).trans ?_
    exact add_le_add_left (add_le_add (localB z) hb) _
  have cover : G.neighborFinset z ⊆ S ∪ U := by
    intro j hj
    by_cases e : j ∈ U
    · exact mem_union_right _ e
    exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj,e⟩)
  have u : ∑ j ∈ U, x j ≤ (U.card:ℝ) := by
    exact (sum_le_sum (g:=fun _ => (1:ℝ)) fun j _ => p.le j).trans (by simp)
  have r : ∑ j ∈ G.neighborFinset z, x j ≤ ∑ j ∈ S ∪ U, x j :=
    sum_le_sum_of_subset_of_nonneg cover fun j _ _ => (p.pos _).le
  rw [sum_union (show Disjoint S U from disjoint_left.mpr fun _ e => (Finset.mem_sdiff.mp e).2),
    ←rowSum,p.eqn,hz,mul_one] at r
  linarith

theorem fullCross (m : maxRad F G) (p : Peak G x) (ht : 0 ≤ t*n)
    (size : ∀ i, reserve h (t*n) < (groupAt f i).card)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ t*n)
    (u : Fin n) (hu : u ∈ groupAt f i \ marked G f i) (v : Fin n)
    (hv : v ∉ groupAt f i) : G.Adj u v := by
  have clear (z) : z ∉ badSet G f t := fun h => (clean z).not_gt (mem_filter.mp h).2
  have hb : ((badSet G f t).card:ℝ) ≤ 66*t*n := by
    rw [eq_empty_of_forall_notMem clear,card_empty,Nat.cast_zero]
    linarith
  obtain ⟨mu,nu⟩ := Finset.mem_sdiff.mp hu
  have df : innerDeg G f u = 0 := Nat.eq_zero_of_not_pos fun h =>
    nu (mem_filter.mpr ⟨mu,h⟩)
  let S := univ \ groupAt f i
  have good (z) (hz : z ∈ S) : z ∉ badSet G f t ∧ f z≠i :=
    ⟨clear _,fun e => (Finset.mem_sdiff.mp hz).2 (inGroup.mpr e)⟩
  have k := useRow m p ht hb (size i) good (show u ∉ S from fun h => (Finset.mem_sdiff.mp h).2 mu)
  rw [rowSum] at k
  have sub : G.neighborFinset u ⊆ S := by
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    have g : j ∈ hits G f u (f u) := by rw [inGroup.mp mu]; exact mem_inter.mpr ⟨hj,h⟩
    exact (show 0 < innerDeg G f u from card_pos.mpr ⟨j,g⟩).ne' df
  by_contra no
  have q : 0 < ∑ j ∈ S \ G.neighborFinset u, x j :=
    sum_pos (fun j _ => p.pos j)
      ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _,hv⟩,
        fun h => no ((G.mem_neighborFinset u v).mp h)⟩⟩
  linarith [sum_sdiff (f:=x) sub]


noncomputable def delta (eps : ℝ) := eps^((1:ℝ)/3)

structure Scales (r h n : ℕ) (theta eps : ℝ) : Prop where
  hr : 2 ≤ r
  hn : 4+r ≤ n
  ep : 0 < eps
  big : 1 ≤ eps*n
  slow : (h:ℝ)+1 ≤ Real.sqrt eps*n
  tiny : (300+3*(h:ℝ))*Real.sqrt eps ≤ delta eps
  mid : (80+(h:ℝ))*delta eps < 1/(r:ℝ)
  small : delta eps < theta

theorem scalesEventually (hr : 2 ≤ r) (h : ℕ) (pt : 0 < theta) :
    ∀ᶠ eps : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, Scales r h n theta eps := by
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have cv : Tendsto (fun z : ℝ => z) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have small : Tendsto delta (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    cv.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/3)
  have more : Tendsto (fun z : ℝ => z^((1:ℝ)/6)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    cv.rpow_const_nhds_zero (by norm_num)
  filter_upwards [show ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin,
    small.eventually (eventually_lt_nhds pt),
    small.eventually (eventually_lt_nhds (by positivity : (0:ℝ) < (1/r)/(80+(h:ℝ)))),
    more.eventually (eventually_lt_nhds (by positivity : (0:ℝ) < 1/(300+3*(h:ℝ))))]
    with e pe se me te
  have cvn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4+r),
    cvn.eventually (eventually_ge_atTop (1/e)),
    cvn.eventually (eventually_ge_atTop (((h:ℝ)+1)/Real.sqrt e))]
    with n hn le he
  refine ⟨hr,hn,pe,(div_le_iff₀' pe).mp le,(div_le_iff₀' (by positivity)).mp he,?_,
    (lt_div_iff₀' (by positivity)).mp me,se⟩
  have v : (300+3*(h:ℝ))*e^((1:ℝ)/6) < 1 := (lt_div_iff₀' (by positivity)).mp te
  have p : 0 < delta e := by unfold delta; positivity
  have eq : Real.sqrt e = e^((1:ℝ)/6)*delta e := by
    rw [delta,←Real.rpow_add pe,Real.sqrt_eq_rpow]
    norm_num
  rw [eq,←mul_assoc]
  exact mul_le_of_le_one_left p.le v.le

theorem scaleBounds (q : Scales r h n theta eps) :
    0 < (n:ℝ) ∧ 0 < delta eps ∧ Real.sqrt eps ≤ delta eps ∧
    (reserve h (Real.sqrt eps*n) + 66*Real.sqrt eps*n + 2) +
      reserve h (Real.sqrt eps*n) + 3*Real.sqrt eps*n ≤ delta eps*n := by
  have np : (0:ℝ) < n := by exact_mod_cast (by have := q.hn; omega : 0 < n)
  have dp : 0 < delta eps := Real.rpow_pos_of_pos q.ep _
  have tp : 0 < Real.sqrt eps := Real.sqrt_pos.mpr q.ep
  have s : Real.sqrt eps ≤ delta eps := by
    linarith [q.tiny,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) tp.le]
  refine ⟨np,dp,s,?_⟩
  unfold reserve
  linarith only [q.slow,mul_le_mul_of_nonneg_right q.tiny np.le,
    show 0 ≤ Real.sqrt eps*n by positivity,show 0 ≤ h*(Real.sqrt eps*n) by positivity]

theorem scaleSize (q : Scales r h n theta eps) (eq : nearEq G f eps) (i : Fin r) :
    reserve h (Real.sqrt eps*n) < (groupAt f i).card ∧
    reserve h (delta eps*n) < (groupAt f i).card := by
  obtain ⟨np,dp,s,_⟩ := scaleBounds q
  have le : reserve h (Real.sqrt eps*n) ≤ reserve h (delta eps*n) :=
    add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s np.le)
      (by positivity)) _
  suffices b : reserve h (delta eps*n) < (groupAt f i).card from ⟨le.trans_lt b,b⟩
  unfold reserve
  have u := (abs_lt.mp (eq.2.2 i)).1
  rw [div_eq_mul_one_div] at u
  linarith only [u,mul_le_mul_of_nonneg_right s np.le,q.slow,
    mul_lt_mul_of_pos_right q.mid np,mul_pos dp np]


theorem regularCut (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (m : maxRad F G) (p : Peak G x) (b : added F r n a) (an : (a+1)*r < n) :
    poor G r eps=∅ ∧ heavy G f theta=∅ ∧
    ∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n := by
  obtain ⟨np,dp,s,lim⟩ := scaleBounds q
  have tp := Real.sqrt_pos.mpr q.ep
  have tn : 0 ≤ Real.sqrt eps*n := (mul_pos tp np).le
  have inn := badBound q.hr q.hn q.big b m p eq q.ep
  have l := innerBound q.hr an b m.1 eq.1 tn inn
  have d := degreeLower m p tn inn (fun i => (scaleSize q eq i).1) l
  have nr : (4:ℝ)+r ≤ n := by exact_mod_cast q.hn
  have low : (1-1/(r:ℝ))*n - 1 ≤ rad G := by
    apply le_trans _ (lowerBound q.hr (by have := q.hn; omega) b m)
    have u : (r:ℝ)/(4*n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith [show 0 ≤ 2*(a:ℝ)/n by positivity]
  have ns : 0 ≤ reserve h (Real.sqrt eps*n) := by unfold reserve; positivity
  refine ⟨eq_empty_of_forall_notMem ?_,eq_empty_of_forall_notMem ?_,?_⟩
  · intro z hz
    have u : (G.degree z:ℝ) ≤ (1-1/(r:ℝ)-3*r*delta eps)*n := (mem_filter.mp hz).2
    have rr : (2:ℝ) ≤ r := by exact_mod_cast q.hr
    linarith only [u,d z,low,lim,ns,tn,mul_pos dp np,mul_le_mul_of_nonneg_right rr (mul_pos dp np).le]
  · intro z hz
    have u := (mem_filter.mp hz).2
    linarith only [u,l z,lim,ns,tn,mul_lt_mul_of_pos_right q.small np,mul_pos dp np]
  intro z
  have c : ((loss G f z).card:ℝ) + G.degree z + (groupAt f (f z)).card =
      (n:ℝ) + innerDeg G f z := by exact_mod_cast degreeDeficit G f z
  have u := (abs_lt.mp (eq.2.2 (f z))).1
  rw [div_eq_mul_one_div] at u
  linarith only [c,u,d z,l z,low,lim]

def classMin (K : ℕ) := 100*(K+1)^2

theorem applyCut {P : ∀ n r : ℕ, ℕ → Graph n → Division n r → ℝ → ℝ → Prop}
    (test : ∀ {r h n a : ℕ} {G : Graph n} {F : Graph h} {f : Division n r}
      {eps theta : ℝ} {x : Vec (Fin n)},
      Scales r h n theta eps → nearEq G f eps → maxRad F G → Peak G x → added F r n a →
      (2*(a+1))*r*r < n → classMin (r*(2*a))*2*r < n → poor G r eps=∅ → heavy G f theta=∅ →
      (∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n) → P n r a G f theta eps) :
    cutCase P := by
  intro r h hr F C reg chromatic
  filter_upwards with l
  intro _
  filter_upwards [show ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin]
    with theta pt
  intro _
  filter_upwards [scalesEventually hr h pt] with eps scales
  intro _
  filter_upwards [scales,prove_claim_10 r h hr F C reg chromatic,
    eventually_gt_atTop (2*(C+1)*r*r),eventually_gt_atTop (classMin (r*(2*C))*2*r)]
      with n q conn big huge
  intro a ac b G m f eq
  obtain ⟨x,p⟩ := getPeak (conn a ac b G m)
  have an : 2*(a+1)*r*r < n := lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by omega))) big
  have small : 2*(a+1)*r < n := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) an
  have a1 : (a+1)*r < n := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) small
  obtain ⟨poorE,heavyE,clean⟩ := regularCut q eq m p b a1
  have size : classMin (r*(2*a))*2*r < n := lt_of_le_of_lt (by unfold classMin; gcongr) huge
  exact test q eq m p b an size poorE heavyE clean



-- Place selected vertices into their own residue classes in a balanced graph
-- of the SAME order n. The extremal excess a is allowed to depend on n.
theorem place (f : Division n r) (V : Finset (Fin n)) (size : V.card*r < n) :
    ∃ e : Equiv.Perm (Fin n), ∀ z ∈ V, (e z).val % r = (f z).val := by
  let q := Fintype.equivFin V
  let j (z : V) : Fin n := ⟨(f z).val + (q z).val*r,by
    have k : (q z).val < V.card := (q z).isLt.trans_eq (Fintype.card_coe V)
    have a := (Nat.mul_le_mul_right r k).trans_lt size
    rw [Nat.succ_mul] at a
    have := (f z).isLt
    omega⟩
  have res (z : V) : (j z).val % r = (f z).val := by
    simp [j,Nat.mod_eq_of_lt (f z).isLt]
  have inj : Function.Injective j := by
    intro z w eq
    have d : (f z).val = (f w).val := by rw [←res,←res,eq]
    have t : (f z).val + (q z).val*r = (f w).val + (q w).val*r := congrArg Fin.val eq
    rw [d] at t
    have rp : 0 < r := by have := (f z).isLt; omega
    exact q.injective (Fin.ext (Nat.eq_of_mul_eq_mul_right rp (Nat.add_left_cancel t)))
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (fun z : V => z.val) j
    (fun _ _ h => Subtype.ext h) inj
  exact ⟨e,fun z hz => by rw [show e z=j ⟨z,hz⟩ from he ⟨z,hz⟩]; exact res _⟩

def implant (G : Graph n) (r : ℕ) (V : Finset (Fin n)) (e : Equiv.Perm (Fin n)) :
    Graph n where
  Adj u v := if e.symm u ∈ V ∧ e.symm v ∈ V then G.Adj (e.symm u) (e.symm v)
    else (turanGraph n r).Adj u v
  symm := by
    constructor
    intro i j h
    split_ifs at h ⊢ <;> first | exact SimpleGraph.Adj.symm h | grind
  loopless := by constructor; simp

theorem implantFree (free : F.Free G) (hr : 2 ≤ r) (ht : 0 ≤ t*n)
    (size : ∀ i, reserve h (t*n) < (groupAt f i).card)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ t*n)
    {V : Finset (Fin n)} {e : Equiv.Perm (Fin n)}
    (lab : ∀ z ∈ V, (e z).val % r = (f z).val) :
    F.Free (implant G r V e) := by
  rintro ⟨c⟩
  let g := fun i => e.symm (c i)
  let col := fun i => (⟨(c i).val % r,Nat.mod_lt _ (by omega)⟩ : Fin r)
  let M := univ.filter fun i => g i ∈ V
  have inM (i) : i ∈ M ↔ g i ∈ V := by simp [M]
  have src (i j) (a : F.Adj i j) :
      if g i ∈ V ∧ g j ∈ V then G.Adj (g i) (g j) else (turanGraph n r).Adj (c i) (c j) :=
    c.toHom.map_rel a
  have cross (i j) (nj : j ∉ M) (a : F.Adj i j) : col i ≠ col j := by
    have u := src i j a
    rw [ite_eq_right (fun h => nj ((inM j).mpr h.2))] at u
    exact fun eq => (turanGraph_adj.mp u) (congrArg Fin.val eq)
  have clear (z) : z ∉ badSet G f t := fun h => (clean z).not_gt (mem_filter.mp h).2
  have hb : ((badSet G f t).card:ℝ) ≤ 66*t*n := by
    rw [eq_empty_of_forall_notMem clear,card_empty,Nat.cast_zero]
    linarith
  apply free
  refine growCopy f ht hb M g (fun i => groupAt f (col i))
    (fun i _ => size _) ?_ ?_ ?_
  · intro i mi j mj
    refine ⟨fun h => c.injective' (e.symm.injective h),fun a => ?_⟩
    have u := src i j a
    rwa [ite_eq_left (And.intro ((inM i).mp mi) ((inM j).mp mj))] at u
  · intro i mi j mj a z mz
    have u : col i=f (g i) := by
      apply Fin.ext
      have h := lab _ ((inM i).mp mi)
      simpa [col,g] using h
    exact Or.inr ⟨clear _,by rw [inGroup.mp mz,←u]; exact cross _ _ mj a⟩
  intro i _ j mj a u mu z mz
  rw [inGroup.mp mu,inGroup.mp mz]
  exact cross _ _ mj a


noncomputable def partsEdges (G : Graph n) (S : Finset (Fin n)) :=
  G.edgeFinset.filter fun e => ∀ z ∈ e, z ∈ S

noncomputable def endpoints (B : Finset (Sym2 (Fin n))) := B.biUnion Sym2.toFinset

theorem endsBound (B : Finset (Sym2 (Fin n))) : (endpoints B).card ≤ 2*B.card := by
  apply card_biUnion_le.trans
  rw [mul_comm,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun b _ => by rw [Sym2.card_toFinset]; split <;> norm_num

theorem pairEnds {B : Finset (Sym2 (Fin n))} {u v : Fin n} (m : s(u,v) ∈ B) :
    u ∈ endpoints B ∧ v ∈ endpoints B :=
  ⟨mem_biUnion.mpr ⟨_,m,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩,
   mem_biUnion.mpr ⟨_,m,Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..)⟩⟩

theorem internalPay (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (m : maxRad F G) (b : added F r n a) (an : 2*(a+1)*r*r < n)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n)
    (i : Fin r) : inside G (groupAt f i) ≤ a := by
  let S := groupAt f i
  by_contra! gt
  obtain ⟨B,sub,c⟩ := exists_subset_card_eq (show a+1 ≤ (partsEdges G S).card from gt)
  let V := endpoints B
  have sz : V.card*r < n := by
    have u := endsBound B
    rw [c] at u
    have k : 2*(a+1)*r < n := lt_of_le_of_lt
      (Nat.le_mul_of_pos_right _ (by have := q.hr; omega)) an
    exact (Nat.mul_le_mul_right r u).trans_lt k
  obtain ⟨e,lab⟩ := place f V sz
  have tag (u) (mu : u ∈ V) : (e u).val % r = i.val := by
    obtain ⟨a,ma,t⟩ := mem_biUnion.mp mu
    rw [lab _ mu,inGroup.mp ((mem_filter.mp (sub ma)).2 _ (Sym2.mem_toFinset.mp t))]
  have ht := (mul_pos (scaleBounds q).2.1 (scaleBounds q).1).le
  let H := implant G r V e
  have free : F.Free H :=
    implantFree m.1 q.hr ht (fun i => (scaleSize q eq i).2) clean lab
  have includeT : turanGraph n r ≤ H := by
    intro u v E
    change if e.symm u ∈ V ∧ e.symm v ∈ V then _ else _
    split
    · next h =>
        have k := (tag _ h.1).trans (tag _ h.2).symm
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at k
        exact ((turanGraph_adj.mp E) k).elim
    · exact E
  have big : B.card ≤ (H.edgeFinset \ (turanGraph n r).edgeFinset).card := by
    refine card_le_card_of_injOn (Sym2.map e) ?_ (Sym2.map.injective e.injective).injOn
    intro d
    induction d using Sym2.inductionOn with
    | _ u v =>
      intro md
      obtain ⟨mu,mv⟩ := pairEnds md
      have a : G.Adj u v := (G.mem_edgeSet).mp
        (mem_edgeFinset.mp (mem_filter.mp (sub md)).1)
      rw [Sym2.map_mk]
      apply Finset.mem_sdiff.mpr
      rw [mem_edgeFinset,mem_edgeSet,mem_edgeFinset,mem_edgeSet]
      constructor
      · simp [H,implant,V,mu,mv,a]
      · exact fun s => (turanGraph_adj.mp s) ((tag _ mu).trans (tag _ mv).symm)
  have small := addedCap b free includeT
  omega

theorem markedBound (G : Graph n) (f : Division n r) (i : Fin r) :
    (marked G f i).card ≤ 2*inside G (groupAt f i) := by
  let B := partsEdges G (groupAt f i)
  refine (card_le_card ?_).trans (endsBound B)
  intro z hz
  obtain ⟨m,d⟩ := mem_filter.mp hz
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (hits G f z (f z)).card from d)
  obtain ⟨zy,fy⟩ := inHits.mp hy
  have e : s(z,y) ∈ B := by
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr zy),?_⟩
    intro u hu
    rcases Sym2.mem_iff.mp hu with rfl|rfl
    · exact m
    exact inGroup.mpr (fy.trans (inGroup.mp m))
  exact (pairEnds e).1


theorem transferDiff (G : Graph n) (f : Division n r)
    {V : Finset (Fin n)} {e : Equiv.Perm (Fin n)}
    (lab : ∀ z ∈ V, (e z).val % r = (f z).val)
    (ends : ∀ u v, G.Adj u v → f u=f v → u ∈ V) :
    (G.edgeFinset \ (skeleton f).edgeFinset).card ≤
        ((implant G r V e).edgeFinset \ (turanGraph n r).edgeFinset).card ∧
      ((turanGraph n r).edgeFinset \ (implant G r V e).edgeFinset).card ≤
        ((skeleton f).edgeFinset \ G.edgeFinset).card := by
  have tags (u v) (m : u ∈ V) (k : v ∈ V) :
      (turanGraph n r).Adj (e u) (e v) ↔ f u ≠ f v := by
    rw [turanGraph_adj,lab u m,lab v k,ne_eq,ne_eq,Fin.ext_iff]
  constructor
  · refine card_le_card_of_injOn (Sym2.map e) ?_ (Sym2.map.injective e.injective).injOn
    intro d
    induction d using Sym2.inductionOn with
    | _ u v =>
      intro h
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
      have adj := G.mem_edgeSet.mp (mem_edgeFinset.mp a)
      have same : f u=f v := by
        by_contra no
        exact b (mem_edgeFinset.mpr ((skeleton f).mem_edgeSet.mpr no))
      have m := ends _ _ adj same
      have k := ends _ _ adj.symm same.symm
      rw [Sym2.map_mk]
      apply Finset.mem_sdiff.mpr
      rw [mem_edgeFinset,mem_edgeSet,mem_edgeFinset,mem_edgeSet,tags _ _ m k]
      exact ⟨by simp [implant,m,k,adj],not_not.mpr same⟩
  refine card_le_card_of_injOn (Sym2.map e.symm) ?_ (Sym2.map.injective e.symm.injective).injOn
  intro d
  induction d using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨v,rfl⟩ := e.surjective v
    intro h
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
    have adj := (turanGraph n r).mem_edgeSet.mp (mem_edgeFinset.mp a)
    rw [mem_edgeFinset,mem_edgeSet] at b
    simp only [implant,Equiv.symm_apply_apply] at b
    have s : u ∈ V ∧ v ∈ V := by
      by_contra no
      exact b (ite_eq_right no ▸ adj)
    rw [ite_eq_left s] at b
    rw [Sym2.map_mk,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    apply Finset.mem_sdiff.mpr
    rw [mem_edgeFinset,mem_edgeSet,mem_edgeFinset,mem_edgeSet]
    exact ⟨(tags _ _ s.1 s.2).mp adj,b⟩

theorem countDiff (b : added F r n a) {H : Graph n} (free : F.Free H) :
    (H.edgeFinset \ (turanGraph n r).edgeFinset).card ≤
      a + ((turanGraph n r).edgeFinset \ H.edgeFinset).card := by
  obtain ⟨Q,k⟩ := b.1
  obtain ⟨T,z,_,e⟩ := b.2 Q k
  rw [edgeTuran z] at e
  have le := k.2 H free
  rw [e,edgeCount] at le
  have x := card_sdiff_add_card_inter H.edgeFinset (turanGraph n r).edgeFinset
  have y := card_sdiff_add_card_inter (turanGraph n r).edgeFinset H.edgeFinset
  rw [inter_comm] at y
  change H.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card + a at le
  omega

-- [REPAIR] DOMAIN_CLARIFICATION L84,L168-170: the added edge count a is the one for order n, bounded by a common C. This covers fixed a as well. All comparison graphs used for this parameter have the same order.
theorem prove_claim_18 : Audit.A8428.claim_18 := by
  apply applyCut
  intro r h n a G F f eps theta x q eq m _ b an _ _ _ clean
  let V := univ.biUnion (marked G f)
  have total : V.card ≤ r*(2*a) := by
    refine card_biUnion_le.trans ?_
    have s (i) := (markedBound G f i).trans (Nat.mul_le_mul_left 2 (internalPay q eq m b an clean i))
    simpa using sum_le_sum (s:=univ) (fun i _ => s i)
  have sz : V.card*r < n := by
    have k : V.card ≤ 2*(a+1)*r := by rw [mul_comm] at total; nlinarith
    exact (Nat.mul_le_mul_right r k).trans_lt an
  obtain ⟨e,lab⟩ := place f V sz
  have ends (u v) (a : G.Adj u v) (same : f u=f v) : u ∈ V := by
    refine mem_biUnion.mpr ⟨f u,mem_univ _,mem_filter.mpr ⟨inGroup.mpr rfl,?_⟩⟩
    exact card_pos.mpr (show (hits G f u (f u)).Nonempty from ⟨v,inHits.mpr ⟨a,same.symm⟩⟩)
  have ht := (mul_pos (scaleBounds q).2.1 (scaleBounds q).1).le
  have free := implantFree m.1 q.hr ht (fun i => (scaleSize q eq i).2) clean lab
  obtain ⟨u,v⟩ := transferDiff G f lab ends
  exact u.trans ((countDiff b free).trans (Nat.add_le_add_left v _))


variable {K : ℕ} {V : Finset (Fin n)}

theorem ordinary (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (m : maxRad F G) (p : Peak G x) (b : added F r n a) (an : 2*(a+1)*r*r < n)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n) :
    ∃ V : Finset (Fin n), V.card ≤ r*(2*a) ∧
      ∀ u ∉ V, ∀ v, (G.Adj u v ↔ f u ≠ f v) := by
  let V := univ.biUnion (marked G f)
  refine ⟨V,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    have s (i) := (markedBound G f i).trans (Nat.mul_le_mul_left 2 (internalPay q eq m b an clean i))
    simpa using sum_le_sum (s:=univ) (fun i _ => s i)
  intro u hu v
  constructor
  · intro E same
    apply hu
    refine mem_biUnion.mpr ⟨f u,mem_univ _,mem_filter.mpr ⟨inGroup.mpr rfl,?_⟩⟩
    exact card_pos.mpr (show (hits G f u (f u)).Nonempty from ⟨v,inHits.mpr ⟨E,same.symm⟩⟩)
  intro ne
  have ht := (mul_pos (scaleBounds q).2.1 (scaleBounds q).1).le
  exact fullCross m p ht (fun i => (scaleSize q eq i).2) clean u
    (Finset.mem_sdiff.mpr ⟨inGroup.mpr rfl,fun h => hu (mem_biUnion.mpr
      ⟨f u,mem_univ _,h⟩)⟩) v (fun h => ne (inGroup.mp h).symm)

theorem largeClasses (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (huge : classMin K*2*r < n) (i : Fin r) : classMin K < (groupAt f i).card := by
  obtain ⟨np,dp,s,_⟩ := scaleBounds q
  have rp : (0:ℝ) < r := by exact_mod_cast (by have := q.hr; omega : 0 < r)
  have big : (classMin K:ℝ)*2 < n/(r:ℝ) :=
    (lt_div_iff₀ rp).mpr (by exact_mod_cast huge)
  have u := (abs_lt.mp (eq.2.2 i)).1
  rw [div_eq_mul_one_div] at u big
  have sz : 6*Real.sqrt eps < 1/(r:ℝ) :=
    by linarith only [q.mid,dp,s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) dp.le]
  exact_mod_cast (show (classMin K:ℝ) < (groupAt f i).card by
    linarith only [big,u,mul_lt_mul_of_pos_right sz np])

theorem radHalf (q : Scales r h n theta eps) (m : maxRad F G) (b : added F r n a) :
    (n:ℝ)/2-1 ≤ rad G := by
  have np := (scaleBounds q).1
  have nr : (4:ℝ)+r ≤ n := by exact_mod_cast q.hn
  have rr : (2:ℝ) ≤ r := by exact_mod_cast q.hr
  apply le_trans _ (lowerBound q.hr (by have := q.hn; omega) b m)
  have u : (r:ℝ)/(4*n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith only [u,show 0 ≤ 2*(a:ℝ)/n by positivity,
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) rr) np.le]

theorem baseRow (x : Vec (Fin n)) (u : Fin n) (mu : u ∈ groupAt f i) :
    act (adjM (skeleton f)) x u = (∑ v, x v) - ∑ v ∈ groupAt f i, x v := by
  have e : (skeleton f).neighborFinset u = univ \ groupAt f i := by
    ext v
    rw [mem_neighborFinset]
    simp [skeleton,inGroup,inGroup.mp mu,ne_comm]
  rw [rowSum,e]
  exact eq_sub_of_add_eq (sum_sdiff (subset_univ _))

theorem ordinaryEq (p : Peak G x) (u : Fin n) (mu : u ∈ groupAt f i)
    (ord : ∀ v, G.Adj u v ↔ f u ≠ f v) :
    rad G*x u = (∑ v, x v) - ∑ v ∈ groupAt f i, x v := by
  rw [←p.eqn,←baseRow x u mu]
  apply sum_congr rfl
  intro v _
  by_cases hv : f u = f v <;> simp [adjM,ord,skeleton,hv]


theorem classEqs (p : Peak G x)
    (vsize : V.card ≤ K) (ord : ∀ u ∉ V, ∀ v, G.Adj u v ↔ f u ≠ f v)
    (i : Fin r) :
    |rad G*(∑ u ∈ groupAt f i, x u) -
      (groupAt f i).card*((∑ v, x v) - ∑ v ∈ groupAt f i, x v)| ≤ (K:ℝ)^2 := by
  have step (u : Fin n) (mu : u ∈ groupAt f i) :
      |rad G*x u - ((∑ v, x v) - ∑ v ∈ groupAt f i, x v)| ≤
      if u ∈ V then (K:ℝ) else 0 := by
    by_cases hu : u ∈ V
    · rw [ite_eq_left hu,←p.eqn,←baseRow x u mu,act,act,←sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ v, if v ∈ V then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro v _
          by_cases mv : v ∈ V
          · rw [ite_eq_left mv]
            unfold adjM
            split_ifs <;> simp [abs_of_pos (p.pos v),p.le]
          have hv : G.Adj u v ↔ f u ≠ f v :=
            ⟨fun e => (ord v mv u).mp e.symm |>.symm,
              fun ne => ((ord v mv u).mpr ne.symm).symm⟩
          by_cases e : f u=f v <;> simp [adjM,skeleton,hv,e,mv]
        _ ≤ (K:ℝ) := by
          rw [←sum_filter]
          simpa using (show (V.card:ℝ) ≤ K by exact_mod_cast vsize)
    simp [hu,ordinaryEq p u mu (ord u hu)]
  have sub : (groupAt f i).filter (fun v => v ∈ V) ⊆ V := fun _ m => (mem_filter.mp m).2
  have l : (((groupAt f i).filter (fun v => v ∈ V)).card:ℝ) ≤ K :=
    by exact_mod_cast (card_le_card sub).trans vsize
  have k := (abs_sum_le_sum_abs _ _).trans (sum_le_sum step)
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at k
  exact k.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right l (by positivity))

theorem balanceGain {R A I J T M N U k : ℝ}
    (pa : 0 < A) (pk : 0 ≤ k) (pr : 100*(k+1)^2 < R)
    (um : 40*k^2 < U) (jm : 0 ≤ N) (mn : N+2 ≤ M)
    (mr : M ≤ 3*R) (nr : N ≤ R) (rt : R ≤ T)
    (base : R*A = T-I)
    (fi : |R*I - M*(T-I)| ≤ k^2)
    (fj : |R*J - N*(T-J)| ≤ k^2) :
    0 < U*A + 2*R*((T-(A+J))-R*A) := by
  have rp : 0 < R := by linarith only [pr,sq_nonneg (k+1)]
  have small : k^2 < R^2/2 := by
    have big : 2*k < R := by linarith only [pr,sq_nonneg k,pk]
    nlinarith only [sq_nonneg k,mul_lt_mul_of_pos_left big rp,
      mul_le_mul_of_nonneg_left big.le pk]
  have lower : 1/8 ≤ A := by
    apply le_of_mul_le_mul_left _ (show 0 < R^2 from sq_pos_of_pos rp)
    rw [←base] at fi
    linarith only [small,(abs_le.mp fi).2,congrArg (R*·) base,
      mul_le_mul_of_nonneg_left rt rp.le,
      mul_le_mul_of_nonneg_right mr (mul_pos rp pa).le]
  let D := (T-(A+J))-R*A
  have estimate : -2*k^2 ≤ (R+N)*D := by
    have k1 : 0 ≤ (M-N-2)*(R*A) := mul_nonneg (by linarith) (mul_pos rp pa).le
    unfold D
    linarith only [(abs_le.mp fi).1,(abs_le.mp fj).2,congrArg (M*·) base,
      congrArg (R*·) base,k1,mul_le_mul_of_nonneg_right nr pa.le]
  have bound : -2*k^2 ≤ R*D := by
    rcases le_total 0 D with dp|dp
    · exact le_trans (by nlinarith [sq_nonneg k]) (mul_nonneg rp.le dp)
    linarith only [estimate,mul_nonpos_of_nonneg_of_nonpos jm dp]
  change 0 < U*A + 2*R*D
  linarith only [bound,mul_lt_mul_of_pos_right um pa,
    mul_le_mul_of_nonneg_left lower (sq_nonneg k),sq_nonneg k]

theorem extraEnergy (H : Graph n) (x d : Vec (Fin n)) (dp : ∀ i, 0 ≤ d i) :
    energy (adjM H) x + (∑ i, 2*d i*act (adjM H) x i) ≤
    energy (adjM H) (fun i => x i + d i) := by
  have cross : (∑ i, x i * act (adjM H) d i) = ∑ i, d i * act (adjM H) x i := by
    simp only [act,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [graphSym H j]; ring
  have add (u) : act (adjM H) (fun i => x i + d i) u = act (adjM H) x u + act (adjM H) d u := by
    simp only [act,mul_add,sum_add_distrib]
  have pos (u) : 0 ≤ act (adjM H) d u :=
    sum_nonneg fun i _ => mul_nonneg (graphNN H _ _) (dp _)
  have split : (∑ i, 2*d i*act (adjM H) x i) =
      (∑ i, d i * act (adjM H) x i) + ∑ i, x i * act (adjM H) d i := by
    rw [cross,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [split,energy,energy,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [add]
  linarith only [mul_nonneg (dp i) (pos i)]


theorem moveGain (m : maxRad F G) (p : Peak G x) (rp : 0 < rad G)
    {H : Graph n} (free : F.Free H) (y : Fin n)
    (off : ∀ i j, i≠y → j≠y → (G.Adj i j ↔ H.Adj i j))
    (O : Finset (Fin n))
    (more : ∀ i ∈ O, act (adjM H) x i = rad G*x i + x y) :
    O.card*x y + 2*rad G*(act (adjM H) x y-rad G*x y) ≤ 0 := by
  have : Nonempty (Fin n) := ⟨y⟩
  let d (i : Fin n) := if i ∈ O then x y / rad G else (0:ℝ)
  let w (i) := x i + d i
  have dp (i) : 0 ≤ d i := by unfold d; split; exact (div_pos (p.pos y) rp).le; exact le_rfl
  have wp (i) : 0 < w i := add_pos_of_pos_of_nonneg (p.pos i) (dp i)
  have pm : 0 < mass w := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨y,mem_univ _,sq_pos_of_pos (wp _)⟩
  have k : energy (adjM H) w ≤ rad G*mass w := by
    exact (rayleigh (graphNN H) (graphSym H) (fun i => (wp i).le) pm).trans
      (mul_le_mul_of_nonneg_right (m.2 H free) pm.le)
  have diff := rowEnergy y x off
  rw [eigenEnergy p,p.eqn] at diff
  have step (i) : 2*d i*act (adjM H) x i - rad G*(w i^2) + rad G*(x i^2) =
      if i ∈ O then x y*(x y / rad G) else 0 := by
    unfold w d
    by_cases hi : i ∈ O
    · rw [ite_eq_left hi,ite_eq_left hi,more _ hi]
      field_simp
      ring
    simp [hi]
  have changeEq : (∑ i, 2*d i*act (adjM H) x i) - rad G*mass w + rad G*mass x =
      O.card*(x y*(x y/rad G)) := by
    unfold mass
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    simp_rw [step]
    rw [←sum_filter]
    simp
  have bound : O.card*(x y*(x y/rad G)) + 2*x y*(act (adjM H) x y-rad G*x y) ≤ 0 :=
    by linarith only [diff,changeEq,(extraEnergy H x d dp).trans k]
  apply le_of_mul_le_mul_left _ (p.pos y)
  rw [mul_zero]
  linarith only [mul_le_mul_of_nonneg_left bound rp.le,
    congrArg (fun v => (O.card:ℝ)*x y*v) (mul_div_cancel₀ (x y) rp.ne')]

theorem swapBound (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (m : maxRad F G) (p : Peak G x) (rp : 0 < rad G)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n)
    {j : Fin r} (ne : i≠j) (yi : y ∈ groupAt f i)
    (ord : ∀ v, G.Adj y v ↔ f y ≠ f v)
    (O : Finset (Fin n)) (old : ∀ u ∈ O, u ∈ groupAt f i ∧ u≠y) :
    O.card*x y + 2*rad G*(((∑ u, x u) - (x y + ∑ u ∈ groupAt f j, x u))-rad G*x y) ≤ 0 := by
  have ht := (mul_pos (scaleBounds q).2.1 (scaleBounds q).1).le
  have clear (z) : z ∉ badSet G f (delta eps) := fun h => (clean z).not_gt (mem_filter.mp h).2
  have hb : ((badSet G f (delta eps)).card:ℝ) ≤ 66*delta eps*n := by
    rw [eq_empty_of_forall_notMem clear,card_empty,Nat.cast_zero]
    linarith
  let S := univ \ insert y (groupAt f j)
  have out : y ∉ S := fun h => (Finset.mem_sdiff.mp h).2 (mem_insert_self ..)
  have good (u) (mu : u ∈ S) : u ∉ badSet G f (delta eps) ∧ f u ≠ j :=
    ⟨clear _,fun e => (Finset.mem_sdiff.mp mu).2 (mem_insert_of_mem (inGroup.mpr e))⟩
  let H := patchRow G y S
  have free : F.Free H := patchFree m.1 ht hb (scaleSize q eq j).2 good y
  have off (u v) (uy : u≠y) (vy : v≠y) : G.Adj u v ↔ H.Adj u v := by
    change G.Adj u v ↔ _ ∧ _
    simp only [ite_eq_right uy,ite_eq_right vy]
    exact ⟨fun a => ⟨a.ne,a⟩,And.right⟩
  have more (u) (mu : u ∈ O) : act (adjM H) x u = rad G*x u + x y := by
    obtain ⟨ui,uy⟩ := old u mu
    have us : u ∈ S := Finset.mem_sdiff.mpr ⟨mem_univ _,fun a =>
      (mem_insert.mp a).elim uy fun uj => ne ((inGroup.mp ui).symm.trans (inGroup.mp uj))⟩
    have nn : y ∉ G.neighborFinset u := by
      rw [mem_neighborFinset]
      exact fun e => (ord u).mp e.symm ((inGroup.mp yi).trans (inGroup.mp ui).symm)
    have e : H.neighborFinset u = insert y (G.neighborFinset u) := by
      ext v
      by_cases vy : v=y
      · subst v; rw [mem_neighborFinset]; simp [H,patchRow,uy,us]
      simp [vy,off u v uy vy]
    rw [←p.eqn,rowSum,rowSum,e,sum_insert nn,add_comm]
  have move := moveGain m p rp free y off O more
  have e : H.neighborFinset y = S := by
    ext u
    rw [mem_neighborFinset]
    simp only [H,patchRow,ite_true]
    exact ⟨And.right,fun h => ⟨fun eq => out (eq.symm ▸ h),h⟩⟩
  have yj : y ∉ groupAt f j := fun b => ne ((inGroup.mp yi).symm.trans (inGroup.mp b))
  have exactRow : act (adjM H) x y = (∑ u, x u) - (x y + ∑ u ∈ groupAt f j, x u) := by
    rw [rowSum,e,←sum_insert yj]
    exact eq_sub_of_add_eq (sum_sdiff (subset_univ _))
  rwa [exactRow] at move


theorem prove_claim_19 : Audit.A8428.claim_19 := by
  apply applyCut
  intro r h n a G F f eps theta x q eq m p b an huge _ _ clean i j
  by_contra! gt
  have ne : i≠j := by rintro rfl; omega
  obtain ⟨V,vsize,ord⟩ := ordinary q eq m p b an clean
  let K := r*(2*a)
  have low := radHalf q m b
  have cardAdd : (groupAt f i).card + (groupAt f j).card ≤ n := by
    have dis : Disjoint (groupAt f i) (groupAt f j) := Finset.disjoint_left.mpr
      (fun _ hi hj => ne ((inGroup.mp hi).symm.trans (inGroup.mp hj)))
    rw [←card_union_of_disjoint dis]
    simpa using card_le_univ (groupAt f i ∪ groupAt f j)
  have addR : ((groupAt f i).card:ℝ) + (groupAt f j).card ≤ n := by exact_mod_cast cardAdd
  have gap : ((groupAt f j).card:ℝ)+2 ≤ (groupAt f i).card := by
    exact_mod_cast (by omega : (groupAt f j).card+2 ≤ (groupAt f i).card)
  have nr : ((groupAt f j).card:ℝ) ≤ rad G := by linarith only [addR,gap,low]
  have bound : 100*((K:ℝ)+1)^2 < rad G := by
    apply lt_of_lt_of_le _ nr
    have big := largeClasses q eq huge j
    unfold classMin at big
    exact_mod_cast big
  have rp : 0 < rad G := by linarith only [bound,sq_nonneg ((K:ℝ)+1)]
  have mr : ((groupAt f i).card:ℝ) ≤ 3*rad G := by
    linarith only [gap,nr,Nat.cast_nonneg (α:=ℝ) K,sq_nonneg (K:ℝ),bound,addR,low,
      Nat.cast_nonneg (α:=ℝ) (groupAt f j).card]
  have rt : rad G ≤ ∑ i, x i := by
    obtain ⟨z,hz⟩ := p.peak
    rw [←mul_one (rad G),←hz,←p.eqn]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (p.pos _).le
      (by unfold adjM; split <;> norm_num)
  let W := groupAt f i \ V
  have count : 40*K^2+1 < W.card := by
    have big : classMin K < (groupAt f i).card := largeClasses q eq huge i
    unfold classMin at big
    have vb : (groupAt f i ∩ V).card ≤ K := (card_le_card inter_subset_right).trans vsize
    have sum : W.card + (groupAt f i ∩ V).card = (groupAt f i).card :=
      card_sdiff_add_card_inter _ _
    nlinarith only [big,vb,sum]
  obtain ⟨y,my⟩ := card_pos.mp (by omega : 0 < W.card)
  obtain ⟨yi,yv⟩ := Finset.mem_sdiff.mp my
  let O := W.erase y
  have os : 40*(K:ℝ)^2 < O.card := by
    exact_mod_cast (by unfold O; rw [card_erase_of_mem my]; omega : 40*K^2 < O.card)
  have old (u) (mu : u ∈ O) : u ∈ groupAt f i ∧ u≠y := by
    obtain ⟨uy,wu⟩ := mem_erase.mp mu
    exact ⟨(Finset.mem_sdiff.mp wu).1,uy⟩
  exact (swapBound q eq m p rp clean ne yi (ord y yv) O old).not_gt
    (balanceGain (p.pos y) (Nat.cast_nonneg K) bound os (Nat.cast_nonneg _) gap
      mr nr rt (ordinaryEq p y yi (ord y yv)) (classEqs p vsize ord i) (classEqs p vsize ord j))

end Sub.S10415
