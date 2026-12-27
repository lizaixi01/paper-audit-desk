import Mathlib
import Audit.A8325

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10387

open Audit.A8325 Finset
open scoped Classical
variable {n k N r : ℕ} {a b c : ℝ} {G : Graph n} {H : Graph k}
  {A U : Pack n k} {X Y : Block n} {P Q : Parts n}

-- The auxiliary uniform hypergraph remembers the occupied vertices.
noncomputable def traces6 (H : Graph k) (G : Graph n) (A : Pack n k) : Parts n :=
  ((box A).filter (embeds H G)).image (fun u => univ.image u)

theorem uniform6 (H : Graph k) (G : Graph n) (A : Pack n k) :
    uniformH k (traces6 H G A) := by
  intro e he
  obtain ⟨u, hu, rfl⟩ := mem_image.mp he
  simp [card_image_of_injective _ (mem_filter.mp hu).2.1]

theorem count6 (H : Graph k) (G : Graph n) (dis : separate A) (sub : U ≤ A) :
    edgesH (traces6 H G A) U = (((box U).filter (embeds H G)).card : ℝ) := by
  unfold edgesH
  rw [←sum_boole]
  refine sum_congr rfl fun u hu => ?_
  have hU := inBox.mp hu
  have mem : u ∈ box A := inBox.mpr fun i => sub i (hU i)
  have e : univ.image u ∈ traces6 H G A ↔ embeds H G u := by
    refine ⟨?_,fun h => mem_image.mpr ⟨u,mem_filter.mpr ⟨mem,h⟩,rfl⟩⟩
    intro h
    obtain ⟨v,hv,h⟩ := mem_image.mp h
    have eq : u = v := by
      funext i
      have m : u i ∈ univ.image v := h.symm ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨j,_,w⟩ := mem_image.mp m
      have hj : u i ∈ A j := w ▸ inBox.mp (mem_filter.mp hv).1 j
      have ji : j = i := by
        by_contra ne
        exact disjoint_left.mp (dis ne) hj (inBox.mp mem i)
      exact ji ▸ w.symm
    exact eq.symm ▸ (mem_filter.mp hv).2
  simp only [hit, e]

theorem volume6 (sz : commonSize A N) : vol A = (N : ℝ)^k := by
  simp [vol, sz _]

theorem pad6 (sub : X ⊆ Y) (p : partitionOf X P) :
    ∃ Q, partitionOf Y Q ∧ P ⊆ Q ∧ Q.card ≤ P.card + 1 := by
  by_cases empty : Y \ X = ∅
  · have e : X = Y := Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp empty)
    exact ⟨P,e ▸ p,Subset.rfl,Nat.le_succ _⟩
  have d (Z) (h : Z ∈ P) : Disjoint (Y \ X) Z :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (childSubset p h v)
  refine ⟨insert (Y \ X) P, ⟨?_,?_,?_⟩,subset_insert _ _,card_insert_le _ _⟩
  · intro Z h
    rcases mem_insert.mp h with rfl|h
    · exact nonempty_iff_ne_empty.mpr empty
    exact p.1 Z h
  · intro V hV W hW ne
    rcases mem_insert.mp hV with rfl|hV <;> rcases mem_insert.mp hW with rfl|hW
    · contradiction
    · exact d _ hW
    · exact (d _ hV).symm
    exact p.2.1 hV hW ne
  rw [biUnion_insert,p.2.2,id_eq,sdiff_union_of_subset sub]

theorem assemble6 (M : Fin r → Block n) (sub : ∀ i, M i ⊆ X)
    (ne : ∀ i, (M i).Nonempty) (dis : Pairwise fun i j => Disjoint (M i) (M j)) :
    ∃ P, partitionOf X P ∧ univ.image M ⊆ P ∧ P.card ≤ r+1 ∧ Function.Injective M := by
  have inj : Function.Injective M := by
    intro i j e
    by_contra h
    obtain ⟨v,hv⟩ := ne i
    exact disjoint_left.mp (dis h) hv (e ▸ hv)
  let T := univ.image M
  have p : partitionOf (T.biUnion id) T := by
    refine ⟨?_,?_,rfl⟩
    · intro Z h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ne i
    intro V hV W hW h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hV
    obtain ⟨j,_,rfl⟩ := mem_image.mp hW
    exact dis (fun e => h (congrArg M e))
  have l : T.biUnion id ⊆ X := by
    intro v hv
    obtain ⟨Z,hZ,h⟩ := mem_biUnion.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hZ
    exact sub i h
  obtain ⟨P,u,v,w⟩ := pad6 l p
  exact ⟨P,u,v,by simpa [T,card_image_of_injective _ inj] using w,inj⟩

theorem colors6 (Y : Block n) (f : Fin n → Fin r → Bool) :
    ∃ Q, partitionOf Y Q ∧ Q.card ≤ 2^r ∧
      ∀ Z ∈ Q, ∀ u ∈ Z, ∀ v ∈ Z, f u = f v := by
  let B := fun z => Y.filter fun v => f v = z
  refine ⟨(Y.image f).image B,⟨?_,?_,?_⟩,?_,?_⟩
  · intro Z h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  · intro V hV W hW ne
    obtain ⟨z,_,rfl⟩ := mem_image.mp hV
    obtain ⟨w,_,rfl⟩ := mem_image.mp hW
    exact disjoint_left.mpr fun _ u v =>
      ne (congrArg B ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2))
  · ext v
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨Z,hZ,m⟩ := mem_biUnion.mp h
      obtain ⟨z,_,rfl⟩ := mem_image.mp hZ
      exact (mem_filter.mp m).1
    exact mem_biUnion.mpr ⟨B (f v),mem_image_of_mem B (mem_image_of_mem f h),
      mem_filter.mpr ⟨h,rfl⟩⟩
  · apply card_image_le.trans
    simpa [Fintype.card_fun] using card_le_univ (Y.image f)
  intro Z h u hu v hv
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm

noncomputable def sparse6 (G : Graph n) (a : ℝ) (X Y : Block n) : ℝ :=
  if density G X Y < a then area X Y else 0

theorem sparseNonneg6 (G : Graph n) (a : ℝ) (X Y : Block n) : 0 ≤ sparse6 G a X Y := by
  unfold sparse6
  split
  · exact areaNonneg _ _
  exact le_rfl

noncomputable def deg6 (G : Graph n) (X : Block n) (v : Fin n) : ℝ :=
  (X.filter fun u => G.Adj v u).card

theorem sparseRow6 (q : partitionOf Y Q) (ne : X.Nonempty)
    (hom : ∀ Z ∈ Q, ∀ u ∈ Z, ∀ v ∈ Z,
      deg6 G X u < a * X.card → deg6 G X v < a * X.card) :
    (X.card:ℝ) * (Y.filter fun u => deg6 G X u < a * X.card).card ≤
      ∑ Z ∈ Q, sparse6 G a X Z := by
  rw [←sum_boole, ←partSum q.2.2 q.2.1,mul_sum]
  refine sum_le_sum fun Z hZ => ?_
  by_cases h : ∃ v ∈ Z, deg6 G X v < a * X.card
  · obtain ⟨v,hv,l⟩ := h
    have low (w) (hw : w ∈ Z) := hom Z hZ v hv w hw l
    have eq : pairs G X Z = ∑ w ∈ Z,deg6 G X w := by
      unfold pairs deg6
      rw [←sum_boole,sum_product,sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [←sum_boole]
      exact sum_congr rfl fun u _ => if_congr (G.adj_comm u w) rfl rfl
    have thin : density G X Z < a := by
      have p := card_pos.mpr ne
      have t := card_pos.mpr (q.1 Z hZ)
      refine (div_lt_iff₀ (by unfold area;positivity : 0 < area X Z)).mpr ?_
      rw [eq]
      calc
        _ < ∑ _w ∈ Z,a * (X.card:ℝ) := sum_lt_sum_of_nonempty (q.1 Z hZ) low
        _ = _ := by rw [sum_const,nsmul_eq_mul];unfold area;ring
    rw [sparse6,ite_eq_left thin,area]
    apply le_of_eq
    congr 1
    calc
      _ = ∑ _w ∈ Z, (1:ℝ) := sum_congr rfl (fun w hw => ite_eq_left (low w hw))
      _ = _ := by simp
  push Not at h
  have z : ∑ w ∈ Z, (if deg6 G X w < a * X.card then (1:ℝ) else 0) = 0 :=
    sum_eq_zero fun w hw => ite_eq_right (h w hw).not_gt
  rw [z,mul_zero]
  exact sparseNonneg6 _ _ _ _

theorem score6 (M : Fin r → Block n) (sub : ∀ j, M j ⊆ X)
    (ne : ∀ j, (M j).Nonempty) (dis : Pairwise fun j l => Disjoint (M j) (M l))
    (G : Graph n) (a : ℝ) (Y : Block n) :
    ∃ P Q, partitionOf X P ∧ partitionOf Y Q ∧ P.card ≤ r+1 ∧ Q.card ≤ 2^r ∧
      ∑ j, ((M j).card:ℝ)*(Y.filter fun u => deg6 G (M j) u < a * (M j).card).card ≤
      ∑ V ∈ P, ∑ W ∈ Q, sparse6 G a V W := by
  obtain ⟨P,p,s,l,inj⟩ := assemble6 M sub ne dis
  let f := fun v j => decide (deg6 G (M j) v < a * (M j).card)
  obtain ⟨Q,q,t,h⟩ := colors6 Y f
  refine ⟨P,Q,p,q,l,t,?_⟩
  calc
    _ ≤ ∑ j, ∑ Z ∈ Q,sparse6 G a (M j) Z := by
      refine sum_le_sum fun j _ => sparseRow6 q (ne j) ?_
      intro Z hz u hu v hv m
      have e := congrFun (h Z hz u hu v hv) j
      simpa [f,m] using e
    _ = ∑ V ∈ univ.image M, ∑ Z ∈ Q,sparse6 G a V Z :=
      by rw [sum_image inj.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg s fun V _ _ =>
      sum_nonneg fun W _ => sparseNonneg6 _ _ _ _

theorem larger6 {W Z : Block n} {t t' : ℝ}
    (h : shattered G a ((k:ℝ)^2)⁻¹ t W Z P Q)
    (wx : W ⊆ X) (zy : Z ⊆ Y) (q : t+1 ≤ t')
    (ge : ((k:ℝ) + 1)*W.card ≥ (k:ℝ)*X.card)
    (ge' : ((k:ℝ) + 1)*Z.card ≥ (k:ℝ)*Y.card)
    (hk : 0 < k) :
    ∃ P' Q', shattered G a (((k:ℝ)+1)^2)⁻¹ t' X Y P' Q' := by
  obtain ⟨p,z,u,v,l⟩ := h
  obtain ⟨P',p',s',c'⟩ := pad6 wx p
  obtain ⟨Q',z',s'',c''⟩ := pad6 zy z
  refine ⟨P',Q',p',z',?_,?_,?_⟩
  · exact (Nat.cast_le.mpr c').trans (by push_cast; linarith)
  · exact (Nat.cast_le.mpr c'').trans (by push_cast; linarith)
  calc
    _ ≤ ((k:ℝ)^2)⁻¹ * area W Z := by
      rw [inv_mul_le_iff₀ (by positivity),←mul_assoc,mul_comm _ (_⁻¹),
        mul_assoc,le_inv_mul_iff₀ (by positivity)]
      unfold area
      convert mul_le_mul ge ge' (by positivity) (by positivity) using 1 <;> ring
    _ ≤ ∑ V ∈ P, ∑ T ∈ Q, sparse6 G a V T := l
    _ ≤ ∑ V ∈ P, ∑ T ∈ Q', sparse6 G a V T :=
      sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg s'' fun _ _ _ => sparseNonneg6 _ _ _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg s' fun _ _ _ =>
      sum_nonneg fun _ _ => sparseNonneg6 _ _ _ _

variable {J : Graph (k+1)} {V : Pack n (k+1)}

noncomputable def tail6 (J : Graph (k+1)) : Graph k := J.comap Fin.succ

noncomputable def nbr6 (J : Graph (k+1)) (G : Graph n) (U : Pack n k)
    (v : Fin n) : Pack n k :=
  fun i => if J.Adj 0 i.succ then (U i).filter (G.Adj v) else U i

theorem nbrSub6 (J : Graph (k+1)) (G : Graph n) (U : Pack n k) (v : Fin n) :
    nbr6 J G U v ≤ U := by
  intro i
  unfold nbr6
  split
  · exact filter_subset _ _
  exact le_rfl

theorem join6 (dis : separate V) (sub : U ≤ Fin.tail V)
    (v : Fin n) (hv : v ∈ V 0) :
    ((box (nbr6 J G U v)).filter (embeds (tail6 J) G)).card ≤
      (((box V).filter (embeds J G)).filter fun f => f 0 = v).card := by
  let F := fun f : Fin k → Fin n => (Fin.cons v f : Fin (k+1) → Fin n)
  apply card_le_card_of_injOn F
  · intro f hf
    obtain ⟨m,inj,p⟩ := mem_filter.mp hf
    have mem (i) : f i ∈ V i.succ := sub i (nbrSub6 J G U v i (inBox.mp m i))
    have adj (i : Fin k) (e : J.Adj 0 i.succ) : G.Adj v (f i) := by
      have t := inBox.mp m i
      simp only [nbr6,ite_eq_left e,mem_filter] at t
      exact t.2
    have u : F f ∈ box V := by
      apply inBox.mpr
      intro i
      cases i using Fin.cases
      · exact hv
      simpa [F] using mem _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨u,?_,?_⟩,rfl⟩
    · intro i j eq
      by_contra h
      have w : F f i ∈ V j := eq.symm ▸ inBox.mp u j
      exact disjoint_left.mp (dis h) (inBox.mp u i) w
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (e.ne rfl).elim
    · simpa [F] using adj _ e
    · simpa [F] using (adj _ e.symm).symm
    · simpa [F] using p _ _ e
  intro f _ g _ h
  funext i
  simpa [F] using congrFun h i.succ

noncomputable def good6 (J : Graph (k+1)) (G : Graph n) (U : Pack n k)
    (a : ℝ) (X : Block n) : Block n :=
  X.filter fun v => ∀ i, a * (U i).card ≤ ((nbr6 J G U v i).card:ℝ)

theorem many6 {m : ℕ} (dis : separate V) (sub : U ≤ Fin.tail V)
    (sz : commonSize U m) (pm : 0 < m) (pa : 0 < a) (pb : 0 < b)
    (reg : regular (traces6 (tail6 J) G (Fin.tail V)) U a b) :
    ((good6 J G U a (V 0)).card:ℝ) * (b*(a*m)^k) ≤
      (((box V).filter (embeds J G)).card:ℝ) := by
  have d : separate (Fin.tail V) :=
    fun i j ne => dis (fun e => ne (Fin.succ_injective k e))
  let C := (box V).filter (embeds J G)
  let L := good6 J G U a (V 0)
  calc
    _ = ∑ _v ∈ L,b*(a*m)^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ L, ((C.filter fun f => f 0 = v).card:ℝ) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨h,t⟩ := mem_filter.mp hv
      let B := nbr6 J G U v
      have l (i) : a*m ≤ ((B i).card:ℝ) := by rw [←sz i]; exact t i
      have p := volPositive (A:=B) fun i =>
        Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (l i))
      have u := (le_div_iff₀ p).mp (reg B (nbrSub6 _ _ _ _) t)
      rw [count6 _ _ d ((nbrSub6 _ _ _ _).trans sub)] at u
      refine le_trans ?_ (u.trans (Nat.cast_le.mpr (join6 dis sub v h)))
      apply mul_le_mul_of_nonneg_left _ pb.le
      simpa [vol] using prod_le_prod₀ (f:=fun _ : Fin k => a * m) (s:=univ) (fun i _ => by positivity) (fun i _ => l i)
    _ ≤ _ := by
      rw [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (card_filter_le _ _)

noncomputable def poor6 (J : Graph (k+1)) (G : Graph n) (U : Pack n k)
    (a : ℝ) (X : Block n) (i : Fin k) : Block n :=
  if J.Adj 0 i.succ then X.filter fun v => deg6 G (U i) v < a * (U i).card else ∅

theorem missed6 (J : Graph (k+1)) (G : Graph n) (U : Pack n k)
    (lt : a < 1/4) (X : Block n) :
    (X.card:ℝ) ≤ ((good6 J G U a X).card:ℝ) + ∑ i, ((poor6 J G U a X i).card:ℝ) := by
  have cover : X ⊆ good6 J G U a X ∪ univ.biUnion (poor6 J G U a X) := by
    intro v hv
    by_cases h : ∀ i, a * (U i).card ≤ ((nbr6 J G U v i).card:ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
    push Not at h
    obtain ⟨i,hi⟩ := h
    have e : J.Adj 0 i.succ := by
      by_contra f
      simp only [nbr6,ite_eq_right f] at hi
      exact hi.not_ge (mul_le_of_le_one_left (by positivity) (by linarith))
    refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)
    rw [poor6,ite_eq_left e]
    exact mem_filter.mpr ⟨hv,by simpa only [nbr6,ite_eq_left e,deg6] using hi⟩
  have h := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  exact_mod_cast h

theorem pickEdge6 (J : Graph (k+1)) (G : Graph n) (M : Fin r → Pack n k)
    (m : Fin r → ℕ) (X : Block n) (pN : 0 < N) (sX : X.card = N)
    (lt : a < 1/4) (l : (N:ℝ)/((k:ℝ)+1) ≤ ∑ j,(m j:ℝ))
    (good : ∀ j, ((good6 J G (M j) a X).card:ℝ) < (N:ℝ)/((k:ℝ)+1))
    (hk : 0 < k) :
    ∃ i : Fin k, J.Adj 0 i.succ ∧
      (((k:ℝ)+1)^2)⁻¹ * ((N:ℝ)*N) ≤
      ∑ j, (m j:ℝ)*(X.filter fun u => deg6 G (M j i) u < a * (M j i).card).card := by
  let T := (((k:ℝ)+1)^2)⁻¹ * ((N:ℝ)*N)
  let W := fun i j => (m j:ℝ)*(poor6 J G (M j) a X i).card
  have e : ∑ _i : Fin k, T ≤ ∑ i, ∑ j,W i j := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm]
    calc
      _ = (N:ℝ)/((k:ℝ)+1) * ((N:ℝ)-N/((k:ℝ)+1)) := by
        unfold T
        field_simp
        ring
      _ ≤ (∑ j,(m j:ℝ)) * ((N:ℝ)-N/((k:ℝ)+1)) := by
        apply mul_le_mul_of_nonneg_right l
        exact sub_nonneg.mpr (div_le_self (by positivity) (by simp))
      _ ≤ _ := by
        rw [sum_mul]
        refine sum_le_sum fun j _ => ?_
        unfold W
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := missed6 J G (M j) lt X
        rw [sX] at h
        linarith [good j]
  obtain ⟨i,_,u⟩ := exists_le_of_sum_le ⟨⟨0,hk⟩,mem_univ _⟩ e
  have adj : J.Adj 0 i.succ := by
    by_contra h
    simp [W,poor6,h] at u
    exact (show 0 < T by unfold T; positivity).not_ge u
  exact ⟨i,adj,by simpa only [W,poor6,ite_eq_left adj] using u⟩

theorem deltaRange6 (hk : 0 < k) (pa : 0 < a) (lt : a < 1/4) :
    0 < deltaH k a ∧ deltaH k a ≤ 1/4 := by
  have y : (2:ℝ) ≤ 2/a := (le_div_iff₀ pa).mpr (by linarith)
  have t : (2:ℝ) ≤ (2/a)^(k^2) := y.trans <|
    le_self_pow₀ (by linarith) (by positivity)
  refine ⟨by unfold deltaH; positivity,?_⟩
  have h : (4:ℝ) ≤ (2:ℝ)^((2/a)^(k^2)) := by
    convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) t using 1
    norm_num
  simpa only [one_div,deltaH] using one_div_le_one_div_of_le (by norm_num) h

theorem exponent6 (hk : 0 < k) (pa : 0 < a) (lt : a < 1/4) :
    16*(k:ℝ)*(a⁻¹)^(k+1) ≤ (2/a)^(2*k+1) := by
  have l : (4:ℝ) ≤ a⁻¹ := (le_inv_comm₀ (by norm_num) pa).mpr (by linarith)
  have z : (4:ℝ) ≤ (a⁻¹)^k := l.trans (le_self_pow₀ (by linarith) hk.ne')
  have u : (2:ℝ) ≤ (2:ℝ)^k := le_self_pow₀ (by norm_num) hk.ne'
  have v : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self.le
  calc
    _ = 2 * k * 2 * 4 * (a⁻¹)^(k+1) := by ring
    _ ≤ 2 * (2:ℝ)^k * 2^k * (a⁻¹)^k * (a⁻¹)^(k+1) := by gcongr
    _ = _ := by rw [div_eq_mul_inv,mul_pow,show 2*k+1=k+(k+1) by omega,pow_add,pow_add]; ring

-- Logarithmic estimates retain some slack in the exponent.
theorem stepBound6 (hk : 0 < k) (pa : 0 < a) (lt : a < 1/4)
    (lc : 1/2 ≤ c) (_uc : c ≤ 1) (eb : b = deltaH k a / 2) :
    deltaH (k+1) a < b * (a*(factor k a b*c))^k / ((k:ℝ)+1) := by
  let u := (2/a)^(k^2) * Real.log 2
  let v := a⁻¹
  let L := v^(k+1) * u
  have L2 := Real.log_two_gt_d9
  have y : (2:ℝ) ≤ 2/a := (le_div_iff₀ pa).mpr (by linarith)
  have w : (2:ℝ) ≤ (2/a)^(k^2) := y.trans (le_self_pow₀ (by linarith) (by positivity))
  have e : 2 * Real.log 2 ≤ u := mul_le_mul_of_nonneg_right w (by linarith)
  have lu : 1 ≤ u := by linarith
  have pu : 0 < u := by linarith
  have lv : 1 ≤ v := by
    unfold v
    exact one_le_inv₀ pa |>.mpr (by linarith)
  have pv : 0 < v := by linarith
  have pc : 0 < c := by linarith
  have pd := (deltaRange6 hk pa lt).1
  have pb : 0 < b := by rw [eb];positivity
  have pf : 0 < factor k a b := by unfold factor; positivity
  have lb : -Real.log b ≤ 2*u := by
    rw [eb,Real.log_div pd.ne' (by norm_num),deltaH,Real.log_inv,
      Real.log_rpow (by norm_num)]
    unfold u at *
    linarith
  have la : -Real.log a ≤ v := by
    have h := Real.log_le_sub_one_of_pos pv
    unfold v at *
    rw [Real.log_inv] at h
    linarith
  have lf : -Real.log (factor k a b) ≤ 6*L := by
    calc
      _ = 3*v^k*(-Real.log b)*(-Real.log a) := by
        unfold factor v
        rw [Real.log_rpow pa,Real.log_inv,inv_pow]
        ring
      _ ≤ 3*v^k*(2*u)*v := by
        have h : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos pa.le (by linarith))
        gcongr
      _ = 6*L := by unfold L;rw [pow_succ];ring
  have uL : u ≤ L := le_mul_of_one_le_left pu.le (one_le_pow₀ lv)
  have vL : v ≤ L := (le_self_pow₀ lv (Nat.succ_ne_zero k)).trans
    (le_mul_of_one_le_right (by positivity) lu)
  have lc' : -Real.log c ≤ L := by
    have h := Real.log_le_log (by norm_num) lc
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have ab : -Real.log (a*(factor k a b*c)) ≤ 8*L := by
    rw [Real.log_mul pa.ne' (by positivity),Real.log_mul pf.ne' pc.ne']
    linarith
  have kr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pL : 0 < L := by positivity
  have kl : L ≤ k*L := le_mul_of_one_le_left pL.le kr
  have logk : Real.log (k+1:ℝ) ≤ k*L := by
    have t := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < k+1)
    linarith [le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ k) (lu.trans uL)]
  have rhs : -Real.log (deltaH (k+1) a) ≥ 16*k*L := by
    rw [deltaH,Real.log_inv,neg_neg,Real.log_rpow (by norm_num),
      show (k+1)^2=k^2+(2*k+1) by ring,pow_add]
    convert mul_le_mul_of_nonneg_right (exponent6 hk pa lt) pu.le using 1 <;>
      simp only [L,v,u] <;> ring
  apply (Real.log_lt_log_iff (by unfold deltaH; positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul pb.ne' (by positivity),
    Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left ab (Nat.cast_nonneg (α:=ℝ) k)]

theorem bounds6 (hk : 0 < k) (pa : 0 < a) (lt : a < 1/4)
    (lc : 1/2 ≤ c) (uc : c ≤ 1) (eb : b = deltaH k a / 2) :
    (2:ℝ)^(deltaH k a)⁻¹ + 1 ≤ (2:ℝ)^(deltaH (k+1) a)⁻¹ ∧
    deltaH (k+1) a ≤ factor k a b*c := by
  obtain ⟨pd,sd⟩ := deltaRange6 hk pa lt
  have p := (deltaRange6 (Nat.succ_pos k) pa lt).1
  have pc : 0 < c := by linarith
  have pb : 0 < b := by linarith
  have sb : b ≤ 1 := by linarith
  have pf : 0 < factor k a b := by unfold factor; positivity
  have sf : factor k a b ≤ 1 := Real.rpow_le_one pa.le (by linarith)
    (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_inv₀ pb).mpr sb)))
  let t := a*(factor k a b*c)
  have pt : 0 < t := by positivity
  have ts : t ≤ factor k a b*c := mul_le_of_le_one_left (by positivity) (by linarith)
  have tt := ts.trans ((mul_le_of_le_one_right pf.le uc).trans sf)
  have low : deltaH (k+1) a ≤ b*t^k := (stepBound6 hk pa lt lc uc eb).le.trans
    (div_le_self (by positivity) (by simp))
  constructor
  · have s := low.trans (mul_le_of_le_one_right pb.le (pow_le_one₀ pt.le tt))
    have e : (deltaH k a)⁻¹+1 ≤ (deltaH (k+1) a)⁻¹ := by
      have h := one_div_le_one_div_of_le p s
      rw [eb, one_div, one_div, inv_div] at h
      have h' := (one_le_inv₀ pd).mpr (by linarith)
      rw [div_eq_mul_inv] at h
      linarith
    calc
      _ ≤ (2:ℝ)^((deltaH k a)⁻¹+1) := by
        rw [Real.rpow_add (by norm_num),Real.rpow_one]
        linarith [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (inv_nonneg.mpr pd.le)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) e
  exact low.trans ((mul_le_of_le_one_left (by positivity) sb).trans
    ((pow_le_of_le_one pt.le tt hk.ne').trans ts))

theorem partitionBound6 {d : ℝ} (pd : 0 < d) (pN : 0 < N)
    {m : Fin r → ℕ} (ms : ∀ j, d*N ≤ (m j:ℝ)) (tot : ∑ j,(m j:ℝ) ≤ N)
    (l : P.card ≤ r+1) (u : Q.card ≤ 2^r) :
    (P.card:ℝ) ≤ (2:ℝ)^d⁻¹ ∧ (Q.card:ℝ) ≤ (2:ℝ)^d⁻¹ := by
  have z : (r:ℝ) ≤ d⁻¹ := by
    have h : ∑ _j : Fin r,d*N ≤ ∑ j,(m j:ℝ) := sum_le_sum fun i _ => ms i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc] at h
    rw [←one_div,le_div_iff₀ pd]
    exact le_of_mul_le_mul_right (by simpa using h.trans tot : (r:ℝ)*d*N ≤ 1*N)
      (by positivity)
  have t := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) z
  rw [Real.rpow_natCast] at t
  have y : P.card ≤ 2^r := l.trans Nat.lt_two_pow_self
  exact ⟨le_trans (by exact_mod_cast y) t,le_trans (by exact_mod_cast u) t⟩

def result6 (H : Graph k) (G : Graph n) (a : ℝ) (A : Pack n k) : Prop :=
  ∃ i j, H.Adj i j ∧ ∃ P Q, shattered G a ((k:ℝ)^2)⁻¹ ((2:ℝ)^(deltaH k a)⁻¹) (A i) (A j) P Q

theorem restrict6 (H : Graph k) (G : Graph n) (dis : separate A)
    (sz : commonSize A N) (pN : 0 < N) (pc : 0 < c)
    (bad : ¬regular (traces6 H G A) A c (deltaH k a)) :
    ∃ U : Pack n k, ∃ m : ℕ, U ≤ A ∧ commonSize U m ∧ 0 < m ∧ c*N ≤ (m:ℝ) ∧
      (((box U).filter (embeds H G)).card:ℝ) ≤ deltaH k a * m^k := by
  unfold regular at bad
  push Not at bad
  obtain ⟨B,sub,ge,low⟩ := bad
  let m := ⌈c*N⌉₊
  have e : c*N ≤ (m:ℝ) := Nat.le_ceil _
  have pm : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) e)
  have l (i) : 1 ≤ m ∧ m ≤ (B i).card :=
    ⟨pm,Nat.ceil_le.mpr (by rw [←sz i];exact ge i)⟩
  obtain ⟨_,U,_,s,w,_,lt⟩ := pickSize (traces6 H G A) B (fun _ => m) l
  have u : commonSize U m := fun i => (w i).2
  refine ⟨U,m,s.trans sub,u,pm,e,?_⟩
  have h := lt.trans low.le
  unfold den at h
  rw [count6 H G dis (s.trans sub),volume6 u] at h
  exact (div_le_iff₀ (by positivity)).mp h

theorem lift6 (hk : 0 < k) (sz : commonSize V N) {m : ℕ}
    (sub : U ≤ Fin.tail V) (sz' : commonSize U m)
    (gm : (k:ℝ)/(k+1)*N ≤ (m:ℝ))
    (pow : (2:ℝ)^(deltaH k a)⁻¹+1 ≤ (2:ℝ)^(deltaH (k+1) a)⁻¹)
    (old : result6 (tail6 J) G a U) : result6 J G a V := by
  obtain ⟨i,j,e,P,Q,p⟩ := old
  have l (x : Fin k) : ((k:ℝ)+1)*(U x).card ≥ (k:ℝ)*(V x.succ).card := by
    rw [sz' x,sz x.succ]
    rw [div_mul_eq_mul_div] at gm
    simpa [mul_comm] using (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mp gm
  refine ⟨i.succ,j.succ,e,?_⟩
  rw [Nat.cast_succ]
  exact larger6 p (sub i) (sub j) pow (l i) (l j) hk

theorem few6 {m : ℕ} (sz : commonSize U m)
    (sub : U ≤ Fin.tail V) (dis : separate V) (pN : 0 < N) (pc : 0 < c)
    (pa : 0 < a) (pb : 0 < b) (big : factor k a b*c*N ≤ (m:ℝ))
    (reg : regular (traces6 (tail6 J) G (Fin.tail V)) U a b)
    (step : deltaH (k+1) a < b * (a*(factor k a b*c))^k / ((k:ℝ)+1))
    (few : (((box V).filter (embeds J G)).card:ℝ) ≤ deltaH (k+1) a*N^(k+1)) :
    ((good6 J G U a (V 0)).card:ℝ) < (N:ℝ)/((k:ℝ)+1) := by
  have pf : 0 < factor k a b := by unfold factor; positivity
  have pm : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) big)
  by_contra! le
  have h := (many6 dis sub sz pm pa pb reg).trans few
  apply (lt_irrefl (deltaH (k+1) a * N^(k+1)))
  calc
    _ < b * (a*(factor k a b*c))^k / ((k:ℝ)+1) * N^(k+1) :=
      mul_lt_mul_of_pos_right step (by positivity)
    _ = (N:ℝ)/((k:ℝ)+1) * (b*(a*(factor k a b*c*N))^k) := by ring
    _ ≤ _ := le_trans (by gcongr) h

theorem total6 {M : Fin r → Pack n k} {R : Pack n k} {m : Fin r → ℕ}
    (hk : 0 < k) (sz : commonSize A N) (de : decomposition A R M)
    (small : ∀ i, ((R i).card:ℝ) < (k:ℝ)/(k+1)*N) (s : ∀ j,commonSize (M j) (m j)) :
    (N:ℝ)/((k:ℝ)+1) ≤ ∑ j,(m j:ℝ) ∧ ∑ j,(m j:ℝ) ≤ N := by
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨pw,d,e⟩ := de i
  have t : ((R i).card:ℝ) + ∑ j,(m j:ℝ) = N := by
    have l := congrArg Finset.card e
    rw [sz i,card_union_of_disjoint d,card_biUnion (fun _ _ _ _ ne => pw ne)] at l
    simp only [fun j => s j i] at l
    exact_mod_cast l.symm
  have h := small i
  have u : (N:ℝ)/((k:ℝ)+1)+(k:ℝ)/(k+1)*N=N := by field_simp;ring
  constructor
  · linarith
  linarith [Nat.cast_nonneg (α:=ℝ) (R i).card]

theorem matched6 (hk : 0 < k) (sz : commonSize V N) (dis : separate V) (pN : 0 < N)
    (pa : 0 < a) (lt : a < 1/4) (pb : 0 < b) (ec : c = (k:ℝ)/(k+1))
    (step : deltaH (k+1) a < b * (a*(factor k a b*c))^k / ((k:ℝ)+1))
    (gd : deltaH (k+1) a ≤ factor k a b*c)
    (mat : matching (traces6 (tail6 J) G (Fin.tail V)) (Fin.tail V) N a b c)
    (few : (((box V).filter (embeds J G)).card:ℝ) ≤ deltaH (k+1) a*N^(k+1)) :
    result6 J G a V := by
  obtain ⟨r,_,R,M,data,reg⟩ := mat
  choose m same big using fun j => (reg j).1
  have pc : 0 < c := by rw [ec]; positivity
  have sub (j) : M j ≤ Fin.tail V := by
    intro i
    rw [(data i).2.2.2]
    exact fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)
  have sm (i) : ((R i).card:ℝ) < (k:ℝ)/(k+1)*N := ec ▸ (data i).1
  have de : decomposition (Fin.tail V) R M := fun i => (data i).2
  obtain ⟨l,u⟩ := total6 hk (fun i => sz i.succ) de sm same
  have good (j) := few6 (same j) (sub j) dis pN pc pa pb (big j) (reg j).2 step few
  obtain ⟨i,adj,v⟩ := pickEdge6 J G M m (V 0) pN (sz 0) lt l good hk
  have pd := (deltaRange6 (Nat.succ_pos k) pa lt).1
  have ms (j) : deltaH (k+1) a * N ≤ (m j:ℝ) :=
    (mul_le_mul_of_nonneg_right gd (by positivity)).trans (big j)
  have ne (j) : (M j i).Nonempty := by
    rw [←card_pos,same j i]
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (ms j))
  obtain ⟨P,Q,p,q,p',q',z⟩ := score6 (fun j => M j i)
    (X:=V i.succ) (fun j => sub j i) ne (de i).1 G a (V 0)
  obtain ⟨bp,bq⟩ := partitionBound6 pd pN ms u p' q'
  refine ⟨i.succ,0,adj.symm,P,Q,p,q,bp,bq,?_⟩
  rw [area,sz i.succ,sz 0,Nat.cast_succ]
  apply le_trans v
  simpa only [sparse6,fun j => same j i] using z

theorem single6 (H : Graph 1) (G : Graph n) {B : Pack n 1} (sz : commonSize B N)
    (pa : 0 < a) (lt : a < 1/4) (pN : 0 < N)
    (few : (((box B).filter (embeds H G)).card:ℝ) ≤ deltaH 1 a * N^1) : False := by
  have every (f : Fin 1 → Fin n) : embeds H G f :=
    ⟨fun x y _ => Subsingleton.elim x y,
      fun x y h => (h.ne (Subsingleton.elim x y)).elim⟩
  rw [filter_true_of_mem (fun f _ => every f),boxSize,volume6 sz] at few
  have h := (deltaRange6 (by decide : 0 < 1) pa lt).2
  exact (mul_lt_of_lt_one_left (by positivity) (by linarith : deltaH 1 a < 1)).not_ge few

-- [REPAIR] IMPLICIT_GUARD h > 0 and N > 0 in the frozen statement make h⁻² and the block densities meaningful (L146–148,269–272). TYPO_FIX in the induction at L287–288 counts copies on W, the sets just chosen by averaging, before extending their partitions to V as in L289–292.
theorem prove_claim_6 : Audit.A8325.claim_6 := by
  intro h
  induction h with
  | zero => intro pos; omega
  | succ k ih =>
    intro _ J a pa lt n G V N pN sz dis few
    change result6 J G a V
    by_cases hk : 0 < k
    · let b := deltaH k a / 2
      let c := (k:ℝ)/(k+1)
      let B : Pack n k := Fin.tail V
      let E := traces6 (tail6 J) G B
      have s : commonSize B N := fun i => sz i.succ
      have d : separate B := fun i j ne => dis (fun e => ne (Fin.succ_injective k e))
      have lc : 1/2 ≤ c :=
        (le_div_iff₀ (by positivity : (0:ℝ) < k+1)).mpr
          (by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk])
      have uc : c ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mpr (by linarith)
      have pc : 0 < c := by linarith
      obtain ⟨pd,sd⟩ := deltaRange6 hk pa lt
      have q : params a b := ⟨pa,lt,by unfold b;positivity,by unfold b;linarith⟩
      obtain ⟨pow,gd⟩ := bounds6 hk pa lt lc uc (rfl : b = deltaH k a / 2)
      by_cases reg : regular E B c (deltaH k a)
      · have mat := matchingForFraction hk (uniform6 (tail6 J) G B) pN s d q pc uc
          (by unfold b; linarith) reg
        exact matched6 hk sz dis pN pa lt q.2.2.1 rfl (stepBound6 hk pa lt lc uc rfl) gd mat few
      obtain ⟨U,m,sub,u,pm,gm,low⟩ := restrict6 (tail6 J) G d s pN pc reg
      have du : separate U := fun i j ne => (d ne).mono (sub i) (sub j)
      exact lift6 hk sz sub u gm pow (ih hk (tail6 J) a pa lt n G U m pm u du low)
    have eq : k = 0 := by omega
    subst k
    exact (single6 J G sz pa lt pN few).elim

end Sub.S10387
