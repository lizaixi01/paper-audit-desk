import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10963

open Audit.A9084 MvPolynomial Finset
open scoped Classical

-- Count monomials directly. The argument below uses finite-dimensional
-- interpolation in three variables, without choosing a projection.

noncomputable def cut3 (d : ℕ) := restrictTotalDegree (Fin 3) ℝ d

instance finite_cut3 (d : ℕ) : Module.Finite ℝ (cut3 d) := by
  unfold cut3
  infer_instance

lemma mem_cut3 (d : ℕ) (p : Poly3) : p ∈ cut3 d ↔ p.totalDegree ≤ d :=
  mem_restrictTotalDegree _ _ _

lemma size_cut3 (d : ℕ) : Module.finrank ℝ (cut3 d) = (d+3).choose 3 := by
  let F := fun k : ℕ => (univ : Finset (Fin 3)).finsuppAntidiag k
  let E := (range (d+1)).biUnion F
  have eq : cut3 d = restrictSupport ℝ (↑E : Set (Fin 3 →₀ ℕ)) := by
    unfold cut3 restrictTotalDegree
    congr 1
    ext v
    simp only [E,F,Set.mem_ofPred_eq,mem_coe,mem_biUnion,mem_range,mem_finsuppAntidiag',
      subset_univ,and_true]
    simp
  have hd : (↑(range (d+1)) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact hij ((mem_finsuppAntidiag'.mp hi).1.symm.trans (mem_finsuppAntidiag'.mp hj).1)
  rw [eq, Module.finrank_eq_card_basis (basisRestrictSupport ℝ (↑E : Set (Fin 3 →₀ ℕ)))]
  change Fintype.card (↥E) = _
  rw [Fintype.card_coe,card_biUnion hd]
  refine Eq.trans ?_ (Nat.sum_range_add_choose d 2)
  refine sum_congr rfl fun k _ => ?_
  unfold F
  rw [card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin,show 3+k-1=k+2 by omega,
    ← Nat.choose_symm (show k ≤ k+2 by omega),Nat.add_sub_cancel_left]

lemma cubic_cut3 (d : ℕ) :
    6 * Module.finrank ℝ (cut3 d) = (d+1)*(d+2)*(d+3) := by
  rw [size_cut3, show 6=Nat.factorial 3 by decide, ← Nat.ascFactorial_eq_factorial_mul_choose]
  simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero]
  ring

-- Every relation p a = q b between coprime polynomials is a
-- simultaneous multiple of the pair (q,p).

noncomputable def difference3 (d : ℕ) (p q : Poly3) :
    ((cut3 (d+q.totalDegree)) × (cut3 (d+p.totalDegree))) →ₗ[ℝ]
      cut3 (d+p.totalDegree+q.totalDegree) where
  toFun x := ⟨p*x.1.val-q*x.2.val, by
    rw [mem_cut3]
    apply (totalDegree_sub _ _).trans
    have h1 := (mem_cut3 _ _).mp x.1.property
    have h2 := (mem_cut3 _ _).mp x.2.property
    exact max_le ((totalDegree_mul _ _).trans (by omega))
      ((totalDegree_mul _ _).trans (by omega))⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    change p*(x.1.val+y.1.val)-q*(x.2.val+y.2.val)=
      (p*x.1.val-q*x.2.val)+(p*y.1.val-q*y.2.val)
    ring
  map_smul' := by
    intro c x
    apply Subtype.ext
    change p*(c • x.1.val)-q*(c • x.2.val) = c • (p*x.1.val-q*x.2.val)
    simp only [smul_eq_C_mul]
    ring

noncomputable def multiples3 (d : ℕ) (p : Poly3) :
    cut3 d →ₗ[ℝ] cut3 (d+p.totalDegree) where
  toFun x := ⟨p*x.val,by
    rw [mem_cut3]
    exact (totalDegree_mul _ _).trans (by
      rw [Nat.add_comm]
      exact Nat.add_le_add_right ((mem_cut3 _ _).mp x.property) _)⟩
  map_add' := fun x y => Subtype.ext (mul_add p x.val y.val)
  map_smul' := fun c x => Subtype.ext (mul_smul_comm c p x.val)

lemma relation_bound (d : ℕ) {p q : Poly3} (hq : q ≠ 0)
    (hc : IsRelPrime p q) :
    Module.finrank ℝ (LinearMap.ker (difference3 d p q)) ≤ Module.finrank ℝ (cut3 d) := by
  let M := (multiples3 d q).prod (multiples3 d p)
  apply le_trans _ M.finrank_range_le
  apply Submodule.finrank_mono
  rintro ⟨a,b⟩ hab
  have eq : p*a.val = q*b.val :=
    sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hab))
  obtain ⟨c,hc'⟩ := hc.symm.dvd_of_dvd_mul_left (show q ∣ p*a.val from ⟨b.val,eq⟩)
  have eq' : b.val = p*c := by
    apply mul_left_cancel₀ hq
    rw [← eq,hc']
    ring
  have he : c ∈ cut3 d := by
    rw [mem_cut3]
    by_cases hz : c = 0
    · simp [hz]
    have h := (mem_cut3 _ _).mp a.property
    rw [hc',totalDegree_mul_of_isDomain hq hz] at h
    omega
  exact ⟨⟨c,he⟩,Prod.ext (Subtype.ext hc'.symm) (Subtype.ext eq'.symm)⟩

noncomputable def sample3 {J : Type} (d : ℕ) (u : J → Vec 3) :
    cut3 d →ₗ[ℝ] (J → ℝ) where
  toFun x := fun j => eval (u j) x.val
  map_add' x y := by funext j; exact map_add (eval (u j)) x.val y.val
  map_smul' c x := by
    funext j
    change eval (u j) (c • x.val) = c * eval (u j) x.val
    rw [smul_eq_C_mul,map_mul,eval_C]

lemma difference_dim (d m n r : ℕ)
    (h : Module.finrank ℝ (cut3 (d+n)) + Module.finrank ℝ (cut3 (d+m)) + r ≤
       Module.finrank ℝ (cut3 (d+m+n)) + Module.finrank ℝ (cut3 d)) :
    r ≤ m*n*(d+m+n+2) := by
  have t := Nat.mul_le_mul_left 6 h
  simp only [Nat.mul_add, cubic_cut3] at t
  nlinarith only [t,show 0 ≤ m*m*n by positivity,show 0 ≤ m*n*n by positivity]

lemma sample_cap {J : Type} [Fintype J] (d : ℕ) (p q : Poly3)
    (hq : q ≠ 0) (hc : IsRelPrime p q) (u : J → Vec 3)
    (hv : ∀ j, eval (u j) p = 0 ∧ eval (u j) q = 0)
    (onto : Function.Surjective (sample3 (d+p.totalDegree+q.totalDegree) u)) :
    Fintype.card J ≤ p.totalDegree*q.totalDegree*(d+p.totalDegree+q.totalDegree+2) := by
  let F := difference3 d p q
  let E := sample3 (d+p.totalDegree+q.totalDegree) u
  have le : LinearMap.range F ≤ LinearMap.ker E := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    rw [LinearMap.mem_ker]
    funext j
    change eval (u j) (p*a.val-q*b.val) = 0
    rw [map_sub,map_mul,map_mul,(hv j).1,(hv j).2,zero_mul,zero_mul,sub_zero]
  have hF := F.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hF
  have hE := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective E from onto),finrank_top,
    Module.finrank_fintype_fun_eq_card] at hE
  apply difference_dim
  rw [← hF,← hE]
  have r : Module.finrank ℝ (LinearMap.ker F) ≤ Module.finrank ℝ (cut3 d) :=
    relation_bound d hq hc
  have s := Submodule.finrank_mono le
  omega

lemma span_of_line (L : GeoLine 3) :
    ∃ u v : Vec 3, v ≠ 0 ∧ ∀ x : Vec 3, x ∈ L.val ↔ ∃ t : ℝ, x = u + t • v := by
  have ne : L.val ≠ ⊥ := by
    intro h
    have z := L.property
    rw [h,AffineSubspace.direction_bot] at z
    simp at z
  obtain ⟨u,hu⟩ := (L.val.nonempty_iff_ne_bot).mpr ne
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ L.val.direction by rw [L.property];decide)
  have nz : v.val ≠ 0 := fun e => hv (Subtype.ext e)
  refine ⟨u,v.val,nz,fun x => ⟨fun hx => ?_,?_⟩⟩
  · let z : L.val.direction := ⟨x-u,AffineSubspace.vsub_mem_direction hx hu⟩
    have h : z ∈ Submodule.span ℝ ({v} : Set L.val.direction) := by
      rw [(finrank_eq_one_iff_of_ne_zero v hv).mp L.property]
      trivial
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    have e : t • v.val = x-u := congrArg Subtype.val ht
    exact ⟨t,by rw [e, add_sub_cancel]⟩
  · rintro ⟨t,rfl⟩
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (L.val.direction.smul_mem t v.property) hu

lemma direction_line (l : GeoLine 3) {x y : Vec 3} (hx : x ∈ l.val) (hy : y ∈ l.val)
    (hn : x ≠ y) : Submodule.span ℝ ({x-y} : Set (Vec 3)) = l.val.direction := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (AffineSubspace.vsub_mem_direction hx hy)
  rw [finrank_span_singleton (sub_ne_zero.mpr hn),l.property]

lemma finite_inter_lines {l k : GeoLine 3} (hne : l ≠ k) :
    ((l.val : Set (Vec 3)) ∩ (k.val : Set (Vec 3))).Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  by_contra hn
  apply hne
  apply Subtype.ext
  apply (AffineSubspace.eq_iff_direction_eq_of_mem hx.1 hx.2).mpr
  exact (direction_line l hx.1 hy.1 hn).symm.trans (direction_line k hx.2 hy.2 hn)

lemma line_infinite (l : GeoLine 3) : (l.val : Set (Vec 3)).Infinite := by
  obtain ⟨u,v,hv,f⟩ := span_of_line l
  let g := fun t : ℝ => u+t • v
  have hi : Function.Injective g := fun _ _ h => smul_left_injective ℝ hv (add_left_cancel h)
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective hi)
  rintro _ ⟨t,rfl⟩
  exact (f _).mpr ⟨t,rfl⟩

lemma private_points (L : Finset (GeoLine 3)) (r : ℕ) (l : ↥L) :
    ∃ f : Fin r → Vec 3, Function.Injective f ∧
      (∀ i, f i ∈ l.val.val) ∧ ∀ i, ∀ k : ↥L, k ≠ l → f i ∉ k.val.val := by
  let S := fun k : GeoLine 3 => (l.val.val : Set (Vec 3)) ∩ (k.val : Set (Vec 3))
  let J := L.erase l.val
  have hfin : (⋃ k ∈ (↑J : Set (GeoLine 3)), S k).Finite :=
    J.finite_toSet.biUnion (fun _ hk => finite_inter_lines (mem_erase.mp hk).1.symm)
  have hu := (line_infinite l.val).sdiff hfin
  let a := Set.Infinite.natEmbedding _ hu
  refine ⟨fun i => (a i.val).val,fun i j h =>
    Fin.ext (a.injective (Subtype.ext h)),fun i => (a i.val).property.1,?_⟩
  intro i k hkl hk
  apply (a i.val).property.2
  exact Set.mem_iUnion₂.mpr ⟨k.val,mem_erase.mpr ⟨fun he => hkl (Subtype.ext he),k.property⟩,
    (a i.val).property.1,hk⟩

-- Affine separators with value one at the designated sample.
lemma normalized3 {x : Vec 3} {s : Set (Vec 3)} (f : Poly3) (hf : f.totalDegree ≤ 1)
    (he : eval x f ≠ 0) (hs : ∀ y ∈ s, eval y f = 0) :
    ∃ g : Poly3, g.totalDegree ≤ 1 ∧ eval x g = 1 ∧ ∀ y ∈ s, eval y g = 0 := by
  refine ⟨(eval x f)⁻¹ • f,(totalDegree_smul_le _ _).trans hf,?_,?_⟩
  · rw [smul_eq_C_mul,map_mul,eval_C,inv_mul_cancel₀ he]
  · intro y hy
    rw [smul_eq_C_mul,map_mul,hs y hy,mul_zero]

lemma small_coordinate (i : Fin 3) (a : ℝ) :
    ((X i-C a : Poly3)).totalDegree ≤ 1 := by
  apply (totalDegree_sub _ _).trans
  simp

lemma separate_point {x y : Vec 3} (h : x ≠ y) :
    ∃ f : Poly3, f.totalDegree ≤ 1 ∧ eval x f = 1 ∧ eval y f = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have he : eval x (X i-C (y i)) ≠ 0 := by simp [hi,sub_ne_zero]
  obtain ⟨f,hf,hx,hy⟩ := normalized3 (s:={y}) _ (small_coordinate i (y i)) he
    (by rintro z rfl';simp only [Set.mem_singleton_iff] at rfl';subst z;simp)
  exact ⟨f,hf,hx,hy y rfl⟩

lemma separate_line {x : Vec 3} {l : GeoLine 3} (h : x ∉ l.val) :
    ∃ f : Poly3, f.totalDegree ≤ 1 ∧ eval x f = 1 ∧ ∀ y ∈ l.val, eval y f = 0 := by
  obtain ⟨u,v,hv,t⟩ := span_of_line l
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  have ne : x ≠ u + ((x j-u j)/v j) • v := fun e => h ((t x).mpr ⟨_,e⟩)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi
  let g : Poly3 := (v j) • (X i-C (u i)) - (v i) • (X j-C (u j))
  have dg : g.totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_smul_le _ _).trans (small_coordinate _ _))
      ((totalDegree_smul_le _ _).trans (small_coordinate _ _)))
  have eg (z : Vec 3) : eval z g = v j*(z i-u i)-v i*(z j-u j) := by
    simp [g,smul_eq_C_mul]
  apply normalized3 g dg
  · rw [eg]
    intro eq
    apply hi
    field_simp
    linear_combination eq
  · intro y hy
    obtain ⟨c,rfl⟩ := (t y).mp hy
    simp only [eg,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

lemma degree_product3 {J : Type} (I : Finset J) (f : J → Poly3)
    (h : ∀ j ∈ I, (f j).totalDegree ≤ 1) : (∏ j ∈ I, f j).totalDegree ≤ I.card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,add_comm]
    apply (totalDegree_mul _ _).trans
    exact Nat.add_le_add (h a (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

variable {L : Finset (GeoLine 3)} {r : ℕ}

lemma unit_sample (v : ↥L → Fin r → Vec 3)
    (hi : ∀ l, Function.Injective (v l)) (hm : ∀ l i, v l i ∈ l.val.val)
    (hne : ∀ l i k, k ≠ l → v l i ∉ k.val.val)
    (l : ↥L) (i : Fin r) :
    ∃ f : Poly3, f.totalDegree ≤ L.card + r ∧ eval (v l i) f = 1 ∧
      ∀ y : ↥L × Fin r, y ≠ (l,i) → eval (v y.1 y.2) f = 0 := by
  have a (k : ↥L) : ∃ f : Poly3, f.totalDegree ≤ 1 ∧ eval (v l i) f = 1 ∧
      (k ≠ l → ∀ y ∈ k.val.val, eval y f = 0) := by
    by_cases hk : k = l
    · exact ⟨1,by simp,by simp,fun h => (h hk).elim⟩
    obtain ⟨f,d,e,w⟩ := separate_line (hne l i k hk)
    exact ⟨f,d,e,fun _ => w⟩
  have b (j : Fin r) : ∃ f : Poly3, f.totalDegree ≤ 1 ∧ eval (v l i) f = 1 ∧
      (j ≠ i → eval (v l j) f = 0) := by
    by_cases hj : j = i
    · exact ⟨1,by simp,by simp,fun h => (h hj).elim⟩
    obtain ⟨f,d,e,w⟩ := separate_point ((hi l).ne (Ne.symm hj))
    exact ⟨f,d,e,fun _ => w⟩
  choose A da ea za using a
  choose B db eb zb using b
  refine ⟨(∏ k,A k)*(∏ j,B j),?_,?_,?_⟩
  · apply (totalDegree_mul _ _).trans
    have ax := degree_product3 univ A (fun k _ => da k)
    have bx := degree_product3 univ B (fun j _ => db j)
    rw [card_univ,Fintype.card_coe] at ax
    rw [card_univ,Fintype.card_fin] at bx
    exact Nat.add_le_add ax bx
  · simp only [map_mul,map_prod,ea,eb,prod_const_one,mul_one]
  · rintro ⟨k,j⟩ hk
    rw [map_mul,map_prod,map_prod]
    by_cases h : k = l
    · subst k
      have hj : j ≠ i := fun e => hk (by rw [e])
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (zb j hj))
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ k) (za k h _ (hm k j))) _

lemma interpolate3 {J : Type} [Fintype J] (d : ℕ) (v : J → Vec 3)
    (h : ∀ i, ∃ p : Poly3, p.totalDegree ≤ d ∧ eval (v i) p = 1 ∧
      ∀ j, j ≠ i → eval (v j) p = 0) :
    Function.Surjective (sample3 d v) := by
  choose f df ef zf using h
  let b := fun i => (⟨f i,(mem_cut3 _ _).mpr (df i)⟩ : cut3 d)
  intro w
  refine ⟨∑ i, w i • b i,?_⟩
  rw [map_sum]
  funext j
  rw [Finset.sum_apply, sum_eq_single j]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change w j * eval (v j) (f j) = _
    rw [ef,mul_one]
  · intro i _ hn
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change w i * eval (v j) (f i) = _
    rw [zf i j (Ne.symm hn),mul_zero]
  · exact fun h' => (h' (mem_univ j)).elim

lemma line_interpolation3 (L : Finset (GeoLine 3)) (r d : ℕ) (hd : L.card + r ≤ d) :
    ∃ u : ↥L × Fin r → Vec 3, (∀ j, u j ∈ j.1.val.val) ∧
      Function.Surjective (sample3 d u) := by
  choose v hi hm hn using private_points L r
  refine ⟨fun j => v j.1 j.2,fun j => hm _ _,interpolate3 _ _ ?_⟩
  rintro ⟨l,i⟩
  obtain ⟨p,d',hp,hz⟩ := unit_sample v hi hm hn l i
  exact ⟨p,d'.trans hd,hp,hz⟩

-- No general-position hypothesis. The number of samples on each line
-- is chosen after fixing the line family. The zero polynomial is allowed.

lemma bezout_card3 (p q : Poly3) (L : Finset (GeoLine 3))
    (h : ∀ l ∈ L, lineSubsetZero p l ∧ lineSubsetZero q l)
    (hc : IsRelPrime p q) :
    L.card ≤ p.totalDegree * q.totalDegree := by
  by_contra! lt
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt lt)
  have nq : q ≠ 0 := by
    intro eq
    have unit : IsUnit p := hc (dvd_refl p) (by rw [eq];exact dvd_zero p)
    obtain ⟨x,hx⟩ := (line_infinite l).nonempty
    exact (unit.map (eval x)).ne_zero ((h l hl).1 x hx)
  let d := L.card + (L.card + 2)^2
  let r := (L.card+2)^2 + p.totalDegree + q.totalDegree
  have eq : d+p.totalDegree+q.totalDegree = L.card+r := by unfold d r;omega
  obtain ⟨u,hu,onto⟩ := line_interpolation3 L r _ eq.ge
  have hv (j : ↥L × Fin r) : eval (u j) p = 0 ∧ eval (u j) q = 0 :=
    ⟨(h _ j.1.property).1 _ (hu j),(h _ j.1.property).2 _ (hu j)⟩
  have cap := sample_cap d p q nq hc u hv onto
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,eq] at cap
  have t : p.totalDegree*q.totalDegree*(L.card+2) < r := by
    unfold r
    nlinarith only [Nat.mul_le_mul_right (L.card+2) lt.le,Nat.zero_le L.card,
      Nat.zero_le p.totalDegree,Nat.zero_le q.totalDegree]
  nlinarith only [t,cap,Nat.mul_le_mul_right r (Nat.succ_le_of_lt lt)]

-- A squarefree polynomial has, for each prime factor, some first
-- derivative avoiding that factor. Work directly with coefficients.

lemma degree_drop3 (p : Poly3) (i : Fin 3) (hne : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  rw [totalDegree_eq]
  obtain ⟨m,hm,eq⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hne)
    (fun s => s.toMultiset.card)
  rw [eq]
  have h := mem_support_iff.mp hm
  rw [coeff_pderiv] at h
  have ht : m + Finsupp.single i 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul h)
  have u := le_totalDegree ht
  change (m + Finsupp.single i 1).sum (fun _ => id) ≤ p.totalDegree at u
  rw [← Finsupp.card_toMultiset, Finsupp.toMultiset_add,Multiset.card_add,Finsupp.toMultiset_single,one_smul,
    Multiset.card_singleton] at u
  exact u

lemma prime_derivative (p : Poly3) (hp : Prime p) :
    ∃ i : Fin 3, ¬ p ∣ pderiv i p := by
  have ne : p.vars.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    have hh := vars_eq_empty_iff_eq_C.mp he
    have hc : p.coeff 0 ≠ 0 := by
      intro e
      exact hp.ne_zero (hh.trans (by rw [e,map_zero]))
    exact hp.not_isUnit (hh.symm ▸ (isUnit_iff_ne_zero.mpr hc).map (C (σ:=Fin 3)))
  obtain ⟨i,hi⟩ := ne
  obtain ⟨d,hd,hdi⟩ := (mem_vars_iff_mem_support i).mp hi
  have le : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi))
  have e : (pderiv i p).coeff (d-Finsupp.single i 1) ≠ 0 := by
    rw [coeff_pderiv,tsub_add_cancel_of_le le]
    exact mul_ne_zero (mem_support_iff.mp hd) (by positivity)
  have nz := support_nonempty.mp ⟨_,mem_support_iff.mpr e⟩
  refine ⟨i,?_⟩
  rintro ⟨b,hb⟩
  have nb : b ≠ 0 := fun eq => nz (by rw [hb,eq,mul_zero])
  have hd' := degree_drop3 p i nz
  rw [hb,totalDegree_mul_of_isDomain hp.ne_zero nb] at hd'
  omega

lemma squarefree_derivative {p b : Poly3} (hs : Squarefree p) (hb : Prime b) (hp : b ∣ p) :
    ∃ i : Fin 3, ¬ b ∣ pderiv i p := by
  obtain ⟨c,rfl⟩ := hp
  have hc : ¬ b ∣ c := by
    intro d
    exact hb.not_isUnit (hs b (mul_dvd_mul_left b d))
  obtain ⟨i,hi⟩ := prime_derivative b hb
  refine ⟨i,fun he => ?_⟩
  rw [pderiv_mul] at he
  have h : b ∣ pderiv i b * c := (dvd_add_left (dvd_mul_right b (pderiv i c))).mp he
  exact (hb.dvd_or_dvd h).elim hi hc

lemma prime_list3 (p : Poly3) (hp : p ≠ 0) :
    ∃ S : Finset Poly3, (∀ b ∈ S, Prime b ∧ b ∣ p) ∧
      ∀ q : Poly3, (∀ b ∈ S, ¬ b ∣ q) → IsRelPrime p q := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ a ha => exact ⟨∅,by simp,fun _ _ => ha.isRelPrime_left⟩
  | h₃ a b ha hb ih =>
    obtain ⟨S,hS,hc⟩ := ih ha
    refine ⟨insert b S,?_,?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf'
      · exact ⟨hb,dvd_mul_right _ _⟩
      exact ⟨(hS f hf').1,(hS f hf').2.trans (dvd_mul_left _ _)⟩
    · intro q hq
      apply IsRelPrime.mul_left
      · exact hb.irreducible.isRelPrime_iff_not_dvd.mpr (hq _ (mem_insert_self _ _))
      exact hc q (fun f hf => hq f (mem_insert_of_mem hf))

lemma one_bad_scalar {b a c : Poly3} (h : (¬ b ∣ a) ∨ (¬ b ∣ c)) :
    {t : ℝ | b ∣ a+t • c}.Subsingleton := by
  intro t ht u hu
  by_contra ne
  change b ∣ a+t • c at ht
  change b ∣ a+u • c at hu
  have r := dvd_sub ht hu
  rw [add_sub_add_left_eq_sub,← sub_smul,smul_eq_C_mul] at r
  have unit : IsUnit (C (t-u) : Poly3) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map C
  have z : b ∣ c := unit.dvd_mul_left.mp r
  have y : b ∣ t • c := by
    rw [smul_eq_C_mul]
    exact z.trans (dvd_mul_left _ _)
  exact h.elim (fun j => j ((dvd_add_left y).mp ht)) (fun j => j z)

lemma separate_factors (S : Finset Poly3) (E : Poly3 → Prop)
    (he : E 0) (hadd : ∀ a c, E a → E c → ∀ t : ℝ, E (a + t • c))
    (h : ∀ b ∈ S, ∃ c, E c ∧ ¬ b ∣ c) :
    ∃ a, E a ∧ ∀ b ∈ S, ¬ b ∣ a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,he,by simp⟩
  | @insert b S _ ih =>
    obtain ⟨a,ha,hS⟩ := ih (fun f hf => h f (mem_insert_of_mem hf))
    obtain ⟨c,hc,hb⟩ := h b (mem_insert_self _ _)
    let D := fun f : Poly3 => {t : ℝ | f ∣ a + t • c}
    have fin (f : Poly3) (hf : f ∈ insert b S) : (D f).Finite := by
      apply Set.Subsingleton.finite
      apply one_bad_scalar
      rcases mem_insert.mp hf with rfl | hj
      · exact Or.inr hb
      exact Or.inl (hS _ hj)
    have z := (insert b S : Finset Poly3).finite_toSet.biUnion (t:=D) fin
    obtain ⟨t,ht⟩ := z.exists_notMem
    exact ⟨a+t • c,hadd _ _ ha hc t,fun f hf he' =>
      ht (Set.mem_iUnion₂.mpr ⟨f,hf,he'⟩)⟩

lemma deriv_on_critical {p : Poly3} {l : GeoLine 3} (hl : CriticalLine p l) (i : Fin 3) :
    lineSubsetZero (pderiv i p) l := by
  intro x hx
  have h := congrFun (hl.2 x hx).2 i
  fin_cases i <;> exact h

-- [NOTE] The gradient is used through a real linear combination of
-- its three components. The squarefree hypothesis is essential here.
theorem prove_claim_14 : Audit.A9084.claim_14 := by
  intro p hp hs L hL
  obtain ⟨S,hS,hc⟩ := prime_list3 p hp
  let E := fun a : Poly3 => a.totalDegree ≤ p.totalDegree ∧ ∀ l ∈ L, lineSubsetZero a l
  have he : E 0 := ⟨by simp,fun _ _ _ _ => map_zero _⟩
  have hadd (a c : Poly3) (ha : E a) (hd : E c) (t : ℝ) : E (a+t • c) := by
    refine ⟨(totalDegree_add _ _).trans (max_le ha.1 ((totalDegree_smul_le _ _).trans hd.1)),?_⟩
    intro l hl x hx
    rw [map_add,smul_eq_C_mul,map_mul,ha.2 l hl x hx,hd.2 l hl x hx,mul_zero,add_zero]
  have sep (b : Poly3) (hb : b ∈ S) : ∃ c, E c ∧ ¬ b ∣ c := by
    obtain ⟨i,hi⟩ := squarefree_derivative hs (hS b hb).1 (hS b hb).2
    have nz : pderiv i p ≠ 0 := fun eq => hi (eq.symm ▸ dvd_zero b)
    exact ⟨pderiv i p,⟨(degree_drop3 p i nz).le,fun l hl => deriv_on_critical (hL l hl) i⟩,hi⟩
  obtain ⟨q,hq,nq⟩ := separate_factors S E he hadd sep
  rw [sq]
  exact (bezout_card3 p q L (fun l hl => ⟨(hL l hl).1,hq.2 l hl⟩)
    (hc q nq)).trans (Nat.mul_le_mul_left _ hq.1)

end Sub.S10963
