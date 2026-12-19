import Mathlib
import Audit.A4251

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7639

open Audit.A4251

open scoped Classical
open Finset MvPolynomial

-- Degree filtration of the three-variable polynomial ring.
noncomputable abbrev Filt3 (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 3) ℝ d
def dim3 (d : ℕ) := (d+3).choose 3

theorem count_deg (d : ℕ) : Module.finrank ℝ (Filt3 d) = dim3 d := by
  let T (n : ℕ) := (Finset.univ : Finset (Fin 3)).finsuppAntidiag n
  have mem (n : ℕ) (f : Fin 3 →₀ ℕ) :
      f ∈ T n ↔ (f.sum fun _ e => e) = n := by
    unfold T
    rw [Finset.mem_finsuppAntidiag']; simp only [Finset.subset_univ,and_true]
  have sub : {f : Fin 3 →₀ ℕ | (f.sum fun _ e => e) ≤ d} =
      (↑((Finset.range (d+1)).biUnion T) : Set _) := by
    ext f
    simp [mem,Nat.lt_succ_iff]
  have dis : (↑(Finset.range (d+1)) : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun f h k => ne (((mem i f).mp h).symm.trans ((mem j f).mp k))
  have cnt (n) : (T n).card = (n+2).choose 2 := by
    unfold T
    rw [card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin,
      show 3+n-1 = n+2 by omega]
    simpa using (Nat.choose_symm (show 2 ≤ n+2 by omega))
  unfold Filt3 restrictTotalDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _),sub]
  change Nat.card ↥((Finset.range (d+1)).biUnion T) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_biUnion dis]
  simp_rw [cnt]
  unfold dim3
  clear sub dis
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Finset.sum_range_succ,ih]
    rw [add_comm]
    exact (Nat.choose_succ_succ (d+3) 2).symm

theorem six_dim (d : ℕ) : 6 * dim3 d = (d+1)*(d+2)*(d+3) := by
  rw [dim3,show 6 = Nat.factorial 3 by decide,← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial_succ]
  <;> ring

variable {p q : Poly3} {d m n : ℕ}

noncomputable def multSpace (p : Poly3) (d : ℕ) : Submodule ℝ Poly3 :=
  LinearMap.range ((LinearMap.mulLeft ℝ p).domRestrict (Filt3 d))

theorem mult_size (hp : p ≠ 0) (d : ℕ) :
    Module.finrank ℝ (multSpace p d) = dim3 d := by
  unfold multSpace
  rw [← count_deg,LinearMap.finrank_range_of_inj]
  intro u v eq
  exact Subtype.ext (mul_left_cancel₀ hp eq)

theorem mult_mem {z} : z ∈ multSpace p d ↔ ∃ w : Poly3, w.totalDegree ≤ d ∧ p*w = z := by
  unfold multSpace
  rw [LinearMap.range_domRestrict,Submodule.mem_map]
  simp only [Filt3,MvPolynomial.mem_restrictTotalDegree,LinearMap.mulLeft_apply]

theorem mult_inter (prime : IsRelPrime p q) (stable : q ≠ 0) (deg : q.totalDegree = n)
    (m t : ℕ) :
    multSpace p (n+t) ⊓ multSpace q (m+t) ≤ multSpace (p*q) t := by
  intro z hz
  obtain ⟨w,dw,rfl⟩ := mult_mem.mp (Submodule.mem_inf.mp hz).1
  obtain ⟨v,_,eq⟩ := mult_mem.mp (Submodule.mem_inf.mp hz).2
  have div : q ∣ p*w := ⟨v,eq.symm⟩
  obtain ⟨a,rfl⟩ := prime.symm.dvd_of_dvd_mul_left div
  refine mult_mem.mpr ⟨a,?_,mul_assoc _ _ _⟩
  by_cases e : a = 0
  · simp [e]
  rw [MvPolynomial.totalDegree_mul_of_isDomain stable e,deg] at dw
  omega

noncomputable def testMap {ι : Type} (X : ι → Vec 3) : Poly3 →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => (MvPolynomial.aeval (X i)).toLinearMap

theorem testMap_eval {ι : Type} (X : ι → Vec 3) (i : ι) (f : Poly3) :
    testMap X f i = MvPolynomial.eval (X i) f := rfl

theorem mult_inside {ι : Type} {X : ι → Vec 3} (zero : ∀ i, eval (X i) p = 0)
    (d D : ℕ) (le : p.totalDegree + d ≤ D) :
    multSpace p d ≤ Filt3 D ⊓ LinearMap.ker (testMap X) := by
  intro f hf
  obtain ⟨w,dw,rfl⟩ := mult_mem.mp hf
  apply Submodule.mem_inf.mpr
  constructor
  · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
  apply LinearMap.mem_ker.mpr
  funext i
  rw [testMap_eval,map_mul,zero,zero_mul,Pi.zero_apply]

theorem kernel_bound {ι : Type} [Fintype ι] {X : ι → Vec 3} (D : ℕ)
    (onto : Function.Surjective ((testMap X).domRestrict (Filt3 D))) :
    Module.finrank ℝ (Filt3 D ⊓ LinearMap.ker (testMap X) : Submodule ℝ Poly3) +
      Fintype.card ι = dim3 D := by
  have h := LinearMap.finrank_range_add_finrank_ker ((testMap X).domRestrict (Filt3 D))
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_pi,
    LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,
    count_deg,add_comm] at h
  exact h

theorem hilbert_bound {ι : Type} [Fintype ι] {X : ι → Vec 3}
    (hp : p ≠ 0) (hq : q ≠ 0) (dp : p.totalDegree = m) (dq : q.totalDegree = n)
    (rp : IsRelPrime p q) (zp : ∀ i, eval (X i) p = 0) (zq : ∀ i, eval (X i) q = 0)
    (t : ℕ) (onto : Function.Surjective ((testMap X).domRestrict (Filt3 (m+n+t)))) :
    dim3 (n+t) + dim3 (m+t) + Fintype.card ι ≤ dim3 (m+n+t) + dim3 t := by
  haveI : Module.Finite ℝ (multSpace p (n+t)) := by unfold multSpace; infer_instance
  haveI : Module.Finite ℝ (multSpace q (m+t)) := by unfold multSpace; infer_instance
  haveI : Module.Finite ℝ (multSpace (p*q) t) := by unfold multSpace; infer_instance
  have hi := Submodule.finrank_mono (mult_inter rp hq dq m t)
  rw [mult_size (mul_ne_zero hp hq)] at hi
  have ls := sup_le (mult_inside zp (n+t) (m+n+t) (by omega)) (mult_inside zq (m+t) _ (by omega))
  have hu := Submodule.finrank_mono ls
  have e := Submodule.finrank_sup_add_finrank_inf_eq (multSpace p (n+t)) (multSpace q (m+t))
  rw [mult_size hp,mult_size hq] at e
  have lim := kernel_bound _ onto
  omega

theorem line_model (l : GeoLine 3) : ∃ p v : Vec 3, v ≠ 0 ∧
    ∀ x, x ∈ l.val ↔ ∃ t : ℝ, x = p+t • v := by
  have nz : l.val.direction ≠ ⊥ := by
    intro z
    have e := l.property
    rw [z] at e
    simp at e
  have ne : l.val ≠ ⊥ := by
    intro e
    apply nz
    rw [e,AffineSubspace.direction_bot]
  obtain ⟨p,hp⟩ := (AffineSubspace.nonempty_iff_ne_bot l.val).mpr ne
  obtain ⟨v,hv,vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have eq : ℝ ∙ v = l.val.direction :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      ((finrank_span_singleton vn).trans l.property.symm)
  refine ⟨p,v,vn,?_⟩
  intro x
  constructor
  · intro hx
    have d : x-p ∈ l.val.direction := AffineSubspace.vsub_mem_direction hx hp
    rw [← eq] at d
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp d
    exact ⟨t,by rw [ht]; abel⟩
  rintro ⟨t,rfl⟩
  rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (l.val.direction.smul_mem t hv) hp

theorem through_two_ek (l : GeoLine 3) {x y : Vec 3} (hx : x ∈ l.val) (hy : y ∈ l.val)
    (ne : x ≠ y) (u) : u ∈ l.val ↔ ∃ t : ℝ, u = x + t • (y-x) := by
  have d : y-x ∈ l.val.direction := AffineSubspace.vsub_mem_direction hy hx
  have eq : ℝ ∙ (y-x) = l.val.direction :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr d)
      ((finrank_span_singleton (sub_ne_zero.mpr ne.symm)).trans l.property.symm)
  constructor
  · intro hu
    have du : u-x ∈ l.val.direction := AffineSubspace.vsub_mem_direction hu hx
    rw [← eq] at du
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp du
    exact ⟨t,by rw [ht]; abel⟩
  rintro ⟨t,rfl⟩
  rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (l.val.direction.smul_mem t d) hx

theorem meet_unique {l k : GeoLine 3} (ne : l ≠ k) :
    ((l.val : Set (Vec 3)) ∩ k.val).Subsingleton := by
  intro x hx y hy
  by_contra xy
  apply ne
  apply Subtype.ext
  ext z
  exact (through_two_ek l hx.1 hy.1 xy z).trans (through_two_ek k hx.2 hy.2 xy z).symm

theorem line_infinite (l : GeoLine 3) : (l.val : Set (Vec 3)).Infinite := by
  obtain ⟨x,v,vn,f⟩ := line_model l
  have e : (l.val : Set (Vec 3)) = Set.range (fun t : ℝ => x+t • v) := by
    ext y
    rw [Set.mem_range]
    exact (f y).trans (exists_congr (fun _ => eq_comm))
  rw [e]
  apply Set.infinite_range_of_injective
  intro a b eq
  have ab : a • v = b • v := add_left_cancel eq
  have q : (a-b) • v = 0 := by rw [sub_smul,ab,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp q).resolve_right vn)

theorem avoid_samples (L : Finset (GeoLine 3)) (B : ℕ) (l : L) :
    ∃ X : Fin B → Vec 3, Function.Injective X ∧ (∀ j, X j ∈ l.val.val) ∧
      ∀ j (k : L), k ≠ l → X j ∉ k.val.val := by
  let U := (l.val.val : Set (Vec 3))
  let R := ⋃ k ∈ (↑(L.erase l.val) : Set (GeoLine 3)), U ∩ (k.val : Set (Vec 3))
  have small : R.Finite := (L.erase l.val).finite_toSet.biUnion
    (fun k hk => (meet_unique (l:=l.val) (k:=k) (mem_erase.mp hk).1.symm).finite)
  let g := Set.Infinite.natEmbedding _ ((line_infinite l.val).diff small)
  refine ⟨fun i => (g i.val).val,?_,fun i => (g i.val).property.1,?_⟩
  · exact fun _ _ e => Fin.ext (g.injective (Subtype.ext e))
  intro i k kl hk
  have e : k.val ≠ l.val := fun e => kl (Subtype.ext e)
  exact (g i.val).property.2 (Set.mem_biUnion (show k.val ∈ (↑(L.erase l.val) : Set _) from
    mem_erase.mpr ⟨e,k.property⟩) ⟨(g i.val).property.1,hk⟩)

noncomputable def linPoly (f : Vec 3 →ₗ[ℝ] ℝ) (p : Vec 3) : Poly3 :=
  ∑ i : Fin 3, C (f (Pi.single i 1)) * (X i - C (p i))

theorem lin_value (f : Vec 3 →ₗ[ℝ] ℝ) (p y : Vec 3) :
    MvPolynomial.eval y (linPoly f p) = f (y-p) := by
  have eq : y - p = ∑ i : Fin 3, (y i-p i) • (Pi.single i 1 : Vec 3) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq,map_sum]
  simp [linPoly,map_sum,mul_comm,smul_eq_mul]

theorem lin_degree (f : Vec 3 →ₗ[ℝ] ℝ) (p : Vec 3) : (linPoly f p).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_finsetSum ..).trans
  apply Finset.sup_le
  intro i _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

theorem separate_direction (W : Submodule ℝ (Vec 3)) {x z : Vec 3} (out : x-z ∉ W) :
    ∃ p : Poly3, p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ ∀ y, y-z ∈ W → eval y p = 0 := by
  have ne : W.mkQ (x-z) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero W).mp out
  obtain ⟨L,hL⟩ := Module.exists_dual_forall_apply_ne_zero (K:=ℝ)
    (fun _ : Unit => W.mkQ (x-z)) (fun _ => ne)
  let f := L.comp W.mkQ
  have n : f (x-z) ≠ 0 := hL ()
  refine ⟨C ((f (x-z))⁻¹)*linPoly f z,?_,?_,?_⟩
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]; exact lin_degree _ _
  · rw [map_mul,eval_C,lin_value,inv_mul_cancel₀ n]
  intro y hy
  have sub : W.mkQ (y-z) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hy
  rw [map_mul,lin_value,show f (y-z) = 0 by rw [show f (y-z) = L (W.mkQ (y-z)) from rfl,sub,map_zero],
    mul_zero]

theorem sep_affine (l : GeoLine 3) {x : Vec 3} (out : x ∉ l.val) :
    ∃ p : Poly3, p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ ∀ y ∈ l.val, eval y p = 0 := by
  obtain ⟨z,v,_,f⟩ := line_model l
  have hz : z ∈ l.val := (f z).mpr ⟨0,by simp⟩
  have e (y : Vec 3) : y-z ∈ l.val.direction ↔ y ∈ l.val :=
    AffineSubspace.vsub_right_mem_direction_iff_mem hz y
  obtain ⟨p,h,eq,r⟩ := separate_direction l.val.direction (mt (e x).mp out)
  exact ⟨p,h,eq,fun y hy => r _ ((e y).mpr hy)⟩

theorem sep_one {x y : Vec 3} (ne : x ≠ y) :
    ∃ p : Poly3, p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ eval y p = 0 := by
  have n : x-y ∉ (⊥ : Submodule ℝ (Vec 3)) := by simpa [sub_eq_zero] using ne
  obtain ⟨p,h,eq,r⟩ := separate_direction _ n
  exact ⟨p,h,eq,r _ (by simp)⟩

theorem product_size {ι : Type} (T : Finset ι) (f : ι → Poly3)
    (h : ∀ i ∈ T, (f i).totalDegree ≤ 1) :
    (∏ i ∈ T, f i).totalDegree ≤ T.card := by
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum h

theorem interpolate_lines (L : Finset (GeoLine 3)) (B : ℕ) :
    ∃ X : (↥L × Fin B) → Vec 3, (∀ i, X i ∈ i.1.val.val) ∧
    ∀ i, ∃ p : Poly3, p.totalDegree ≤ L.card + B ∧
      eval (X i) p = 1 ∧ ∀ j, j ≠ i → eval (X j) p = 0 := by
  choose Y inj mem avoid using avoid_samples L B
  refine ⟨fun i => Y i.1 i.2,fun i => mem _ _,?_⟩
  rintro ⟨l,i⟩
  have across (k : ↥L) (ne : k ≠ l) := sep_affine k.val (avoid l i k ne)
  have along (j : Fin B) (ne : j ≠ i) := sep_one ((inj l).ne ne.symm)
  choose! f hf using across
  choose! g hg using along
  let U := Finset.univ.erase l
  let V := Finset.univ.erase i
  let A := ∏ k ∈ U, f k
  let D := ∏ j ∈ V, g j
  have F (k) (hk : k ∈ U) := hf k (mem_erase.mp hk).1
  have G (j) (hj : j ∈ V) := hg j (mem_erase.mp hj).1
  refine ⟨A*D,?_,?_,?_⟩
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    have hA := product_size U f (fun k hk => (F k hk).1)
    have hD := product_size V g (fun j hj => (G j hj).1)
    have ul : U.card ≤ L.card := by simpa using Finset.card_le_univ U
    have vl : V.card ≤ B := by simpa using Finset.card_le_univ V
    exact Nat.add_le_add (hA.trans ul) (hD.trans vl)
  · change eval (Y l i) (A*D) = _
    unfold A D
    rw [map_mul,map_prod,map_prod,prod_eq_one (fun k hk => (F k hk).2.1),
      prod_eq_one (fun j hj => (G j hj).2.1),one_mul]
  rintro ⟨k,j⟩ ne
  change eval (Y k j) (A*D) = _
  rw [map_mul]
  by_cases h : k = l
  · subst k
    have nj : j ≠ i := fun e => ne (by rw [e])
    unfold D
    rw [map_prod,map_prod,prod_eq_zero (f:=fun t => eval (Y l j) (g t)) (show j ∈ V from mem_erase.mpr ⟨nj,mem_univ _⟩) (hg j nj).2.2,
      mul_zero]
  unfold A
  rw [map_prod,prod_eq_zero (f:=fun t => eval (Y k j) (f t)) (show k ∈ U from mem_erase.mpr ⟨h,mem_univ _⟩)
    ((hf k h).2.2 _ (mem k j)),zero_mul]

theorem interpolate_onto {ι : Type} [Fintype ι] {X : ι → Vec 3}
    (h : ∀ i, ∃ p : Poly3, p.totalDegree ≤ d ∧
      eval (X i) p = 1 ∧ ∀ j, j ≠ i → eval (X j) p = 0)
    {D : ℕ} (le : d ≤ D) :
    Function.Surjective ((testMap X).domRestrict (Filt3 D)) := by
  choose f hf using h
  intro y
  let p : Poly3 := ∑ i, C (y i) * f i
  have deg : p ∈ Filt3 D := by
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (hf i).1.trans le
  refine ⟨⟨p,deg⟩,?_⟩
  funext j
  change testMap X p j = _
  rw [testMap_eval]
  unfold p
  rw [map_sum,Finset.sum_eq_single j]
  · rw [map_mul,eval_C,(hf j).2.1,mul_one]
  · exact fun i _ ne => by rw [map_mul,(hf i).2.2 j ne.symm,mul_zero]
  simp

theorem common_unit {L : Finset (GeoLine 3)} (non : L.Nonempty)
    (h : ∀ l ∈ L, lineSubsetZero p l) : ¬ IsUnit p := by
  intro unit
  obtain ⟨l,hl⟩ := non
  obtain ⟨z,v,_,f⟩ := line_model l
  have u := unit.map (eval z)
  rw [h l hl z ((f z).mpr ⟨0,by simp⟩)] at u
  exact not_isUnit_zero u

-- For coprime p,q, the dimension available for independent evaluations
-- grows with slope at most m*n. Each line gives one more evaluation per
-- degree after a fixed interpolation cost.
theorem dimension_gap (m n L B : ℕ) (count : L = m*n+1) (size : B = m*n*(L+m+n+4)+1) :
    let t := L+B
    dim3 (m+n+t) + dim3 t < dim3 (n+t) + dim3 (m+t) + L*B := by
  intro t
  have id : 6*dim3 (m+n+t) + 6*dim3 t =
      6*dim3 (n+t) + 6*dim3 (m+t) + 3*m*n*(2*t+m+n+4) := by
    rw [six_dim,six_dim,six_dim,six_dim]
    ring
  have less : 3*m*n*(2*t+m+n+4) < 6*(L*B) := calc
    _ ≤ 3*m*n*(2*(t+m+n+4)) := Nat.mul_le_mul_left _ (by omega)
    _ = 6*(m*n*(L+m+n+4) + m*n*B) := by unfold t; ring
    _ < 6*(L*B) := by rw [count] at *; rw [add_mul,one_mul]; omega
  omega

theorem prove_claim_17 : Audit.A4251.claim_17 := by
  intro p q m n dp dq L size hz
  have non : L.Nonempty := card_pos.mp (by omega)
  have up := common_unit non (fun l h => (hz l h).1)
  have uq := common_unit non (fun l h => (hz l h).2)
  by_cases a : p = 0
  · exact ⟨q,uq,by rw [a]; exact dvd_zero _,dvd_refl _⟩
  by_cases b : q = 0
  · exact ⟨p,up,dvd_refl _,by rw [b]; exact dvd_zero _⟩
  by_contra bad
  have cop : IsRelPrime p q := by
    intro r rp rq
    by_contra nunit
    exact bad ⟨r,nunit,rp,rq⟩
  let B := m*n*(L.card+m+n+4)+1
  let t := L.card+B
  obtain ⟨X,hX,sep⟩ := interpolate_lines L B
  have onto := interpolate_onto sep (show L.card+B ≤ m+n+t by unfold t; omega)
  have bound := hilbert_bound a b dp dq cop
    (fun i => (hz i.1.val i.1.property).1 _ (hX i))
    (fun i => (hz i.1.val i.1.property).2 _ (hX i)) t onto
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at bound
  exact not_lt_of_ge bound (dimension_gap m n L.card B size rfl)

end Sub.S7639
