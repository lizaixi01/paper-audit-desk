import Mathlib
import Audit.A7116

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8399

open Audit.A7116

open scoped Matrix.Norms.Operator NNReal
open Finset

abbrev SquareC (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

-- Only finitely many matrix entries need transporting to the complex field.
-- Enlarge a countable field by independent variables and take its algebraic closure.
lemma copy_field (K : Type) [Field K] [CharZero K]
    (hK : Cardinal.mk K ≤ Cardinal.aleph0) : Nonempty (K →+* ℂ) := by
  let R := MvPolynomial ℂ K
  let L := FractionRing R
  let M := AlgebraicClosure L
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  have hL : Cardinal.mk L = Cardinal.mk ℂ := by
    unfold L R
    rw [FractionRing.cardinalMk,MvPolynomial.cardinalMk_eq_max,
      max_eq_right (hK.trans hc.le),max_eq_left hc.le]
  have hM : Cardinal.mk ℂ = Cardinal.mk M := by
    have hi := Cardinal.mk_le_of_injective (algebraMap L M).injective
    have hu := Algebra.IsAlgebraic.cardinalMk_le_max L M
    rw [hL] at hi hu
    rw [max_eq_left hc.le] at hu
    exact le_antisymm hi hu
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hc (Cardinal.eq.mp hM)
  exact ⟨e.symm.toRingHom.comp ((algebraMap L M).comp
    ((algebraMap R L).comp (MvPolynomial.C (σ:=ℂ))))⟩

variable {n : ℕ} {G : Type} [Group G]

lemma complex_rep [Finite G] {k : Type} [Field k] [CharZero k]
    (ρ : G →* Matrix (Fin n) (Fin n) k) (hinj : Function.Injective ρ) :
    ∃ A : G →* SquareC n, Function.Injective A := by
  let I := Set.range (fun t : G × Fin n × Fin n => ρ t.1 t.2.1 t.2.2)
  let K := Subfield.closure I
  have hI : Cardinal.mk I ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range _).countable.to_subtype
  obtain ⟨e⟩ := copy_field K ((Subfield.cardinalMk_closure_le_max I).trans (max_le hI le_rfl))
  let A (g : G) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
    ⟨ρ g i j,Subfield.subset_closure (show ρ g i j ∈ I from ⟨(g,i,j),rfl⟩)⟩
  have ha (g : G) : K.subtype.mapMatrix (A g) = ρ g := rfl
  have h1 : Function.Injective (K.subtype.mapMatrix (m:=Fin n)) :=
    Matrix.map_injective K.subtype_injective
  let B : G →* Matrix (Fin n) (Fin n) K :=
    { toFun := A
      map_one' := h1 (by rw [ha,map_one,map_one])
      map_mul' := fun a b => h1 (by rw [ha,map_mul,map_mul,ha,ha]) }
  refine ⟨e.mapMatrix.toMonoidHom.comp B,?_⟩
  intro g h he
  have h2 : A g = A h := Matrix.map_injective e.injective he
  exact hinj (by rw [← ha,← ha,h2])

lemma row_bound {A : SquareC n} (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A‖ ≤ (n:ℝ)+1 := by
  have h' : ‖A‖₊ ≤ (n : ℝ≥0) := by
    rw [Matrix.linfty_opNNNorm_def]
    apply Finset.sup_le
    intro i _
    have h1 (j) (_ : j ∈ univ) : ‖A i j‖₊ ≤ 1 := h i j
    simpa using sum_le_sum h1
  have hh : ‖A‖ ≤ ((n:ℝ≥0):ℝ) := h'
  push_cast at hh
  linarith

lemma column_det (A B : SquareC n) (i j : Fin n) :
    (A.updateCol i (fun k => (A*B) k j)).det = A.det * B i j := by
  rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
  change (A.adjugate * (A*B)) i j = _
  rw [← mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,one_mul,Matrix.smul_apply,smul_eq_mul]

-- A maximal determinant choice of columns from the finite orbit of the
-- coordinate vectors provides a uniform coordinate bound, by Cramer's rule.
lemma bounded_rep [Finite G] (ρ : G →* SquareC n) (hinj : Function.Injective ρ) :
    ∃ B : G →* SquareC n, Function.Injective B ∧ ∀ g, ‖B g‖ ≤ (n:ℝ)+1 := by
  classical
  let _ := Fintype.ofFinite G
  let cols (s : Fin n → G × Fin n) : SquareC n :=
    Matrix.of fun i j => ρ (s j).1 i (s j).2
  let seed (j : Fin n) : G × Fin n := (1,j)
  have hseed : cols seed = 1 := by ext i j; simp [seed,cols]
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun t => ‖(cols t).det‖) ⟨seed,mem_univ _⟩
  let A := cols s
  have hpos : 0 < ‖A.det‖ := by
    have h := hs seed (mem_univ _)
    rw [hseed,Matrix.det_one,norm_one] at h
    exact zero_lt_one.trans_le h
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hpos)
  have hl := Matrix.mul_nonsing_inv A hu
  have hr := Matrix.nonsing_inv_mul A hu
  let B : G →* SquareC n :=
    { toFun g := A⁻¹ * ρ g * A
      map_one' := by rw [map_one,mul_one,hr]
      map_mul' := fun g h => by
        rw [map_mul]
        simp only [mul_assoc,← mul_assoc A A⁻¹,hl,one_mul] }
  have hc (g : G) : A * B g = ρ g * A := by
    change A * (A⁻¹ * ρ g * A) = _
    rw [← mul_assoc,← mul_assoc,hl,one_mul]
  refine ⟨B,?_,?_⟩
  · intro g h he
    apply hinj
    have hh := congrArg (fun X => A * X) he
    simp only [hc] at hh
    have ha := congrArg (fun X => X * A⁻¹) hh
    simpa only [mul_assoc,hl,mul_one] using ha
  intro g
  apply row_bound
  intro i j
  let t := Function.update s i (g*(s j).1,(s j).2)
  have he : cols t = A.updateCol i (fun k => (A*B g) k j) := by
    rw [hc]
    ext k l
    rw [Matrix.updateCol_apply]
    by_cases hli : l=i
    · subst l
      simp only [cols,t,Matrix.of_apply,Function.update_self,ite_eq_left,map_mul]
      rw [Matrix.mul_apply,Matrix.mul_apply]
      rfl
    · simp [cols,A,t,hli]
  have h := hs t (mem_univ _)
  rw [he,column_det,norm_mul] at h
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact h) hpos

variable [Fintype G] (ρ : G →* SquareC n)

-- Maximize the norm over both finite translation orbits.
noncomputable def gauge (A : SquareC n) : ℝ :=
  univ.sup' univ_nonempty (fun p : G × G => ‖ρ p.1 * A * ρ p.2‖)

noncomputable def radius (x : G) := gauge ρ (ρ x-1)

lemma gauge_ge (A : SquareC n) (g h : G) : ‖ρ g * A * ρ h‖ ≤ gauge ρ A :=
  le_sup' (fun p : G × G => ‖ρ p.1 * A * ρ p.2‖) (mem_univ (g,h))

lemma gauge_le {A : SquareC n} {c : ℝ}
    (h : ∀ g k : G, ‖ρ g * A * ρ k‖ ≤ c) : gauge ρ A ≤ c :=
  sup'_le _ _ (fun p _ => h p.1 p.2)

lemma gauge_dom (A : SquareC n) : ‖A‖ ≤ gauge ρ A := by
  simpa using gauge_ge ρ A 1 1

lemma gauge_nn (A : SquareC n) : 0 ≤ gauge ρ A := (norm_nonneg _).trans (gauge_dom ρ A)

lemma gauge_sub (A B : SquareC n) :
    gauge ρ (A-B) ≤ gauge ρ A + gauge ρ B := by
  apply gauge_le
  intro g h
  rw [mul_sub,sub_mul]
  exact (norm_sub_le _ _).trans (add_le_add (gauge_ge ρ A g h) (gauge_ge ρ B g h))

lemma gauge_mul (A B : SquareC n) :
    gauge ρ (A*B) ≤ gauge ρ A * gauge ρ B := by
  apply gauge_le
  intro g h
  rw [← mul_assoc,mul_assoc (ρ g * A)]
  have hl := gauge_ge ρ A g 1
  have hr := gauge_ge ρ B 1 h
  rw [map_one,mul_one] at hl
  rw [map_one,one_mul] at hr
  exact (norm_mul_le _ _).trans (mul_le_mul hl hr (norm_nonneg _) (gauge_nn ρ _))

lemma gauge_shift (A : SquareC n) (x y : G) :
    gauge ρ (ρ x*A*ρ y) ≤ gauge ρ A := by
  apply gauge_le
  intro g h
  simpa only [map_mul,mul_assoc] using gauge_ge ρ A (g*x) (y*h)

lemma radius_conj (x g : G) : radius ρ (g*x*g⁻¹) ≤ radius ρ x := by
  have he : ρ (g*x*g⁻¹)-1 = ρ g*(ρ x-1)*ρ g⁻¹ := by
    rw [map_mul,map_mul,mul_sub,sub_mul,mul_one,← map_mul ρ g g⁻¹,mul_inv_cancel,map_one]
  rw [radius,he]
  exact gauge_shift ρ _ _ _

lemma radius_pos (hi : Function.Injective ρ) {x : G} (hx : x ≠ 1) : 0 < radius ρ x := by
  apply lt_of_lt_of_le _ (gauge_dom ρ _)
  apply norm_pos_iff.mpr
  exact sub_ne_zero.mpr (by rw [← map_one ρ]; exact hi.ne hx)

lemma smaller (x y : G) :
    radius ρ (y*x*y⁻¹*x⁻¹) ≤ 2 * radius ρ x * radius ρ y := by
  let A := ρ x-1
  let B := ρ y-1
  have hprod : B*A-A*B = ρ y * ρ x - ρ x * ρ y := by
    unfold A B
    noncomm_ring
  have he : ρ (y*x*y⁻¹*x⁻¹)-1 = ρ 1 * (B*A-A*B) * ρ (y⁻¹*x⁻¹) := by
    rw [map_one,one_mul,hprod,sub_mul,← map_mul,← map_mul,← map_mul,← map_mul]
    congr 2 <;> group
    simp
  rw [radius,he]
  refine (gauge_shift ρ _ _ _).trans ((gauge_sub ρ _ _).trans ?_)
  apply le_trans (add_le_add (gauge_mul ρ B A) (gauge_mul ρ A B))
  change radius ρ y * radius ρ x + radius ρ x * radius ρ y ≤ _
  exact le_of_eq (by ring)

lemma unit_average {ι : Type} [Fintype ι] [Nonempty ι] (A : ι → SquareC n)
    (h : ∀ i, ‖A i-1‖ < 1) :
    IsUnit (((Fintype.card ι:ℂ)⁻¹) • (∑ i, A i)) := by
  have hp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hq : (Fintype.card ι:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have he : ∑ i, ((1:SquareC n)-A i) =
      (Fintype.card ι:ℂ) • (1:SquareC n) - ∑ i, A i := by
    rw [sum_sub_distrib,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  have hb : ‖∑ i, ((1:SquareC n)-A i)‖ < (Fintype.card ι:ℝ) := by
    apply (norm_sum_le _ _).trans_lt
    have hl (i) (_ : i ∈ univ) : ‖(1:SquareC n)-A i‖ < (1:ℝ) := by
      rw [norm_sub_rev]
      exact h i
    simpa using sum_lt_sum_of_nonempty univ_nonempty hl
  have hh : ‖((Fintype.card ι:ℂ)⁻¹) • (∑ i, ((1:SquareC n)-A i))‖ < 1 := by
    rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_lt_iff₀ hp,mul_one]
    exact hb
  rw [he,smul_sub,inv_smul_smul₀ hq] at hh
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hh

-- If x commutes with its conjugate by a small y, average y over
-- conjugation by powers of x. The invertible average still intertwines
-- the two operators and commutes with x, so the conjugate equals x.
lemma rigidity (hi : Function.Injective ρ) {x y : G}
    (hy : radius ρ y < 1) (hc : Commute x (y*x*y⁻¹)) : Commute x y := by
  let H := Subgroup.zpowers x
  let w : H := ⟨x,Subgroup.mem_zpowers x⟩
  let z := y*x*y⁻¹
  let V (a : H) := a.val*y*a.val⁻¹
  let A (a : H) := ρ (V a)
  have hsmall (a : H) : ‖A a-1‖ < 1 :=
    (gauge_dom ρ _).trans_lt ((radius_conj ρ y a.val).trans_lt hy)
  have hu := unit_average A hsmall
  have he (a : H) : z * V a = V a * x := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp a.property
    unfold V
    rw [← hi,← mul_assoc,← mul_assoc,(hc.zpow_left i).eq.symm]
    have hx : Commute x (x^i)⁻¹ := (Commute.refl x).zpow_right i |>.inv_right
    rw [mul_assoc (x^i) z y,show z*y=y*x by unfold z; group,
      ← mul_assoc (x^i) y x,mul_assoc _ x,hx.eq]
    group
  have hconj (a : H) : V (w*a)*x = x*V a := by
    change x*a.val*y*(x*a.val)⁻¹*x = x*(a.val*y*a.val⁻¹)
    group
  have hsum : ρ z * (∑ i, A i) = ρ x * (∑ i, A i) := by
    calc
      _ = (∑ i, A i)*ρ x := by
        rw [mul_sum,sum_mul]
        refine sum_congr rfl fun i _ => ?_
        unfold A
        rw [← map_mul,← map_mul,he]
      _ = _ := by
        rw [← Equiv.sum_comp (Equiv.mulLeft w) A,sum_mul,
          Equiv.sum_comp (Equiv.mulLeft w) A,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        change ρ (V (w*i))*ρ x = ρ x*ρ (V i)
        rw [← map_mul,← map_mul,hconj]
  have hz : z = x := by
    apply hi
    apply hu.mul_right_cancel
    rw [mul_smul_comm,mul_smul_comm,hsum]
  change x*y = y*x
  exact (mul_inv_eq_iff_eq_mul.mp hz).symm

lemma small_commute (hi : Function.Injective ρ) {x y : G}
    (hx : radius ρ x < 1/2) (hy : radius ρ y < 1/2) : Commute x y := by
  classical
  by_contra he
  let S := univ.filter (fun g : G => ¬ Commute x g)
  have hyS : y ∈ S := mem_filter.mpr ⟨mem_univ _,he⟩
  obtain ⟨b,hb,hmin⟩ := exists_min_image S (radius ρ) ⟨y,hyS⟩
  have hn : ¬ Commute x b := (mem_filter.mp hb).2
  have hb1 := (hmin _ hyS).trans_lt hy
  have hp := radius_pos ρ hi (show b ≠ 1 by rintro rfl; exact hn (Commute.one_right _))
  let c := b*x*b⁻¹*x⁻¹
  have hs : radius ρ c < radius ρ b :=
    (smaller ρ x b).trans_lt (mul_lt_of_lt_one_left hp (by linarith))
  have hc : Commute x c := by
    by_contra h
    exact hs.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  apply hn
  apply rigidity ρ hi (by linarith : radius ρ b < 1)
  have ht := hc.mul_right (Commute.refl x)
  rwa [show c*x=b*x*b⁻¹ by unfold c; group] at ht

noncomputable def smallSub := Subgroup.closure {x | radius ρ x < 1/2}

lemma small_normal : (smallSub ρ).Normal := by
  constructor
  intro x hx g
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure ((radius_conj ρ x g).trans_lt hx)
  | one => simp
  | mul a b _ _ ha hb =>
    rw [show g*(a*b)*g⁻¹ = (g*a*g⁻¹)*(g*b*g⁻¹) by group]
    exact (smallSub ρ).mul_mem ha hb
  | inv a _ ha =>
    rw [show g*a⁻¹*g⁻¹=(g*a*g⁻¹)⁻¹ by group]
    exact (smallSub ρ).inv_mem ha

lemma small_abelian (hi : Function.Injective ρ) {x y : G} (hx : x ∈ smallSub ρ)
    (hy : y ∈ smallSub ρ) : x*y = y*x := by
  exact (Subgroup.closure_induction₂ (p:=fun a b _ _ => Commute a b)
    (fun _ _ hx hy => small_commute ρ hi hx hy)
    (fun _ _ => Commute.one_left _) (fun _ _ => Commute.one_right _)
    (fun _ _ _ _ _ _ h k => h.mul_left k) (fun _ _ _ _ _ _ h k => h.mul_right k)
    (fun _ _ _ _ h => h.inv_left) (fun _ _ _ _ h => h.inv_right) hx hy).eq

lemma quotient_dist {C : ℝ} (hC : 0 < C) (hb : ∀ g, ‖ρ g‖ ≤ C)
    (x y : G) : radius ρ (x⁻¹*y) ≤ C^2 * dist (ρ x) (ρ y) := by
  rw [radius,show ρ (x⁻¹*y)-1 = ρ x⁻¹*(ρ y-ρ x) by
    rw [mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one]]
  apply gauge_le
  intro g h
  rw [← mul_assoc,← map_mul,dist_eq_norm,norm_sub_rev]
  apply le_trans (norm_mul_le _ _)
  apply le_trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hh := mul_le_mul_of_nonneg_left (hb h) (show 0 ≤ C * ‖ρ y-ρ x‖ from
    mul_nonneg hC.le (norm_nonneg _))
  rw [show C^2*‖ρ y-ρ x‖ = C*‖ρ y-ρ x‖*C by ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb _)
    (norm_nonneg _)) (norm_nonneg _)).trans hh

theorem uniform_index (n : ℕ) : ∃ J : ℕ, 0 < J ∧
    ∀ {G : Type} [Group G] [Fintype G] (ρ : G →* SquareC n),
      (∀ g, ‖ρ g‖ ≤ (n:ℝ)+1) → (smallSub ρ).index ≤ J := by
  classical
  let C := (n:ℝ)+1
  let ε := 1 / (4*C^2)
  have hC : 0 < C := by unfold C; positivity
  have hp : 0 < ε := by unfold ε; positivity
  obtain ⟨S,_,hfin,hS⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0:SquareC n) C).totallyBounded ε hp
  refine ⟨Nat.card S + 1,Nat.succ_pos _,?_⟩
  intro G _ _ ρ hb
  have : Finite S := hfin
  rw [Subgroup.index_eq_card]
  have choose (u : G ⧸ smallSub ρ) : ∃ p : S, dist (ρ u.out) p.val < ε := by
    have hm : ρ u.out ∈ Metric.closedBall (0:SquareC n) C := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hb _
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hS hm)
    obtain ⟨hs,hb'⟩ := Set.mem_iUnion.mp hp
    exact ⟨⟨p,hs⟩,hb'⟩
  choose f hf using choose
  apply Nat.le_succ_of_le
  apply Nat.card_le_card_of_injective f
  intro u v he
  have hd : dist (ρ u.out) (ρ v.out) < ε+ε := by
    apply (dist_triangle _ (f u).val _).trans_lt
    have hv := hf v
    rw [← he,dist_comm] at hv
    exact add_lt_add (hf u) hv
  have hm : u.out⁻¹*v.out ∈ smallSub ρ := by
    apply Subgroup.subset_closure
    change radius ρ (u.out⁻¹*v.out) < 1/2
    refine (quotient_dist ρ hC hb _ _).trans_lt ?_
    have hh : C^2 * (ε+ε) = 1/2 := by unfold ε; field_simp; ring
    exact (mul_lt_mul_of_pos_left hd (sq_pos_of_pos hC)).trans_eq hh
  have hq := (QuotientGroup.eq (s:=smallSub ρ)).mpr hm
  exact u.out_eq.symm.trans (hq.trans v.out_eq)

theorem prove_claim_1 : Audit.A7116.claim_1 := by
  classical
  intro n k _ _ _
  obtain ⟨J,hJ,hind⟩ := uniform_index n
  refine ⟨J,hJ,?_⟩
  intro K hK
  let _ : Fintype K := Fintype.ofFinite K
  let σ := (Units.coeHom (Matrix (Fin n) (Fin n) k)).comp K.subtype
  have hi : Function.Injective σ := Units.val_injective.comp K.subtype_injective
  obtain ⟨A,hA⟩ := complex_rep σ hi
  obtain ⟨ρ,hρ,hb⟩ := bounded_rep A hA
  let H := smallSub ρ
  have he : (H.map K.subtype).subgroupOf K = H :=
    Subgroup.comap_map_eq_self_of_injective K.subtype_injective H
  refine ⟨H.map K.subtype,Subgroup.map_subtype_le H,?_,?_,?_⟩
  · rw [he]
    exact small_normal ρ
  · intro x y
    obtain ⟨a,ha,hax⟩ := x.property
    obtain ⟨b,hb',hby⟩ := y.property
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    rw [← hax,← hby,← map_mul,← map_mul,small_abelian ρ hρ ha hb']
  · change ((H.map K.subtype).subgroupOf K).index ≤ J
    rw [he]
    exact hind ρ hb

end Sub.S8399
