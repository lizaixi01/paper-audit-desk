import Mathlib
import Audit.A3307

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11015

open Audit.A3307 Filter Topology Finset
open scoped Classical BigOperators ComplexInnerProductSpace

noncomputable def jcAv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (b y : H) (F : W N) (j : ℕ) : H :=
  ((F j).card:ℂ)⁻¹ • ∑ n ∈ F j, inner ℂ (T^[n.val] b) y • T^[n.val] b

def JcBound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (u : H) (C : ℝ) : Prop :=
  ∀ S : Finset H, Orthonormal ℂ (fun x : ↥S => x.val) →
    ∀ k : H → N, ∑ x ∈ S, ‖inner ℂ (T^[(k x).val] u) x‖^2 ≤ C
theorem jcoPick {α : Type} (P : α → Set N) (F : W N) (hf : fol F)
    (hp : ∀ x, hasD F (P x) 0) (S : Finset α) : ∃ n, ∀ x ∈ S, n ∉ P x := by
  have hd : hasD F {n | ∃ x ∈ S, n ∈ P x} 0 := by
    induction S using Finset.induction_on with
    | empty =>
      unfold hasD
      apply tendsto_const_nhds.congr
      intro i
      simp [Audit.A3307.dens]
    | @insert x S _ ih =>
      apply smallDensity (hp x) ih
      intro n hn
      obtain ⟨y, hy, h⟩ := hn
      rcases mem_insert.mp hy with rfl | hy'
      · exact Or.inl h
      · exact Or.inr ⟨y, hy', h⟩
  by_contra! h
  have hu : {n | ∃ x ∈ S, n ∈ P x} = Set.univ := Set.eq_univ_of_forall h
  rw [hu] at hd
  have h1 : hasD F Set.univ 1 := by
    unfold hasD
    apply tendsto_const_nhds.congr
    intro i
    have hne : ((F i).card:ℝ) ≠ 0 := by exact_mod_cast (hf.1 i).card_pos.ne'
    simp [Audit.A3307.dens, hne]
  exact zero_ne_one (tendsto_nhds_unique hd h1)

theorem jcOrtho {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →ₗᵢ[ℂ] H) (a b : H) (ha : hubCompact T a) (hb : hubWeak T b) :
    inner ℂ a b = 0 := by
  apply inner_eq_zero_symm.mpr
  by_contra h
  let e := ‖inner ℂ b a‖ / 2
  have he : 0 < e := half_pos (norm_pos_iff.mpr h)
  obtain ⟨K,hK⟩ := ha (e/(‖b‖+1)) (by positivity)
  obtain ⟨n, hn⟩ := jcoPick (fun y => {i : N | e ≤ ‖inner ℂ (T^[i.val] b) y‖})
    sparseIntervals folSp (fun y => hb e he y _ folSp)
    ((Finset.range (K.val+1)).image (fun k => T^[k] a))
  obtain ⟨k,hk,hclose⟩ := hK n
  have hsmall : ‖inner ℂ (T^[n.val] b) (T^[k.val] a)‖ < e :=
    lt_of_not_ge (hn _ (mem_image.mpr ⟨k.val,mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩))
  have hnorm (i : ℕ) : ‖T^[i] b‖ = ‖b‖ := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', T.norm_map, ih]
  have hinner (i : ℕ) : inner ℂ (T^[i] b) (T^[i] a) = inner ℂ b a := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', T.inner_map_map, ih]
  have hdiff := norm_inner_le_norm (𝕜 := ℂ) (T^[n.val] b) (T^[n.val] a - T^[k.val] a)
  rw [inner_sub_right, hnorm, hinner] at hdiff
  have htri := (norm_sub_norm_le (inner ℂ b a)
    (inner ℂ (T^[n.val] b) (T^[k.val] a))).trans hdiff
  rw [le_div_iff₀ (by positivity : 0 < ‖b‖+1)] at hclose
  unfold e at hclose hsmall
  linarith only [htri, hclose, hsmall, norm_nonneg (T^[n.val] a - T^[k.val] a)]

theorem jcpMax {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗᵢ[ℂ] H} {u : H} {C : ℝ} (h : JcBound T u C) {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset H, ∀ v : H, ‖v‖ = 1 → (∀ x ∈ S, inner ℂ v x = 0) →
      ∀ m : N, ‖inner ℂ (T^[m.val] u) v‖ < δ := by
  let P (S : Finset H) := (∀ x ∈ S, ‖x‖ = 1) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → inner ℂ x y = 0) ∧
    ∀ x ∈ S, ∃ m : N, δ ≤ ‖inner ℂ (T^[m.val] u) x‖
  let A := {n : ℕ | ∃ S : Finset H, P S ∧ S.card = n}
  have ne : A.Nonempty := ⟨0,∅,by simp [P],rfl⟩
  have bd : BddAbove A := by
    refine ⟨⌈C/δ^2⌉₊,?_⟩
    rintro _ ⟨S,⟨hu,ho,hx⟩,rfl⟩
    choose! k hk using hx
    have hon : Orthonormal ℂ (fun x : ↥S => x.val) :=
      ⟨fun x => hu x x.property,fun x y hxy => ho x x.property y y.property
        (fun he => hxy (Subtype.ext he))⟩
    have le : ∑ _x ∈ S, δ^2 ≤ C :=
      (sum_le_sum (fun x hx => pow_le_pow_left₀ hd.le (hk x hx) 2)).trans (h S hon k)
    rw [sum_const,nsmul_eq_mul] at le
    exact Nat.cast_le (α := ℝ) |>.mp (((le_div_iff₀ (by positivity)).mpr le).trans (Nat.le_ceil _))
  obtain ⟨S,⟨hu,ho,hx⟩,hS⟩ := Nat.sSup_mem ne bd
  refine ⟨S,fun v hv hvS m => ?_⟩
  by_contra! hi
  have hn : v ∉ S := by
    intro hv'
    have he := inner_self_eq_zero.mp (hvS v hv')
    simp [he] at hv
  have hnew : P (insert v S) := by
    refine ⟨?_,?_,?_⟩
    · intro x hxs
      rcases mem_insert.mp hxs with rfl|hx'
      · exact hv
      · exact hu x hx'
    · intro x hxs y hys hne
      rcases mem_insert.mp hxs with rfl|h₁ <;> rcases mem_insert.mp hys with rfl|h₂
      · exact False.elim (hne rfl)
      · exact hvS _ h₂
      · exact inner_eq_zero_symm.mp (hvS _ h₁)
      · exact ho _ h₁ _ h₂ hne
    · intro x hxs
      rcases mem_insert.mp hxs with rfl|hx'
      · exact ⟨m,hi⟩
      · exact hx _ hx'
  have hle : (insert v S).card ≤ sSup A := le_csSup bd ⟨_,hnew,rfl⟩
  rw [card_insert_of_notMem hn,hS] at hle
  omega

theorem jcpNet {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    (f : N → E) (R δ : ℝ) (hd : 0 < δ) (hr : ∀ m, ‖f m‖ ≤ R) :
    ∃ K : N, ∀ m, ∃ k ≤ K, dist (f m) (f k) < δ := by
  have ht : TotallyBounded (Set.range f) := by
    apply (isCompact_closedBall (0:E) R).totallyBounded.subset
    rintro _ ⟨m,rfl⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using hr m
  obtain ⟨s,hs,hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded ht δ hd
  obtain ⟨K,hK⟩ := (hfin.image (Function.invFun f)).bddAbove
  refine ⟨K,fun m => ?_⟩
  obtain ⟨x,hx,hxm⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_range_self m))
  refine ⟨Function.invFun f x,hK (Set.mem_image_of_mem _ hx),?_⟩
  rw [Function.invFun_eq (hs hx)]
  exact hxm

theorem jcpShort {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset H) (δ : ℝ) (hd : 0 < δ) (x : H)
    (h : ∀ v : H, ‖v‖ = 1 → (∀ y ∈ S, inner ℂ v y = 0) → ‖inner ℂ x v‖ < δ) :
    dist x ((Submodule.span ℂ (S : Set H)).starProjection x) ≤ δ := by
  let V := Submodule.span ℂ (S : Set H)
  let r := x - V.starProjection x
  rw [dist_eq_norm]
  by_contra! bad
  have hr : 0 < ‖r‖ := hd.trans bad
  let v := (‖r‖:ℂ)⁻¹ • r
  have hu : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr,inv_mul_cancel₀ hr.ne']
  have hp (y : H) (hy : y ∈ V) : inner ℂ r y = 0 :=
    Submodule.starProjection_inner_eq_zero x y hy
  have hv : ∀ y ∈ S, inner ℂ v y = 0 := by
    intro y hy
    unfold v
    rw [inner_smul_left,hp y (Submodule.subset_span hy),mul_zero]
  have hi : inner ℂ x r = inner ℂ r r := by
    have ht : inner ℂ (V.starProjection x) r = 0 :=
      inner_eq_zero_symm.mp (hp _ (V.starProjection_apply_mem x))
    exact (show inner ℂ (x - V.starProjection x) r = inner ℂ x r by
      rw [inner_sub_left,ht,sub_zero]).symm
  have hn : ‖inner ℂ x v‖ = ‖r‖ := by
    unfold v
    rw [inner_smul_right,hi,inner_self_eq_norm_sq_to_K,
      norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_pow,
      RCLike.norm_ofReal,abs_of_pos hr,sq,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  exact bad.not_ge (hn ▸ (h v hu hv).le)

theorem jcCompact {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →ₗᵢ[ℂ] H) (u : H) (C : ℝ) (h : JcBound T u C) :
    hubCompact T u := by
  intro ε hε
  obtain ⟨S,hS⟩ := jcpMax h (by positivity : 0 < ε/4)
  let V := Submodule.span ℂ (S : Set H)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_finset ℂ S
  let : ProperSpace V := FiniteDimensional.proper ℂ V
  let f (m : N) := T^[m.val] u
  let p (m : N) := V.orthogonalProjectionOnto (f m)
  have hn (n : ℕ) : ‖T^[n] u‖ = ‖u‖ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',T.norm_map,ih]
  have hb (m : N) : ‖p m‖ ≤ ‖u‖ :=
    (V.norm_orthogonalProjectionOnto_apply_le (f m)).trans_eq (hn m.val)
  have near (m : N) : dist (f m) (p m : H) ≤ ε/4 :=
    jcpShort S _ (by positivity) (f m) fun v hv ho => hS v hv ho m
  obtain ⟨K,hK⟩ := jcpNet p ‖u‖ (ε/2) (by positivity) hb
  refine ⟨K,fun m => ?_⟩
  obtain ⟨k,hk,hkm⟩ := hK m
  refine ⟨k,hk,?_⟩
  change ‖f m - f k‖ ≤ ε
  rw [← dist_eq_norm]
  apply (dist_triangle4_right (f m) (f k) (p m : H) (p k : H)).trans
  have hs : dist (p m : H) (p k : H) < ε/2 := hkm
  linarith only [near m,near k,hs]

theorem jcbGap {α : Type} (A B : Finset α) (g : α → ℝ) (M : ℝ)
    (hm : 0 ≤ M) (hg : ∀ n, 0 ≤ g n) (hb : ∀ n, g n ≤ M) :
    (∑ n ∈ B, g n) / A.card ≤ (∑ n ∈ A, g n) / A.card + gapSet A B * M := by
  have he : (∑ n ∈ B, g n) ≤
      (∑ n ∈ A, g n) + (((A \ B) ∪ (B \ A)).card:ℝ) * M := by
    have hsub : B ⊆ (B \ A) ∪ A := by rw [sdiff_union_self_eq_union]; exact subset_union_left
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg n)).trans ?_
    rw [sum_union sdiff_disjoint, add_comm]
    apply add_le_add le_rfl
    refine (sum_le_card_nsmul (B \ A) g M (fun n _ => hb n)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card subset_union_right)) hm
  refine (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)).trans_eq ?_
  unfold gapSet
  ring

theorem jcbAvg (A : Finset N) (ha : A.Nonempty) (g h : N → ℂ) (M : ℝ)
    (hg : ∀ n, ‖g n‖ ≤ M) :
    ((A.card:ℝ)⁻¹ * ‖∑ n ∈ A, g n * h n‖)^2 ≤
      M^2 * ((∑ n ∈ A, ‖h n‖^2) / (A.card:ℝ)) := by
  have ha' : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have h₁ : ‖∑ n ∈ A, g n * h n‖ ≤ ∑ n ∈ A, ‖g n‖ * ‖h n‖ := by
    simpa only [norm_mul] using norm_sum_le A (fun n => g n * h n)
  have h₂ := sum_mul_sq_le_sq_mul_sq A (fun n => ‖g n‖) (fun n => ‖h n‖)
  have h₃ : ∑ n ∈ A, ‖g n‖^2 ≤ (A.card:ℝ) * M^2 := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hg n) 2)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
    (h₂.trans (mul_le_mul_of_nonneg_right h₃ (by positivity)))) (sq_nonneg _)).trans_eq ?_
  field_simp

theorem jcbNorm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (b : H) (n : ℕ) : ‖T^[n] b‖ = ‖b‖ := by
  rw [← LinearIsometry.coe_pow,LinearIsometry.norm_map]

theorem jcbOne {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (b y x : H) (hx : ‖x‖ = 1) (F : W N) (j : ℕ)
    (hne : (F j).Nonempty) (k : N) :
    ‖inner ℂ (T^[k.val] (jcAv T b y F j)) x‖^2 ≤
    ‖b‖^2 * ‖y‖^2 * (((∑ n ∈ F j, ‖inner ℂ (T^[n.val] b) x‖^2) / ((F j).card:ℝ))
      + gapSet (F j) ((F j).image (· + k)) * ‖b‖^2) := by
  let g (n : N) := starRingEnd ℂ (inner ℂ (T^[n.val] b) y)
  let r (n : N) := inner ℂ (T^[n.val] b) x
  have hg (n : N) : ‖g n‖ ≤ ‖b‖ * ‖y‖ := by
    unfold g
    rw [Complex.norm_conj]
    simpa only [jcbNorm] using norm_inner_le_norm (𝕜 := ℂ) (T^[n.val] b) y
  have hr (n : N) : ‖r n‖^2 ≤ ‖b‖^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [jcbNorm, hx, mul_one] using norm_inner_le_norm (𝕜 := ℂ) (T^[n.val] b) x
  have he : ‖inner ℂ (T^[k.val] (jcAv T b y F j)) x‖ =
      ((F j).card:ℝ)⁻¹ * ‖∑ n ∈ F j, g n * r (n+k)‖ := by
    unfold jcAv
    rw [← LinearIsometry.coe_pow T k.val, map_smul, map_sum, inner_smul_left,
      norm_mul, Complex.norm_conj, norm_inv, Complex.norm_natCast, sum_inner]
    congr 2
    apply sum_congr rfl
    intro n _
    rw [map_smul, inner_smul_left, LinearIsometry.coe_pow]
    unfold r g
    rw [PNat.add_coe, Nat.add_comm n.val, Function.iterate_add_apply]
  have h₀ := jcbGap (F j) ((F j).image (· + k)) (fun n => ‖r n‖^2) (‖b‖^2)
    (sq_nonneg _) (fun _ => sq_nonneg _) hr
  rw [sum_image (add_left_injective k).injOn] at h₀
  rw [he]
  refine (jcbAvg (F j) hne g (fun n => r (n+k)) _ hg).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h₀ (by positivity)


theorem jcbBess {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset H) (ho : Orthonormal ℂ (fun x : ↥S => x.val)) (v : H) :
    ∑ x ∈ S, ‖inner ℂ v x‖^2 ≤ ‖v‖^2 := by
  have h := ho.sum_inner_products_le (s:=Finset.univ) v
  rw [← Finset.sum_coe_sort]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro x _
  rw [norm_inner_symm (𝕜:=ℂ)]

theorem jcbTotal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (b y : H) (F : W N) (j : ℕ) (hj : (F j).Nonempty)
    (S : Finset H) (ho : Orthonormal ℂ (fun x : ↥S => x.val)) (k : H → N) :
    ∑ x ∈ S, ‖inner ℂ (T^[(k x).val] (jcAv T b y F j)) x‖^2 ≤
    ‖b‖^2*‖y‖^2*(‖b‖^2 + ∑ x ∈ S, gapSet (F j) ((F j).image (· + k x)) * ‖b‖^2) := by
  have h := sum_le_sum (s:=S) (fun x hx => jcbOne T b y x (ho.norm_eq_one ⟨x,hx⟩) F j hj (k x))
  rw [← mul_sum, sum_add_distrib, ← sum_div, sum_comm] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  rw [div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hj) : 0 < ((F j).card:ℝ))]
  calc
    _ ≤ ∑ _n ∈ F j, ‖b‖^2 := sum_le_sum fun n _ => by
      simpa only [jcbNorm] using jcbBess S ho (T^[n.val] b)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem jcBessel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →ₗᵢ[ℂ] H) (b y : H) (F : W N) (hf : fol F)
    (p : Ultrafilter ℕ) (hp : p.toFilter ≤ atTop) (u : H)
    (hw : ∀ z : H, Tendsto (fun j => inner ℂ (jcAv T b y F j) z) p.toFilter (𝓝 (inner ℂ u z))) :
    JcBound T u (‖b‖^4 * ‖y‖^2) := by
  intro S ho k
  have hweak (x : H) : Tendsto (fun j => ‖inner ℂ (T^[(k x).val] (jcAv T b y F j)) x‖^2)
      p.toFilter (𝓝 (‖inner ℂ (T^[(k x).val] u) x‖^2)) := by
    let A : H →L[ℂ] H := (T ^ (k x).val).toContinuousLinearMap
    have h := hw (ContinuousLinearMap.adjoint A x)
    simp only [ContinuousLinearMap.adjoint_inner_right] at h
    rw [← LinearIsometry.coe_pow T (k x).val]
    exact h.norm.pow 2
  have hgap (x : H) : Tendsto (fun j => gapSet (F j) ((F j).image (· + k x)) * ‖b‖^2)
      p.toFilter (𝓝 0) := by
    have h : Tendsto (fun j => gapSet (F j) ((F j).image (· + k x))) atTop (𝓝 0) := by
      have hh := hf.2 (k x)
      unfold stableShifts at hh
      convert hh using 1
      funext j
      congr 2
      exact Subsingleton.elim _ _
    simpa using (h.mono_left hp).mul_const (‖b‖^2)
  have hl := tendsto_finsetSum S (fun x _ => hweak x)
  have hr0 := tendsto_finsetSum S (fun x _ => hgap x)
  have hr := (hr0.const_add (‖b‖^2)).const_mul (‖b‖^2*‖y‖^2)
  have hout := le_of_tendsto_of_tendsto' hl hr (fun j => jcbTotal T b y F j (hf.1 j) S ho k)
  refine hout.trans_eq ?_
  rw [sum_const_zero, add_zero]
  ring

theorem jcLimit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : ℕ → H) (M : ℝ) (hv : ∀ j, ‖v j‖ ≤ M) (p : Ultrafilter ℕ) :
    ∃ u : H, ∀ z, Tendsto (fun j => inner ℂ (v j) z) p.toFilter (𝓝 (inner ℂ u z)) := by
  have aux (z : H) : ∃ x : ℂ, ‖x‖ ≤ M * ‖z‖ ∧
      Tendsto (fun j => inner ℂ (v j) z) p.toFilter (𝓝 x) := by
    obtain ⟨x,hx,hl⟩ := (isCompact_closedBall (0:ℂ) (M*‖z‖)).ultrafilter_le_nhds
      (p.map (fun j => inner ℂ (v j) z)) (by
        rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
        exact Eventually.of_forall (fun j => Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]
          exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _)))))
    rw [Ultrafilter.coe_map] at hl
    exact ⟨x,by simpa using Metric.mem_closedBall.mp hx,hl⟩
  choose f hf ht using aux
  let L : H →ₗ[ℂ] ℂ := {
    toFun := f
    map_add' := by
      intro x y
      exact tendsto_nhds_unique (ht (x+y)) (by simpa only [inner_add_right] using (ht x).add (ht y))
    map_smul' := by
      intro a x
      exact tendsto_nhds_unique (ht (a • x)) (by
        simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using (ht x).const_mul a) }
  obtain ⟨u,hu⟩ := (InnerProductSpace.toDual ℂ H).surjective (L.mkContinuous M hf)
  refine ⟨u,fun z => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply,hu]
  exact ht z

theorem jcNorm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (n : ℕ) (x : H) : ‖T^[n] x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', T.norm_map,ih]

theorem jcShift {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →ₗᵢ[ℂ] H) (b : H) (h : ∀ a, hubCompact T a → inner ℂ b a = 0)
    (n : ℕ) (a : H) (ha : hubCompact T a) : inner ℂ (T^[n] b) a = 0 := by
  have hin (k : ℕ) (x y : H) : inner ℂ (T^[k] x) (T^[k] y) = inner ℂ x y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply', T.inner_map_map,ih]
  have hcom (k : ℕ) : hubCompact T (T^[k] a) := by
    induction k with
    | zero => exact ha
    | succ k ih => rw [Function.iterate_succ_apply']; exact (compactRules T).2.2 _ ih
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let d := ‖inner ℂ (T^[n] b) a‖ / (‖b‖+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨K,hK⟩ := ha d hd
  let m : N := ⟨K.val+n+1,by omega⟩
  obtain ⟨k,hk,hne⟩ := hK m
  let j := K.val-k.val+1
  have eq : m.val = k.val+(n+j) := by
    have : k.val ≤ K.val := hk
    dsimp [m,j]
    omega
  have hs : ‖a-T^[n+j] a‖ ≤ d := by
    have iso (r : ℕ) (x y : H) : dist (T^[r] x) (T^[r] y) = dist x y := by
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',T.isometry.dist_eq,ih]
    rw [eq,Function.iterate_add_apply,← dist_eq_norm_sub,iso,dist_comm,dist_eq_norm_sub] at hne
    exact hne
  have he : inner ℂ (T^[n] b) (T^[n+j] a) = 0 := by
    rw [Function.iterate_add_apply,hin,h _ (hcom j)]
  have hle := (norm_inner_le_norm (𝕜:=ℂ) (T^[n] b) (a - T^[n+j] a)).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  rw [inner_sub_right,he,sub_zero,jcNorm] at hle
  have hmul : d*(‖b‖+1) = ‖inner ℂ (T^[n] b) a‖ :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith only [hmul,hd,hle]

theorem jcWeak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →ₗᵢ[ℂ] H) (b : H) (hb : ∀ a, hubCompact T a → inner ℂ b a = 0) :
    hubWeak T b := by
  intro e he y F hf
  let v := jcAv T b y F
  have cardp (j : ℕ) : 0 < ((F j).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hf.1 j))
  have hnorm (j : ℕ) : ‖v j‖ ≤ ‖b‖ * ‖y‖ * ‖b‖ := by
    unfold v jcAv
    rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (cardp j)]
    apply le_trans (norm_sum_le _ _)
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun n _ => by
      rw [norm_smul,jcNorm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [jcNorm] using norm_inner_le_norm (𝕜:=ℂ) (T^[n.val] b) y
  set S := {n : N | e ≤ ‖inner ℂ (T^[n.val] b) y‖}
  rw [hasD,Filter.tendsto_iff_ultrafilter]
  intro p hp
  obtain ⟨u,hu⟩ := jcLimit v _ hnorm p
  have hc := jcCompact T u _ (jcBessel T b y F hf p hp u hu)
  have inner0 (j : ℕ) : inner ℂ (v j) u = 0 := by
    simp only [v,jcAv,inner_smul_left,sum_inner,jcShift T b hb _ u hc,mul_zero,sum_const_zero]
  have zero : u = 0 := inner_self_eq_zero.mp (tendsto_nhds_unique (hu u)
    (by simp only [inner0]; exact tendsto_const_nhds))
  subst u
  have hty : Tendsto (fun j => (inner ℂ (v j) y).re) p.toFilter (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp (hu y)
  have hright : Tendsto (fun j => (inner ℂ (v j) y).re/e^2) p.toFilter (𝓝 0) := by
    simpa using hty.div_const (e^2)
  refine squeeze_zero (fun j => by unfold Audit.A3307.dens;positivity) (fun j => ?_) hright
  have eq : inner ℂ (v j) y =
      (((((F j).card:ℝ)⁻¹ * ∑ n ∈ F j, ‖inner ℂ (T^[n.val] b) y‖^2) : ℝ) : ℂ) := by
    simp only [v,jcAv,inner_smul_left,sum_inner,map_inv₀,map_natCast,Complex.conj_mul',
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,Complex.ofReal_pow]
  rw [eq,Complex.ofReal_re,le_div_iff₀ (by positivity : 0 < e^2)]
  unfold Audit.A3307.dens
  rw [div_mul_eq_mul_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g:=fun n : N => ‖inner ℂ (T^[n.val] b) y‖^2) ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
  intro n hn
  exact pow_le_pow_left₀ he.le (mem_filter.mp hn).2 _

-- [NOTE] L1195-L1226: as in the surrounding complex function spaces, isometry means a norm-preserving complex linear operator. Neither surjectivity nor separability is assumed.
-- [NOTE] The direct sum at L1220 is expressed by existence and uniqueness of the two components, with orthogonality stated separately.
theorem prove_claim_21 : claim_21 := by
  intro H _ _ _ T
  refine ⟨jcOrtho T,?_⟩
  intro x
  obtain ⟨hc,⟨V,hV⟩,_⟩ := compactRules T
  have hv (u : H) : u ∈ V ↔ hubCompact T u := by
    change u ∈ (V : Set H) ↔ _
    rw [hV]
    rfl
  have hclosed : IsClosed (V : Set H) := hV.symm ▸ hc
  let _ : CompleteSpace V := hclosed.completeSpace_coe
  have hp : V.starProjection x ∈ V := by rw [V.starProjection_apply]; exact Subtype.property _
  have ho := (V.mem_orthogonal' _).mp (V.sub_starProjection_mem_orthogonal x)
  refine ⟨(V.starProjection x,x-V.starProjection x),⟨(hv _).mp hp,
    jcWeak T _ (fun a h => ho a ((hv a).mpr h)),(add_sub_cancel _ _).symm⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,hab⟩
  change x = a + b at hab
  have hs : x-a = b := by rw [hab,add_sub_cancel_left]
  have he : V.starProjection x = a := Submodule.eq_starProjection_of_mem_orthogonal
    ((hv _).mpr ha) (by
      rw [hs]
      exact (V.mem_orthogonal _).mpr fun u hu => jcOrtho T u b ((hv _).mp hu) hb)
  rw [he,hs]

end Sub.S11015
