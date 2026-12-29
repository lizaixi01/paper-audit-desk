import Mathlib
import Audit.A3307

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11024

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
theorem jjHilbert : claim_21 := by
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

open Audit.A3307 Filter Topology Finset MeasureTheory
open scoped Classical BigOperators ENNReal
theorem jhwShift (D : W N) (hf : fol D) (b : N → ℝ)
    (hb : ∀ n, 0 ≤ b n) (hb' : ∀ n, b n ≤ 1) (m : N) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in atTop, avgR D (fun n => b (n+m)) i ≤ avgR D b i + c := by
  have ht := hf.2 m
  unfold stableShifts gapSet at ht
  have hdec : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat :=
    Subsingleton.elim _ _
  rw [hdec] at ht
  filter_upwards [ht.eventually_le_const hc] with i hi
  let A := D i
  let E := A.image (· + m)
  let S := (A \ E) ∪ (E \ A)
  have hs : E ⊆ A ∪ (E \ A) := by
    intro x hx
    by_cases h : x ∈ A
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hx,h⟩))
  have hsum : ∑ n ∈ A, b (n+m) ≤ ∑ n ∈ A, b n + (S.card:ℝ) := calc
    _ = ∑ n ∈ E, b n := (sum_image (fun _ _ _ _ e => add_right_cancel e)).symm
    _ ≤ ∑ n ∈ A ∪ (E \ A), b n := sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hb x)
    _ = ∑ n ∈ A, b n + ∑ n ∈ E \ A, b n := sum_union disjoint_sdiff_self_right
    _ ≤ _ := by
      apply add_le_add_right
      refine (sum_le_sum_of_subset_of_nonneg (t := S) subset_union_right (fun x _ _ => hb x)).trans ?_
      simpa using (sum_le_card_nsmul S b 1 fun x _ => hb' x)
  exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg A.card)).trans
    (by rw [add_div]; exact add_le_add le_rfl hi)

theorem jhwAverage (D : W N) (hf : fol D) (b : N → ℝ)
    (hb : ∀ n, 0 ≤ b n) (hb' : ∀ n, b n ≤ 1) (T : Finset N)
    (hit : ∀ n, ∃ m ∈ T, 1/2 < b (n+m)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ avgR D b i := by
  have hT : T.Nonempty := by
    obtain ⟨m,hm,_⟩ := hit 1
    exact ⟨m,hm⟩
  have hp : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  let c := (1/4:ℝ)/T.card
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [(eventually_all_finset T).mpr (fun m _ => jhwShift D hf b hb hb' m c hc)]
    with i hi
  have hd : 0 < ((D i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
  have hu : (1/2:ℝ) ≤ T.card * (avgR D b i + c) := calc
    _ ≤ avgR D (fun n => ∑ m ∈ T, b (n+m)) i := by
      rw [avgR, le_div_iff₀ hd, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun n _ => ?_
      obtain ⟨m,hm,h⟩ := hit n
      exact h.le.trans (single_le_sum (f := fun m => b (n+m)) (fun _ _ => hb _) hm)
    _ = ∑ m ∈ T, avgR D (fun n => b (n+m)) i := by
      unfold avgR
      rw [sum_comm, Finset.sum_div]
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hi
  have htc : (T.card:ℝ)*c = 1/4 := mul_div_cancel₀ _ hp.ne'
  apply le_of_mul_le_mul_left _ hp
  linarith only [htc,hu]

theorem jhWeight {K : Type} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (a : N → K) (ha : ∀ m n, a (m+n) = a m * a n) (V : Set K) (hv : IsOpen V)
    (hne : (a ⁻¹' V).Nonempty) (D : W N) (hf : fol D) :
    ∃ w : K → ℝ, Continuous w ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ 1) ∧
      (∀ x, 0 < w x → x ∈ V) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ avgR D (fun n => w (a n)) i := by
  obtain ⟨n, hn⟩ := hne
  have hd : Disjoint Vᶜ {a n} := Set.disjoint_singleton_right.mpr (not_not.mpr hn)
  obtain ⟨w,hw0,hw1,hw⟩ := exists_continuous_zero_one_of_isClosed hv.isClosed_compl
    isClosed_singleton hd
  refine ⟨w, w.continuous, fun x => (hw x).1, fun x => (hw x).2, ?_, ?_⟩
  · intro x hx
    by_contra h
    exact hx.ne' (hw0 (show x ∈ Vᶜ from h))
  have hone : w (a n) = 1 := hw1 (Set.mem_singleton _)
  obtain ⟨H,hH⟩ := prove_claim_35 K a ha
  let U (m : N) := {x : K | 1/2 < w (x*a m)}
  have ho (m : N) : IsOpen (U m) :=
    isOpen_lt continuous_const (w.continuous.comp (continuous_id.mul continuous_const))
  have cov : closure (Set.range a) ⊆ ⋃ m, U m := by
    intro x hx
    have hx' : x ∈ H := show x ∈ (H : Set K) by rwa [hH]
    have han : a n ∈ H := show a n ∈ (H : Set K) by
      rw [hH]
      exact subset_closure (Set.mem_range_self n)
    have hc : x⁻¹ * a n ∈ closure (Set.range a) := by
      rw [← hH]
      exact H.mul_mem (H.inv_mem hx') han
    have hxo : IsOpen {y : K | 1/2 < w (x*y)} :=
      isOpen_lt continuous_const (w.continuous.comp (continuous_const.mul continuous_id))
    have hgood : 1/2 < w (x*(x⁻¹ * a n)) := by rw [mul_inv_cancel_left,hone]; norm_num
    obtain ⟨_, hy, m, rfl⟩ := mem_closure_iff.mp hc _ hxo hgood
    exact Set.mem_iUnion.mpr ⟨m,hy⟩
  obtain ⟨T,hT⟩ := isClosed_closure.isCompact.elim_finite_subcover U ho cov
  refine jhwAverage D hf (fun n => w (a n)) (fun n => (hw _).1) (fun n => (hw _).2) T ?_
  intro j
  obtain ⟨m,hm,h⟩ := Set.mem_iUnion₂.mp (hT (subset_closure (Set.mem_range_self j)))
  exact ⟨m,hm,by rw [ha]; exact h⟩

open UniformSpace in
theorem jibCompletion {G : Type} [AddCommGroup G] (p : AddGroupSeminorm G)
    (hp : ∀ δ : ℝ, 0 < δ → ∃ S : Set G, S.Finite ∧ ∀ x, ∃ y ∈ S, p (x-y) < δ)
    (a : N → G) (ha : ∀ m n, a (m+n) = a m + a n) (ε : ℝ) (he : 0 < ε) :
    ∃ B, bohr B true ∧ ∀ m ∈ B, p (a m) < ε := by
  let : SeminormedAddCommGroup G := p.toSeminormedAddCommGroup
  have ht : TotallyBounded (Set.univ : Set G) := by
    apply Metric.totallyBounded_iff.mpr
    intro δ hδ
    obtain ⟨S,hS,hcov⟩ := hp δ hδ
    refine ⟨S, hS, fun x _ => ?_⟩
    obtain ⟨y,hy,hxy⟩ := hcov x
    refine Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ?_⟩
    rw [dist_eq_norm_sub]
    exact hxy
  have htc := (ht.image (Completion.uniformContinuous_coe G)).closure
  rw [Set.image_univ, Completion.denseRange_coe.closure_range] at htc
  have : CompactSpace (Completion G) :=
    isCompact_univ_iff.mp (htc.isCompact_of_isComplete isComplete_univ)
  let K := Multiplicative (Completion G)
  let b (m : N) : K := Multiplicative.ofAdd (a m : Completion G)
  have hb (m n : N) : b (m+n) = b m * b n := by
    unfold b
    rw [ha, Completion.coe_add]
    rfl
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨r,⟨hr,hre⟩,hf⟩ := exists_null_frontier_thickening
    (Measure.haar : Measure K) ({1} : Set K) he
  rw [Metric.thickening_singleton] at hf
  have h1 := Metric.mem_ball_self (x := (1 : K)) hr
  let V := Metric.ball (1 : K) r
  have hg : goodOpen V true :=
    ⟨Metric.isOpen_ball, ⟨1,h1⟩, fun _ => h1, Measure.haar, inferInstance, hf⟩
  refine ⟨b ⁻¹' V, ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    b, V, hb, hg, rfl⟩, ?_⟩
  intro m hm
  have h : dist (b m) 1 < r := Metric.mem_ball.mp hm
  unfold b at h
  rw [dist_one_right, norm_ofAdd, Completion.norm_coe] at h
  exact h.trans hre

theorem jibSeminorm (d : ℕ → ℕ → ℝ) (h0 : ∀ x, d x x = 0)
    (hs : ∀ x y, d x y = d y x) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (hm : ∀ x y k, d (x+k) (y+k) = d x y) :
    ∃ p : AddGroupSeminorm ℤ, ∀ m n : ℕ, p ((m:ℤ)-n) = d m n := by
  let q (x : ℤ) := d x.toNat (-x).toNat
  have hq (x : ℤ) (m n : ℕ) (hx : x = (m:ℤ)-n) : q x = d m n := by
    unfold q
    rw [← hm _ _ n, show x.toNat+n = m+(-x).toNat by omega,
      add_comm (-x).toNat n, hm]
  have hadd (x y : ℤ) : q (x+y) ≤ q x + q y := by
    rw [hq _ (x.toNat+y.toNat) ((-x).toNat+(-y).toNat) (by omega)]
    refine (ht _ ((-x).toNat + y.toNat) _).trans_eq ?_
    rw [hm, add_comm (-x).toNat y.toNat, add_comm (-x).toNat (-y).toNat, hm]
  have hneg (x : ℤ) : q (-x) = q x := by
    unfold q
    rw [neg_neg, hs]
  let p : AddGroupSeminorm ℤ := ⟨q, by simp [q,h0], hadd, hneg⟩
  exact ⟨p, fun m n => hq _ m n rfl⟩

theorem jiBohr (d : ℕ → ℕ → ℝ) (h0 : ∀ x, d x x = 0)
    (hs : ∀ x y, d x y = d y x) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (hm : ∀ x y k, d (x+k) (y+k) = d x y)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m, ∃ k ≤ K, d m k < ε)
    (ε : ℝ) (he : 0 < ε) : ∃ B, bohr B true ∧ ∀ m ∈ B, d m.val 0 < ε := by
  obtain ⟨p,hp⟩ := jibSeminorm d h0 hs ht hm
  have hcov (δ : ℝ) (hδ : 0 < δ) :
      ∃ S : Set ℤ, S.Finite ∧ ∀ x, ∃ y ∈ S, p (x-y) < δ := by
    obtain ⟨K,hK⟩ := hc (δ/2) (by positivity)
    let b (ij : Fin (K+1) × Fin (K+1)) : ℤ := (ij.1.val:ℤ) - ij.2.val
    refine ⟨Set.range b, Set.finite_range b, ?_⟩
    intro x
    obtain ⟨i,hi,hi'⟩ := hK x.toNat
    obtain ⟨j,hj,hj'⟩ := hK (-x).toNat
    refine ⟨(i:ℤ)-j, ⟨(⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩, ?_⟩
    rw [show x - ((i:ℤ)-j) = ((x.toNat:ℤ)-i) - (((-x).toNat:ℤ)-j) by omega]
    refine (map_sub_le_add p _ _).trans_lt ?_
    rw [hp, hp]
    linarith only [hi',hj']
  obtain ⟨B,hB,hsmall⟩ := jibCompletion p hcov (fun m => (m.val : ℤ))
    (by intro m n; rw [PNat.add_coe, Nat.cast_add]) ε he
  refine ⟨B,hB,fun m hm' => ?_⟩
  rw [← hp, Nat.cast_zero, sub_zero]
  exact hsmall m hm'

theorem jiMeasure (D : W N) (hf : fol D) [MeasurableSpace (U N)] [BorelSpace (U N)] :
    ∃ μ : Measure (U N), IsProbabilityMeasure μ ∧ Measure.Regular μ ∧
      ∃ q : U ℕ, free q ∧ ∀ f : U N → ℝ, Continuous f →
        Tendsto (avgR D (fun x => f (pure x))) q.toFilter (𝓝 (∫ y, f y ∂μ)) := by
  let q := hyperfilter ℕ
  let A (g : CompactlySupportedContinuousMap (U N) ℝ) := avgR D (fun x => g (pure x))
  have hc (i : ℕ) : 0 < ((D i).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hf.1 i))
  have hex (g : CompactlySupportedContinuousMap (U N) ℝ) :
      ∃ c : ℝ, Tendsto (A g) q.toFilter (𝓝 c) := by
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn (map_continuous g).continuousOn
    have hb (i : ℕ) : A g i ∈ Metric.closedBall (0:ℝ) M := by
      unfold A avgR
      rw [Metric.mem_closedBall, dist_zero_right, norm_div, Real.norm_natCast,
        div_le_iff₀ (hc i), mul_comm]
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun x _ => hM (pure x) (Set.mem_univ _))
    obtain ⟨c,_,ht⟩ := (isCompact_closedBall (0:ℝ) M).ultrafilter_le_nhds' (q.map (A g))
      (show ∀ᶠ i in q.toFilter, A g i ∈ Metric.closedBall (0:ℝ) M from Eventually.of_forall hb)
    exact ⟨c,ht⟩
  choose L hL using hex
  let Λ : CompactlySupportedContinuousMap (U N) ℝ →ₚ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun g h => by
        refine tendsto_nhds_unique (hL (g+h)) (((hL g).add (hL h)).congr' ?_)
        exact Eventually.of_forall fun i => by
          simp only [A, avgR, CompactlySupportedContinuousMap.coe_add, Pi.add_apply,
            sum_add_distrib, add_div]
      map_smul' := fun z g => by
        change L (z • g) = z * L g
        refine tendsto_nhds_unique (hL (z • g)) (((hL g).const_mul z).congr' ?_)
        exact Eventually.of_forall fun i => by
          simp only [A, avgR, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply,
            smul_eq_mul, ← mul_sum, mul_div_assoc]
      monotone' := fun g h hgh => by
        exact le_of_tendsto_of_tendsto' (hL g) (hL h) fun i => div_le_div_of_nonneg_right
          (sum_le_sum fun x _ => hgh (pure x)) (hc i).le }
  let μ := RealRMK.rieszMeasure Λ
  have ht (f : U N → ℝ) (h : Continuous f) :
      Tendsto (avgR D (fun x => f (pure x))) q.toFilter (𝓝 (∫ y, f y ∂μ)) := by
    let g : CompactlySupportedContinuousMap (U N) ℝ :=
      ⟨⟨f,h⟩, HasCompactSupport.of_compactSpace f⟩
    change Tendsto (A g) q.toFilter (𝓝 (∫ y, g y ∂RealRMK.rieszMeasure Λ))
    rw [RealRMK.integral_rieszMeasure]
    exact hL g
  refine ⟨μ, ?_, inferInstance, q, hyperfilter_le_cofinite, ht⟩
  apply isProbabilityMeasure_iff_real.mpr
  have h1 := ht (fun _ => 1) continuous_const
  rw [integral_const,smul_eq_mul,mul_one] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun i => by
    simp [avgR,div_self (hc i).ne']


theorem jjCont (n : N) : Continuous (fun p : U N => p.map (n + ·)) :=
  ultrafilterBasis_is_basis.continuous_iff.2 <| Set.forall_mem_range.mpr
    fun s => ultrafilter_isOpen_basic ((n + ·) ⁻¹' s)

theorem jjiGap {Y : Type} (A D : Finset Y) (b : Y → ℝ) (M : ℝ)
    (hb : ∀ x, ‖b x‖ ≤ M) :
    |(∑ x ∈ D, b x) - ∑ x ∈ A, b x| / (A.card:ℝ) ≤ gapSet A D * (2*M) := by
  let S := (A \ D) ∪ (D \ A)
  have bound (R : Finset Y) (h : R ⊆ S) : |∑ x ∈ R, b x| ≤ (S.card : ℝ) * M := by
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans
      ((sum_le_sum_of_subset_of_nonneg h (fun x _ _ => norm_nonneg _)).trans ?_)
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul S (fun x => ‖b x‖) M (fun x _ => hb x)
  rw [← sum_inter_add_sum_sdiff D A b, ← sum_inter_add_sum_sdiff A D b,
      Finset.inter_comm D A, add_sub_add_left_eq_sub]
  unfold gapSet
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sub _ _).trans (le_trans (add_le_add
    (bound _ subset_union_right) (bound _ subset_union_left)) ?_)
  unfold S
  exact le_of_eq (by ring)

theorem jjInv (D : W N) (hf : fol D) [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ] [μ.Regular]
    (q : U ℕ) (hq : free q)
    (hm : ∀ f : U N → ℝ, Continuous f →
      Tendsto (avgR D (fun x => f (pure x))) q.toFilter (𝓝 (∫ y, f y ∂μ)))
    (n : N) : MeasurePreserving (fun p : U N => p.map (n + ·)) μ μ := by
  let T (p : U N) := p.map (n + ·)
  have hc : Continuous T := jjCont n
  have hr : (Measure.map T μ).InnerRegular := Measure.InnerRegular.map_of_continuous hc
  refine ⟨hc.measurable, Measure.ext_of_integral_eq_on_compactlySupported ?_⟩
  intro g
  have hg := map_continuous g
  rw [integral_map hc.aemeasurable hg.aestronglyMeasurable]
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hq' : q.toFilter ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hq
  have hgap : Tendsto (fun i => gapSet (D i) ((D i).image (· + n))) atTop (𝓝 0) := by
    have hs := hf.2 n
    unfold stableShifts at hs
    convert hs using 1
    funext j
    congr 2
    exact Subsingleton.elim _ _
  have ht := ((hm _ (hg.comp hc)).sub (hm _ hg)).abs
  have hb := (hgap.mono_left hq').mul_const (2*M)
  rw [zero_mul] at hb
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto' ht hb ?_
  intro i
  simp only [Function.comp_apply, T, Ultrafilter.map_pure, avgR, ← sub_div,
    abs_div, Nat.abs_cast]
  have h := jjiGap (D i) ((D i).image (· + n)) (fun x => g (pure x))
    M (fun x => hM _ (Set.mem_univ _))
  rw [sum_image (add_left_injective n).injOn] at h
  simpa only [add_comm n] using h

theorem jjsSwap {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (F : X → X → ℝ)
    (h : Continuous (fun z : X × X => F z.1 z.2)) :
    (∫ x, ∫ y, F x y ∂μ ∂μ) = ∫ y, ∫ x, F x y ∂μ ∂μ :=
  integral_integral_swap_of_hasCompactSupport (f := F) h (HasCompactSupport.of_compactSpace _)

theorem jjsCont {X K : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace K] [CompactSpace K] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : K → X → ℝ) (h : Continuous (fun z : K × X => F z.1 z.2)) :
    Continuous fun k => ∫ x, F k x ∂μ := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (f := F) (μ := μ) h isCompact_univ)

theorem jjsMean {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (q : X → ℝ) (hq : Continuous q) :
    (∫ x, q x ∂μ)^2 ≤ ∫ x, (q x)^2 ∂μ := by
  let m := ∫ x, q x ∂μ
  have hi {g : X → ℝ} (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, 2*m*q x - m^2 ∂μ := by
      rw [integral_sub (hi (by fun_prop)) (integrable_const _), integral_const_mul]
      simp [m]
      ring
    _ ≤ _ := by
      refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) (fun x => ?_)
      change 2*m*q x - m^2 ≤ q x^2
      nlinarith only [sq_nonneg (m-q x)]

theorem jjSquare {X K : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [CommGroup K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : X → K) (hA : Continuous A)
    (hinv : ∀ u : K → ℝ, Continuous u → ∀ y : X,
      (∫ p, u (A p * A y) ∂μ) = ∫ p, u (A p) ∂μ)
    (w : K → ℝ) (hw : Continuous w) (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : 0 < ∫ p, w (A p) ∂μ) (f : X → ℝ) (hf : Continuous f) (M : ℝ)
    (hb : ∀ p, |f p| ≤ M) :
    ∃ Wt : K → ℝ, Continuous Wt ∧ (∀ k, 0 ≤ Wt k) ∧
      (∀ k, 0 < Wt k → ∃ t, 0 < w t ∧ 0 < w (t*k)) ∧
      (∫ p, Wt (A p) ∂μ) = 1 ∧
      (∀ y : X, |∫ p, Wt (A p / A y) * f p ∂μ| ≤ M) ∧
      (∫ p, f p ∂μ)^2 ≤ ∫ y, f y * (∫ p, Wt (A p / A y) * f p ∂μ) ∂μ := by
  let m := ∫ p, w (A p) ∂μ
  let v (k : K) := w k / m
  have hv : Continuous v := hw.div_const _
  have hv0 (k : K) : 0 ≤ v k := div_nonneg (hw0 k) hw1.le
  have hv1 : (∫ p, v (A p) ∂μ) = 1 := by
    unfold v
    rw [integral_div]
    exact div_self hw1.ne'
  let Wt (k : K) := ∫ x, v (A x) * v (A x*k) ∂μ
  have hwt : Continuous Wt :=
    jjsCont μ (fun k x => v (A x) * v (A x*k)) (by fun_prop)
  have hwt0 (k : K) : 0 ≤ Wt k :=
    integral_nonneg fun _ => mul_nonneg (hv0 _) (hv0 _)
  have hav (x : X) : (∫ p, v (A x*A p) ∂μ) = 1 := by
    simp_rw [mul_comm (A x)]
    exact (hinv v hv x).trans hv1
  have hwt1 : (∫ p, Wt (A p) ∂μ) = 1 := by
    unfold Wt
    rw [jjsSwap μ (fun p x => v (A x) * v (A x*A p)) (by fun_prop)]
    simp_rw [integral_const_mul, hav, mul_one]
    exact hv1
  have ht (y : X) : (∫ p, Wt (A p / A y) ∂μ) = 1 := by
    have heq := hinv (fun k => Wt (k / A y)) (by fun_prop) y
    simp only [mul_div_cancel_right] at heq
    exact heq.symm.trans hwt1
  refine ⟨Wt,hwt,hwt0,?_,hwt1,?_,?_⟩
  · intro k hk
    by_contra! h
    apply hk.not_ge
    apply integral_nonpos
    intro x
    change v (A x) * v (A x*k) ≤ 0
    by_cases hx : 0 < w (A x)
    · exact mul_nonpos_of_nonneg_of_nonpos (hv0 _) (div_nonpos_of_nonpos_of_nonneg
        (h (A x) hx) hw1.le)
    · exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hw1.le) (hv0 _)
  · intro y
    have hi {g : X → ℝ} (hg : Continuous g) : Integrable g μ :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ p, Wt (A p / A y) * M ∂μ := by
        refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) (fun p => ?_)
        rw [abs_mul, abs_of_nonneg (hwt0 _)]
        exact mul_le_mul_of_nonneg_left (hb p) (hwt0 _)
      _ = M := by rw [integral_mul_const, ht, one_mul]
  let Q (k : K) := ∫ p, v (k*A p)*f p ∂μ
  let q (x : X) := Q (A x)
  have hQ : Continuous Q := jjsCont μ (fun k p => v (k*A p)*f p) (by fun_prop)
  have hq : Continuous q := hQ.comp hA
  have avq : (∫ x, q x ∂μ) = ∫ p, f p ∂μ := by
    unfold q Q
    rw [jjsSwap μ (fun x p => v (A x*A p)*f p) (by fun_prop)]
    simp_rw [integral_mul_const, hinv v hv, hv1, one_mul]
  have pair (p y : X) : Wt (A p / A y) = ∫ x, v (A x*A y)*v (A x*A p) ∂μ := by
    have e := hinv (fun k => v k * v (k * (A p / A y))) (by fun_prop) y
    simp only [mul_assoc, mul_div_cancel] at e
    exact e.symm
  have factor (y : X) :
      (∫ p, Wt (A p / A y) * f p ∂μ) = ∫ x, v (A x*A y)*q x ∂μ := by
    simp_rw [pair, ← integral_mul_const]
    rw [jjsSwap μ (fun p x => v (A x*A y)*v (A x*A p)*f p) (by fun_prop)]
    simp_rw [mul_assoc, integral_const_mul]
    rfl
  have sqr : (∫ y, f y * (∫ p, Wt (A p / A y) * f p ∂μ) ∂μ) = ∫ x, q x^2 ∂μ := by
    simp_rw [factor, ← integral_const_mul]
    rw [jjsSwap μ (fun y x => f y * (v (A x*A y)*q x)) (by fun_prop)]
    simp_rw [show ∀ x y, f y * (v (A x*A y)*q x) = v (A x*A y)*f y*q x from
      fun x y => by ring, integral_mul_const, sq]
    rfl
  rw [sqr, ← avq]
  exact jjsMean μ q hq

noncomputable def jjVec [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ] (f : C(U N,ℂ)) : Lp ℂ 2 μ :=
  (ContinuousMap.memLp μ ℂ f).toLp f

theorem jjKoop [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ]
    (hinv : ∀ n : N, MeasurePreserving (fun p : U N => p.map (n+·)) μ μ) :
    ∃ T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ, ∀ (g : C(U N,ℂ)) (n : N),
      T^[n.val] (jjVec μ g) =
        jjVec μ ⟨fun p : U N => g (p.map (n+·)), g.continuous.comp (jjCont n)⟩ := by
  let T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ _ (hinv 1)
  let S (g : C(U N,ℂ)) (n : N) : C(U N,ℂ) :=
    ⟨fun p : U N => g (p.map (n+·)), g.continuous.comp (jjCont n)⟩
  have hT (g : C(U N,ℂ)) : T (jjVec μ g) = jjVec μ (S g 1) := rfl
  refine ⟨T,fun g n => ?_⟩
  change T^[n.val] (jjVec μ g) = jjVec μ (S g n)
  induction n using PNat.recOn with
  | one => exact hT g
  | succ n ih =>
    rw [PNat.add_coe, PNat.one_coe, Function.iterate_succ_apply', ih, hT]
    congr 1
    ext p
    change g ((p.map (1 + ·)).map (n + ·)) = g (p.map ((n+1) + ·))
    rw [Ultrafilter.map_map, Function.comp_def]
    simp only [add_assoc]

theorem jjDensity [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ] [μ.Regular] (v : Lp ℂ 2 μ)
    (ε : ℝ) (he : 0 < ε) : ∃ g : C(U N,ℂ), ‖jjVec μ g - v‖ ≤ ε := by
  obtain ⟨g,hg⟩ := (ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ
    ENNReal.ofNat_ne_top).exists_dist_lt v he
  rw [dist_comm,dist_eq_norm] at hg
  exact ⟨g,hg.le⟩

theorem jjMap [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ] (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (ht : ∀ (g : C(U N,ℂ)) (n : N), T^[n.val] (jjVec μ g) =
      jjVec μ ⟨fun p : U N => g (p.map (n+·)), g.continuous.comp (jjCont n)⟩)
    {K : Type} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (a : N → K) (A : U N → K) (hA : Continuous A)
    (hs : ∀ (p : U N) (n : N), A (p.map (n+·)) = A p * a n)
    (g : K → ℝ) (hg : Continuous g) :
    hubCompact T (jjVec μ ⟨fun p => (g (A p) : ℂ), Complex.continuous_ofReal.comp (hg.comp hA)⟩) := by
  let G : C(U N,ℂ) := ⟨fun p => (g (A p) : ℂ), Complex.continuous_ofReal.comp (hg.comp hA)⟩
  let B : C(K × U N,ℂ) := ⟨fun x => (g (A x.2 * x.1) : ℂ),
    Complex.continuous_ofReal.comp (hg.comp ((hA.comp continuous_snd).mul continuous_fst))⟩
  let P (x : K) := jjVec μ (B.curry x)
  have hc : Continuous P :=
    (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).continuous.comp B.curry.continuous
  let R (n : N) := T^[n.val] (jjVec μ G)
  have htb : TotallyBounded (Set.range R) := by
    apply (isCompact_range hc).totallyBounded.subset
    rintro _ ⟨n,rfl⟩
    refine ⟨a n,?_⟩
    unfold P R
    rw [ht]
    congr 1
    ext p
    change (g (A p * a n) : ℂ) = (g (A (p.map (n+·))) : ℂ)
    rw [hs]
  intro ε he
  obtain ⟨s,hs',hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded htb ε he
  obtain ⟨L,hL⟩ := (hfin.image (Function.invFun R)).bddAbove
  refine ⟨L,fun n => ?_⟩
  obtain ⟨x,hx,hxn⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_range_self n))
  refine ⟨Function.invFun R x,hL (Set.mem_image_of_mem _ hx),?_⟩
  change ‖R n - R (Function.invFun R x)‖ ≤ ε
  rw [← dist_eq_norm, Function.invFun_eq (hs' hx)]
  exact (Metric.mem_ball.mp hxn).le

theorem jjNorm [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ] (g : C(U N,ℂ)) (M : ℝ)
    (hb : ∀ p, ‖g p‖ ≤ M) : ‖jjVec μ g‖ ≤ M := by
  have hM := (norm_nonneg _).trans (hb (pure 1))
  have he : ∀ᵐ p ∂μ, ‖jjVec μ g p‖ ≤ M := by
    unfold jjVec
    filter_upwards [(ContinuousMap.memLp (p := 2) μ ℂ g).coeFn_toLp] with p h
    rw [h]
    exact hb p
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (f := jjVec μ g) hM he

theorem jjInner [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ] (g h : C(U N,ℂ)) :
    inner ℂ (jjVec μ g) (jjVec μ h) = ∫ p, h p * star (g p) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  unfold jjVec
  filter_upwards [(ContinuousMap.memLp (p := 2) μ ℂ g).coeFn_toLp,
    (ContinuousMap.memLp (p := 2) μ ℂ h).coeFn_toLp] with p hg hh
  rw [hg,hh,RCLike.inner_apply,starRingEnd_apply]

theorem jjFat {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → ℝ) (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) (hw1 : (∫ p, w p ∂μ) = 1)
    (L : ℝ) (hL : ∀ p, w p ≤ L) (v : ℕ → X → ℝ) (hv : ∀ n, Measurable (v n))
    (M : ℝ) (hb : ∀ n p, |v n p| ≤ M) (r : ℝ)
    (hz : ∀ᶠ n in atTop, r ≤ ∫ p, w p * v n p ∂μ) :
    0 < μ {p | 0 < w p ∧ r ≤ limsup (fun n => v n p) atTop} := by
  let f (n : ℕ) (p : X) := w p * v n p
  let u (n : ℕ) (p : X) := ⨆ k : ℕ, f (n+k) p
  let J (p : X) := ⨅ n, u n p
  have hm (n : ℕ) : Measurable (u n) :=
    Measurable.iSup fun k => hw.mul (hv (n+k))
  have hf (n : ℕ) (p : X) : ‖f n p‖ ≤ (L*M) := by
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 p)]
    exact mul_le_mul (hL p) (hb n p) (abs_nonneg _) ((hw0 p).trans (hL p))
  have hsup (n : ℕ) (p : X) (k : ℕ) : f (n+k) p ≤ u n p := by
    refine le_ciSup ⟨(L*M), ?_⟩ k
    rintro _ ⟨i,rfl⟩
    exact (le_abs_self _).trans (hf _ _)
  have hle (n : ℕ) (p : X) : f n p ≤ u n p := hsup n p 0
  have hu (n : ℕ) (p : X) : ‖u n p‖ ≤ (L*M) := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(abs_le.mp (hf n p)).1.trans (hle n p),
      ciSup_le fun k => (abs_le.mp (hf (n+k) p)).2⟩
  have hlow (p : X) : BddBelow (Set.range (fun n => u n p)) := by
    refine ⟨-(L*M), ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (abs_le.mp (hu i p)).1
  have ht (p : X) : Tendsto (fun n => u n p) atTop (𝓝 (J p)) := by
    refine tendsto_atTop_ciInf ?_ (hlow p)
    intro i j hij
    refine ciSup_le fun k => ?_
    rw [show j+k = i+(j-i+k) by omega]
    exact hsup _ _ _
  have hi : ∀ᶠ n in atTop, r ≤ ∫ p, u n p ∂μ := by
    filter_upwards [hz] with n hn
    refine hn.trans ?_
    exact integral_mono
      (Integrable.of_bound (hw.mul (hv n)).aestronglyMeasurable (L*M) (Eventually.of_forall (hf n)))
      (Integrable.of_bound (hm n).aestronglyMeasurable (L*M) (Eventually.of_forall (hu n))) (hle n)
  have hint : Integrable J μ :=
    Integrable.of_bound (Measurable.iInf hm).aestronglyMeasurable (L*M)
      (Eventually.of_forall fun p => le_of_tendsto (ht p).norm (Eventually.of_forall fun n => hu n p))
  have hpos : r ≤ ∫ p, J p ∂μ :=
    ge_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ => (L*M))
      (fun n => (hm n).aestronglyMeasurable) (integrable_const (L*M))
      (fun n => Eventually.of_forall (hu n)) (Eventually.of_forall ht)) hi

  by_contra h
  have hem : ∀ᵐ p ∂μ, ¬(0 < w p ∧ r ≤ limsup (fun n => v n p) atTop) := by
    rw [ae_iff]
    simp only [not_not]
    exact nonpos_iff_eq_zero.mp (le_of_not_gt h)
  have hlt : ∀ᵐ p ∂μ, 0 < w p → J p < w p * r := by
    filter_upwards [hem] with p hp'
    intro hwp
    have hneg : limsup (fun n => v n p) atTop < r :=
      lt_of_not_ge fun h' => hp' ⟨hwp,h'⟩
    obtain ⟨c,hc,hc0⟩ := exists_between hneg
    have hbd : IsBoundedUnder (· ≤ ·) atTop (fun n => v n p) :=
      isBoundedUnder_of_eventually_le (a := M)
        (Eventually.of_forall fun n => (le_abs_self _).trans (hb n p))
    obtain ⟨n,hn⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hc hbd)
    refine (ciInf_le (hlow p) n).trans_lt (lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hc0 hwp))
    exact ciSup_le fun k => mul_le_mul_of_nonneg_left (hn (n+k) (Nat.le_add_right _ _)).le hwp.le
  have hle' : J ≤ᵐ[μ] (fun p => w p * r) := by
    filter_upwards [hlt] with p hneg
    rcases (hw0 p).eq_or_lt with h0|h'
    · exact (ciInf_le (hlow p) 0).trans (ciSup_le fun k => by simp [f, ← h0])
    exact (hneg h').le
  have hwi : Integrable w μ :=
    Integrable.of_bound hw.aestronglyMeasurable L (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 p)]
      exact hL p)
  have heq : J =ᵐ[μ] fun p => w p * r := by
    apply (integral_eq_iff_of_ae_le hint (hwi.mul_const r) hle').mp
    apply le_antisymm (integral_mono_ae hint (hwi.mul_const r) hle')
    rw [integral_mul_const, hw1, one_mul]
    exact hpos
  have hwz : w =ᵐ[μ] 0 := by
    filter_upwards [hlt, heq] with p hneg heq'
    exact le_antisymm (le_of_not_gt fun h' => (hneg h').ne heq') (hw0 p)
  rw [integral_congr_ae hwz] at hw1
  simp at hw1

theorem jjTake {I : Type} [Countable I] (q : U ℕ) (hq : free q) (u : I → ℕ → ℂ)
    (z : I → ℂ) (h : ∀ i, Tendsto (u i) q.toFilter (𝓝 (z i))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, Tendsto (u i ∘ t) atTop (𝓝 (z i)) := by
  let V (n : ℕ) (i : I) := u i n
  have hc : MapClusterPt z atTop V :=
    mapClusterPt_iff_ultrafilter.mpr ⟨q, by rw [← Nat.cofinite_eq_atTop]; exact hq,
      tendsto_pi_nhds.mpr h⟩
  obtain ⟨t,ht,hz⟩ := hc.tendsto_subseq
  exact ⟨t,ht,tendsto_pi_nhds.mp hz⟩

theorem jjFree (F : W N) (hf : fol F) (p : U N) (hp : ess F p) : free p := by
  have hg := cardGrows F hf.1 (· + ·) add_right_injective hf.2
  intro S hS
  change S ∈ p
  by_contra hn
  exact posMany F hg Sᶜ (hp Sᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hn)) hS

theorem jjeWeak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (b y : H) (hb : hubWeak T b) (F : W N) (hf : fol F)
    (p : U N) (hp : ess F p) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in p.toFilter, ‖inner ℂ y (T^[n.val] b)‖ < δ := by
  let S := {n : N | δ ≤ ‖inner ℂ (T^[n.val] b) y‖}
  have hs : Tendsto (Audit.A3307.dens F S) atTop (𝓝 0) := hb δ hd y F hf
  have hn : S ∉ p := fun h => (hp _ h).ne' hs.limsup_eq
  have hc : Sᶜ ∈ p.toFilter := Ultrafilter.compl_mem_iff_notMem.mpr hn
  filter_upwards [hc] with n h
  rw [norm_inner_symm]
  exact lt_of_not_ge h

theorem jjEnd {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (x c b y w : H) (hx : x = c+b) (hb : hubWeak T b)
    (F : W N) (hf : fol F) (p : U N) (hp : ess F p) (M δ : ℝ) (hm : 1 ≤ M)
    (hd : 0 < δ) (hy : ‖y‖ ≤ M) (hx' : ‖x‖ ≤ M) (hw : ‖w-c‖ ≤ δ)
    (hret : {n : N | ‖T^[n.val] c-c‖ < δ} ∈ p) (v : N → ℝ)
    (hv : ∀ n, (v n : ℂ) = inner ℂ y (T^[n.val] x)) (r : ℝ)
    (hr : r ≤ (inner ℂ y w).re) :
    ∃ z : ℝ, Tendsto v p.toFilter (𝓝 z) ∧ r - 3*δ*M ≤ z := by
  have hM : 0 ≤ M := zero_le_one.trans hm
  have hi (k : ℕ) : ‖T^[k] x‖ = ‖x‖ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', T.norm_map, ih]
  have hbd (n : N) : v n ∈ Metric.closedBall (0:ℝ) (M*M) := by
    rw [Metric.mem_closedBall, dist_zero_right, ← Complex.norm_real, hv]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hy ((hi n.val).trans_le hx') (norm_nonneg _) hM)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℝ) (M*M)).ultrafilter_le_nhds' (p.map v)
    (show ∀ᶠ n in p.toFilter, v n ∈ Metric.closedBall (0:ℝ) (M*M) from Eventually.of_forall hbd)
  have ht : Tendsto v p.toFilter (𝓝 z) := hz
  refine ⟨z, ht, ge_of_tendsto ht ?_⟩
  have hlin (k : ℕ) : T^[k] x = T^[k] c + T^[k] b := by
    induction k with
    | zero => exact hx
    | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have hdiff (u v : H) (h : ‖u-v‖ ≤ δ) :
      (inner ℂ y u).re - (inner ℂ y v).re ≤ M*δ := by
    rw [← Complex.sub_re, ← inner_sub_right]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul hy h (norm_nonneg _) hM))
  filter_upwards [show ∀ᶠ n in p.toFilter, ‖T^[n.val] c-c‖ < δ from hret,
    jjeWeak T b y hb F hf p hp δ hd] with n hn hweak
  have hnc : ‖c-T^[n.val] c‖ ≤ δ := (norm_sub_rev _ _).trans_le hn.le
  have hneg := (abs_le.mp ((Complex.abs_re_le_norm _).trans hweak.le)).1
  have hval := congrArg Complex.re (hv n)
  rw [Complex.ofReal_re, hlin, inner_add_right, Complex.add_re] at hval
  have hδ := mul_le_mul_of_nonneg_left hm hd.le
  linarith only [hr, hdiff w c hw, hdiff c _ hnc, hneg, hval, hδ]

theorem jjgDual {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup E] [Module ℂ E] (X : E →ₗ[ℂ] H) (R : E →ₗ[ℂ] ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ c, ‖R c‖ ≤ M * ‖X c‖) :
    ∃ y : H, ‖y‖ ≤ M ∧ ∀ c, inner ℂ y (X c) = R c := by
  have hk : X.rangeRestrict.ker ≤ R.ker := by
    rw [LinearMap.ker_rangeRestrict]
    intro c hc
    have h := hb c
    rw [LinearMap.mem_ker.mp hc, norm_zero, mul_zero] at h
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp h)
  let L : X.range →ₗ[ℂ] ℂ :=
    LinearMap.liftOfSurjective X.surjective_rangeRestrict ⟨R,hk⟩
  have hL (c : E) : L (X.rangeRestrict c) = R c :=
    LinearMap.equivOfSurjective_apply X.surjective_rangeRestrict hk
  have hbound (w : X.range) : ‖L w‖ ≤ M * ‖w‖ := by
    obtain ⟨c,rfl⟩ := X.surjective_rangeRestrict w
    rw [hL]
    exact hb c
  obtain ⟨F,hF,hn⟩ := exists_extension_norm_eq X.range (L.mkContinuous M hbound)
  obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℂ H).surjective F
  refine ⟨y, ?_, fun c => ?_⟩
  · rw [← (InnerProductSpace.toDual ℂ H).norm_map y, hy, hn]
    exact L.mkContinuous_norm_le hM hbound
  · rw [← InnerProductSpace.toDual_apply_apply, hy]
    exact (hF (X.rangeRestrict c)).trans (hL c)

theorem jjgRow (D : W N) (hf : fol D) (f g : CF N) (M : ℝ)
    (hg : ∀ n, ‖g n‖ ≤ M) (k : ℕ) :
    ‖avr D (fun j => f j * star (g j)) k‖ ≤ M * Real.sqrt (energy D f k) := by
  have hp : 0 < ((D k).card : ℝ) := by exact_mod_cast (hf.1 k).card_pos
  have hh : Real.sqrt (energy D g k) ≤ M := by
    refine Real.sqrt_le_iff.mpr ⟨(norm_nonneg _).trans (hg 1), ?_⟩
    unfold energy avgR
    rw [div_le_iff₀ hp, mul_comm]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (D k) (fun n => ‖g n‖^2)
      (M^2) (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hg n) 2)
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
  unfold avr energy avgR
  rw [norm_div, Complex.norm_natCast, Real.sqrt_div (by positivity),
    Real.sqrt_div (by positivity), div_mul_div_comm, Real.mul_self_sqrt hp.le]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem jjgFinite {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : I → H) (u : I → CF N) (D : W N) (hf : fol D)
    (hu : ∀ i j, ip D (u i) (u j) (inner ℂ (x j) (x i)))
    (g : CF N) (M : ℝ) (hg : ∀ n, ‖g n‖ ≤ M)
    (r : I → ℂ) (hr : ∀ i, ip D (u i) g (r i)) (S : Finset I) (c : I → ℂ) :
    ‖∑ i ∈ S, c i * r i‖ ≤ M * ‖∑ i ∈ S, c i • x i‖ := by
  let v := ∑ i ∈ S, c i • x i
  let w : CF N := fun n => ∑ i ∈ S, c i * u i n
  have hwi (j : I) : ip D w (u j) (inner ℂ (x j) v) := by
    simpa only [w, v, inner_sum, inner_smul_right] using
      ipSum S c u (u j) (fun i => inner ℂ (x j) (x i)) (fun i => hu i j)
  have hiw (j : I) : ip D (u j) w (inner ℂ v (x j)) := by
    have h : star (inner ℂ (x j) v) = inner ℂ v (x j) := inner_conj_symm _ _
    exact h ▸ ipFlip (hwi j)
  have hww : ip D w w (inner ℂ v v) := by
    have h := ipSum S c u w (fun i => inner ℂ v (x i)) hiw
    have he : inner ℂ v v = ∑ i ∈ S, c i * inner ℂ v (x i) := by
      conv => lhs; rhs; unfold v
      rw [inner_sum]
      simp only [inner_smul_right]
    rw [he]
    exact h
  have hs : (inner ℂ v v).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  have ht := (tendSelf hww).sqrt
  rw [hs, Real.sqrt_sq (norm_nonneg _)] at ht
  have hrg : ip D w g (∑ i ∈ S, c i * r i) := ipSum S c u g r hr
  unfold ip at hrg
  exact le_of_tendsto_of_tendsto' hrg.norm (ht.const_mul M) (jjgRow D hf w g M hg)

theorem jjGram {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x : I → H) (u : I → CF N) (D : W N) (hf : fol D)
    (hu : ∀ i j, ip D (u i) (u j) (inner ℂ (x j) (x i)))
    (g : CF N) (M : ℝ) (hg : ∀ n, ‖g n‖ ≤ M)
    (r : I → ℂ) (hr : ∀ i, ip D (u i) g (r i)) :
    ∃ y : H, ‖y‖ ≤ M ∧ ∀ i, inner ℂ y (x i) = r i := by
  have hb (c : I →₀ ℂ) :
      ‖Finsupp.linearCombination ℂ r c‖ ≤ M * ‖Finsupp.linearCombination ℂ x c‖ := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using
      jjgFinite x u D hf hu g M hg r hr c.support c
  obtain ⟨y,hy,he⟩ := jjgDual (Finsupp.linearCombination ℂ x) (Finsupp.linearCombination ℂ r)
    M ((norm_nonneg _).trans (hg 1)) hb
  refine ⟨y,hy,fun i => ?_⟩
  simpa only [Finsupp.linearCombination_single, one_smul] using he (Finsupp.single i 1)

theorem jjIp {I : Type} [Countable I] (B : W N) (hf : fol B) (u : I → CF N)
    (hu : ∀ i, bd (u i)) (g : CF N) (hg : bd g) :
    ∃ D, subW B D ∧ ∃ r : I → ℂ, ∀ i, ip D (u i) g (r i) := by
  choose M hM using hu
  obtain ⟨R,hR⟩ := hg
  let K (i : I) := Metric.closedBall (0 : ℂ) (M i * R)
  have hK (i : I) : CompactSpace (K i) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let a (j : ℕ) (i : I) := avr B (fun n => u i n * star (g n)) j
  have hb (j : ℕ) (i : I) : a j i ∈ K i := by
    have hp : 0 < ((B j).card : ℝ) := by exact_mod_cast (hf.1 j).card_pos
    unfold a K avr
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_natCast,
      div_le_iff₀ hp, mul_comm]
    refine (norm_sum_le_of_le (B j) (n := fun _ => M i * R) ?_).trans_eq ?_
    · intro n _
      rw [norm_mul, norm_star]
      exact mul_le_mul (hM i n) (hR n) (norm_nonneg _) ((norm_nonneg _).trans (hM i n))
    · rw [sum_const, nsmul_eq_mul]
  let v (j : ℕ) (i : I) : K i := ⟨a j i, hb j i⟩
  obtain ⟨r,t,ht,hr⟩ := CompactSpace.tendsto_subseq v
  refine ⟨B ∘ t, ⟨t,ht,rfl⟩, fun i => (r i).val, ?_⟩
  intro i
  exact (continuous_subtype_val.tendsto (r i)).comp (tendsto_pi_nhds.mp hr i)

theorem jjIpReal (B : W N) (x g : CF N) (hg : realF g) (z : ℂ) (h : ip B x g z) :
    Tendsto (avgR B (fun n => (x n).re * (g n).re)) atTop (𝓝 z.re) := by
  unfold ip at h
  unfold realF at hg
  apply ((Complex.continuous_re.tendsto z).comp h).congr
  intro j
  simp only [Function.comp_apply, avr, avgR, Complex.div_natCast_re, Complex.re_sum,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, hg, neg_zero,
    mul_zero, sub_zero]

theorem jjIpBoth (B : W N) (x g : CF N) (hx : realF x) (hg : realF g) (z : ℂ)
    (h : ip B x g z) : (z.re : ℂ) = z := by
  unfold ip at h
  unfold realF at hx hg
  have hi : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 z.im) := by
    apply ((Complex.continuous_im.tendsto z).comp h).congr
    intro j
    simp only [Function.comp_apply, avr, Complex.div_natCast_im, Complex.im_sum,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hx, hg,
      neg_zero, mul_zero, zero_mul, add_zero, sum_const_zero, zero_div]
  exact Complex.ext rfl (tendsto_nhds_unique tendsto_const_nhds hi)

theorem jjFind [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ] (F : W N) (hess : μ {p | ess F p} = 1)
    (D : W N) (hf : fol D) (f Wt G w : C(U N,ℝ))
    (h0 : ∀ p, 0 ≤ Wt p) (hw1 : (∫ p, Wt p ∂μ) = 1)
    (hG : ∀ n : N, (∫ p : U N, Wt p * f (p.map (n+·)) ∂μ) = G (pure n))
    (r : ℝ) (hr : ∀ᶠ i in atTop, r ≤ avgR D (fun n => w (pure n) * G (pure n)) i) :
    ∃ p : U N, ess F p ∧ 0 < Wt p ∧ ∃ B, subW D B ∧ ∃ z : ℝ, r ≤ z ∧
      Tendsto (avgR B (fun n => w (pure n) * f (p.map (n+·)))) atTop (𝓝 z) := by
  let b (n : N) (p : U N) := w (pure n) * f (p.map (n+·))
  let v (i : ℕ) (p : U N) := avgR D (fun n => b n p) i
  have hb (n : N) : Continuous (b n) := continuous_const.mul (f.continuous.comp (jjCont n))
  have hv (i : ℕ) : Measurable (v i) :=
    ((continuous_finsetSum (D i) fun n _ => hb n).div_const _).measurable
  let M := ‖w‖ * ‖f‖
  have hm (i : ℕ) (p : U N) : |v i p| ≤ M := by
    have hi : 0 < ((D i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
    unfold v
    rw [avgR, abs_div, Nat.abs_cast, div_le_iff₀ hi, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    unfold b
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul (w.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have heq (i : ℕ) : (∫ p, Wt p * v i p ∂μ) = avgR D (fun n => w (pure n) * G (pure n)) i := by
    have hi (n : N) : Integrable (fun p => Wt p * b n p) μ :=
      (Wt.continuous.mul (hb n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold v avgR
    simp_rw [← mul_div_assoc, mul_sum]
    rw [integral_div, integral_finsetSum (D i) (fun n _ => hi n)]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    unfold b
    simp_rw [mul_left_comm _ (w (pure n)), integral_const_mul, hG]
  have hwt (p : U N) : Wt p ≤ ‖Wt‖ := (le_abs_self _).trans (Wt.norm_coe_le_norm _)
  have hz : ∀ᶠ i in atTop, r ≤ ∫ p, Wt p * v i p ∂μ := by
    simp_rw [heq]
    exact hr
  have hpos := jjFat μ Wt Wt.continuous.measurable h0 hw1 _ hwt v hv M hm r hz
  have hex : ∃ p, ess F p ∧ 0 < Wt p ∧ r ≤ limsup (fun i => v i p) atTop := by
    by_contra h
    have hsub : {p | 0 < Wt p ∧ r ≤ limsup (fun i => v i p) atTop} ⊆ {p | ess F p}ᶜ :=
      fun p hp h' => h ⟨p,h',hp⟩
    have hl := hpos.trans_le (measure_mono hsub)
    rw [measure_compl (closedEssential F).measurableSet (measure_ne_top μ _),
      hess,measure_univ,tsub_self] at hl
    exact lt_irrefl _ hl
  obtain ⟨p,hp,hwp,hlim⟩ := hex
  have hle : IsBoundedUnder (· ≤ ·) atTop (fun i => v i p) :=
    isBoundedUnder_of_eventually_le (a := M) (Eventually.of_forall fun i => (abs_le.mp (hm i p)).2)
  have hge : IsBoundedUnder (· ≥ ·) atTop (fun i => v i p) :=
    ⟨-M, eventually_map.mpr (Eventually.of_forall fun i => (abs_le.mp (hm i p)).1)⟩
  obtain ⟨t,ht,htr⟩ := exists_seq_tendsto_limsup hge.isCoboundedUnder_le hle
  obtain ⟨s,hs,hts⟩ := strictMono_subseq_of_tendsto_atTop htr
  exact ⟨p,hp,hwp,D ∘ (t ∘ s),⟨t ∘ s,hts,rfl⟩,_,hlim,ht.comp hs.tendsto_atTop⟩

noncomputable def jjReal (f : C(U N,ℝ)) : C(U N,ℂ) :=
  ⟨fun p => (f p : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

theorem jjRe [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ] (g : C(U N,ℂ)) (h : C(U N,ℝ)) :
    (inner ℂ (jjVec μ g) (jjVec μ (jjReal h))).re = ∫ p, (g p).re * h p ∂μ := by
  rw [jjInner]
  have hi : Integrable (fun p => jjReal h p * star (g p)) μ :=
    ((jjReal h).continuous.mul g.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← RCLike.re_to_complex, ← integral_re hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  change ((h p : ℂ) * star (g p)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.star_def,
    Complex.conj_re, mul_comm]


theorem jjRows [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ] (F : W N)
    (q : U ℕ) (hq : free q)
    (hm : ∀ f : U N → ℝ, Continuous f →
      Tendsto (avgR F (fun x => f (pure x))) q.toFilter (𝓝 (∫ y, f y ∂μ)))
    {I : Type} [Countable I] (u : I → C(U N,ℂ)) (h : C(U N,ℝ)) :
    ∃ D, subW F D ∧
      (∀ i j, ip D (fun n => u i (pure n)) (fun n => u j (pure n))
        (inner ℂ (jjVec μ (u j)) (jjVec μ (u i)))) ∧
      Tendsto (avgR D (fun n => h (pure n))) atTop (𝓝 (∫ p, h p ∂μ)) := by
  have hc (g : U N → ℂ) (hg : Continuous g) :
      Tendsto (avr F (fun n => g (pure n))) q.toFilter (𝓝 (∫ p, g p ∂μ)) := by
    have hi : Integrable g μ := hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hr := hm _ (Complex.continuous_re.comp hg)
    have hj := hm _ (Complex.continuous_im.comp hg)
    have he : (∫ p, g p ∂μ) =
        (↑(∫ p, (g p).re ∂μ) : ℂ) + (↑(∫ p, (g p).im ∂μ) : ℂ) * Complex.I :=
      (integral_re_add_im hi).symm
    rw [he]
    refine (hr.ofReal.add (hj.ofReal.mul_const Complex.I)).congr' ?_
    refine Eventually.of_forall fun i => ?_
    simp only [Function.comp_apply,avgR,avr,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_sum,div_mul_eq_mul_div,← add_div, sum_mul,← sum_add_distrib,Complex.re_add_im]
  let V : Option (I × I) → ℕ → ℂ
    | none => fun k => (avgR F (fun n => h (pure n)) k : ℂ)
    | some (i,j) => avr F (fun n => u i (pure n) * star (u j (pure n)))
  let z : Option (I × I) → ℂ
    | none => (↑(∫ p, h p ∂μ) : ℂ)
    | some (i,j) => ∫ p, u i p * star (u j p) ∂μ
  have ht (b : Option (I × I)) : Tendsto (V b) q.toFilter (𝓝 (z b)) := by
    rcases b with _|⟨i,j⟩
    · exact (hm _ h.continuous).ofReal
    · exact hc (fun p => u i p * star (u j p)) ((u i).continuous.mul (u j).continuous.star)
  obtain ⟨t,hmono,hlim⟩ := jjTake q hq V z ht
  refine ⟨F ∘ t,⟨t,hmono,rfl⟩,?_,?_⟩
  · intro i j
    rw [jjInner]
    exact hlim (some (i,j))
  exact (Complex.continuous_re.tendsto _).comp (hlim none)

theorem jjReturn {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (x : H) (hx : hubCompact T x) (δ : ℝ) (hd : 0 < δ) :
    ∃ B, bohr B true ∧ ∀ n ∈ B, ‖T^[n.val] x - x‖ < δ := by
  let d (m n : ℕ) := dist (T^[m] x) (T^[n] x)
  have hm (m n k : ℕ) : d (m+k) (n+k) = d m n := by
    unfold d
    rw [add_comm m k,add_comm n k,Function.iterate_add_apply,Function.iterate_add_apply]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',T.isometry.dist_eq,ih]
  have hc (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ m, ∃ k ≤ K, d m k < ε := by
    obtain ⟨K,hK⟩ := hx (ε/2) (by positivity)
    refine ⟨K.val,fun m => ?_⟩
    by_cases h : 0 < m
    · obtain ⟨k,hk,hk'⟩ := hK ⟨m,h⟩
      exact ⟨k.val,hk,by unfold d; rw [dist_eq_norm_sub]; exact hk'.trans_lt (by linarith)⟩
    · exact ⟨0,Nat.zero_le _,by simp [d,show m = 0 by omega,hε]⟩
  obtain ⟨B,hb,h⟩ := jiBohr d (fun _ => dist_self _) (fun _ _ => dist_comm _ _)
    (fun _ _ _ => dist_triangle _ _ _) hm hc δ hd
  exact ⟨B,hb,fun n hn => by simpa [d,dist_eq_norm_sub] using h n hn⟩

theorem jjTrans {K : Type} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (a : N → K) (ha : ∀ m n, a (m+n) = a m * a n) :
    ∃ A : U N → K, Continuous A ∧ (∀ n, A (pure n) = a n) ∧
      ∀ (p : U N) (n : N), A (p.map (n+·)) = A p * a n := by
  let A := Ultrafilter.extend a
  have he (n : N) : A (pure n) = a n := congrFun (ultrafilter_extend_extends a) n
  have hc : Continuous A := continuous_ultrafilter_extend _
  refine ⟨A,hc,he,?_⟩
  intro p n
  have eq : (fun p : U N => A (p.map (n+·))) = fun p => A p * a n := by
    apply denseRange_pure.equalizer (hc.comp (jjCont n)) (hc.mul continuous_const)
    funext k
    change A (pure (n+k)) = A (pure k)*a n
    rw [he,he,ha,mul_comm]
  exact congrFun eq p

theorem jjOpen {K : Type} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K]
    (V : Set K) (hv : IsOpen V) (h1 : (1:K) ∈ V) :
    ∃ O : Set K, IsOpen O ∧ 1 ∈ O ∧ ∀ t k : K, t ∈ O → t*k ∈ O → k ∈ V := by
  have h : (fun p : K × K => p.2 / p.1) ⁻¹' V ∈ 𝓝 ((1:K),1) :=
    (show Continuous (fun p : K × K => p.2 / p.1) by fun_prop).continuousAt (hv.mem_nhds (by simp [h1]))
  rw [nhds_prod_eq] at h
  obtain ⟨A,hA,B,hB,hsub⟩ := mem_prod_iff.mp h
  obtain ⟨O,hO,ho,h1'⟩ := mem_nhds_iff.mp (inter_mem hA hB)
  refine ⟨O,ho,h1',fun t k ht hk => ?_⟩
  have hv' : t*k/t ∈ V := hsub (show (t,t*k) ∈ A ×ˢ B from ⟨(hO ht).1,(hO hk).2⟩)
  simpa using hv'

theorem jjInvar [MeasurableSpace (U N)] [BorelSpace (U N)] (μ : Measure (U N)) [IsProbabilityMeasure μ] {K : Type} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (hinv : ∀ n : N, MeasurePreserving (fun p : U N => p.map (n+·)) μ μ)
    (a : N → K) (A : U N → K) (hA : Continuous A) (he : ∀ n, A (pure n) = a n)
    (hs : ∀ (p : U N) (n : N), A (p.map (n+·)) = A p * a n)
    (u : K → ℝ) (hu : Continuous u) (y : U N) :
    (∫ p, u (A p * A y) ∂μ) = ∫ p, u (A p) ∂μ := by
  have hc : Continuous (fun k => ∫ p, u (A p * k) ∂μ) := by
    simpa using continuous_parametric_integral_of_continuous (μ:=μ)
      (f:=fun k p => u (A p * k)) (hu.comp ((hA.comp continuous_snd).mul continuous_fst))
      isCompact_univ
  have eq : (fun y => ∫ p, u (A p * A y) ∂μ) = fun _ : U N => ∫ p, u (A p) ∂μ := by
    apply denseRange_pure.equalizer (hc.comp hA) continuous_const
    funext n
    have h := (integral_map (μ:=μ) (hinv n).measurable.aemeasurable
      (f:=fun p => u (A p)) (hu.comp hA).aestronglyMeasurable)
    rw [(hinv n).map_eq] at h
    simp only [Function.comp_apply,he,hs] at h ⊢
    exact h.symm
  exact congrFun eq y

theorem jjKernel [MeasurableSpace (U N)] [BorelSpace (U N)]
    (μ : Measure (U N)) [IsProbabilityMeasure μ]
    (hinv : ∀ n : N, MeasurePreserving (fun p : U N => p.map (n+·)) μ μ)
    (D : W N) (hf : fol D) (q : U ℕ) (hq : free q)
    (hm : ∀ f : U N → ℝ, Continuous f →
      Tendsto (avgR D (fun x => f (pure x))) q.toFilter (𝓝 (∫ y, f y ∂μ)))
    (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (ht : ∀ (g : C(U N,ℂ)) (n : N), T^[n.val] (jjVec μ g) =
      jjVec μ ⟨fun p : U N => g (p.map (n+·)), g.continuous.comp (jjCont n)⟩)
    (B : Set N) (hb : bohr B true) (f : C(U N,ℝ)) (M : ℝ) (hM : ∀ p, |f p| ≤ M) :
    ∃ Wt G : C(U N,ℝ), (∀ p, 0 ≤ Wt p) ∧ (∀ p : U N, 0 < Wt p → B ∈ p) ∧
      (∫ p, Wt p ∂μ) = 1 ∧ (∀ p, |G p| ≤ M) ∧ hubCompact T (jjVec μ (jjReal G)) ∧
      (∫ p, f p ∂μ)^2 ≤ (∫ p, f p * G p ∂μ) ∧
      ∀ n : N, (∫ p : U N, Wt p * f (p.map (n+·)) ∂μ) = G (pure n) := by
  obtain ⟨K,hK,met,cp,tg,a,V,ha,hv,rfl⟩ := hb
  obtain ⟨A,hA,he,hs⟩ := jjTrans a ha
  obtain ⟨O,ho,h1,ho'⟩ := jjOpen V hv.1 (hv.2.2.1 rfl)
  have hne : (a ⁻¹' O).Nonempty := by
    obtain ⟨H,hH⟩ := prove_claim_35 K a ha
    have hone : (1:K) ∈ closure (Set.range a) := hH ▸ H.one_mem
    obtain ⟨y,hy,⟨n,rfl⟩⟩ := mem_closure_iff.mp hone O ho h1
    exact ⟨n,hy⟩
  obtain ⟨w,hw,hw₀,_,hp,c,hc,hc'⟩ := jhWeight a ha O ho hne D hf
  have hw₁ : 0 < ∫ p, w (A p) ∂μ := by
    have hq' : q.toFilter ≤ atTop := by rw [← Nat.cofinite_eq_atTop];exact hq
    apply hc.trans_le
    apply ge_of_tendsto (hm (fun p => w (A p)) (hw.comp hA))
    simpa only [he] using hc'.filter_mono hq'
  obtain ⟨R,hR,h0,hpos,hI,hbnd,hlo⟩ := jjSquare μ A hA (jjInvar μ hinv a A hA he hs)
    w hw hw₀ hw₁ f f.continuous M hM
  let g (k : K) := ∫ p, R (A p / k) * f p ∂μ
  have hg : Continuous g := jjsCont μ (fun k p => R (A p / k) * f p) (by fun_prop)
  let Wt : C(U N,ℝ) := ⟨R ∘ A, hR.comp hA⟩
  refine ⟨Wt,⟨g ∘ A,hg.comp hA⟩,fun p => h0 _,?_,hI,hbnd,jjMap μ T ht a A hA hs g hg,hlo,?_⟩
  · intro p h
    obtain ⟨t,ht',hu⟩ := hpos _ h
    have hv' := ho' _ _ (hp _ ht') (hp _ hu)
    have hl := (hA.tendsto p).comp (Ultrafilter.tendsto_pure_self p)
    change (a ⁻¹' V) ∈ p.toFilter
    have hl' : Tendsto a p.toFilter (𝓝 (A p)) := by simpa only [Function.comp_def,he] using hl
    exact hl' (hv.1.mem_nhds hv')
  intro n
  let l (p : U N) := R (A p / a n) * f p
  have hl : Continuous l := by unfold l; fun_prop
  have hi := integral_map (μ:=μ) (hinv n).measurable.aemeasurable hl.aestronglyMeasurable
  rw [(hinv n).map_eq] at hi
  change (∫ p, R (A p) * f (p.map (n+·)) ∂μ) = g (A (pure n))
  rw [he]
  simpa only [l,g,hs,mul_div_cancel_right] using hi.symm

theorem jjExt (f : CF N) (hf : realF f) (M : ℝ) (hm : ∀ n, ‖f n‖ ≤ M) :
    ∃ g : C(U N,ℝ), (∀ p, |g p| ≤ M) ∧ (∀ n, (g (pure n) : ℂ) = f n) ∧
      ∀ p : U N, uShift f p (fun n => (g (p.map (n+·)) : ℂ)) := by
  let K := Metric.closedBall (0:ℝ) M
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let a (n : N) : K := ⟨(f n).re,by
    simpa [K,Metric.mem_closedBall] using (Complex.abs_re_le_norm _).trans (hm n)⟩
  let g : C(U N,ℝ) := ⟨fun p => (Ultrafilter.extend a p).val,
    continuous_subtype_val.comp (continuous_ultrafilter_extend a)⟩
  have h (n : N) : (g (pure n) : ℂ) = f n := by
    have ht : g (pure n) = (f n).re := congrArg Subtype.val (congrFun (ultrafilter_extend_extends a) n)
    apply Complex.ext
    · exact ht
    · exact (hf n).symm
  refine ⟨g,fun p => ?_,h,?_⟩
  · change |(Ultrafilter.extend a p).val| ≤ M
    simpa only [K,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using (Ultrafilter.extend a p).property
  intro p n
  have he := ((Complex.continuous_ofReal.comp (g.continuous.comp (jjCont n))).tendsto p).comp
    (Ultrafilter.tendsto_pure_self p)
  exact he.congr (fun y => h (n+y))

theorem jjSub {F D A : W N} (h : subW F D) (h' : subW D A) : subW F A := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := h'
  exact ⟨r ∘ t,hr.comp ht,rfl⟩

theorem jjSubIp {F D : W N} (h : subW F D) {x y : CF N} {z : ℂ} (hx : ip F x y z) :
    ip D x y z := by
  obtain ⟨r,hr,rfl⟩ := h
  exact (show Tendsto _ _ _ from hx).comp hr.tendsto_atTop

theorem prove_claim_10 : claim_10 := by
  intro f F a hf hb hF hav ε he
  obtain ⟨L,hL⟩ := hb
  let M := max L 1
  have hm : 1 ≤ M := le_max_right _ _
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have hM (n : N) : ‖f n‖ ≤ M := (hL n).trans (le_max_left _ _)
  let δ := ε/(6*M)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g,hg,hg',hshift⟩ := jjExt f hf.1 M hM
  let : MeasurableSpace (U N) := borel (U N)
  have : BorelSpace (U N) := ⟨rfl⟩
  obtain ⟨μ,hμ,hreg,q,hq,hint⟩ := jiMeasure F hF
  have hess : μ {p | ess F p} = 1 := (measEssential F).2 μ hμ hreg ⟨q,hq,hint⟩
  have hinv := jjInv F hF μ q hq hint
  have ha : (∫ p, g p ∂μ) = a := by
    have hr := jjIpReal F 1 f hf.1 _ hav
    have he' (n : N) : (f n).re = g (pure n) := (congrArg Complex.re (hg' n)).symm
    simp only [Pi.one_apply, Complex.one_re,one_mul,he',Complex.ofReal_re] at hr
    have hq' : q.toFilter ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hq
    exact tendsto_nhds_unique (hint _ g.continuous) (hr.mono_left hq')
  obtain ⟨T,ht⟩ := jjKoop μ hinv
  let x := jjVec μ (jjReal g)
  have hx' : ‖x‖ ≤ M := jjNorm μ (jjReal g) M (fun p => by
    change ‖(g p : ℂ)‖ ≤ _
    simpa using hg p)
  obtain ⟨ho,hdec⟩ := jjHilbert _ T
  obtain ⟨⟨c,b⟩,⟨hc,hb,hx⟩,_⟩ := hdec x
  change x = c+b at hx
  obtain ⟨S,hS,hret⟩ := jjReturn T c hc δ hd
  obtain ⟨Wt,G,h0,hp,h1,hG,hcG,hlo,hrow⟩ :=
    jjKernel μ hinv F hF q hq hint T ht S hS g M hg
  obtain ⟨w,hw⟩ := jjDensity μ c δ hd
  let R : C(U N,ℝ) := ⟨fun p => (w p).re,Complex.continuous_re.comp w.continuous⟩
  let r := a^2 - 2*δ*M
  have hineq : r < ∫ p, R p * G p ∂μ := by
    have hgG : (inner ℂ x (jjVec μ (jjReal G))).re = ∫ p, g p * G p ∂μ := jjRe μ (jjReal g) G
    rw [ha,← hgG] at hlo
    have H := ho (jjVec μ (jjReal G)) b hcG hb
    have H' : inner ℂ b (jjVec μ (jjReal G)) = 0 := by
      rw [← inner_conj_symm,H,map_zero]
    rw [hx,inner_add_left,H',add_zero] at hlo
    have hGM : ‖jjVec μ (jjReal G)‖ ≤ M := jjNorm μ (jjReal G) M (fun p => by
      change ‖(G p : ℂ)‖ ≤ _
      simpa using hG p)
    have herr := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜:=ℂ)
      (jjVec μ w - c) (jjVec μ (jjReal G))).trans (mul_le_mul hw hGM (norm_nonneg _) hd.le))
    rw [inner_sub_left,Complex.sub_re,jjRe] at herr
    have hh := (abs_le.mp herr).1
    change r < ∫ p, (w p).re * G p ∂μ
    unfold r
    linarith only [hh,hlo,mul_pos hd hm']
  let u : Option N → C(U N,ℂ) := fun i => match i with
    | none => w
    | some n => ⟨fun p : U N => jjReal g (p.map (n+·)), (jjReal g).continuous.comp (jjCont n)⟩
  obtain ⟨D,hD,hgram,hlim⟩ := jjRows μ F q hq hint u (R*G)
  have hd' := folSub F D hF hD
  obtain ⟨p,hpe,hpw,B,hB,z,hz,hz'⟩ := jjFind μ F hess D hd' g Wt G R h0 h1 hrow r
    ((hlim.eventually (lt_mem_nhds hineq)).mono fun i hi => hi.le)
  let v : CF N := fun n => g (p.map (n+·))
  have hv (n : N) : ‖v n‖ ≤ M := by simpa [v] using hg (p.map (n+·))
  have hrv : realF v := fun n => rfl
  let l (i : Option N) : CF N := fun n => u i (pure n)
  have hl (i : Option N) : bd (l i) :=
    ⟨‖u i‖,fun n => (u i).norm_coe_le_norm (pure n)⟩
  have hfb := jjSub hD hB
  obtain ⟨E,hE,s,hs⟩ := jjIp B (folSub F B hF hfb) l hl v ⟨M,hv⟩
  have hfe := jjSub hfb hE
  obtain ⟨y,hy,hy'⟩ := jjGram (fun i => jjVec μ (u i)) l E (folSub F E hF hfe)
    (fun i j => jjSubIp (jjSub hB hE) (hgram i j)) v M hv s hs
  have hwy : r ≤ (inner ℂ y (jjVec μ w)).re := by
    have hwy' : inner ℂ y (jjVec μ w) = s none := hy' none
    rw [hwy']
    have hp' := jjIpReal E (l none) v hrv _ (hs none)
    obtain ⟨t,htt,rfl⟩ := hE
    exact hz.trans_eq (tendsto_nhds_unique (hz'.comp htt.tendsto_atTop) hp')
  have heq (n : N) : l (some n) = shift f n := by
    funext m
    change (g (pure (n+m)) : ℂ) = f (m+n)
    rw [hg',add_comm]
  let V (n : N) := (s (some n)).re
  have hV (n : N) : (V n : ℂ) = s (some n) :=
    jjIpBoth E (l (some n)) v (fun m => rfl) hrv (s (some n)) (hs (some n))
  have hsv (n : N) : (V n : ℂ) = inner ℂ y (T^[n.val] x) := by
    rw [hV]
    unfold x
    rw [ht]
    exact (hy' (some n)).symm
  have hpret : {n : N | ‖T^[n.val] c-c‖ < δ} ∈ p :=
    mem_of_superset (hp p hpw) (fun n hn => hret n hn)
  obtain ⟨Z,hZ,hZ'⟩ := jjEnd T x c b y (jjVec μ w) hx hb F hF p hpe M δ hm hd hy hx'
    hw hpret V hsv r hwy
  refine ⟨E,p,v,V,Z,hfe,jjFree F hF p hpe,hshift p,jjSubIp hfe hav,?_,hZ,?_⟩
  · intro n
    rw [hV,← heq]
    exact hs (some n)
  · have hdM : δ*(6*M) = ε := div_mul_cancel₀ _ (by positivity)
    unfold r at hZ'
    linarith only [hZ',hdM,he]

theorem jjIndLimit (F : W N) (A : Set N) (a : ℝ) :
    densAt F A a ↔ Tendsto (avr F (ind A)) atTop (𝓝 (a:ℂ)) := by
  have heq (i : ℕ) : avr F (ind A) i = (proportion A (F i) : ℂ) := by
    simp [avr,ind,proportion]
  constructor
  · intro h
    apply ((Complex.continuous_ofReal.tendsto a).comp
      (show Tendsto _ _ _ from h)).congr
    exact fun i => (heq i).symm
  · intro h
    apply ((Complex.continuous_re.tendsto (a:ℂ)).comp h).congr
    intro i
    simp only [Function.comp_apply,heq,Complex.ofReal_re]

theorem prove_claim_9 : claim_9 := by
  intro A F hF a ha ε he
  have hp : posF (ind A) := by
    constructor
    · intro n
      by_cases h : n ∈ A <;> simp [ind,h]
    · intro n
      by_cases h : n ∈ A <;> simp [ind,h]
  have hb : bd (ind A) := by
    refine ⟨1,fun n => ?_⟩
    by_cases h : n ∈ A <;> simp [ind,h]
  have ho : (fun n => (1 : CF N) n * star (ind A n)) = ind A := by
    funext n
    by_cases h : n ∈ A <;> simp [ind,h]
  have hi : ip F 1 (ind A) a := by
    rw [ip,ho]
    exact (jjIndLimit F A a).mp ha
  obtain ⟨B,p,h,v,z,hB,hp',hh,hA,hv,ht,hz⟩ := prove_claim_10 (ind A) F a hp hb hF hi ε he
  refine ⟨B,p,v,z,hB,hp',?_,?_,ht,hz⟩
  · rw [ip,ho] at hA
    exact (jjIndLimit B A a).mpr hA
  intro m
  have hval (n : N) : h n = if {k | n+k ∈ A} ∈ p then 1 else 0 :=
    tendsto_nhds_unique (hh n) (prove_claim_56.2 A p n)
  let S := {n : N | n+m ∈ A ∧ {k | n+k ∈ A} ∈ p}
  have heq : (fun n => shift (ind A) m n * star (h n)) = ind S := by
    funext n
    by_cases hn : n+m ∈ A <;> by_cases hk : {k | n+k ∈ A} ∈ p <;>
      simp [hval,shift,ind,S,hn,hk]
  have hlim := hv m
  rw [ip,heq] at hlim
  exact (jjIndLimit B S (v m)).mpr hlim

theorem prove_claim_2 : claim_2 := by
  rintro A ⟨F,hf,hpos⟩
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n => proportion A (F n)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n => by
      change 0 ≤ proportion A (F n)
      unfold proportion
      positivity)⟩
  obtain ⟨r,hr,ht⟩ := exists_seq_tendsto_limsup hlo.isCoboundedUnder_le (fractionUpper F A)
  obtain ⟨s,hs,hmono⟩ := strictMono_subseq_of_tendsto_atTop ht
  let B := F ∘ (r ∘ s)
  have hb : natWin B := folSub F B hf ⟨_,hmono,rfl⟩
  have hd : densAt B A (upperD F A) := hr.comp hs.tendsto_atTop
  have hsq : 0 < upperD F A ^ 2 := sq_pos_of_pos hpos
  obtain ⟨H,p,d,L,hH,hp,_,hrow,hlim,hL⟩ :=
    prove_claim_9 A B hb _ hd _ (half_pos hsq)
  exact prove_claim_5 A ⟨H, folSub B H hb hH, p, d, L, hp, hrow, hlim,
    (sub_pos.mpr (half_lt_self hsq)).trans_le hL⟩

theorem prove_claim_1 : claim_1 := by
  intro A hpos
  have hf : natWin prefixN := by
    have h := prove_claim_51 (fun _ => 0) (fun n => n+1) (fun n => Nat.succ_pos n)
      (by simpa only [Nat.sub_zero] using tendsto_add_atTop_nat 1)
    simp only [Nat.Ico_zero_eq_range] at h
    exact h
  exact prove_claim_2 A ⟨prefixN, hf, hpos⟩

end Sub.S11024
