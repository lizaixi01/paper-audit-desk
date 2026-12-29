import Mathlib
import Audit.A3307

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11020

open Audit.A3307 Filter Topology Finset
open scoped Classical BigOperators ENNReal
noncomputable def jeR {Y : Type} (F : W Y) (h : CF Y) (i : ℕ) := Real.sqrt (energy F h i)
theorem jeAdd {Y : Type} (F : W Y) (n : ℕ) (f g : CF Y) :
    jeR F (f+g) n ≤ jeR F f n + jeR F g n := by
  have h0 (v : CF Y) : 0 ≤ ∑ i ∈ F n, ‖v i‖^2 := sum_nonneg fun i _ => sq_nonneg _
  unfold jeR energy avgR
  rw [Real.sqrt_div (h0 _), Real.sqrt_div (h0 _), Real.sqrt_div (h0 _), ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have hs := Finset.sum_le_sum (s:=F n) (fun i _ =>
    show ‖(f+g) i‖^2 ≤ ‖f i‖^2 + ‖g i‖^2 + 2*(‖f i‖*‖g i‖) from by
      rw [Pi.add_apply]
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i) (g i)) 2
      nlinarith)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (F n) (fun i => ‖f i‖) (fun i => ‖g i‖)
  nlinarith [Real.sq_sqrt (h0 f),Real.sq_sqrt (h0 g)]

theorem jeTriangle {Y : Type} (F : W Y) (i : ℕ) (f g : CF Y) :
    |jeR F f i - jeR F g i| ≤ jeR F (f-g) i := by
  have h := jeAdd F i (f-g) g
  rw [sub_add_cancel] at h
  have h' := jeAdd F i (g-f) f
  rw [sub_add_cancel] at h'
  have he : jeR F (g-f) i = jeR F (f-g) i := by
    simp only [jeR,energy,avgR,Pi.sub_apply,norm_sub_rev (g _) (f _)]
  rw [he] at h'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem jeMBd {Y : Type} [Group Y] (a : CF Y) (ha : matrixCF a) : bd a := by
  obtain ⟨n,v,w,M,_,_,h⟩ := ha
  refine ⟨‖w‖ * ‖v‖,fun g => ?_⟩
  rw [h g]
  simpa using norm_inner_le_norm (𝕜:=ℂ) (M g w) v

theorem jgTransfer {Y E : Type} [Group Y] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (a : CF Y) (v w : E)
    (M : Y → (E ≃ₗᵢ[ℂ] E)) (h1 : ∀ u, M 1 u = u)
    (hm : ∀ g h u, M (g*h) u = M g (M h u))
    (ha : ∀ g, a g = inner ℂ (M g w) v) : matrixCF a := by
  let n : N := ⟨Module.finrank ℂ E, Module.finrank_pos⟩
  let e : E ≃ₗᵢ[ℂ] Vec n := (stdOrthonormalBasis ℂ E).repr
  refine ⟨n, e v, e w, fun g => (e.symm.trans (M g)).trans e, ?_, ?_, ?_⟩
  · intro u
    change e (M 1 (e.symm u)) = u
    rw [h1, e.apply_symm_apply]
  · intro g h u
    change e (M (g*h) (e.symm u)) = e (M g (e.symm (e (M h (e.symm u)))))
    rw [e.symm_apply_apply, hm]
  · intro g
    change a g = inner ℂ (e (M g (e.symm (e w)))) (e v)
    rw [e.symm_apply_apply, e.inner_map_map, ha]

theorem jgScale {Y : Type} [Group Y] (z : ℂ) {a : CF Y} (ha : matrixCF a) :
    matrixCF (z • a) := by
  obtain ⟨n,v,w,M,h1,hm,h⟩ := ha
  refine ⟨n,z • v,w,M,h1,hm,fun g => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, inner_smul_right, h]

theorem jgAdd {Y : Type} [Group Y] {a b : CF Y} (ha : matrixCF a) (hb : matrixCF b) :
    matrixCF (a+b) := by
  obtain ⟨n,v,w,M,h1,hm,h⟩ := ha
  obtain ⟨n',v',w',M',h1',hm',h'⟩ := hb
  refine jgTransfer (a+b) (WithLp.toLp 2 (v,v')) (WithLp.toLp 2 (w,w'))
    (fun g => LinearIsometryEquiv.withLpProdCongr 2 (M g) (M' g)) ?_ ?_ ?_
  · intro u
    rw [LinearIsometryEquiv.withLpProdCongr_apply,h1,h1']
    rfl
  · intro g k u
    rw [LinearIsometryEquiv.withLpProdCongr_apply,hm,hm']
    rfl
  · intro g
    rw [Pi.add_apply, h, h']
    rfl

theorem jgConst {Y : Type} [Group Y] (z : ℂ) : matrixCF (fun _ : Y => z) := by
  refine jgTransfer _ z 1 (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => ?_)
  simp [RCLike.inner_apply]

theorem jgFinite {Y : Type} [Group Y] [Finite Y] (a : CF Y) : matrixCF a := by
  let _ := Fintype.ofFinite Y
  let M (g : Y) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft g)
  refine jgTransfer a (WithLp.toLp 2 a : EuclideanSpace ℂ Y)
    (EuclideanSpace.single 1 1) M ?_ ?_ ?_
  · intro u
    apply PiLp.ext
    intro x
    change u (1⁻¹*x) = u x
    rw [inv_one, one_mul]
  · intro g h u
    apply PiLp.ext
    intro x
    change u ((g*h)⁻¹*x) = u (h⁻¹*(g⁻¹*x))
    rw [mul_inv_rev, mul_assoc]
  · intro g
    unfold M
    rw [EuclideanSpace.piLpCongrLeft_single, EuclideanSpace.inner_single_left,
      map_one (starRingEnd ℂ), one_mul]
    change a g = a (g*1)
    rw [mul_one]

open scoped TensorProduct

theorem jgMul {Y : Type} [Group Y] {a b : CF Y}
    (ha : matrixCF a) (hb : matrixCF b) : matrixCF (a*b) := by
  obtain ⟨n,v,w,M,h1,hm,he⟩ := ha
  obtain ⟨k,x,y,L,h2,hl,hf⟩ := hb
  let P (g : Y) := TensorProduct.congrIsometry (M g) (L g)
  have hp (g : Y) (s : Vec n) (t : Vec k) :
      P g (s ⊗ₜ[ℂ] t) = M g s ⊗ₜ[ℂ] L g t := by
    unfold P
    rw [TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul]
    rfl
  refine jgTransfer (a*b) (v ⊗ₜ[ℂ] x) (w ⊗ₜ[ℂ] y) P ?_ ?_ ?_
  · intro u
    induction u using TensorProduct.inductionOn with
    | tmul s t => rw [hp, h1, h2]
    | add s t hs ht => rw [map_add, hs, ht]
  · intro g h u
    induction u using TensorProduct.inductionOn with
    | tmul s t => rw [hp, hp, hp, hm, hl]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  · intro g
    rw [Pi.mul_apply, he, hf, hp, TensorProduct.inner_tmul]

theorem jgConj {Y : Type} [Group Y] {a : CF Y} (ha : matrixCF a) :
    matrixCF (fun x => star (a x)) := by
  obtain ⟨n,v,w,M,h1,hm,he⟩ := ha
  let C (u : Vec n) : Vec n := WithLp.toLp 2 (fun i => star (u i))
  have hc (u : Vec n) : C (C u) = u := by
    ext i
    exact star_star (u i)
  have ha (x y : Vec n) : C (x+y) = C x + C y := by
    ext i
    exact star_add _ _
  have hs (z : ℂ) (x : Vec n) : C (z • x) = star z • C x := by
    ext i
    exact star_smul z (x i)
  have hn (x : Vec n) : ‖C x‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [C]
  let P (g : Y) : Vec n ≃ₗᵢ[ℂ] Vec n :=
    { toFun := fun x => C (M g (C x))
      invFun := fun x => C ((M g).symm (C x))
      left_inv := fun x => by simp only [hc, LinearIsometryEquiv.symm_apply_apply]
      right_inv := fun x => by simp only [hc, LinearIsometryEquiv.apply_symm_apply]
      map_add' := fun x y => by rw [ha, map_add, ha]
      map_smul' := fun z x => by rw [hs, map_smul, hs, star_star]; rfl
      norm_map' := fun x => by
        change ‖C (M g (C x))‖ = ‖x‖
        rw [hn, LinearIsometryEquiv.norm_map, hn] }
  refine ⟨n,C v,C w,P,?_,?_,?_⟩
  · intro u
    change C (M 1 (C u)) = u
    rw [h1, hc]
  · intro g h u
    change C (M (g*h) (C u)) = C (M g (C (C (M h (C u)))))
    rw [hm, hc]
  · intro g
    change star (a g) = inner ℂ (C (M g (C (C w)))) (C v)
    rw [he, hc]
    simp [PiLp.inner_apply, RCLike.inner_apply, C, mul_comm]

theorem jgcpEval {Y : Type} [Group Y] {w : Y → ℝ}
    (h : matrixCF (fun n => Complex.ofReal (w n))) (p : Polynomial ℝ) :
    matrixCF (fun n => Complex.ofReal (p.eval (w n))) := by
  induction p using Polynomial.induction_on with
  | C c => simpa using jgConst (Y := Y) c
  | add p q hp hq =>
    simpa only [Pi.add_def, Polynomial.eval_add, Complex.ofReal_add] using jgAdd hp hq
  | monomial k c ih =>
    simpa only [Pi.mul_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, pow_succ, Complex.ofReal_mul, mul_assoc] using jgMul ih h

theorem jgcpNear {Y : Type} [Group Y] (u : CF Y) (hu : matrixCF u)
    (a b δ : ℝ) (hδ : 0 < δ) :
    ∃ w : CF Y, matrixCF w ∧ ∀ n, ‖Complex.ofReal (min (max (u n).re a) b) - w n‖ ≤ δ := by
  have hr : matrixCF (fun n => Complex.ofReal (u n).re) := by
    have h := jgScale (1/2) (jgAdd hu (jgConj hu))
    convert h using 1
    funext n
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  obtain ⟨M,hm⟩ := jeMBd _ hr
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-M) M
    (fun x => min (max x a) b) (by fun_prop) δ hδ
  refine ⟨_, jgcpEval hr p, fun n => ?_⟩
  have he : |(u n).re| ≤ M := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hm n
  have hx := hp (u n).re (abs_le.mp he)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact hx.le

theorem jgcpClamp {Y : Type} [Group Y] (F : W Y) (hf : folG F)
    (v : CF Y) (hv : gBes F v) (a b : ℝ) :
    gBes F (fun n => Complex.ofReal (min (max (v n).re a) b)) := by
  intro ε he
  have hd : 0 < ε/3 := by positivity
  obtain ⟨u,hu,hs⟩ := hv _ hd
  obtain ⟨w,hw,hb⟩ := jgcpNear u hu a b _ hd
  let G (z : CF Y) : CF Y := fun n => Complex.ofReal (min (max (z n).re a) b)
  have hc (n : Y) : ‖(G v - G u) n‖ ≤ ‖(v-u) n‖ := by
    simp only [G,Pi.sub_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact (abs_max_sub_max_le_abs _ _ _).trans (Complex.abs_re_le_norm (v n-u n))
    · rw [sub_self,abs_zero]
      exact norm_nonneg _
  have hl (i : ℕ) : jeR F (G v - G u) i ≤ jeR F (v-u) i := by
    unfold jeR energy avgR
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hc n) 2) (by positivity))
  have hr (i : ℕ) : jeR F (G u - w) i ≤ ε/3 := by
    unfold jeR energy avgR
    have hp : 0 < ((F i).card : ℝ) := by exact_mod_cast (hf.1 i).card_pos
    refine Real.sqrt_le_iff.mpr ⟨hd.le,?_⟩
    rw [div_le_iff₀ hp, mul_comm]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (F i)
      (fun n => ‖(G u - w) n‖^2) ((ε/3)^2)
      (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hb n) 2)
  refine ⟨w,hw,?_⟩
  change sn F (G v - w) < _
  refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff he).mpr
    (show ε/3 + ε/3 < ε by linarith))
  unfold sn
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_lt_of_limsup_lt hs] with i hi
  have hsmall : jeR F (v-u) i < ε/3 := (ENNReal.ofReal_lt_ofReal_iff hd).mp hi
  have ht := jeAdd F i (G v - G u) (G u - w)
  rw [sub_add_sub_cancel] at ht
  exact ENNReal.ofReal_le_ofReal (ht.trans (add_le_add ((hl i).trans hsmall.le) (hr i)))

theorem jgInherit {Y : Type} [Group Y] (F : W Y) (hf : folG F)
    (f v : CF Y) (hv : gBes F v) :
    ∃ u, gBes F u ∧ inheritI f u ∧ ∀ i, energy F (f-u) i ≤ energy F (f-v) i := by
  by_cases ok : ∃ c d, c ≤ d ∧ withinI f c d
  · obtain ⟨c,d,_,real,bounds⟩ := ok
    let S := Set.range (fun n => (f n).re)
    let a := sInf S
    let b := sSup S
    have below : BddBelow S := ⟨c,by rintro _ ⟨n,rfl⟩; exact (bounds n).1⟩
    have above : BddAbove S := ⟨d,by rintro _ ⟨n,rfl⟩; exact (bounds n).2⟩
    have mid (n : Y) : a ≤ (f n).re ∧ (f n).re ≤ b :=
      ⟨csInf_le below ⟨n,rfl⟩,le_csSup above ⟨n,rfl⟩⟩
    have ab := (mid 1).1.trans (mid 1).2
    refine ⟨_,jgcpClamp F hf v hv a b,?_,?_⟩
    · intro l r _ inp
      have la : l ≤ a := le_csInf (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact (inp.2 n).1)
      have br : b ≤ r := csSup_le (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact (inp.2 n).2)
      exact ⟨fun n => rfl,fun n => ⟨la.trans (le_min (le_max_right _ _) ab), (min_le_right _ _).trans br⟩⟩
    intro i
    unfold energy avgR
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro n _
    exact pow_le_pow_left₀ (norm_nonneg _) (clamped a b (f n) (v n) ⟨real n,mid n⟩).1 2
  exact ⟨v,hv,fun c d h w => (ok ⟨c,d,h,w⟩).elim,fun _ => le_rfl⟩

theorem jggFirst {Y : Type} (G : W Y) (a : ℕ → CF Y) :
    ∃ u : CF Y, ∀ (i : ℕ) (S : Finset Y), (∀ k < i, G k ⊆ S) →
      (∑ x ∈ G i, ‖(u - a i) x‖ ^ 2) ≤
        ∑ x ∈ S, ∑ k ∈ range (i+1), ‖a k x - a i x‖ ^ 2 := by
  let u (x : Y) := if H : ∃ k, x ∈ G k then a (Nat.find H) x else 0
  have hval (i : ℕ) (x : Y) (hx : x ∈ G i) :
      ∃ k ≤ i, x ∈ G k ∧ u x = a k x := by
    have H : ∃ k, x ∈ G k := ⟨i, hx⟩
    exact ⟨Nat.find H, Nat.find_min' H hx, Nat.find_spec H, dite_eq_left H⟩
  refine ⟨u, ?_⟩
  intro i S hS
  calc
    _ = ∑ x ∈ G i ∩ S, ‖(u - a i) x‖ ^ 2 := by
      symm
      apply sum_subset inter_subset_left
      intro x hx hnot
      obtain ⟨k,hk,hkx,hu⟩ := hval i x hx
      have he : k = i := hk.eq_or_lt.resolve_right fun hlt =>
        hnot (mem_inter.mpr ⟨hx, hS k hlt hkx⟩)
      simp [hu, he]
    _ ≤ ∑ x ∈ G i ∩ S, ∑ k ∈ range (i+1), ‖a k x - a i x‖ ^ 2 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨k,hk,_,hu⟩ := hval i x (mem_inter.mp hx).1
      rw [Pi.sub_apply, hu]
      exact single_le_sum (f := fun l => ‖a l x - a i x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hk))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem jgGlue {Y : Type} [Group Y] [Infinite Y] (F : W Y) (hf : folG F)
    (a : ℕ → CF Y) (P : ℕ → ℕ → Prop) (h : ∀ i, ∀ᶠ j in atTop, P i j) :
    ∃ (t : ℕ → ℕ) (u : CF Y), StrictMono t ∧ (∀ i, P i (t i)) ∧
      Tendsto (fun i => jeR F (u - a i) (t i)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => ((F n).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (cardGrows F hf.1 (· * ·) mul_right_injective fun g => (hf.2 g).1)
  let S (m : ℕ) := (range (m+1)).biUnion F
  let E (i m : ℕ) := ∑ x ∈ S m, ∑ k ∈ range (i+1), ‖a k x - a i x‖ ^ 2
  have hp (i m : ℕ) : ∃ j, m < j ∧ P i j ∧ E i m / (F j).card ≤ (1/2:ℝ)^i := by
    have ht := (tendsto_const_nhds (x := E i m)).div_atTop hc
    exact ((eventually_gt_atTop m).and ((h i).and
      (ht.eventually_le_const (by positivity)))).exists
  choose nextWin hnext using hp
  let s := Nat.rec (motive := fun _ => ℕ) 0 nextWin
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun i => (hnext i (s i)).1
  let t (i : ℕ) := s (i+1)
  obtain ⟨u, hu⟩ := jggFirst (F ∘ t) a
  refine ⟨t, u, strictMono_nat_of_lt_succ (fun i => hs (Nat.lt_succ_self (i+1))),
    fun i => (hnext i (s i)).2.1, ?_⟩
  have henergy : Tendsto (fun i => energy F (u - a i) (t i)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => by unfold energy avgR; positivity) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
    intro i
    apply le_trans _ (hnext i (s i)).2.2
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply hu i (S (s i))
    intro k hk x hx
    exact mem_biUnion.mpr ⟨t k, mem_range.mpr (Nat.lt_succ_of_le (hs.monotone hk)), hx⟩
  simpa only [jeR, Real.sqrt_zero] using henergy.sqrt

theorem jgMid {Y : Type} (F : W Y) (f x y : CF Y) (i : ℕ) :
    4 * energy F (f - (1/2:ℂ) • (x+y)) i + energy F (x-y) i =
      2 * energy F (f-x) i + 2 * energy F (f-y) i := by
  have step (a b c : ℂ) :
      4 * ‖a - (1/2:ℂ) * (b+c)‖^2 + ‖b-c‖^2 =
        2 * ‖a-b‖^2 + 2 * ‖a-c‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    ring
  have h := Finset.sum_congr (s₁ := F i) rfl (fun z _ => step (f z) (x z) (y z))
  simp only [sum_add_distrib, ← mul_sum] at h
  unfold energy avgR
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, ← mul_div_assoc, ← add_div, h]

theorem jgoLower {Y : Type} [Group Y] (F : W Y) (f u : CF Y) (hu : gBes F u) (d : ℝ)
    (hl : ∀ a, matrixCF a → ∀ r : ℝ, r < d → ∀ᶠ i in atTop, r ≤ energy F (f-a) i)
    (a : CF Y) (ha : matrixCF a) (r : ℝ) (hr : r < d) :
    ∀ᶠ i in atTop, r ≤ energy F (f-u-a) i := by
  have hp (i : ℕ) : 0 ≤ energy F (f-u-a) i := by unfold energy avgR; positivity
  by_cases h : r ≤ 0
  · exact Eventually.of_forall fun i => h.trans (hp i)
  obtain ⟨s,hrs,hs⟩ := exists_between hr
  have he := sub_pos.mpr (Real.sqrt_lt_sqrt (not_le.mp h).le hrs)
  obtain ⟨b, hb, hu'⟩ := hu _ he
  filter_upwards [hl _ (jgAdd hb ha) s hs, eventually_lt_of_limsup_lt hu'] with i hi hi'
  have h1 : jeR F (u-b) i < Real.sqrt s - Real.sqrt r :=
    (ENNReal.ofReal_lt_ofReal_iff he).mp hi'
  have h2 : Real.sqrt s ≤ jeR F (f-(b+a)) i := Real.sqrt_le_sqrt hi
  have h3 := jeAdd F i (f-u-a) (u-b)
  rw [show f-u-a+(u-b) = f-(b+a) by abel] at h3
  apply (Real.sqrt_le_sqrt_iff (hp i)).mp
  change Real.sqrt r ≤ jeR F (f-u-a) i
  linarith only [h1,h2,h3]

theorem jgoExpand {Y : Type} (F : W Y) (v a : CF Y) (t : ℝ) (i : ℕ) :
    energy F (v - (t:ℂ) • (fun x => star (a x))) i =
      energy F v i + t^2 * energy F a i - 2*t * (avr F (fun x => v x * a x) i).re := by
  have step (z w : ℂ) : ‖z - (t:ℂ)*star w‖^2 =
      ‖z‖^2 + t^2*‖w‖^2 - 2*t*(z*w).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, mul_pow, norm_star, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, map_mul, Complex.conj_ofReal, Complex.star_def,
      Complex.conj_conj, mul_left_comm z, Complex.re_ofReal_mul]
    ring
  unfold energy avgR avr
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, step, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, Complex.div_natCast_re, Complex.re_sum, sub_div, add_div,
    mul_div_assoc]

theorem jgoBound {Y : Type} [Group Y] (F : W Y) (hf : folG F) (v : CF Y) (d : ℝ)
    (ht : Tendsto (energy F v) atTop (𝓝 d))
    (hl : ∀ a, matrixCF a → ∀ r : ℝ, r < d → ∀ᶠ i in atTop, r ≤ energy F (v-a) i)
    (a : CF Y) (ha : matrixCF a) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, (avr F (fun x => v x * a x) i).re < ε := by
  obtain ⟨M,hM⟩ := jeMBd a ha
  let t := ε / (M^2+1)
  have ht' : 0 < t := by unfold t; positivity
  have te : t*(M^2+1) = ε := div_mul_cancel₀ _ (by positivity)
  have ht2 := sq_pos_of_pos ht'
  filter_upwards [ht.eventually (gt_mem_nhds (show d < d+t^2 by linarith only [ht2])),
    hl _ (jgScale (t:ℂ) (jgConj ha)) (d-t^2) (by linarith only [ht2])] with i hi hi'
  rw [jgoExpand] at hi'
  have hma : energy F a i ≤ M^2 := by
    have hp : 0 < ((F i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
    unfold energy avgR
    rw [div_le_iff₀ hp, mul_comm]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (F i) (fun x => ‖a x‖^2) (M^2)
      (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*t)
  linarith only [hi, hi', mul_le_mul_of_nonneg_left hma ht2.le,
    congrArg (fun z => t*z) te, sq_nonneg (t*M)]

theorem jgOrth {Y : Type} [Group Y] (F : W Y) (hf : folG F) (f u : CF Y)
    (hu : gBes F u) (d : ℝ) (ht : Tendsto (energy F (f-u)) atTop (𝓝 d))
    (hl : ∀ a, matrixCF a → ∀ r : ℝ, r < d → ∀ᶠ i in atTop, r ≤ energy F (f-a) i) :
    ∀ a, matrixCF a → Tendsto (avr F (fun x => (f-u) x * a x)) atTop (𝓝 0) := by
  intro a ha
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let w := avr F (fun x => (f-u) x * a x)
  have upper (z : ℂ) : ∀ᶠ i in atTop, (z * w i).re < ε/2 := by
    filter_upwards [jgoBound F hf (f-u) d ht (jgoLower F f u hu d hl)
      _ (jgScale z ha) (ε/2) (by positivity)] with i hi
    have hw : avr F (fun x => (f-u) x * (z • a) x) i = z * w i := by
      unfold w avr
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm ((f-u) _) z, ← mul_sum, mul_div_assoc]
    rw [hw] at hi
    exact hi
  filter_upwards [upper 1, upper (-1), upper Complex.I, upper (-Complex.I)] with i h1 h2 h3 h4
  rw [one_mul] at h1
  rw [neg_one_mul, Complex.neg_re] at h2
  rw [Complex.I_mul_re] at h3
  rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h4
  rw [dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im (w i)).trans_lt
  have hr : |(w i).re| < ε/2 := abs_lt.mpr ⟨by linarith only [h2], h1⟩
  have hi : |(w i).im| < ε/2 := abs_lt.mpr ⟨by linarith only [h3], h4⟩
  linarith only [hr,hi]

theorem jgSelect {X : Type} (E : X → ℕ → ℝ) (hn : ∀ x i, 0 ≤ E x i)
    (x₀ : X) (M : ℝ) (hM : ∀ᶠ i in atTop, E x₀ i ≤ M) :
    ∃ (r : ℕ → ℕ) (d : ℝ) (a : ℕ → X), StrictMono r ∧ 0 ≤ d ∧
      (∀ n, ∀ᶠ i in atTop, E (a n) (r i) ≤ d+(1/2:ℝ)^n) ∧
      ∀ x b, b < d → ∀ᶠ i in atTop, b ≤ E x (r i) := by
  let S := {p : ℕ → Prop // ∃ᶠ i in atTop, p i}
  let V (p : S) : Set ℝ := {b | ∃ x, ∃ᶠ i in atTop, p.val i ∧ E x i ≤ b}
  have hm (p : S) : M ∈ V p := ⟨x₀,p.property.and_eventually hM⟩
  have hb (p : S) : 0 ∈ lowerBounds (V p) := by
    rintro b ⟨x,hx⟩
    obtain ⟨i,_,hi⟩ := hx.exists
    exact (hn x i).trans hi
  let w (p : S) := sInf (V p)
  have step (n : ℕ) (p : S) : ∃ (q : S) (x : X),
      ∀ i, q.val i → p.val i ∧ E x i ≤ w p + (1/2:ℝ)^n := by
    obtain ⟨b,⟨x,hx⟩,hb'⟩ := exists_lt_of_csInf_lt (s:=V p) ⟨M,hm p⟩
      (show w p < w p + (1/2:ℝ)^n by simp)
    exact ⟨⟨_,hx⟩,x,fun i hi => ⟨hi.1,hi.2.trans hb'.le⟩⟩
  choose next a ha using step
  let P := Nat.rec (motive := fun _ => S) ⟨fun _ => True, (Eventually.of_forall fun _ => trivial).frequently⟩ next
  have sub (n : ℕ) (i : ℕ) (hi : (P (n+1)).val i) :
      (P n).val i ∧ E (a n (P n)) i ≤ w (P n) + (1/2:ℝ)^n := ha n (P n) i hi
  have incl (k j : ℕ) (hkj : k ≤ j) (i : ℕ) : (P j).val i → (P k).val i := by
    induction j,hkj using Nat.le_induction with
    | base => exact id
    | succ j _ ih => exact fun hi => ih (sub j i hi).1
  have pick (n l : ℕ) : ∃ i, l < i ∧ (P n).val i := frequently_atTop.mp (P n).property (l+1)
  choose g hg using pick
  let r := Nat.rec (motive := fun _ => ℕ) (g 0 0) (fun n => g (n+1))
  have hr : StrictMono r := strictMono_nat_of_lt_succ fun i => (hg (i+1) (r i)).1
  have hr' (n : ℕ) : (P n).val (r n) := by
    cases n with
    | zero => exact (hg 0 0).2
    | succ i => exact (hg (i+1) (r i)).2
  let D := Set.range (fun n => w (P n))
  have hD : BddAbove D := by
    refine ⟨M,?_⟩
    rintro _ ⟨n,rfl⟩
    exact csInf_le ⟨0,hb _⟩ (hm _)
  have hsup (n : ℕ) : w (P n) ≤ sSup D := le_csSup hD ⟨n,rfl⟩
  refine ⟨r,sSup D, fun n => a n (P n),hr, (le_csInf ⟨M,hm _⟩ (hb (P 0))).trans (hsup 0),?_,?_⟩
  · intro n
    filter_upwards [eventually_ge_atTop (n+1)] with i hi
    exact (sub n _ (incl _ _ hi _ (hr' i))).2.trans (add_le_add_left (hsup n) _)
  intro x b h
  obtain ⟨_,⟨n,rfl⟩,hw⟩ := (lt_csSup_iff hD (Set.range_nonempty _)).mp h
  have hx : ∀ᶠ i in atTop, (P n).val i → b ≤ E x i := by
    by_contra hx
    have h1 : ∃ᶠ i in atTop, (P n).val i ∧ E x i ≤ b := by
      apply (show ∃ᶠ i in atTop, ¬ ((P n).val i → b ≤ E x i) from not_eventually.mp hx).mono
      intro i hi
      exact ⟨by tauto, le_of_not_ge (fun e => hi (fun _ => e))⟩
    exact hw.not_ge (csInf_le ⟨0,hb (P n)⟩ (show b ∈ V (P n) from ⟨x,h1⟩))
  filter_upwards [hr.tendsto_atTop.eventually hx,eventually_ge_atTop n] with i hi hi'
  exact hi (incl _ _ hi' _ (hr' i))

theorem jgSub {Y : Type} [Group Y] (F : W Y) (hf : folG F) (r : ℕ → ℕ) (hr : StrictMono r) :
    folG (F ∘ r) := by
  refine ⟨fun i => hf.1 (r i),fun g => ?_⟩
  obtain ⟨h1,h2⟩ := hf.2 g
  unfold smallMove stableShifts at *
  exact ⟨h1.comp hr.tendsto_atTop,h2.comp hr.tendsto_atTop⟩

theorem jgZero {Y : Type} [Group Y] : matrixCF (0 : CF Y) := jgConst 0

theorem jgBd {Y : Type} (F : W Y) (f : CF Y) (hf : inL F f) :
    ∃ M : ℝ, ∀ᶠ i in atTop, jeR F f i ≤ M := by
  obtain ⟨M,_,hM,_⟩ := ENNReal.lt_iff_exists_real_btwn.mp hf
  have hp : 0 < M := ENNReal.ofReal_pos.mp (bot_le.trans_lt hM)
  refine ⟨M,?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hM] with i hi
  exact ((ENNReal.ofReal_lt_ofReal_iff hp).mp hi).le

theorem jgIn {Y : Type} (F : W Y) (f : CF Y) (M : ℝ) (hm : ∀ᶠ i in atTop, jeR F f i ≤ M) :
    inL F f := by
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r:=M))
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ => bot_le)) ?_
  exact hm.mono fun i hi => ENNReal.ofReal_le_ofReal hi

theorem jgNear {Y : Type} [Group Y] (F : W Y) (a : CF Y) (ha : matrixCF a) :
    gBes F a := by
  intro ε he
  refine ⟨a,ha,?_⟩
  simp [sn,energy,avgR,ENNReal.ofReal_pos.mpr he]

theorem jgSeq {Y : Type} [Group Y] (F : W Y) (f : CF Y) (hf : inL F f) :
    ∃ (r : ℕ → ℕ) (d : ℝ) (a : ℕ → CF Y), StrictMono r ∧ 0 ≤ d ∧ (∀ i, matrixCF (a i)) ∧
      (∀ n, ∀ᶠ i in atTop, energy (F ∘ r) (f-a n) i ≤ d+(1/2:ℝ)^n) ∧
      ∀ w, matrixCF w → ∀ b, b < d → ∀ᶠ i in atTop, b ≤ energy (F ∘ r) (f-w) i := by
  obtain ⟨M,hM⟩ := jgBd F f hf
  let X := {w : CF Y // matrixCF w}
  let E (w : X) := energy F (f-w.val)
  have hn (w : X) (i : ℕ) : 0 ≤ E w i := by unfold E energy avgR; positivity
  have h0 : ∀ᶠ i in atTop, E ⟨0,jgZero⟩ i ≤ M^2 := by
    filter_upwards [hM] with i hi
    simpa only [E,sub_zero] using (Real.sqrt_le_iff.mp hi).2
  obtain ⟨r,d,a,hr,hd,hu,hl⟩ := jgSelect E hn _ _ h0
  exact ⟨r,d,fun n => (a n).val,hr,hd,fun n => (a n).property,hu,fun w hw => hl ⟨w,hw⟩⟩

theorem jgErr : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem jgRealize {Y : Type} [Group Y] [Infinite Y] (F : W Y) (hf : folG F)
    (f : CF Y) (d : ℝ) (hd : 0 ≤ d) (a : ℕ → CF Y) (ha : ∀ i, matrixCF (a i))
    (hu : ∀ n, ∀ᶠ i in atTop, energy F (f-a n) i ≤ d+(1/2:ℝ)^n)
    (hl : ∀ w, matrixCF w → ∀ b, b < d → ∀ᶠ i in atTop, b ≤ energy F (f-w) i) :
    ∃ (t : ℕ → ℕ) (v : CF Y), StrictMono t ∧ gBes (F ∘ t) v ∧
      ∀ r, d < r → ∀ᶠ i in atTop, energy (F ∘ t) (f-v) i < r := by
  let δ (i : ℕ) := (1/2:ℝ)^i
  have hδ (i : ℕ) : 0 < δ i := by unfold δ; positivity
  let P (n i : ℕ) := energy F (f-a n) i ≤ d+δ n ∧
    ∀ k ≤ n, energy F (a n-a k) i ≤ 6*δ n + 2*δ k
  have hP (n : ℕ) : ∀ᶠ i in atTop, P n i := by
    have hk (k : ℕ) : ∀ᶠ i in atTop, energy F (a n-a k) i ≤ 6*δ n + 2*δ k := by
      have hm := jgScale (1/2:ℂ) (jgAdd (ha n) (ha k))
      filter_upwards [hu n,hu k,hl _ hm (d-δ n) (sub_lt_self d (hδ n))] with i hi hj hx
      change _ ≤ d+δ n at hi
      change _ ≤ d+δ k at hj
      linarith only [hi,hj,hx,jgMid F f (a n) (a k) i]
    filter_upwards [hu n, (eventually_all_finset (Finset.range (n+1))).mpr fun k _ => hk k] with i hi hj
    exact ⟨hi,fun k hkn => hj k (mem_range.mpr (by omega))⟩
  obtain ⟨t,v,ht,hp,hv⟩ := jgGlue F hf a P hP
  refine ⟨t,v,ht,?_,?_⟩
  · intro ε he
    have he' : 0 < ε^2/128 := by positivity
    obtain ⟨k,hk⟩ := (jgErr.eventually (gt_mem_nhds he')).exists
    change δ k < _ at hk
    refine ⟨a k,ha k,lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff he).mpr
      (show ε/2 < ε by linarith))⟩
    refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ => bot_le)) ?_
    filter_upwards [eventually_ge_atTop k,hv.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
      jgErr.eventually (gt_mem_nhds he')] with n hn hn' hn''
    change δ n < _ at hn''
    have h1 : jeR F (a n-a k) (t n) ≤ ε/4 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by linarith only [(hp n).2 k hn,hk,hn'']⟩
    have h2 := jeAdd F (t n) (v-a n) (a n-a k)
    rw [sub_add_sub_cancel] at h2
    apply ENNReal.ofReal_le_ofReal
    change jeR F (v-a k) (t n) ≤ ε/2
    linarith
  · intro r hr
    have hg : Tendsto (fun i => Real.sqrt (d+δ i) + jeR F (v-a i) (t i)) atTop (𝓝 (Real.sqrt d)) := by
      simpa only [add_zero] using ((tendsto_const_nhds (x:=d)).add jgErr).sqrt.add hv
    filter_upwards [hg.eventually (gt_mem_nhds (Real.sqrt_lt_sqrt hd hr))] with i hi
    have h1 := (jeAdd F (t i) (f-a i) (a i-v))
    rw [sub_add_sub_cancel] at h1
    have h2 : jeR F (a i-v) (t i) = jeR F (v-a i) (t i) := by
      simp only [jeR,energy,avgR,Pi.sub_apply,norm_sub_rev (a i _) (v _)]
    have h3 : jeR F (f-a i) (t i) ≤ Real.sqrt (d+δ i) := Real.sqrt_le_sqrt (hp i).1
    apply lt_of_not_ge
    intro h
    have h4 : Real.sqrt r ≤ jeR F (f-v) (t i) := Real.sqrt_le_sqrt h
    linarith

theorem jgDone {Y : Type} [Group Y] [Infinite Y] (F : W Y) (hf : folG F)
    (f : CF Y) (h : inL F f) :
    ∃ D u, subW F D ∧ inL D u ∧ gBes D u ∧ gAnti D (f-u) ∧ inheritI f u := by
  obtain ⟨r,d,a,hr,hd,ha,hu,hl⟩ := jgSeq F f h
  have hF := jgSub F hf r hr
  obtain ⟨t,v,ht,hv,hv'⟩ := jgRealize (F ∘ r) hF f d hd a ha hu hl
  let D := (F ∘ r) ∘ t
  have hD : folG D := jgSub (F ∘ r) hF t ht
  obtain ⟨u,hu',hin,he⟩ := jgInherit D hD f v hv
  have hlo : ∀ w, matrixCF w → ∀ b, b < d → ∀ᶠ i in atTop, b ≤ energy D (f-w) i :=
    fun w hw b hb => ht.tendsto_atTop.eventually (hl w hw b hb)
  have hlim : Tendsto (energy D (f-u)) atTop (𝓝 d) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨b,hb,hbd⟩ := exists_between hx
      have hb' := jgoLower D f u hu' d hlo 0 jgZero b hbd
      simp only [sub_zero] at hb'
      exact hb'.mono fun i hi => hb.trans_le hi
    · intro x hx
      exact (hv' x hx).mono fun i hi => (he i).trans_lt hi
  have hi : inL D (f-u) := by
    unfold inL sn
    rw [(ENNReal.tendsto_ofReal hlim.sqrt).limsup_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨D,u,⟨r ∘ t,hr.comp ht,rfl⟩,?_,hu',⟨hi,jgOrth D hD f u hu' d hlim hlo⟩,hin⟩
  obtain ⟨M,hM⟩ := jgBd F f h
  obtain ⟨L,hL⟩ := jgBd D (f-u) hi
  apply jgIn D u (L+M)
  filter_upwards [hL,(hr.comp ht).tendsto_atTop.eventually hM] with i hi hi'
  have htri := (abs_le.mp (jeTriangle D i f u)).1
  change jeR D f i ≤ M at hi'
  linarith only [hi,hi',htri]

theorem prove_claim_46 : claim_46 := by
  intro Y gY _ F hf f h
  rcases finite_or_infinite Y with hY|hY
  · refine ⟨F,f,⟨id,strictMono_id,rfl⟩,h,jgNear F f (jgFinite f),?_,fun _ _ _ hw => hw⟩
    rw [sub_self]
    constructor
    · simp [inL,sn,energy,avgR]
    · intro a _
      unfold avr
      simp
  exact jgDone F hf f h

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

theorem jhFatou {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → ℝ) (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1)
    (hp : 0 < ∫ p, w p ∂μ) (v : ℕ → X → ℝ) (hv : ∀ n, Measurable (v n))
    (M : ℝ) (hb : ∀ n p, |v n p| ≤ M) (hz : ∀ n, (∫ p, w p * v n p ∂μ) = 0) :
    0 < μ {p | 0 < w p ∧ 0 ≤ limsup (fun n => v n p) atTop} := by
  let f (n : ℕ) (p : X) := w p * v n p
  let u (n : ℕ) (p : X) := ⨆ k : ℕ, f (n+k) p
  let L (p : X) := ⨅ n, u n p
  have hm (n : ℕ) : Measurable (u n) :=
    Measurable.iSup fun k => hw.mul (hv (n+k))
  have hf (n : ℕ) (p : X) : ‖f n p‖ ≤ M := by
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 p)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw1 p)).trans (hb n p)
  have hsup (n : ℕ) (p : X) (k : ℕ) : f (n+k) p ≤ u n p := by
    refine le_ciSup ⟨M, ?_⟩ k
    rintro _ ⟨i,rfl⟩
    exact (le_abs_self _).trans (hf _ _)
  have hle (n : ℕ) (p : X) : f n p ≤ u n p := hsup n p 0
  have hu (n : ℕ) (p : X) : ‖u n p‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(abs_le.mp (hf n p)).1.trans (hle n p),
      ciSup_le fun k => (abs_le.mp (hf (n+k) p)).2⟩
  have hlow (p : X) : BddBelow (Set.range (fun n => u n p)) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (abs_le.mp (hu i p)).1
  have ht (p : X) : Tendsto (fun n => u n p) atTop (𝓝 (L p)) := by
    refine tendsto_atTop_ciInf ?_ (hlow p)
    intro i j hij
    refine ciSup_le fun k => ?_
    rw [show j+k = i+(j-i+k) by omega]
    exact hsup _ _ _
  have hi (n : ℕ) : 0 ≤ ∫ p, u n p ∂μ := by
    rw [← hz n]
    exact integral_mono
      (Integrable.of_bound (hw.mul (hv n)).aestronglyMeasurable M (Eventually.of_forall (hf n)))
      (Integrable.of_bound (hm n).aestronglyMeasurable M (Eventually.of_forall (hu n))) (hle n)
  have hint : Integrable L μ :=
    Integrable.of_bound (Measurable.iInf hm).aestronglyMeasurable M
      (Eventually.of_forall fun p => le_of_tendsto (ht p).norm (Eventually.of_forall fun n => hu n p))
  have hpos : 0 ≤ ∫ p, L p ∂μ :=
    ge_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const M)
      (fun n => Eventually.of_forall (hu n)) (Eventually.of_forall ht)) (Eventually.of_forall hi)

  by_contra h
  have hem : ∀ᵐ p ∂μ, ¬(0 < w p ∧ 0 ≤ limsup (fun n => v n p) atTop) := by
    rw [ae_iff]
    simp only [not_not]
    exact nonpos_iff_eq_zero.mp (le_of_not_gt h)
  have hlt : ∀ᵐ p ∂μ, 0 < w p → L p < 0 := by
    filter_upwards [hem] with p hp'
    intro hwp
    have hneg : limsup (fun n => v n p) atTop < 0 :=
      lt_of_not_ge fun h' => hp' ⟨hwp,h'⟩
    obtain ⟨c,hc,hc0⟩ := exists_between hneg
    have hbd : IsBoundedUnder (· ≤ ·) atTop (fun n => v n p) :=
      isBoundedUnder_of_eventually_le (a := M)
        (Eventually.of_forall fun n => (le_abs_self _).trans (hb n p))
    obtain ⟨n,hn⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hc hbd)
    refine (ciInf_le (hlow p) n).trans_lt (lt_of_le_of_lt ?_ (mul_neg_of_pos_of_neg hwp hc0))
    exact ciSup_le fun k => mul_le_mul_of_nonneg_left (hn (n+k) (Nat.le_add_right _ _)).le hwp.le
  have hle' : L ≤ᵐ[μ] 0 := by
    filter_upwards [hlt] with p hneg
    rcases (hw0 p).eq_or_lt with h0|h'
    · exact (ciInf_le (hlow p) 0).trans (ciSup_le fun k => by simp [f, ← h0])
    exact (hneg h').le
  have heq : L =ᵐ[μ] 0 :=
    (integral_eq_iff_of_ae_le hint (integrable_zero _ _ _) hle').mp
      (by simp only [Pi.zero_apply, integral_zero]; exact (integral_nonpos_of_ae hle').antisymm hpos)
  have hwz : w =ᵐ[μ] 0 := by
    filter_upwards [hlt, heq] with p hneg heq'
    exact le_antisymm (le_of_not_gt fun h' => (hneg h').ne heq') (hw0 p)
  rw [integral_congr_ae hwz] at hp
  simp only [Pi.zero_apply, integral_zero, lt_self_iff_false] at hp

theorem jhfPhase (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ n : N, z ^ n.val = chi θ n := by
  let t := z.arg / (2 * Real.pi)
  have harg : (z.arg : ℂ) = (t : ℂ) * (2 * Real.pi) := by
    exact_mod_cast (div_mul_cancel₀ z.arg (by positivity : 2 * Real.pi ≠ 0)).symm
  have hbase : z = Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (Int.fract t)) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    refine h.symm.trans (Complex.exp_eq_exp_iff_exists_int.mpr ⟨⌊t⌋, ?_⟩)
    rw [harg, Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast]
    ring
  refine ⟨Int.fract t, Int.fract_nonneg t, Int.fract_lt_one t, ?_⟩
  intro n
  rw [hbase, ← Complex.exp_nat_mul, chi]
  congr 1
  ring

theorem jhfShift (D : W N) (hf : fol D) (a : CF N) (hb : bd a)
    (ht : Tendsto (avr D a) atTop (𝓝 0)) (x : N) :
    Tendsto (avr D (fun n => a (x+n))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hb
  have heq : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat :=
    Subsingleton.elim _ _
  have hg := hf.2 x
  unfold stableShifts at hg
  rw [heq] at hg
  have hbound (E : Finset N) : ‖∑ n ∈ E, a n‖ ≤ E.card * M := by
    simpa only [sum_const, nsmul_eq_mul] using
      norm_sum_le_of_le (f := a) (n := fun _ => M) E (fun n _ => hM n)
  have hs : Tendsto (fun i => avr D (fun n => a (x+n)) i - avr D a i) atTop (𝓝 0) := by
    have hg' := hg.mul_const M
    rw [zero_mul] at hg'
    apply squeeze_zero_norm' _ hg'
    apply Eventually.of_forall
    intro i
    let E := (D i).image (· + x)
    have hE : ∑ n ∈ D i, a (x+n) = ∑ n ∈ E, a n := by
      unfold E
      rw [sum_image (add_left_injective x).injOn]
      exact sum_congr rfl fun n _ => congrArg a (add_comm x n)
    have hd : Disjoint (D i \ E) (E \ D i) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
    change ‖avr D (fun n => a (x+n)) i - avr D a i‖ ≤ gapSet (D i) E * M
    unfold avr gapSet
    rw [heq, hE, ← sub_div, norm_div, Complex.norm_natCast, div_mul_eq_mul_div,
      ← sum_sdiff_sub_sum_sdiff, card_union_of_disjoint hd, Nat.cast_add, add_mul, add_comm]
    exact div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (hbound _) (hbound _))) (Nat.cast_nonneg _)
  simpa only [sub_add_cancel, zero_add] using hs.add ht

theorem jhFreq (D : W N) (hf : fol D) (f : CF N) (hb : bd f) (ha : anti D f)
    (x : N) (z : ℂ) (hz : ‖z‖ = 1) :
    Tendsto (avr D (fun n => f (x+n) * z ^ n.val)) atTop (𝓝 0) := by
  obtain ⟨θ, h0, h1, hθ⟩ := jhfPhase z hz
  let a : CF N := fun n => f n * z ^ n.val
  have hta : Tendsto (avr D a) atTop (𝓝 0) := by
    simpa only [a, hθ] using ha.2 θ h0 h1
  have hba : bd a := by
    obtain ⟨M,hM⟩ := hb
    refine ⟨M, fun n => ?_⟩
    simpa only [a, norm_mul, norm_pow, hz, one_pow, mul_one] using hM n
  have hn : z ^ x.val ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hz]; norm_num))
  have ht := (jhfShift D hf a hba hta x).div_const (z ^ x.val)
  rw [zero_div] at ht
  apply ht.congr
  intro i
  rw [avr, avr, div_right_comm, sum_div]
  congr 1
  apply sum_congr rfl
  intro n _
  unfold a
  rw [PNat.add_coe, pow_add, mul_comm (z ^ x.val), ← mul_assoc, mul_div_cancel_right₀ _ hn]

open MeasureTheory
open scoped CompactlySupported

theorem jhcSpectral {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] (A : C(S, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    ∃ μ : Measure S, IsFiniteMeasure μ ∧
      ∀ g : C(S, ℂ), (∫ x, ‖g x‖ ^ 2 ∂μ) = ‖A g v‖ ^ 2 := by
  let j (f : C_c(S, ℝ)) : C(S, ℂ) :=
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.toContinuousMap.continuous⟩
  have hj (f : C_c(S, ℝ)) (x : S) : j f x = (f x : ℂ) := rfl
  let L : C_c(S, ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => (inner ℂ v (A (j f) v)).re
    map_add' := by
      intro f g
      have h : j (f+g) = j f + j g := by ext x; simp [hj]
      rw [h, map_add, add_apply, inner_add_right, Complex.add_re]
    map_smul' := by
      intro c f
      have h : j (c • f) = (c : ℂ) • j f := by
        ext x
        simp [hj, smul_eq_mul]
      rw [h, map_smul, smul_apply, inner_smul_right]
      simp [Complex.mul_re, smul_eq_mul] }
  have hsq (f : C_c(S, ℝ)) (g : C(S, ℂ)) (h : ∀ x, f x = ‖g x‖ ^ 2) :
      L f = ‖A g v‖ ^ 2 := by
    have hfg : j f = star g * g := by
      apply ContinuousMap.ext
      intro x
      rw [hj, h, ContinuousMap.mul_apply, ContinuousMap.star_apply,
        Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    change (inner ℂ v (A (j f) v)).re = _
    rw [hfg, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (A g v)
  have hpos (f : C_c(S, ℝ)) (hf : 0 ≤ f) : 0 ≤ L f := by
    let g : C(S, ℂ) := ⟨fun x => (Real.sqrt (f x) : ℂ),
      Complex.continuous_ofReal.comp f.toContinuousMap.continuous.sqrt⟩
    have hg (x : S) : f x = ‖g x‖ ^ 2 := by
      change f x = ‖(Real.sqrt (f x) : ℂ)‖ ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (show 0 ≤ f x from hf x)]
    rw [hsq f g hg]
    exact sq_nonneg _
  let Λ := PositiveLinearMap.mk₀ L hpos
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, ?_⟩
  intro g
  let f : C_c(S, ℝ) := ⟨⟨fun x => ‖g x‖ ^ 2, g.continuous.norm.pow 2⟩,
    HasCompactSupport.of_compactSpace _⟩
  exact (RealRMK.integral_rieszMeasure Λ f).trans (hsq f g (fun _ => rfl))

theorem jhcConvergence {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (A : C(S, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (P : ℕ → C(S, ℂ))
    (M : ℝ) (hb : ∀ i x, ‖P i x‖ ≤ M)
    (hz : ∀ x, Tendsto (fun i => P i x) atTop (𝓝 0)) :
    Tendsto (fun i => A (P i) v) atTop (𝓝 0) := by
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  obtain ⟨μ, hμ, he⟩ := jhcSpectral A v
  have h : Tendsto (fun i => ∫ x, ‖P i x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ : S, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun i x => ‖P i x‖ ^ 2) (f := fun _ => 0) (fun _ => M ^ 2)
      (fun i => ((P i).continuous.norm.pow 2).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro i
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb i x) 2
    · apply Eventually.of_forall
      intro x
      simpa using (hz x).norm.pow 2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [he, integral_zero, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h.sqrt

theorem jhcPoly {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (A : C(S, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (q : C(S, ℂ)) (hq : ∀ x, ‖q x‖ = 1)
    (D : W N) (hf : fol D) (f : CF N) (hb : bd f)
    (hz : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (avr D (fun n => f n * z ^ n.val)) atTop (𝓝 0)) :
    Tendsto (fun i => (((D i).card : ℂ)⁻¹) • ∑ n ∈ D i, f n • ((A q) ^ n.val) v)
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hb
  let P (i : ℕ) : C(S, ℂ) :=
    ((D i).card : ℂ)⁻¹ • ∑ n ∈ D i, f n • q ^ n.val
  have hP (i : ℕ) (x : S) : P i x = avr D (fun n => f n * q x ^ n.val) i := by
    simp only [P, avr, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
      ContinuousMap.pow_apply, smul_eq_mul, inv_mul_eq_div]
  have hp (i : ℕ) (x : S) : ‖P i x‖ ≤ M := by
    have hpos : 0 < ((D i).card : ℝ) := by exact_mod_cast (hf.1 i).card_pos
    rw [hP, avr, norm_div, Complex.norm_natCast, div_le_iff₀ hpos, mul_comm]
    refine (norm_sum_le_of_le (D i) (n := fun _ => M) ?_).trans_eq ?_
    · intro n _
      simpa only [norm_mul, norm_pow, hq x, one_pow, mul_one] using hM n
    · rw [sum_const, nsmul_eq_mul]
  have ht (x : S) : Tendsto (fun i => P i x) atTop (𝓝 0) := by
    simp_rw [hP]
    exact hz _ (hq x)
  simpa only [P, map_smul, map_sum, map_pow, smul_apply, sum_apply] using
    jhcConvergence A v P M hp ht

theorem jhCfc {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H ≃ₗᵢ[ℂ] H) (v : H) (D : W N) (hf : fol D)
    (f : CF N) (hb : bd f)
    (hz : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (avr D (fun n => f n * z ^ n.val)) atTop (𝓝 0)) :
    Tendsto (fun i => (((D i).card : ℂ)⁻¹) • ∑ n ∈ D i, f n • ((T : H → H)^[n.val]) v)
      atTop (𝓝 0) := by
  let u : H →L[ℂ] H := T
  have hu : u ∈ unitary (H →L[ℂ] H) := (Unitary.linearIsometryEquiv.symm T).property
  let A := cfcHom (R := ℂ) (isStarNormal_of_mem_unitary hu)
  let q := (ContinuousMap.id ℂ).restrict (spectrum ℂ u)
  have hq (x : spectrum ℂ u) : ‖q x‖ = 1 := spectrum.norm_eq_one_of_unitary hu x.property
  have hA : A q = u := cfcHom_id _
  have h := jhcPoly A v q hq D hf f hb hz
  simp only [hA, pow_apply_eq_iterate] at h
  exact h

theorem jhhRotate {K : Type} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]
    (a : N → K) (ha : ∀ m n, a (m+n) = a m * a n) (w : K → ℝ) (hw : Continuous w) :
    ∃ (T : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (v : Lp ℂ 2 μ),
      ∀ n : N, ⇑(T^[n.val] v) =ᵐ[μ] fun x => (w (x*a n) : ℂ) := by
  let s (x : K) := x * a 1
  let r (x : K) := x * (a 1)⁻¹
  have hs : MeasurePreserving s μ μ := measurePreserving_mul_right μ (a 1)
  have hr : MeasurePreserving r μ μ := measurePreserving_mul_right μ (a 1)⁻¹
  let L : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ s hs
  have hsur : Function.Surjective L := by
    intro v
    refine ⟨Lp.compMeasurePreserving r hr v, ?_⟩
    change Lp.compMeasurePreserving s hs (Lp.compMeasurePreserving r hr v) = v
    rw [← Lp.compMeasurePreserving_comp_apply v hr hs]
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving v (hr.comp hs)).trans ?_
    filter_upwards with x
    simp [r,s]
  let T := LinearIsometryEquiv.ofSurjective L hsur
  let b : C(K,ℂ) := ⟨fun x => (w x : ℂ), Complex.continuous_ofReal.comp hw⟩
  have hb : MemLp b 2 μ := ContinuousMap.memLp μ ℂ b
  refine ⟨T, hb.toLp b, ?_⟩
  intro n
  have hp (j : ℕ) (x : K) : s^[j] x = x * (a 1)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, ← mul_assoc]
  have han : a n = (a 1)^n.val := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero n.2.ne'
    let p (k : ℕ) : N := ⟨k+1, Nat.succ_pos _⟩
    have hh (k : ℕ) : a (p k) = (a 1)^(k+1) := by
      induction k with
      | zero => exact (pow_one _).symm
      | succ k ih =>
        rw [show p (k+1) = p k + 1 from rfl, ha, ih, pow_succ _ (k+1)]
    rw [show n = p j from Subtype.ext hj]
    exact hh j
  change ⇑((⇑(Lp.compMeasurePreserving s hs))^[n.val] (hb.toLp b)) =ᵐ[μ] _
  rw [Lp.compMeasurePreserving_iterate, Lp.toLp_compMeasurePreserving]
  refine (MemLp.coeFn_toLp _).trans ?_
  filter_upwards with x
  rw [Function.comp_apply, hp, han]
  rfl

theorem jhHilb {K : Type} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]
    (a : N → K) (ha : ∀ m n, a (m+n) = a m * a n) (w : K → ℝ) (hw : Continuous w)
    (D : W N) (hf : fol D) (f : CF N) (hb : bd f)
    (hz : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (avr D (fun n => f n * z^n.val)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖avr D (fun n => f n * (w (x*a n) : ℂ)) i‖^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨T,v,hv⟩ := jhhRotate μ a ha w hw
  let P (n : N) := f n • T^[n.val] v
  let W' (i : ℕ) := (((D i).card : ℂ)⁻¹) • ∑ n ∈ D i, P n
  have ht : Tendsto W' atTop (𝓝 0) := jhCfc T v D hf f hb hz
  have hnorm : Tendsto (fun i => ‖W' i‖^2) atTop (𝓝 0) := by
    simpa using ht.norm.pow 2
  have hp (n : N) : ⇑(P n) =ᵐ[μ] fun x => f n * (w (x*a n) : ℂ) := by
    refine (Lp.coeFn_smul (f n) (T^[n.val] v)).trans ?_
    filter_upwards [hv n] with x hx
    rw [Pi.smul_apply, smul_eq_mul, hx]
  refine hnorm.congr (fun i => ?_)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (((D i).card : ℂ)⁻¹) (∑ n ∈ D i, P n),
    Lp.coeFn_fun_finsetSum (D i) P,
    (eventually_all_finset (D i)).mpr fun n _ => hp n] with x hx hy hz'
  change inner ℝ (W' i x) (W' i x) = _
  unfold W'
  rw [real_inner_self_eq_norm_sq, hx, Pi.smul_apply, hy, smul_eq_mul,
    avr, div_eq_inv_mul]
  rw [show ∑ n ∈ D i, P n x = ∑ n ∈ D i, f n * (w (x*a n) : ℂ) from sum_congr rfl hz']

theorem jhPoint {K : Type} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]
    (a : N → K) (w : K → ℝ) (hw : Continuous w) (D : W N) (hf : fol D)
    (f : CF N) (hb : bd f)
    (hz : Tendsto (fun i => ∫ x, ‖avr D (fun n => f n * (w (x*a n) : ℂ)) i‖^2 ∂μ)
      atTop (𝓝 0)) :
    Tendsto (avr D (fun n => f n * (w (a n) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := hb
  have h0 := (norm_nonneg (f 1)).trans (hM 1)
  let A (i : ℕ) (x : K) := avr D (fun n => f n * (w (x*a n) : ℂ)) i
  have hc (i : ℕ) : Continuous (A i) := by
    unfold A avr
    exact (continuous_finsetSum _ fun n _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp
        (hw.comp (continuous_id.mul continuous_const)))).div_const _
  have hu : UniformContinuous (fun z : K × K => w (z.1*z.2)) :=
    CompactSpace.uniformContinuous_of_continuous (hw.comp (continuous_fst.mul continuous_snd))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/2 := half_pos he
  obtain ⟨δ,hd,hd'⟩ := Metric.uniformContinuous_iff.mp hu
    (ε/2/(M+1)) (by positivity)
  let B := Metric.ball (1:K) δ
  have hμ : 0 < μ.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ 1 hd).ne' (measure_ne_top _ _)
  have heq (i : ℕ) (x : K) (hx : x ∈ B) : ‖A i 1 - A i x‖ ≤ ε/2 := by
    have hdiff (n : N) :
        ‖f n * (w (1*a n) : ℂ) - f n * (w (x*a n) : ℂ)‖ ≤ ε/2 := by
      have hy : dist ((1:K),a n) (x,a n) < δ := by
        rw [Prod.dist_eq]
        exact max_lt (by rw [dist_comm]; exact hx) (by simpa using hd)
      have ht : |w (1*a n) - w (x*a n)| < ε/2/(M+1) := by
        rw [← Real.dist_eq]
        exact hd' hy
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul ((hM n).trans (le_add_of_nonneg_right zero_le_one))
        ht.le (abs_nonneg _) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    have hcard : 0 < ((D i).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hf.1 i))
    unfold A avr
    rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hcard, mul_comm]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun n _ => hdiff n)
  filter_upwards [hz.eventually (gt_mem_nhds (mul_pos hμ (sq_pos_of_pos hp)))] with i hi
  rw [dist_zero_right]
  change ‖avr D (fun n => f n * (w (a n) : ℂ)) i‖ < ε
  have h1 : A i 1 = avr D (fun n => f n * (w (a n) : ℂ)) i := by simp [A]
  rw [← h1]
  by_contra! hbad
  have hlow (x : K) (hx : x ∈ B) : (ε/2)^2 ≤ ‖A i x‖^2 := by
    apply pow_le_pow_left₀ hp.le
    linarith [heq i x hx, norm_le_norm_sub_add (A i 1) (A i x)]
  have hi' : Integrable (fun x => ‖A i x‖^2) μ :=
    ((hc i).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (not_le_of_gt hi) ((setIntegral_ge_of_const_le Metric.isOpen_ball.measurableSet
    (measure_ne_top _ _) hlow hi'.integrableOn).trans
      (setIntegral_le_integral hi' (Eventually.of_forall fun _ => sq_nonneg _)))

theorem jfnExtend (h : CF N) (hb : bd h) :
    ∃ G : U N → CF N, (∀ p, uShift h p (G p)) ∧
      (∀ x, Continuous (fun p => G p x)) ∧ ∀ y, G (pure y) = shift h y := by
  obtain ⟨M,hM⟩ := hb
  let K := Metric.closedBall (0:ℂ) M
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (x y : N) : K := ⟨h (x+y), by simpa [K, Metric.mem_closedBall] using hM (x+y)⟩
  let G (p : U N) (x : N) := (Ultrafilter.extend (f x) p).val
  have hc (x : N) : Continuous (fun p => G p x) :=
    continuous_subtype_val.comp (continuous_ultrafilter_extend (f x))
  have hp (y : N) : G (pure y) = shift h y := by
    funext x
    exact congrArg Subtype.val (congrFun (ultrafilter_extend_extends (f x)) y)
  refine ⟨G, ?_, hc, hp⟩
  intro p x
  have hq := ((hc x).tendsto p).comp (Ultrafilter.tendsto_pure_self p)
  simp only [Function.comp_def, hp, shift] at hq
  exact hq

theorem jhAnti {K : Type} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (a : N → K) (ha : ∀ m n, a (m+n) = a m * a n) (w : K → ℝ) (hw : Continuous w)
    (D : W N) (hf : fol D) (f : CF N) (hb : bd f) (h : anti D f) (x : N) :
    Tendsto (avgR D (fun n => w (a n) * (f (x+n)).re)) atTop (𝓝 0) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  have hμ : μ.IsHaarMeasure := by unfold μ; infer_instance
  have hbd : bd (fun n => f (x+n)) := by
    obtain ⟨M,hM⟩ := hb
    exact ⟨M,fun n => hM (x+n)⟩
  have ht := jhPoint μ a w hw D hf _ hbd (jhHilb μ a ha w hw D hf _ hbd (jhFreq D hf f hb h x))
  have he : (fun i => (avr D (fun n => f (x+n) * (w (a n) : ℂ)) i).re) =
      avgR D (fun n => w (a n) * (f (x+n)).re) := by
    funext i
    unfold avr avgR
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]
    simp [mul_comm]
  rw [← he]
  exact Complex.continuous_re.continuousAt.tendsto.comp ht

theorem jhBuild (D : W N) (hf : fol D) (f : CF N) (hb : bd f) (h : anti D f)
    (B : Set N) (hne : B.Nonempty) (hB : bohr B false) :
    ∃ Wt : U N → ℝ, Continuous Wt ∧ (∀ p, 0 ≤ Wt p) ∧ (∀ p, Wt p ≤ 1) ∧
      (∀ p : U N, 0 < Wt p → B ∈ p) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ avgR D (fun n => Wt (pure n)) i) ∧
      ∀ x, Tendsto (avgR D (fun n => Wt (pure n) * (f (x+n)).re)) atTop (𝓝 0) := by
  obtain ⟨K,hK,met,cp,tg,a,V,ha,hv,rfl⟩ := hB
  obtain ⟨w,hw,h0,h1,hp,hc⟩ := jhWeight a ha V hv.1 hne D hf
  let Wt := w ∘ Ultrafilter.extend a
  have ht : Continuous Wt := hw.comp (continuous_ultrafilter_extend a)
  have hw' (n : N) : Wt (pure n) = w (a n) :=
    congrArg w (congrFun (ultrafilter_extend_extends a) n)
  refine ⟨Wt,ht,fun p => h0 _,fun p => h1 _,?_,?_,?_⟩
  · intro p hpos
    have he := (ht.tendsto p).comp (Ultrafilter.tendsto_pure_self p)
    change (a ⁻¹' V) ∈ p.toFilter
    filter_upwards [he.eventually (lt_mem_nhds hpos)] with n hn
    exact hp _ (by simpa only [Function.comp_apply,hw'] using hn)
  · simpa only [hw'] using hc
  intro x
  simpa only [hw'] using jhAnti a ha w hw D hf f hb h x

theorem prove_claim_39 : claim_39 := by
  intro D hf f _ hb h B hne hB g hg
  obtain ⟨W₀,hw,h0,h1,hp,⟨c,hc,hc'⟩,hz⟩ := jhBuild D hf f hb h B hne hB
  obtain ⟨G,hu,ht,he⟩ := jfnExtend f hb
  let : MeasurableSpace (U N) := borel (U N)
  have : BorelSpace (U N) := ⟨rfl⟩
  let v (i : ℕ) (p : U N) := avgR D (fun n => g n * (G p n).re) i
  have hv (i : ℕ) : Continuous (v i) := by
    unfold v avgR
    exact (continuous_finsetSum _ fun n _ =>
      continuous_const.mul (Complex.continuous_re.comp (ht n))).div_const _
  have heq : {p | B ∈ p ∧ ∃ k, uShift f p k ∧ nonnegAvg D g k} =
      {p : U N | B ∈ p ∧ 0 ≤ limsup (fun i => v i p) atTop} := by
    ext p
    constructor
    · rintro ⟨hp',k,hk,hk'⟩
      have hgk : k = G p := funext fun n => tendsto_nhds_unique (hk n) (hu p n)
      subst k
      exact ⟨hp',hk'⟩
    · rintro ⟨hp',hk⟩
      exact ⟨hp',G p,hu p,hk⟩
  rw [heq]
  refine ⟨fun _ => ?_,?_⟩
  · exact (ultrafilter_isOpen_basic B).measurableSet.inter
      (measurableSet_le measurable_const (Measurable.limsup fun i => (hv i).measurable))
  intro μ
  change Measure (U N) at μ
  rintro hμ _ ⟨q,hq,hm⟩
  change IsProbabilityMeasure μ at hμ
  have hq' : q.toFilter ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hq
  have hp' : 0 < ∫ p, W₀ p ∂μ :=
    hc.trans_le (ge_of_tendsto (hm W₀ hw) (hc'.filter_mono hq'))
  have hi (n : N) : (∫ p, W₀ p * (G p n).re ∂μ) = 0 := by
    have hT := hm (fun p => W₀ p * (G p n).re) (hw.mul (Complex.continuous_re.comp (ht n)))
    simp only [he,shift] at hT
    exact tendsto_nhds_unique hT ((hz n).mono_left hq')
  have hi' (i : ℕ) : (∫ p, W₀ p * v i p ∂μ) = 0 := by
    have hi'' (n : N) : Integrable (fun p => g n * (W₀ p * (G p n).re)) μ :=
      (continuous_const.mul (hw.mul (Complex.continuous_re.comp (ht n)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hev (p : U N) : W₀ p * v i p =
        (∑ n ∈ D i, g n * (W₀ p * (G p n).re)) / (D i).card := by
      unfold v avgR
      rw [← mul_div_assoc,mul_sum]
      congr 1
      exact sum_congr rfl fun n _ => mul_left_comm _ _ _
    simp_rw [hev]
    rw [integral_div, integral_finsetSum _ (fun n _ => hi'' n)]
    simp [integral_const_mul,hi]
  obtain ⟨L,hL⟩ := hg
  obtain ⟨M,hM⟩ := hb
  have hbd (i : ℕ) (p : U N) : |v i p| ≤ L*M := by
    have hh (n : N) : ‖G p n‖ ≤ M :=
      le_of_tendsto (hu p n).norm (Eventually.of_forall fun m => hM (n+m))
    have hd : 0 < ((D i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
    unfold v avgR
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_comm]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro n _
    rw [abs_mul]
    exact mul_le_mul (hL n) ((Complex.abs_re_le_norm _).trans (hh n)) (abs_nonneg _)
      ((abs_nonneg _).trans (hL n))
  apply lt_of_lt_of_le (jhFatou μ W₀ hw.measurable h0 h1 hp' v
    (fun i => (hv i).measurable) (L*M) hbd hi')
  exact measure_mono fun p h' => ⟨hp p h'.1,h'.2⟩

theorem jePick (P : ℕ → ℕ → Prop) (h : ∀ i, ∀ᶠ k in atTop, P i k) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, P i (t i) := by
  choose s hs using fun i => eventually_atTop.1 (h i)
  let t := Nat.rec (motive := fun _ => ℕ) (s 0) (fun i a => max (s (i+1)) (a+1))
  refine ⟨t, strictMono_nat_of_lt_succ (fun i => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), ?_⟩
  rintro (_|i)
  · exact hs 0 _ le_rfl
  · exact hs _ _ (le_max_left _ _)

theorem jfaShift (F : W N) (u : CF N) (K : ℝ) (hK : 0 < K) (x : N) (j : ℕ) :
    avgR F (fun g => min (‖u (x+g)‖^2) K) j ≤
      energy F u j + gapSet (F j) ((F j).image (· + x)) * K := by
  let D := (F j).image (· + x)
  let f (g : N) := min (‖u g‖^2) K
  let E := (F j \ D) ∪ (D \ F j)
  have hsub : D ⊆ F j ∪ (D \ F j) := by
    intro y hy
    by_cases h : y ∈ F j
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hy,h⟩))
  have hs : ∑ g ∈ F j, f (x+g) ≤ ∑ g ∈ F j, ‖u g‖^2 + (E.card:ℝ)*K := calc
    _ = ∑ g ∈ D, f g := by
      unfold D
      rw [sum_image (fun _ _ _ _ e => add_right_cancel e)]
      exact sum_congr rfl fun g _ => congrArg f (add_comm x g)
    _ ≤ ∑ g ∈ F j ∪ (D \ F j), f g := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => le_min (sq_nonneg _) hK.le)
    _ = ∑ g ∈ F j, f g + ∑ g ∈ D \ F j, f g := sum_union disjoint_sdiff_self_right
    _ ≤ _ := by
      refine add_le_add (sum_le_sum fun _ _ => min_le_left _ _) ?_
      calc
        _ ≤ ∑ _ ∈ D \ F j, K := sum_le_sum fun _ _ => min_le_right _ _
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card subset_union_right)) hK.le
  unfold energy avgR gapSet
  have hdec : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat :=
    Subsingleton.elim _ _
  rw [hdec]
  rw [div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right hs (by positivity)

theorem jfClip (F : W N) (hf : fol F) (u : CF N) (ε : ℝ) (he : 0 < ε)
    (hs : sn F u < ENNReal.ofReal ε) (x : N) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ j in atTop, avgR F (fun m => min (‖u (x+m)‖^2) K) j ≤ ε^2 := by
  obtain ⟨d,hd,hde⟩ := exists_between hs
  have hdt : d ≠ ⊤ := (hde.trans ENNReal.ofReal_lt_top).ne
  have hde' : d.toReal < ε := by
    rw [← ENNReal.ofReal_toReal hdt] at hde
    exact (ENNReal.ofReal_lt_ofReal_iff he).mp hde
  have hgap : 0 < ε^2 - d.toReal^2 := by
    exact sub_pos.mpr (pow_lt_pow_left₀ hde' ENNReal.toReal_nonneg (by decide))
  have hu' : ∀ᶠ j in atTop, energy F u j ≤ d.toReal^2 := by
    filter_upwards [eventually_lt_of_limsup_lt hd] with j hj
    have hr : Real.sqrt (energy F u j) ≤ d.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hdt).mp hj.le
    exact (Real.sqrt_le_iff.mp hr).2
  have ht : Tendsto (fun j => gapSet (F j) ((F j).image (· + x)) * K)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun j => gapSet (F j) ((F j).image (· + x))) atTop (𝓝 0) := by
      have hdec : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat :=
        Subsingleton.elim _ _
      have hm := hf.2 x
      unfold stableShifts at hm
      rw [hdec] at hm
      exact hm
    simpa using hm.mul_const K
  filter_upwards [hu', ht.eventually (gt_mem_nhds hgap)] with j hj hj'
  exact (jfaShift F u K hK x j).trans (by linarith only [hj,hj'])

theorem jfaCS {Y : Type} (F : W Y) (u : Y → ℝ) (j : ℕ) (hj : (F j).Nonempty) :
    (avgR F u j)^2 ≤ avgR F (fun g => (u g)^2) j := by
  have hp : 0 < ((F j).card:ℝ) := by exact_mod_cast hj.card_pos
  have cs := sum_mul_sq_le_sq_mul_sq (F j) (fun _ => (1 : ℝ)) u
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  unfold avgR
  rw [div_pow, div_le_iff₀ (by positivity), sq ((F j).card:ℝ), ← mul_assoc,
    div_mul_cancel₀ _ hp.ne', mul_comm _ ((F j).card:ℝ)]
  exact cs

theorem jfaClipSq (F : W N) (hf : fol F) (u : CF N) (i : ℕ) (K : ℝ) (hK : 0 < K) :
    (min (jeR F u i) K)^2 ≤ avgR F (fun x => min (‖u x‖^2) ((F i).card*K^2)) i := by
  let B := (F i).card*K^2
  have hp : 0 < ((F i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
  have hb : 0 ≤ B := by unfold B; positivity
  have hn : 0 ≤ min (jeR F u i) K := le_min (Real.sqrt_nonneg _) hK.le
  by_cases h : ∃ x ∈ F i, B ≤ ‖u x‖^2
  · obtain ⟨x, hx, hu⟩ := h
    refine (pow_le_pow_left₀ hn (min_le_right _ _) 2).trans ?_
    rw [avgR, le_div_iff₀ hp, mul_comm]
    calc
      _ = min (‖u x‖^2) B := (min_eq_right hu).symm
      _ ≤ _ := single_le_sum (f := fun y => min (‖u y‖^2) B)
        (fun _ _ => le_min (sq_nonneg _) hb) hx
  · push Not at h
    refine (pow_le_pow_left₀ hn (min_le_left _ _) 2).trans ?_
    unfold jeR
    rw [Real.sq_sqrt (by unfold energy avgR; positivity)]
    unfold energy avgR
    apply div_le_div_of_nonneg_right _ hp.le
    exact sum_le_sum fun x hx => (min_eq_left (h x hx).le).symm.le

theorem jfAvg (F : W N) (hf : fol F) (u : CF N) (ε : ℝ) (he : 0 < ε)
    (hs : sn F u < ENNReal.ofReal ε) (i : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ j in atTop, avgR F (fun m => min (jeR F (shift u m) i) K) j ≤ ε := by
  have hpi : 0 < ((F i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
  let B := (F i).card*K^2
  have hb : 0 < B := by unfold B; positivity
  filter_upwards [(eventually_all_finset (F i)).mpr fun x _ =>
    jfClip F hf u ε he hs x B hb] with j hj
  apply le_of_sq_le_sq _ he.le
  refine (jfaCS F _ j (hf.1 j)).trans ?_
  calc
    _ ≤ avgR F (fun m => avgR F (fun x => min (‖u (x+m)‖^2) B) i) j := by
      unfold avgR
      exact div_le_div_of_nonneg_right (sum_le_sum fun m _ =>
        jfaClipSq F hf (shift u m) i K hK) (by positivity)
    _ = avgR F (fun x => avgR F (fun m => min (‖u (x+m)‖^2) B) j) i := by
      unfold avgR
      simp only [← Finset.sum_div]
      rw [sum_comm, div_right_comm]
    _ ≤ _ := by
      rw [avgR, div_le_iff₀ hpi, mul_comm]
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hj

theorem jfuGap {Y : Type} (A D : Finset Y) (b : Y → ℝ) (C : ℝ)
    (hb : ∀ x, 0 ≤ b x) (hC : ∀ x, b x ≤ C) :
    |(∑ x ∈ D, b x) - ∑ x ∈ A, b x| ≤
      (((A \ D) ∪ (D \ A)).card : ℝ) * C := by
  let S := (A \ D) ∪ (D \ A)
  have bound : ∀ R : Finset Y, R ⊆ S → (∑ x ∈ R, b x) ≤ (S.card : ℝ) * C := by
    intro R h
    refine (sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hb x)).trans ?_
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul S b C (fun x _ => hC x)
  rw [← sum_inter_add_sum_sdiff D A b, ← sum_inter_add_sum_sdiff A D b,
      Finset.inter_comm D A, add_sub_add_left_eq_sub, abs_sub_le_iff]
  exact ⟨(sub_le_self _ (sum_nonneg fun x _ => hb x)).trans (bound _ subset_union_right),
    (sub_le_self _ (sum_nonneg fun x _ => hb x)).trans (bound _ subset_union_left)⟩

theorem jfuFixed (F : W N) (hf : fol F)
    (a : CF N) (C : ℝ) (hC : ∀ x, ‖a x‖ ^ 2 ≤ C)
    (η : ℝ) (hη : 0 < η) (g : N) :
    ∀ᶠ i in atTop, |energy F (shift a g) i - energy F a i| ≤ η := by
  let : DecidableEq N := Classical.typeDecidableEq N
  have ht : Tendsto (fun i => gapSet (F i) ((F i).image (· + g)) * C) atTop (𝓝 0) := by
    have hs : Tendsto (fun i => gapSet (F i) ((F i).image (· + g))) atTop (𝓝 0) :=
      hf.2 g
    simpa only [zero_mul] using hs.mul_const C
  filter_upwards [ht.eventually_le_const hη] with i hi
  apply le_trans _ hi
  unfold energy avgR shift gapSet
  rw [← sub_div, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := jfuGap (F i) ((F i).image (· + g)) (fun x => ‖a x‖ ^ 2)
    C (fun _ => sq_nonneg _) hC
  rw [sum_image (add_left_injective g).injOn] at h
  exact h

theorem jfuAvg {Y : Type} (F : W Y) (i : ℕ) (hi : (F i).Nonempty)
    (a b : CF Y) (η : ℝ) (h : ∀ x, |‖a x‖ ^ 2 - ‖b x‖ ^ 2| ≤ η) :
    |energy F a i - energy F b i| ≤ η := by
  unfold energy avgR
  rw [← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
  have hpos : (0 : ℝ) < (F i).card := by exact_mod_cast Finset.card_pos.mpr hi
  apply (div_le_iff₀ hpos).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm]
  simpa only [nsmul_eq_mul] using
    sum_le_card_nsmul (F i) (fun x => |‖a x‖ ^ 2 - ‖b x‖ ^ 2|) η (fun x _ => h x)

theorem jfuSqrt {x y ε : ℝ} (he : 0 < ε) (h : |x - y| ≤ ε ^ 2) :
    |Real.sqrt x - Real.sqrt y| ≤ ε := by
  have aux : ∀ u v : ℝ, u - v ≤ ε ^ 2 → Real.sqrt u - Real.sqrt v ≤ ε := by
    intro u v huv
    apply sub_le_iff_le_add.mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hv : v ≤ Real.sqrt v ^ 2 := by
      by_cases hv : 0 ≤ v
      · exact (Real.sq_sqrt hv).ge
      · exact le_trans (le_of_not_ge hv) (sq_nonneg _)
    nlinarith only [huv, hv, mul_nonneg he.le (Real.sqrt_nonneg v)]
  rw [abs_sub_le_iff] at h ⊢
  exact ⟨aux x y h.1, aux y x h.2⟩

theorem jfuSq (z t : ℂ) (B D : ℝ) (hz : ‖z‖ ≤ B) (ht : ‖t‖ ≤ B)
    (h : ‖z - t‖ ≤ D) :
    |‖z‖ ^ 2 - ‖t‖ ^ 2| ≤ (B + B) * D := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (add_le_add hz ht) ((abs_norm_sub_norm_le z t).trans h)
    (abs_nonneg _) (add_nonneg ((norm_nonneg _).trans hz) ((norm_nonneg _).trans ht))

theorem jfuParam (a : CF N) (ha : trig a) :
    ∃ (k : ℕ) (P : N → Fin k → Circle) (B : ℝ),
      0 ≤ B ∧ (∀ n, ‖a n‖ ≤ B) ∧
      ∀ m r n, ‖a (n + m) - a (n + r)‖ ≤ B * dist (P m) (P r) := by
  obtain ⟨k, c, θ, _, h⟩ := ha
  have hmul (t : ℝ) (m n : N) : chi t (m+n) = chi t m * chi t n := by
    unfold chi
    rw [← Complex.exp_add, PNat.add_coe, Nat.cast_add]
    congr 1
    ring
  have hunit (t : ℝ) (n : N) : ‖chi t n‖ = 1 := by
    simp [chi, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  let P (n : N) (i : Fin k) : Circle :=
    ⟨chi (θ i) n, by
      change chi (θ i) n ∈ Metric.sphere (0 : ℂ) 1
      simp only [Metric.mem_sphere, dist_zero_right, hunit]⟩
  refine ⟨k, P, ∑ i, ‖c i‖, sum_nonneg (fun _ _ => norm_nonneg _), ?_, ?_⟩
  · intro n
    rw [h]
    simpa only [norm_mul, hunit, mul_one] using
      norm_sum_le univ (fun i => c i * chi (θ i) n)
  intro m r n
  rw [h, h, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [hmul, hmul, ← mul_sub, ← mul_sub, norm_mul, norm_mul, hunit, one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← dist_eq_norm_sub]
  exact dist_le_pi_dist (P m) (P r) i

theorem jfuNet (a b : CF N) (ha : trig a) (hb : trig b) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, (∀ n, ‖(a-b) n‖ ^ 2 ≤ C) ∧ ∃ S : Set N, S.Finite ∧
      ∀ m : N, ∃ r ∈ S, ∀ n, |‖(a-b) (n+m)‖ ^ 2 - ‖(a-b) (n+r)‖ ^ 2| ≤ η := by
  obtain ⟨k, P, A, hA, ha0, ha1⟩ := jfuParam a ha
  obtain ⟨l, Q, B, hB, hb0, hb1⟩ := jfuParam b hb
  let orb := fun m => (P m, Q m)
  let D := A + B
  have hD : ∀ n, ‖(a-b) n‖ ≤ D := fun n => norm_sub_le_of_le (ha0 n) (hb0 n)
  let L := (D + D) * D
  have hL : 0 ≤ L := by unfold L D; positivity
  let δ := η / (L + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have htb : TotallyBounded (Set.range orb) :=
    isCompact_univ.totallyBounded.subset (Set.subset_univ _)
  obtain ⟨U, hU, hfin, cover⟩ := Metric.finite_approx_of_totallyBounded htb δ hd
  let rep := Function.invFun orb
  refine ⟨D ^ 2, fun n => pow_le_pow_left₀ (norm_nonneg _) (hD n) 2,
    rep '' U, hfin.image rep, ?_⟩
  intro m
  obtain ⟨y, hy, hnear⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_range_self m))
  let r := rep y
  refine ⟨r, ⟨y, hy, rfl⟩, ?_⟩
  have hyrep : orb r = y := Function.invFun_eq (hU hy)
  have hdist : dist (orb m) (orb r) ≤ δ := by
    rw [hyrep]
    exact (Metric.mem_ball.mp hnear).le
  rw [Prod.dist_eq, max_le_iff] at hdist
  intro n
  have hdiff : ‖(a-b) (n+m) - (a-b) (n+r)‖ ≤ D * δ := by
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, show D = A + B from rfl, add_mul]
    exact norm_sub_le_of_le
      ((ha1 m r n).trans (mul_le_mul_of_nonneg_left hdist.1 hA))
      ((hb1 m r n).trans (mul_le_mul_of_nonneg_left hdist.2 hB))
  refine (jfuSq _ _ D _ (hD _) (hD _) hdiff).trans ?_
  calc
    _ = δ * L := by unfold L; ring
    _ ≤ δ * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    _ = η := div_mul_cancel₀ η (by positivity : L + 1 ≠ 0)

theorem jfUniform (F : W N) (hf : fol F) (a b : CF N) (ha : trig a) (hb : trig b)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ m : N, |jeR F (shift (a-b) m) i - jeR F (a-b) i| ≤ ε := by
  let η := ε ^ 2 / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C, hC, S, hS, hnet⟩ := jfuNet a b ha hb η hη
  have hall : ∀ᶠ i in atTop, ∀ r ∈ S,
      |energy F (shift (a-b) r) i - energy F (a-b) i| ≤ η :=
    hS.eventually_all.mpr (fun r _ => jfuFixed F hf (a-b) C hC η hη r)
  filter_upwards [hall] with i hi m
  obtain ⟨r, hr, hx⟩ := hnet m
  apply jfuSqrt he
  refine (abs_sub_le _ (energy F (shift (a-b) r) i) _).trans ?_
  have h1 := jfuAvg F i (hf.1 i) (shift (a-b) m) (shift (a-b) r) η hx
  exact (add_le_add h1 (hi r hr)).trans (by unfold η; linarith)

open MeasureTheory

theorem jfbOpen {K : Type} [CommGroup K] [MetricSpace K]
    [CompactSpace K] [IsTopologicalGroup K] {U : Set K} (hu : U ∈ 𝓝 (1:K)) :
    ∃ V ⊆ U, goodOpen V true := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨r,⟨hr,hrs⟩,hf⟩ := exists_null_frontier_thickening
    (Measure.haar : Measure K) ({1} : Set K) hδ
  rw [Metric.thickening_singleton] at hf
  have h1 := Metric.mem_ball_self (x := (1:K)) hr
  exact ⟨Metric.ball (1:K) r, (Metric.ball_subset_ball hrs.le).trans hb,
    Metric.isOpen_ball, ⟨1,h1⟩, fun _ => h1, Measure.haar, inferInstance, hf⟩

theorem jfBohr (a : CF N) (ha : trig a) (ε : ℝ) (he : 0 < ε) :
    ∃ B, bohr B true ∧ ∀ m ∈ B, ∀ n : N, ‖a (m+n)-a n‖ ≤ ε := by
  obtain ⟨r, c, θ, _, ha⟩ := ha
  have hmul (t : ℝ) (m n : N) : chi t (m+n) = chi t m * chi t n := by
    unfold chi
    rw [← Complex.exp_add, PNat.add_coe, Nat.cast_add]
    congr 1
    ring
  have hunit (t : ℝ) (n : N) : ‖chi t n‖ = 1 := by
    simp [chi, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  let P (n : N) (i : Fin r) : Circle :=
    ⟨chi (θ i) n, by
      change chi (θ i) n ∈ Metric.sphere (0:ℂ) 1
      simp only [Metric.mem_sphere, dist_zero_right, hunit]⟩
  have hp (m n : N) : P (m+n) = P m * P n := by
    ext i
    exact hmul (θ i) m n
  let E (z : Fin r → Circle) := ∑ i, ‖c i‖ * ‖(z i : ℂ) - 1‖
  have hc : Continuous E := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hi : Continuous (fun z : Fin r → Circle => (z i : ℂ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    exact continuous_const.mul (hi.sub continuous_const).norm
  have h1 : E 1 < ε := by simpa [E] using he
  obtain ⟨V,hv,hgood⟩ := jfbOpen (U := {z | E z < ε})
    (hc.continuousAt.eventually (gt_mem_nhds h1))
  refine ⟨P ⁻¹' V, ⟨Fin r → Circle, inferInstance, inferInstance,
    inferInstance, inferInstance, P, V, hp, hgood, rfl⟩, ?_⟩
  intro m hm n
  have hε : E (P m) < ε := hv hm
  rw [ha, ha, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hε.le)
  unfold E
  apply sum_congr rfl
  intro i _
  change ‖c i * chi (θ i) (m+n) - c i * chi (θ i) n‖ =
    ‖c i‖ * ‖chi (θ i) m - 1‖
  rw [hmul, ← mul_sub, ← sub_one_mul, norm_mul, norm_mul, hunit, mul_one]

theorem jftBd (a : CF N) (ha : trig a) : bd a := by
  obtain ⟨r,c,θ,_,he⟩ := ha
  refine ⟨∑ i, ‖c i‖, fun n => ?_⟩
  rw [he]
  refine (norm_sum_le _ _).trans_eq ?_
  apply sum_congr rfl
  intro i _
  simp [chi, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem jfBound (F : W N) (hf : fol F) (f : CF N) (h : f ∈ bes F) :
    ∃ M : ℝ, 0 < M ∧ sn F f < ENNReal.ofReal M := by
  obtain ⟨a,ha,hs⟩ := h 1 zero_lt_one
  obtain ⟨M,hM⟩ := jftBd a ha
  have h₀ := (norm_nonneg (a 1)).trans (hM 1)
  have hb : sn F a ≤ ENNReal.ofReal M := by
    unfold sn
    refine limsup_le_of_le (h := Eventually.of_forall ?_)
    intro i
    apply ENNReal.ofReal_le_ofReal
    refine Real.sqrt_le_iff.mpr ⟨h₀,?_⟩
    have hpos : 0 < ((F i).card : ℝ) := by exact_mod_cast (hf.1 i).card_pos
    unfold energy avgR
    rw [div_le_iff₀ hpos, mul_comm]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (F i) (fun x => ‖a x‖^2) (M^2)
      (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)
  have ht := snAdd F (f-a) a
  rw [sub_add_cancel] at ht
  have he : sn F f < ∞ := ht.trans_lt
    (ENNReal.add_lt_top.mpr ⟨hs.trans ENNReal.ofReal_lt_top, hb.trans_lt ENNReal.ofReal_lt_top⟩)
  exact ⟨(sn F f).toReal + 1, by positivity,
    (ENNReal.lt_ofReal_iff_toReal_lt he.ne).mpr (lt_add_one _)⟩

theorem jfTExt (a : CF N) (ha : trig a) :
    ∃ G : U N → CF N, (∀ p, uShift a p (G p)) ∧ ∀ x, Continuous (fun p => G p x) := by
  obtain ⟨M,hM⟩ := jftBd a ha
  let K := Metric.closedBall (0:ℂ) M
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (x y : N) : K := ⟨a (x+y), by simpa [K, Metric.mem_closedBall] using hM (x+y)⟩
  let G (p : U N) (x : N) := (Ultrafilter.extend (f x) p).val
  have hc (x : N) : Continuous (fun p => G p x) :=
    continuous_subtype_val.comp (continuous_ultrafilter_extend (f x))
  have hp (y x : N) : G (pure y) x = a (x+y) :=
    congrArg Subtype.val (congrFun (ultrafilter_extend_extends (f x)) y)
  refine ⟨G, ?_, hc⟩
  intro p x
  simpa only [Function.comp_def, hp] using ((hc x).tendsto p).comp (Ultrafilter.tendsto_pure_self p)

theorem jfExt (f : CF N) {m : MeasurableSpace (U N)} [BorelSpace (U N)] :
    ∃ (G : U N → CF N) (S : Set (U N)), MeasurableSet S ∧
      (∀ x, Measurable (fun p => G p x)) ∧ (∀ p ∈ S, uShift f p (G p)) ∧
      (∀ p g, uShift f p g → p ∈ S) ∧
      (∀ p : U N, (∀ x : N, ∃ M : ℝ, ∀ᶠ y in p.toFilter, ‖f (x+y)‖ ≤ M) → p ∈ S) := by
  let _ := borel (OnePoint ℂ)
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  let ι : ℂ → OnePoint ℂ := OnePoint.some
  have ho : Topology.IsOpenEmbedding ι := OnePoint.isOpenEmbedding_coe
  have hm : MeasurableEmbedding ι := ho.measurableEmbedding
  let a (x y : N) := ι (f (x+y))
  let E (x : N) := Ultrafilter.extend (a x)
  have hc (x : N) : Continuous (E x) := continuous_ultrafilter_extend (a x)
  have ht (x : N) (p : U N) : Tendsto (a x) p.toFilter (𝓝 (E x p)) := by
    have h : E x ∘ pure = a x := ultrafilter_extend_extends (a x)
    rw [← h]
    exact ((hc x).tendsto p).comp (Ultrafilter.tendsto_pure_self p)
  let G (p : U N) (x : N) := hm.invFun (E x p)
  let S := ⋂ x : N, (E x) ⁻¹' Set.range ι
  refine ⟨G, S, MeasurableSet.iInter fun x => (hc x).measurable hm.measurableSet_range,
    fun x => hm.measurable_invFun.comp (hc x).measurable, ?_, ?_, ?_⟩
  · intro p hp x
    obtain ⟨z,hz⟩ := (Set.mem_iInter.mp hp x : E x p ∈ Set.range ι)
    apply ho.isInducing.tendsto_nhds_iff.mpr
    change Tendsto (a x) p.toFilter (𝓝 (ι (hm.invFun (E x p))))
    rw [← hz, hm.leftInverse_invFun z, hz]
    exact ht x p
  · intro p g hg
    refine Set.mem_iInter.mpr fun x => ?_
    exact ⟨g x, tendsto_nhds_unique ((ho.continuous.tendsto (g x)).comp (hg x)) (ht x p)⟩
  · intro p hp
    refine Set.mem_iInter.mpr fun x => ?_
    obtain ⟨M,hM⟩ := hp x
    have hclosed := ((isCompact_closedBall (0 : ℂ) M).image ho.continuous).isClosed
    have hmem : E x p ∈ ι '' Metric.closedBall (0 : ℂ) M := by
      apply hclosed.mem_of_tendsto (ht x p)
      filter_upwards [hM] with y hy
      exact ⟨f (x+y), Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy), rfl⟩
    exact Set.image_subset_range _ _ hmem

theorem jflExt {Y : Type} (u : Y → ℝ) (hu : ∀ x, 0 ≤ u x) (K : ℝ) (hK : 0 < K) :
    ∃ f : U Y → ℝ, Continuous f ∧ (∀ p, 0 ≤ f p) ∧
      (∀ x, f (pure x) = min (u x) K) ∧
      ∀ p : U Y, Tendsto (fun x => min (u x) K) p.toFilter (𝓝 (f p)) := by
  let g (x : Y) : Set.Icc 0 K := ⟨min (u x) K, le_min (hu x) hK.le, min_le_right _ _⟩
  let f (p : U Y) := (Ultrafilter.extend g p).val
  have hc : Continuous f := continuous_subtype_val.comp (continuous_ultrafilter_extend g)
  have hp (x : Y) : f (pure x) = min (u x) K :=
    congrArg Subtype.val (congrFun (ultrafilter_extend_extends g) x)
  refine ⟨f, hc, fun p => (Ultrafilter.extend g p).property.1, hp, ?_⟩
  intro p
  simpa only [Function.comp_def, hp] using (hc.tendsto p).comp (Ultrafilter.tendsto_pure_self p)

theorem jfLift {Y : Type} (D : W Y) [MeasurableSpace (U Y)] [BorelSpace (U Y)]
    (μ : Measure (U Y)) [IsProbabilityMeasure μ] (q : U ℕ) (hq : free q)
    (hm : ∀ f : U Y → ℝ, Continuous f →
      Tendsto (avgR D (fun x => f (pure x))) q.toFilter (𝓝 (∫ y, f y ∂μ)))
    (u : Y → ℝ) (hu : ∀ x, 0 ≤ u x) (c : ℝ)
    (hb : ∀ K : ℝ, 0 < K → ∀ᶠ i in atTop, avgR D (fun x => min (u x) K) i ≤ c) :
    (∀ᵐ p : U Y ∂μ, ∃ M : ℝ, ∀ᶠ y in p.toFilter, u y ≤ M) ∧
    ∀ v : U Y → ℝ, Measurable v → (∀ᵐ p ∂μ, Tendsto u p.toFilter (𝓝 (v p))) →
      (∫⁻ p, ENNReal.ofReal (v p) ∂μ) ≤ ENNReal.ofReal c := by
  have hq' : q.toFilter ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hq
  let K (n : ℕ) := (n:ℝ) + 1
  have hK (n : ℕ) : 0 < K n := by unfold K; positivity
  have hex (x : ℝ) : ∃ n, x < K n := by
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact ⟨n,hn.trans (lt_add_one _)⟩
  choose f hc hn hp ht using fun n : ℕ => jflExt u hu (K n) (hK n)
  let F (n : ℕ) (p : U Y) := ENNReal.ofReal (f n p)
  have hf (n : ℕ) : Measurable (F n) := (hc n).measurable.ennreal_ofReal
  have hmono : Monotone F := by
    intro i j hij p
    apply ENNReal.ofReal_le_ofReal
    exact le_of_tendsto_of_tendsto' (ht i p) (ht j p) fun _ =>
      min_le_min le_rfl (add_le_add_left (Nat.cast_le.mpr hij) _)
  have hi : (∫⁻ p, ⨆ n, F n p ∂μ) ≤ ENNReal.ofReal c := by
    rw [lintegral_iSup hf hmono]
    refine iSup_le fun n => ?_
    have hint : Integrable (f n) μ :=
      (hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hn n))]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_tendsto (hm (f n) (hc n))
    simpa only [hp] using (hb (K n) (hK n)).filter_mono hq'
  constructor
  · filter_upwards [ae_lt_top (Measurable.iSup hf) (hi.trans_lt ENNReal.ofReal_lt_top).ne]
      with p hfin
    obtain ⟨n, hx⟩ := hex (⨆ i, F i p).toReal
    have hlt : f n p < K n := (ENNReal.ofReal_lt_ofReal_iff (hK n)).mp
      ((le_iSup (fun i => F i p) n).trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).mpr hx))
    refine ⟨K n, ?_⟩
    filter_upwards [(ht n p).eventually (gt_mem_nhds hlt)] with y hy
    exact ((min_lt_iff.mp hy).resolve_right (lt_irrefl _)).le
  · intro v _ hv
    refine le_trans (lintegral_mono_ae ?_) hi
    filter_upwards [hv] with p hlim
    obtain ⟨n,hlt⟩ := hex (v p)
    have he : f n p = v p :=
      (tendsto_nhds_unique (ht n p) (hlim.min tendsto_const_nhds)).trans (min_eq_left hlt.le)
    exact le_iSup_of_le n (le_of_eq (congrArg ENNReal.ofReal he.symm))

theorem jfRBound (F : W N) (hf : fol F) (v : CF N) (i : ℕ)
    (δ : ℝ) (hd : 0 < δ) (hb : ∀ x, ‖v x‖ ≤ δ) : jeR F v i ≤ δ := by
  refine Real.sqrt_le_iff.mpr ⟨hd.le,?_⟩
  have hci : 0 < ((F i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
  unfold energy avgR
  rw [div_le_iff₀ hci,mul_comm]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul (F i) (fun x => ‖v x‖^2) (δ^2)
    (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)

theorem jfRSub (F : W N) (i : ℕ) (u v w : CF N) :
    jeR F (u-w) i ≤ jeR F (u-v) i + jeR F (v-w) i := by
  simpa only [sub_add_sub_cancel] using jeAdd F i (u-v) (v-w)

theorem jfRLimit (F : W N) (i : ℕ) (p : U N) (f g : CF N) (h : uShift f p g) :
    Tendsto (fun m => jeR F (shift f m) i) p.toFilter (𝓝 (jeR F g i)) := by
  unfold jeR energy avgR shift
  exact ((tendsto_finsetSum _ fun n _ => (h n).norm.pow 2).div_const _).sqrt

theorem jfE (F : W N) (v : CF N) (δ : ℝ) (hd : 0 < δ) (hv : sn F v < ENNReal.ofReal δ) :
    ∀ᶠ i in atTop, jeR F v i ≤ δ := by
  filter_upwards [eventually_lt_of_limsup_lt hv] with i hi
  exact ((ENNReal.ofReal_lt_ofReal_iff hd).mp hi).le

theorem jfAp (F : W N) (hf : fol F) (f a b : CF N) (ha : trig a) (hb : trig b)
    (δ : ℝ) (hd : 0 < δ) (h1 : sn F (f-a) < ENNReal.ofReal δ)
    (h2 : sn F (f-b) < ENNReal.ofReal δ)
    (B : Set N) (hB : ∀ m ∈ B, ∀ n : N, ‖a (m+n)-a n‖ ≤ δ) :
    ∀ᶠ i in atTop, ∀ (p : U N) (w : CF N), B ∈ p → uShift b p w →
      jeR F (w-f) i ≤ 5*δ := by
  filter_upwards [jfUniform F hf b a hb ha δ hd, jfE F _ δ hd h1, jfE F _ δ hd h2]
    with i hi hia hib
  intro p w hp hw
  have ht : Tendsto (fun m => jeR F (shift b m - f) i) p.toFilter (𝓝 (jeR F (w-f) i)) := by
    unfold jeR energy avgR
    simp only [Pi.sub_apply,shift]
    exact ((tendsto_finsetSum _ fun n _ => ((hw n).sub_const (f n)).norm.pow 2).div_const _).sqrt
  apply le_of_tendsto ht
  filter_upwards [show B ∈ p.toFilter from hp] with m hm
  have hma : jeR F (shift a m - a) i ≤ δ := by
    apply jfRBound F hf _ i δ hd
    intro x
    simpa only [Pi.sub_apply, shift, add_comm x m] using hB m hm x
  have hba := jfRSub F i b f a
  have hbf : jeR F (b-f) i = jeR F (f-b) i := by
    simp only [jeR,energy,avgR,Pi.sub_apply,norm_sub_rev (b _) (f _)]
  have haf : jeR F (a-f) i = jeR F (f-a) i := by
    simp only [jeR,energy,avgR,Pi.sub_apply,norm_sub_rev (a _) (f _)]
  have hshift := (abs_le.mp (hi m)).2
  change jeR F (shift b m - shift a m) i - jeR F (b-a) i ≤ δ at hshift
  linarith [jfRSub F i (shift b m) (shift a m) f, jfRSub F i (shift a m) a f]

theorem jfDecay {X : Type} [MeasurableSpace X] (μ : Measure X)
    (e : ℕ → X → ℝ) (hm : ∀ i, Measurable (e i)) (hn : ∀ i p, 0 ≤ e i p)
    (hi : ∀ i, (∫⁻ p, ENNReal.ofReal (e i p) ∂μ) ≤ ENNReal.ofReal ((1/2:ℝ)^i)) :
    ∀ᵐ p ∂μ, Tendsto (fun i => e i p) atTop (𝓝 0) := by
  have he (i : ℕ) : AEMeasurable (fun p => ENNReal.ofReal (e i p)) μ :=
    (hm i).ennreal_ofReal.aemeasurable
  have hs : ∫⁻ p, ∑' i, ENNReal.ofReal (e i p) ∂μ ≠ ∞ := by
    rw [lintegral_tsum he]
    refine ne_of_lt ((tsum_le_tsum hi).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum he) hs] with p hp
  simpa only [ENNReal.toReal_ofReal (hn _ p)] using
    (ENNReal.summable_toReal hp.ne).tendsto_atTop_zero

theorem jfMeasR {X : Type} [MeasurableSpace X] (D : W N) (g : X → CF N)
    (hg : ∀ n, Measurable (fun p => g p n)) (i : ℕ) :
    Measurable (fun p => jeR D (g p) i) := by
  unfold jeR energy avgR
  exact (Measurable.div_const (Finset.measurable_fun_sum _ (fun n _ => (hg n).norm.pow_const _)) _).sqrt

theorem jfFull (F : W N) (hf : fol F) (f : CF N) (h : f ∈ bes F)
    (δ : ℝ) (hd : 0 < δ) (B : Set N) (t : ℕ → ℕ) (ht : StrictMono t)
    (b : ℕ → CF N) (hb : ∀ i, trig (b i))
    (hs : ∀ i, sn F (f-b i) < ENNReal.ofReal ((1/2:ℝ)^i))
    (hu : ∀ i, ∀ (p : U N) (w : CF N), B ∈ p → uShift (b i) p w →
        jeR F (w-f) (t i) ≤ 5*δ) :
    measured (F ∘ t) {p | B ∈ p → ∃ g, uShift f p g ∧ sn (F ∘ t) (g-f) < ENNReal.ofReal (7*δ)} true := by
  let D := F ∘ t
  let : MeasurableSpace (U N) := borel (U N)
  have : BorelSpace (U N) := ⟨rfl⟩
  obtain ⟨G,S,hS,hG,htG,hin,hbd⟩ := jfExt f (m := inferInstance)
  have heq : {p | B ∈ p → ∃ g, uShift f p g ∧ sn (F ∘ t) (g-f) < ENNReal.ofReal (7*δ)} =
      {p : U N | B ∈ p}ᶜ ∪ (S ∩ {p | sn D (G p-f) < ENNReal.ofReal (7*δ)}) := by
    ext p
    constructor
    · intro hp
      by_cases hm : B ∈ p
      · obtain ⟨g,hg,h'⟩ := hp hm
        have hs' := hin p g hg
        have hw : G p = g := funext fun x => tendsto_nhds_unique (htG p hs' x) (hg x)
        exact Or.inr ⟨hs',by simpa only [Set.mem_ofPred_eq,hw] using (show sn D (g-f) < _ from h')⟩
      · exact Or.inl hm
    · intro hp hbp
      obtain ⟨hs',hl⟩ := hp.resolve_left (fun h => h hbp)
      exact ⟨G p,htG p hs',hl⟩
  rw [heq]
  refine ⟨fun _ => ?_,?_⟩
  · have hmeas : Measurable (fun p => sn D (G p - f)) :=
      Measurable.limsup (fun i => (jfMeasR D (fun p => G p - f)
        (fun n => (hG n).sub_const (f n)) i).ennreal_ofReal)
    exact (ultrafilter_isOpen_basic B).measurableSet.compl.union
      (hS.inter (measurableSet_lt hmeas measurable_const))
  intro μ
  change Measure (U N) at μ
  rintro hμ _ ⟨q,hq,hm⟩
  change IsProbabilityMeasure μ at hμ
  obtain ⟨M,hM,hfM⟩ := jfBound F hf f h
  have hbnd (x : N) : ∀ᵐ p : U N ∂μ, ∃ L : ℝ, ∀ᶠ y in p.toFilter, ‖f (x+y)‖ ≤ L := by
    have hz := (jfLift D μ q hq hm (fun y => ‖f (x+y)‖^2) (fun _ => sq_nonneg _) (M^2)
      (fun K hK => ht.tendsto_atTop.eventually (jfClip F hf f M hM hfM x K hK))).1
    filter_upwards [hz] with p hp
    obtain ⟨L,hL⟩ := hp
    refine ⟨L+1,?_⟩
    filter_upwards [hL] with y hy
    nlinarith [sq_nonneg (‖f (x+y)‖ - 1/2)]
  have hae : ∀ᵐ p ∂μ, p ∈ S := (ae_all_iff.mpr hbnd).mono (fun p hp => hbd p hp)
  choose A hA hc using fun i => jfTExt (b i) (hb i)
  let e (i : ℕ) (p : U N) := jeR D (G p-A i p) i
  have he (i : ℕ) : Measurable (e i) := jfMeasR D (fun p => G p - A i p)
    (fun n => (hG n).sub (hc i n).measurable) i
  have hi (i : ℕ) : (∫⁻ p, ENNReal.ofReal (e i p) ∂μ) ≤ ENNReal.ofReal ((1/2:ℝ)^i) := by
    refine (jfLift D μ q hq hm (fun m => jeR F (shift (f-b i) m) (t i))
      (fun _ => Real.sqrt_nonneg _) ((1/2:ℝ)^i) (fun K hK => ht.tendsto_atTop.eventually
        (jfAvg F hf (f-b i) _ (by positivity) (hs i) (t i) K hK))).2 (e i) (he i) ?_
    filter_upwards [hae] with p hp
    exact jfRLimit F (t i) p (f-b i) (G p-A i p)
      (fun n => (htG p hp n).sub (hA i p n))
  have hz := jfDecay μ e he (fun _ _ => Real.sqrt_nonneg _) hi
  apply (measure_congr (t := Set.univ) _).trans measure_univ
  filter_upwards [hz,hae] with p hp hp'
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  by_cases hbp : B ∈ p
  · refine Or.inr ⟨hp',?_⟩
    change sn D (G p-f) < _
    apply lt_of_le_of_lt _ (show ENNReal.ofReal (6*δ) < ENNReal.ofReal (7*δ) from
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ => bot_le)) ?_
    filter_upwards [hp.eventually (gt_mem_nhds hd)] with i hi'
    apply ENNReal.ofReal_le_ofReal
    apply (jfRSub D i (G p) (A i p) f).trans
    have hu' : jeR D (A i p - f) i ≤ 5*δ := hu i p (A i p) hbp (hA i p)
    change jeR D (G p-A i p) i < δ at hi'
    linarith
  · exact Or.inl hbp

theorem jiReturn : claim_38 := by
  intro F hf f h ε he
  let δ := ε/7
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,hs⟩ := h δ hd
  obtain ⟨B,hB,hm⟩ := jfBohr a ha δ hd
  choose b hb h' using fun i : ℕ => h (min δ ((1/2:ℝ)^i)) (by positivity)
  have h1 (i : ℕ) : sn F (f-b i) < ENNReal.ofReal δ :=
    (h' i).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have h2 (i : ℕ) : sn F (f-b i) < ENNReal.ofReal ((1/2:ℝ)^i) :=
    (h' i).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  obtain ⟨t,ht,hu⟩ := jePick _ (fun i => jfAp F hf f a (b i) ha (hb i) δ hd hs (h1 i) B hm)
  refine ⟨B,F ∘ t,hB,⟨t,ht,rfl⟩,?_⟩
  have hd' : 7*δ = ε := by unfold δ; ring
  simpa only [hd'] using jfFull F hf f h δ hd B t ht b hb h2 hu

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

theorem jiEssential (D : W N) (hf : fol D) (A : Set N) (r : ℝ)
    (hr : 0 < r) (h : hasD D A r) : ∃ p : U N, ess D p ∧ A ∈ p := by
  let : MeasurableSpace (U N) := borel (U N)
  have : BorelSpace (U N) := ⟨rfl⟩
  obtain ⟨μ,hμ,hreg,q,hq,hm⟩ := jiMeasure D hf
  have h1 : μ {p | ess D p} = 1 := (measEssential D).2 μ hμ hreg ⟨q,hq,hm⟩
  have h0 : μ {p | ess D p}ᶜ = 0 := by
    rw [measure_compl (closedEssential D).measurableSet (measure_ne_top _ _),
      h1, measure_univ, tsub_self]
  have hc : IsClopen (coneU A) :=
    ⟨ultrafilter_isClosed_basic A,ultrafilter_isOpen_basic A⟩
  have ht := hm _ (hc.continuous_indicator (continuous_const (y := (1:ℝ))))
  have hi : (∫ y, (coneU A).indicator (fun _ => (1:ℝ)) y ∂μ) = (μ (coneU A)).toReal := by
    refine (integral_indicator (μ := μ) (f := fun _ => (1:ℝ)) hc.isOpen.measurableSet).trans ?_
    rw [setIntegral_const]
    simp [Measure.real]
  have he : avgR D (fun x => (coneU A).indicator (fun _ => (1:ℝ)) (pure x)) = Audit.A3307.dens D A := by
    funext n
    simp [avgR,Audit.A3307.dens,Set.indicator,coneU]
  rw [hi, he] at ht
  have hq' : q.toFilter ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hq
  have heq : (μ (coneU A)).toReal = r :=
    tendsto_nhds_unique ht ((show Tendsto (Audit.A3307.dens D A) atTop (𝓝 r) from h).mono_left hq')
  by_contra hn
  have hz : μ (coneU A) = 0 := by
    apply measure_mono_null _ h0
    exact fun p hp hess => hn ⟨p,hess,hp⟩
  rw [hz, ENNReal.toReal_zero] at heq
  exact hr.ne heq

theorem jisDens (D : W N) (hf : fol D) (E : ℕ → Set N) :
    ∃ A, subW D A ∧ ∀ k, ∃ r, hasD A (E k) r := by
  have hb (i k : ℕ) : Audit.A3307.dens D (E k) i ∈ Set.Icc (0:ℝ) 1 := by
    unfold Audit.A3307.dens
    refine ⟨by positivity, ?_⟩
    have hp : (0:ℝ) < (D i).card := by exact_mod_cast (hf.1 i).card_pos
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast Finset.card_filter_le _ _
  let v (i k : ℕ) : Set.Icc (0:ℝ) 1 := ⟨Audit.A3307.dens D (E k) i, hb i k⟩
  obtain ⟨r,t,ht,hr⟩ := CompactSpace.tendsto_subseq v
  refine ⟨D ∘ t, ⟨t,ht,rfl⟩, fun k => ⟨(r k).val, ?_⟩⟩
  exact (continuous_subtype_val.tendsto (r k)).comp (tendsto_pi_nhds.mp hr k)

theorem jiStable {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y]
    (Φ : U N → Y) (hΦ : Continuous Φ) (D : W N) (hf : fol D) :
    ∃ A, subW D A ∧ ∀ p, ess A p → ∀ B, subW A B →
      ∃ q, ess B q ∧ Φ q = Φ p := by
  obtain ⟨V,hV⟩ := TopologicalSpace.exists_seq_basis Y
  let E (k : ℕ) := {n : N | Φ (pure n) ∈ V k}
  obtain ⟨A,hA,hlim⟩ := jisDens D hf E
  refine ⟨A,hA,?_⟩
  intro p hp B hB
  have hfol := folSub A B (folSub D A hf hA) hB
  have hcont (q : U N) : Tendsto (fun n => Φ (pure n)) q.toFilter (𝓝 (Φ q)) :=
    (hΦ.tendsto q).comp (Ultrafilter.tendsto_pure_self q)
  change Φ p ∈ Φ '' {q | ess B q}
  by_contra hnot
  have hcomp := (closedEssential B).isCompact.image hΦ
  obtain ⟨R,S,hR,hS,hsub,hpS,hdis⟩ := hcomp.separation_of_notMem hnot
  obtain ⟨_,⟨k,rfl⟩,hpk,hk⟩ := hV.exists_subset_of_mem_open hpS hS
  have hmem : E k ∈ p :=
    (hcont p).eventually ((hV.isOpen (Set.mem_range_self k)).mem_nhds hpk)
  obtain ⟨r,hr⟩ := hlim k
  have htr : Tendsto (Audit.A3307.dens A (E k)) atTop (𝓝 r) := hr
  have hpos : 0 < r := (hp _ hmem).trans_eq htr.limsup_eq
  have hden : hasD B (E k) r := by
    obtain ⟨s,hs,rfl⟩ := hB
    exact htr.comp hs.tendsto_atTop
  obtain ⟨q,hq,hqE⟩ := jiEssential B hfol (E k) r hpos hden
  have hqR := (hcont q).eventually (hR.mem_nhds (hsub ⟨q,hq,rfl⟩))
  have hqV : ∀ᶠ n in q.toFilter, Φ (pure n) ∈ V k := hqE
  obtain ⟨n,hnR,hnV⟩ := (hqR.and hqV).exists
  exact Set.disjoint_left.mp hdis hnR (hk hnV)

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

theorem jicGap {Y : Type} (A D : Finset Y) (b : Y → ℝ) (C : ℝ)
    (hb : ∀ x, 0 ≤ b x) (hC : ∀ x, b x ≤ C) :
    |(∑ x ∈ D, b x) - ∑ x ∈ A, b x| ≤
      (((A \ D) ∪ (D \ A)).card : ℝ) * C := by
  let S := (A \ D) ∪ (D \ A)
  have bound : ∀ R : Finset Y, R ⊆ S → (∑ x ∈ R, b x) ≤ (S.card : ℝ) * C := by
    intro R h
    refine (sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hb x)).trans ?_
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul S b C (fun x _ => hC x)
  rw [← sum_inter_add_sum_sdiff D A b, ← sum_inter_add_sum_sdiff A D b,
      Finset.inter_comm D A, add_sub_add_left_eq_sub, abs_sub_le_iff]
  exact ⟨(sub_le_self _ (sum_nonneg fun x _ => hb x)).trans (bound _ subset_union_right),
    (sub_le_self _ (sum_nonneg fun x _ => hb x)).trans (bound _ subset_union_left)⟩


theorem jicControl (F : W N) (f g : CF N) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (h : ∀ i, energy F f i ≤ energy F g i + t i) :
    sn F f ≤ sn F g := by
  let b (i : ℕ) := ENNReal.ofReal (Real.sqrt (t i))
  have hb : limsup b atTop = 0 := by
    simpa only [Real.sqrt_zero, ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal ht.sqrt).limsup_eq
  have hu := limAdd (rootEnergy F g) b
  rw [hb,add_zero] at hu
  refine le_trans (limsup_le_limsup ?_) hu
  apply Eventually.of_forall
  intro i
  change ENNReal.ofReal (Real.sqrt (energy F f i)) ≤
    ENNReal.ofReal (Real.sqrt (energy F g i)) + ENNReal.ofReal (Real.sqrt (t i))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (h i).trans ?_⟩
  have htg : 0 ≤ energy F g i := by unfold energy avgR; positivity
  have ht' : t i ≤ Real.sqrt (t i)^2 := by
    rcases le_total 0 (t i) with hp | hn
    · exact (Real.sq_sqrt hp).ge
    · exact hn.trans (sq_nonneg _)
  nlinarith only [Real.sq_sqrt htg,ht', mul_nonneg (Real.sqrt_nonneg (energy F g i))
    (Real.sqrt_nonneg (t i))]

theorem jicShift (F : W N) (hf : fol F) (f : CF N) (hb : bd f) (m : N) :
    sn F (shift f m) = sn F f := by
  obtain ⟨M,hM⟩ := hb
  let t (i : ℕ) := gapSet (F i) ((F i).image (· + m)) * M^2
  have hdec : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat :=
    Subsingleton.elim _ _
  have ht : Tendsto t atTop (𝓝 0) := by
    have hm := hf.2 m
    unfold stableShifts at hm
    rw [hdec] at hm
    simpa only [zero_mul] using hm.mul_const (M^2)
  have hdiff (i : ℕ) : |energy F (shift f m) i - energy F f i| ≤ t i := by
    unfold t gapSet shift energy avgR
    rw [← sub_div, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := jicGap (F i) ((F i).image (· + m)) (fun x => ‖f x‖^2) (M^2)
      (fun _ => sq_nonneg _) (fun x => pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)
    rw [sum_image (fun _ _ _ _ e => add_right_cancel e)] at h
    exact h
  exact le_antisymm (jicControl F _ _ t ht (fun i => by linarith only [abs_le.mp (hdiff i)]))
    (jicControl F _ _ t ht (fun i => by linarith only [abs_le.mp (hdiff i)]))

theorem jiCmp (F : W N) (hf : fol F) (c : CF N) (hc : cmp F c)
    (hb : bd c) (ε : ℝ) (he : 0 < ε) :
    ∃ B, bohr B true ∧ ∀ n ∈ B, sn F (shift c n-c) < ENNReal.ofReal ε := by
  let u (k : ℕ) (n : N) := c ⟨n.val+k, Nat.add_pos_left n.2 _⟩
  have u0 : u 0 = c := rfl
  have up (m : N) : u m.val = shift c m := rfl
  have uf (k : ℕ) : sn F (u k) ≠ ⊤ := by
    by_cases hk : k = 0
    · rw [hk, u0]
      exact hc.1.ne
    · let m : N := ⟨k,Nat.pos_of_ne_zero hk⟩
      rw [show u k = shift c m from rfl, jicShift F hf c hb]
      exact hc.1.ne
  have db (x y : ℕ) : bd (u x-u y) := by
    obtain ⟨M,hM⟩ := hb
    exact ⟨M+M, fun n => (norm_sub_le (u x n) (u y n)).trans (add_le_add (hM _) (hM _))⟩
  have df (x y : ℕ) : sn F (u x-u y) ≠ ⊤ := by
    have hh : sn F (-u y) = sn F (u y) := by simp [sn,energy]
    rw [sub_eq_add_neg]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨uf x, by rw [hh]; exact uf y⟩)
      (snAdd F (u x) (-u y))
  let d (x y : ℕ) := (sn F (u x-u y)).toReal
  have h0 (x : ℕ) : d x x = 0 := by simp [d,snZero]
  have hs (x y : ℕ) : d x y = d y x := by
    simp only [d,sn,energy,avgR,Pi.sub_apply,norm_sub_rev (u x _) (u y _)]
  have ht (x y z : ℕ) : d x z ≤ d x y + d y z := by
    have h := snAdd F (u x-u y) (u y-u z)
    rw [sub_add_sub_cancel] at h
    unfold d
    rw [← ENNReal.toReal_add (df x y) (df y z)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨df x y,df y z⟩) h
  have hm (x y k : ℕ) : d (x+k) (y+k) = d x y := by
    by_cases hk : k = 0
    · simp [hk]
    let m : N := ⟨k,Nat.pos_of_ne_zero hk⟩
    have hu (r : ℕ) : u (r+k) = shift (u r) m := by
      funext n
      apply congrArg c
      apply Subtype.ext
      change n.val + (r+k) = n.val + k + r
      omega
    unfold d
    rw [hu,hu,show shift (u x) m - shift (u y) m = shift (u x-u y) m from rfl,
      jicShift F hf _ (db x y)]
  have hcov (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℕ, ∀ m, ∃ k ≤ K, d m k < δ := by
    obtain ⟨K,hK⟩ := hc.2 δ hδ
    refine ⟨K.val, fun m => ?_⟩
    by_cases hm : m = 0
    · exact ⟨0,Nat.zero_le _, by rw [hm,h0]; exact hδ⟩
    obtain ⟨k,hk,hnear⟩ := hK ⟨m,Nat.pos_of_ne_zero hm⟩
    exact ⟨k.val, hk, ENNReal.toReal_lt_of_lt_ofReal hnear⟩
  obtain ⟨B,hB,h⟩ := jiBohr d h0 hs ht hm hcov ε he
  refine ⟨B,hB,fun n hn => ?_⟩
  have hh := (ENNReal.lt_ofReal_iff_toReal_lt (df n.val 0)).mpr (h n hn)
  rwa [up,u0] at hh

theorem jiIp (D : W N) (hf : fol D) (c v : CF N) (hc : bd c) (hv : bd v)
    (hr : realF c) (hr' : realF v) (hp : nonnegAvg D (fun n => (c n).re) v) :
    ∃ B, subW D B ∧ ∃ z : ℝ, 0 ≤ z ∧ ip B c v z := by
  obtain ⟨M,hM⟩ := hc
  obtain ⟨L,hL⟩ := hv
  let b (n : N) := (c n).re * (v n).re
  have hh (i : ℕ) : |avgR D b i| ≤ M*L := by
    have hi : 0 < ((D i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
    rw [avgR, abs_div, Nat.abs_cast, div_le_iff₀ hi, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    unfold b
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans (hM n))
      ((Complex.abs_re_le_norm _).trans (hL n)) (abs_nonneg _) ((norm_nonneg _).trans (hM 1))
  have hle : IsBoundedUnder (· ≤ ·) atTop (avgR D b) :=
    ⟨M*L, eventually_map.mpr (Eventually.of_forall fun i => (abs_le.mp (hh i)).2)⟩
  have hge : IsBoundedUnder (· ≥ ·) atTop (avgR D b) :=
    ⟨-(M*L), eventually_map.mpr (Eventually.of_forall fun i => (abs_le.mp (hh i)).1)⟩
  obtain ⟨r,ht,htr⟩ := exists_seq_tendsto_limsup hge.isCoboundedUnder_le hle
  obtain ⟨s,hs,hrs⟩ := strictMono_subseq_of_tendsto_atTop htr
  refine ⟨D ∘ (r ∘ s), ⟨r ∘ s, hrs, rfl⟩, limsup (avgR D b) atTop, hp, ?_⟩
  have heq (n : N) : (b n : ℂ) = c n * star (v n) := by
    apply Complex.ext <;> simp [b,Complex.mul_re,Complex.mul_im,hr n,hr' n]
  apply ((Complex.continuous_ofReal.tendsto _).comp (ht.comp hs.tendsto_atTop)).congr
  intro i
  simp only [Function.comp_apply, avgR, avr, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum, heq]

theorem jiSub {F D A : W N} (h : subW F D) (h' : subW D A) : subW F A := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := h'
  exact ⟨r ∘ t,hr.comp ht,rfl⟩

theorem jiSn {F A : W N} (hf : fol F) (ha : subW F A) (f : CF N) : sn A f ≤ sn F f := by
  have h := folSub F A hf ha
  obtain ⟨r,hr,rfl⟩ := ha
  exact prove_claim_58 _ _ hf h ⟨r,hr,Eventually.of_forall fun _ => rfl⟩ f

theorem jiCommon (D A : W N) (hf : fol A) (h : subW D A) (S T : Set (U N))
    (hs : measured D S true) (ht : measured A T false) :
    ∃ p, ess A p ∧ p ∈ S ∧ p ∈ T := by
  let : MeasurableSpace (U N) := borel (U N)
  have : BorelSpace (U N) := ⟨rfl⟩
  obtain ⟨μ,hm,hr,q,hq,hμ⟩ := jiMeasure A hf
  have hp : 0 < μ T := ht.2 μ hm hr ⟨q,hq,hμ⟩
  have he : μ {p | ess A p} = 1 := (measEssential A).2 μ hm hr ⟨q,hq,hμ⟩
  have hs' : μ S = 1 := by
    obtain ⟨r,hmono,rfl⟩ := h
    refine hs.2 μ hm hr ⟨q.map r,?_,?_⟩
    · change Filter.map r q.toFilter ≤ cofinite
      rw [Nat.cofinite_eq_atTop]
      exact hmono.tendsto_atTop.mono_left (by rw [← Nat.cofinite_eq_atTop];exact hq)
    intro f hc
    change Tendsto _ (Filter.map r q.toFilter) _
    rw [tendsto_map'_iff]
    exact hμ _ hc
  have h1 : μ Sᶜ = 0 := by
    rw [measure_compl (show MeasurableSet S from hs.1 rfl) (measure_ne_top _ _),
      measure_univ,hs',tsub_self]
  have h2 : μ {p | ess A p}ᶜ = 0 := by
    rw [measure_compl (show MeasurableSet {p | ess A p} from (measEssential A).1 rfl)
      (measure_ne_top _ _),measure_univ,he,tsub_self]
  have hne : 0 < μ ((T ∩ S) ∩ {p | ess A p}) := by
    rw [measure_inter_conull h2, measure_inter_conull h1]
    exact hp
  obtain ⟨p,⟨hT,hS⟩,hE⟩ := nonempty_of_measure_ne_zero hne.ne'
  exact ⟨p,hE,hS,hT⟩

theorem prove_claim_32 : claim_32 := by
  intro ε he F hf a b c ha hba _ hb hbb hrb hc hbc hpc
  have he' : 0 < ε/3 := by positivity
  obtain ⟨S,D,hS,hD,hret⟩ := jiReturn F hf a ha _ he'
  obtain ⟨T,hT,hcmp⟩ := jiCmp F hf c hc hbc _ he'
  have hst := prove_claim_34 S T hS hT
  have hne := zeroReturn _ hst
  have hbo : bohr (S ∩ T) false := by
    obtain ⟨K,g,m,hk,ht,α,V,hα,hv,heq⟩ := hst
    exact ⟨K,g,m,hk,ht,α,V,hα,⟨hv.1,hv.2.1,by simp,hv.2.2.2⟩,heq⟩
  obtain ⟨G,hg,hg',_⟩ := jfnExtend a hba
  obtain ⟨H,hh,hh',_⟩ := jfnExtend b hbb
  let U₀ := {p : U N | S ∩ T ∈ p}
  have hcl : IsClopen U₀ :=
    ⟨ultrafilter_isClosed_basic _,ultrafilter_isOpen_basic _⟩
  let I := U₀.indicator (fun _ => (1:ℝ))
  let Φ (p : U N) := (G p,H p,I p)
  have hΦ : Continuous Φ := (continuous_pi hg').prodMk ((continuous_pi hh').prodMk
    (hcl.continuous_indicator (continuous_const (y:=(1:ℝ)))))
  have hd := folSub F D hf hD
  obtain ⟨A,hA,hs⟩ := jiStable Φ hΦ D hd
  have hfa := jiSub hD hA
  have hfol := folSub D A hd hA
  have hanti : anti A b := by
    refine ⟨(jiSn hf hfa b).trans_lt hb.1,?_⟩
    obtain ⟨r,hmono,rfl⟩ := hfa
    exact fun θ hθ ht => (hb.2 θ hθ ht).comp hmono.tendsto_atTop
  obtain ⟨L,hL⟩ := hbc
  have hbc' : bd c := ⟨L,hL⟩
  have hcorr := prove_claim_39 A hfol b hrb hbb hanti (S ∩ T) hne hbo (fun n => (c n).re)
    ⟨L,fun n => (Complex.abs_re_le_norm _).trans (hL n)⟩
  obtain ⟨p,hp,hp',hpst,v,hv,hpos⟩ := jiCommon D A hfol hA _ _ hret hcorr
  obtain ⟨u,hu,hu'⟩ := hp' (mem_of_superset hpst Set.inter_subset_left)
  have heq : G p = u := funext fun x => tendsto_nhds_unique (hg p x) (hu x)
  have heq' : H p = v := funext fun x => tendsto_nhds_unique (hh p x) (hv x)
  have hrv : realF v := by
    intro x
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hv x))
      (tendsto_const_nhds.congr (fun n => (hrb (x+n)).symm))
  have hbv : bd v := by
    obtain ⟨M,hM⟩ := hbb
    exact ⟨M,fun x => le_of_tendsto (hv x).norm (Eventually.of_forall fun n => hM _)⟩
  obtain ⟨B,hB,z,hz,hi⟩ := jiIp A hfol c v hbc' hbv hpc.1 hrv hpos
  obtain ⟨q,hq,hq'⟩ := hs p hp B hB
  have hqg : G q = u := (congrArg Prod.fst hq').trans heq
  have hqh : H q = v := (congrArg (fun y => y.2.1) hq').trans heq'
  have hqI : I q = I p := congrArg (fun y => y.2.2) hq'
  have hqs : S ∩ T ∈ q := by
    change q ∈ U₀
    by_contra hn
    have hm : p ∈ U₀ := hpst
    simp [I,hm,hn] at hqI
  have hfb := jiSub hfa hB
  refine ⟨B,q,u,v,hfb,hq,?_,hqg ▸ hg q,(jiSn hd (jiSub hA hB) _).trans_lt hu',
    hqh ▸ hh q,z,hz,hi⟩
  apply mem_of_superset hqs
  intro n hn
  exact (jiSn hf hfb _).trans_lt (hcmp n hn.2)

end Sub.S11020
