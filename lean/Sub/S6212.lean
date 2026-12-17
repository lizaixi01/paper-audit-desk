import Mathlib
import Audit.A3036

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6212

universe u

open Matrix Finset

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx]

private lemma card_filter_eigenvalues_eq_finrank {V : Type u} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (μ : ℝ) :
    (Finset.univ.filter fun i => hM.eigenvalues i = μ).card =
      Module.finrank ℝ (LinearMap.ker (M.mulVecLin - μ • LinearMap.id)) := by
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := M.mulVecLin - μ • LinearMap.id
  let eLp : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := WithLp.linearEquiv 2 ℝ (V → ℝ)
  let B : Module.Basis V ℝ (V → ℝ) := hM.eigenvectorBasis.toBasis.map eLp
  have hB_eig : ∀ i : V, M *ᵥ B i = hM.eigenvalues i • B i := by
    intro i
    exact hM.mulVec_eigenvectorBasis i
  have hB_app : ∀ i : V, L (B i) = (hM.eigenvalues i - μ) • B i := by
    intro i
    simp only [L, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hB_eig i, sub_smul]
  have hmem : ∀ v : V → ℝ,
      v ∈ LinearMap.ker L ↔
        ∀ i : V, hM.eigenvalues i ≠ μ → B.repr v i = 0 := by
    intro v
    rw [LinearMap.mem_ker]
    have hv : v = ∑ i : V, B.repr v i • B i := (B.sum_repr v).symm
    have hact : L v = ∑ i : V, ((hM.eigenvalues i - μ) * B.repr v i) • B i := by
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hB_app i, smul_smul, mul_comm]
    rw [hact]
    constructor
    · intro h0 i hi
      have hcoord : B.repr (∑ j : V, ((hM.eigenvalues j - μ) * B.repr v j) • B j) i = 0 := by
        rw [h0, map_zero, Finsupp.zero_apply]
      rw [map_sum, finsupp_finset_sum_apply] at hcoord
      simp only [map_smul, B.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
      rcases mul_eq_zero.mp hcoord with hsub | hzero
      · exact absurd (sub_eq_zero.mp hsub) hi
      · exact hzero
    · intro hcoeff
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : hM.eigenvalues i = μ
      · simp [hi]
      · simp [hcoeff i hi]
  let S := {i : V // hM.eigenvalues i = μ}
  let φ : LinearMap.ker L ≃ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v i => B.repr v.1 i.1
      map_add' := fun v w => by ext i; simp
      map_smul' := fun c v => by ext i; simp
      invFun := fun c =>
        ⟨∑ i : S, c i • B i.1, by
          rw [hmem]
          intro j hj
          rw [map_sum, finsupp_finset_sum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_smul, B.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
          have hne : i.1 ≠ j := fun hEq => hj (hEq ▸ i.2)
          simp [hne]⟩
      left_inv := fun v => by
        apply Subtype.ext
        change ∑ i : S, B.repr v.1 i.1 • B i.1 = v.1
        have h1 : ∀ i : V, hM.eigenvalues i ≠ μ → B.repr v.1 i = 0 := (hmem v.1).mp v.2
        have hsum1 : ∑ i : S, B.repr v.1 i.1 • B i.1 =
            ∑ i ∈ Finset.univ.filter (fun i : V => hM.eigenvalues i = μ), B.repr v.1 i • B i :=
          Finset.sum_bij (fun (i : S) _ => i.1)
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hsum2 :
            ∑ i ∈ Finset.univ.filter (fun i : V => hM.eigenvalues i = μ), B.repr v.1 i • B i =
              ∑ i : V, B.repr v.1 i • B i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : hM.eigenvalues i = μ
          · simp [hi]
          · simp [hi, h1 i hi]
        rw [hsum1, hsum2, B.sum_repr]
      right_inv := fun c => by
        ext ⟨j, hj⟩
        change B.repr (∑ i : S, c i • B i.1) j = c ⟨j, hj⟩
        rw [map_sum, finsupp_finset_sum_apply]
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp [B.repr_self]
        · intro i _ hne
          rw [map_smul, B.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
          have hne' : i.1 ≠ j := fun hEq => hne (Subtype.ext hEq)
          simp [hne']
        · intro hmem'
          exact absurd (Finset.mem_univ _) hmem' }
  change (Finset.univ.filter fun i => hM.eigenvalues i = μ).card = Module.finrank ℝ (LinearMap.ker L)
  rw [φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

private lemma specMult_eq_finrank {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (μ : ℝ) :
    Audit.A3036.specMult H μ =
      Module.finrank ℝ (LinearMap.ker ((Audit.A3036.normLap H).mulVecLin - μ • LinearMap.id)) :=
  card_filter_eigenvalues_eq_finrank (Audit.A3036.normLap_hermitian H) μ

private lemma count_specMS {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (μ : ℝ) :
    (Audit.A3036.specMS H).count μ = Audit.A3036.specMult H μ := by
  unfold Audit.A3036.specMS Audit.A3036.specMult
  rw [Multiset.count_map]
  have hfn : (fun a : V => μ = Audit.A3036.specEig H a) =
      (fun i : V => Audit.A3036.specEig H i = μ) := funext fun _ => propext eq_comm
  simp only [hfn]
  rfl

private lemma degree_pos_of_connected_nontrivial {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (hnt : Nontrivial V) (u : V) :
    0 < H.degree u := by
  rcases exists_ne u with ⟨w, hwu⟩
  obtain ⟨p⟩ := hconn u w
  cases p with
  | nil => exact absurd rfl hwu
  | @cons _ v _ hadj _ =>
    rw [← H.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr hadj⟩

private lemma two_sub_normLap_quad {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : ∀ u : V, 0 < H.degree u) (x : V → ℝ) :
    2 * (2 * dotProduct x x - dotProduct x (Audit.A3036.normLap H *ᵥ x)) =
      ∑ u : V, ∑ v ∈ H.neighborFinset u,
        (x u / Real.sqrt (H.degree u : ℝ) + x v / Real.sqrt (H.degree v : ℝ)) ^ 2 := by
  let y : V → ℝ := fun u => x u / Real.sqrt (H.degree u : ℝ)
  have hsq : ∀ u : V, x u ^ 2 = (H.degree u : ℝ) * y u ^ 2 := by
    intro u
    have hd : (0 : ℝ) < (H.degree u : ℝ) := Nat.cast_pos.mpr (hdeg u)
    have hs : Real.sqrt (H.degree u : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
    dsimp only [y]
    rw [div_pow, Real.sq_sqrt (le_of_lt hd)]
    field_simp
  have hxy : ∀ u v : V, H.Adj u v →
      x u * (Real.sqrt ((H.degree u * H.degree v : ℕ) : ℝ))⁻¹ * x v = y u * y v := by
    intro u v _
    have hdu : (0 : ℝ) ≤ (H.degree u : ℝ) := Nat.cast_nonneg _
    have hdv : (0 : ℝ) ≤ (H.degree v : ℝ) := Nat.cast_nonneg _
    dsimp only [y]
    rw [Nat.cast_mul, Real.sqrt_mul hdu]
    ring
  have hdot : dotProduct x (Audit.A3036.normLap H *ᵥ x) =
      dotProduct x x - ∑ u : V, ∑ v ∈ H.neighborFinset u, y u * y v := by
    simp only [dotProduct, Matrix.mulVec, Audit.A3036.normLap_apply]
    have h1 : ∀ u : V,
        x u * (∑ v : V,
          ((if u = v then (1 : ℝ) else 0) -
            if H.Adj u v then (Real.sqrt ((H.degree u * H.degree v : ℕ) : ℝ))⁻¹ else 0) * x v) =
        x u * x u - ∑ v ∈ H.neighborFinset u, y u * y v := by
      intro u
      have hsub :
          ∑ v : V,
            ((if u = v then (1 : ℝ) else 0) -
              if H.Adj u v then (Real.sqrt ((H.degree u * H.degree v : ℕ) : ℝ))⁻¹ else 0) * x v =
          x u - ∑ v ∈ H.neighborFinset u,
            (Real.sqrt ((H.degree u * H.degree v : ℕ) : ℝ))⁻¹ * x v := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v
        simp [SimpleGraph.mem_neighborFinset]
      rw [hsub, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp hv
      have := hxy u v hadj
      linarith
    simp_rw [h1, Finset.sum_sub_distrib]
  have hsum_sq : ∑ u : V, ∑ v ∈ H.neighborFinset u, y u ^ 2 = dotProduct x x := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have := hsq u
    linarith
  have hsum_sq' : ∑ u : V, ∑ v ∈ H.neighborFinset u, y v ^ 2 = dotProduct x x := by
    have hcomm :
        ∑ u : V, ∑ v ∈ H.neighborFinset u, y v ^ 2 =
          ∑ u : V, ∑ v ∈ H.neighborFinset u, y u ^ 2 := by
      have hfilt : ∀ g : V → V → ℝ,
          ∑ u : V, ∑ v ∈ H.neighborFinset u, g u v =
            ∑ u : V, ∑ v : V, if H.Adj u v then g u v else 0 := by
        intro g
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v
        simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, hfilt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp [H.adj_comm]
    rw [hcomm, hsum_sq]
  have hexp :
      ∑ u : V, ∑ v ∈ H.neighborFinset u, (y u + y v) ^ 2 =
        (∑ u : V, ∑ v ∈ H.neighborFinset u, y u ^ 2) +
        (∑ u : V, ∑ v ∈ H.neighborFinset u, y v ^ 2) +
        2 * (∑ u : V, ∑ v ∈ H.neighborFinset u, y u * y v) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hdot, hexp, hsum_sq, hsum_sq']
  ring

private lemma specEig_le_two {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : ∀ u : V, 0 < H.degree u) (i : V) :
    Audit.A3036.specEig H i ≤ 2 := by
  let hH := Audit.A3036.normLap_hermitian H
  let x : V → ℝ := (hH.eigenvectorBasis i).ofLp
  have heig : Audit.A3036.normLap H *ᵥ x = Audit.A3036.specEig H i • x :=
    hH.mulVec_eigenvectorBasis i
  have hnorm : dotProduct x x = 1 := by
    have h1 : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖hH.eigenvectorBasis i‖ ^ 2 = ∑ u : V, ‖x u‖ ^ 2 := by
      simpa [x] using EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i)
    rw [h1, one_pow] at h2
    simp only [Real.norm_eq_abs, sq] at h2
    simpa [dotProduct] using h2.symm
  have hquad := two_sub_normLap_quad H hdeg x
  have hnonneg : 0 ≤ ∑ u : V, ∑ v ∈ H.neighborFinset u,
      (x u / Real.sqrt (H.degree u : ℝ) + x v / Real.sqrt (H.degree v : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  rw [heig, dotProduct_smul, smul_eq_mul, hnorm] at hquad
  linarith

private lemma mem_ker_two_iff {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : ∀ u : V, 0 < H.degree u) (x : V → ℝ) :
    x ∈ LinearMap.ker ((Audit.A3036.normLap H).mulVecLin - (2 : ℝ) • LinearMap.id) ↔
      ∀ u v : V, H.Adj u v →
        x u / Real.sqrt (H.degree u : ℝ) + x v / Real.sqrt (H.degree v : ℝ) = 0 := by
  let y : V → ℝ := fun u => x u / Real.sqrt (H.degree u : ℝ)
  constructor
  · intro hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hx
    have hquad := two_sub_normLap_quad H hdeg x
    rw [hx, dotProduct_smul, smul_eq_mul] at hquad
    have hsum0 :
        ∑ u : V, ∑ v ∈ H.neighborFinset u, (y u + y v) ^ 2 = 0 := by
      dsimp only [y]
      linarith
    intro u v hadj
    have hu0 : ∑ w ∈ H.neighborFinset u, (y u + y w) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _)).mp hsum0 u (Finset.mem_univ u)
    have hv0 : (y u + y v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hu0 v
        ((H.mem_neighborFinset u v).mpr hadj)
    exact sq_eq_zero_iff.mp hv0
  · intro hadd
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    ext u
    simp only [Matrix.mulVec, dotProduct, Audit.A3036.normLap_apply, Pi.smul_apply, smul_eq_mul]
    have hdu : (0 : ℝ) < (H.degree u : ℝ) := Nat.cast_pos.mpr (hdeg u)
    have hsu : Real.sqrt (H.degree u : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdu)
    have hsub :
        ∑ v : V,
          ((if u = v then (1 : ℝ) else 0) -
            if H.Adj u v then (Real.sqrt ((H.degree u * H.degree v : ℕ) : ℝ))⁻¹ else 0) * x v =
        x u - ∑ v ∈ H.neighborFinset u,
          (Real.sqrt ((H.degree u * H.degree v : ℕ) : ℝ))⁻¹ * x v := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    rw [hsub]
    have hterm :
        ∑ v ∈ H.neighborFinset u,
          (Real.sqrt ((H.degree u * H.degree v : ℕ) : ℝ))⁻¹ * x v =
        ∑ _v ∈ H.neighborFinset u, -(x u / (H.degree u : ℝ)) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp hv
      have hdv : (0 : ℝ) < (H.degree v : ℝ) := Nat.cast_pos.mpr (hdeg v)
      have hsv : Real.sqrt (H.degree v : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdv)
      have hy : x v / Real.sqrt (H.degree v : ℝ) = -(x u / Real.sqrt (H.degree u : ℝ)) := by
        linarith [hadd u v hadj]
      rw [Nat.cast_mul, Real.sqrt_mul (le_of_lt hdu), mul_inv, mul_assoc]
      have hxv : (Real.sqrt (H.degree v : ℝ))⁻¹ * x v = -(x u / Real.sqrt (H.degree u : ℝ)) := by
        rw [← div_eq_inv_mul, hy]
      rw [hxv, show (Real.sqrt (H.degree u : ℝ))⁻¹ * -(x u / Real.sqrt (H.degree u : ℝ)) =
          -(x u / (Real.sqrt (H.degree u : ℝ) ^ 2)) by ring, Real.sq_sqrt (le_of_lt hdu)]
    rw [hterm, Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hdu0 : (H.degree u : ℝ) ≠ 0 := ne_of_gt hdu
    field_simp
    ring

private lemma oneStep_connected {V : Type u} (H : SimpleGraph V) (hconn : H.Connected) :
    (Audit.A3036.oneStep H).Connected := by
  let E := {e : Sym2 V // e ∈ H.edgeSet}
  have hneV : Nonempty V := hconn.nonempty
  have : Nonempty (V ⊕ E) := ⟨Sum.inl hneV.some⟩
  have hinl : ∀ a b : V, (Audit.A3036.oneStep H).Reachable (Sum.inl a) (Sum.inl b) := by
    intro a b
    obtain ⟨p⟩ := hconn a b
    let emb : H →g Audit.A3036.oneStep H :=
      ⟨Sum.inl, fun {x y} hxy => hxy⟩
    exact ⟨p.map emb⟩
  have hinr : ∀ e : E, ∃ a : V, (Audit.A3036.oneStep H).Adj (Sum.inr e) (Sum.inl a) := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      exact ⟨a, by simp [Audit.A3036.oneStep, Audit.A3036.oneStepAdj]⟩
  refine SimpleGraph.Connected.mk ?_
  intro x y
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hinl a b
    | inr e =>
      rcases hinr e with ⟨b, hb⟩
      exact (hinl a b).trans (SimpleGraph.Adj.reachable hb.symm)
  | inr e1 =>
    rcases hinr e1 with ⟨a, ha⟩
    cases y with
    | inl b => exact (SimpleGraph.Adj.reachable ha).trans (hinl a b)
    | inr e2 =>
      rcases hinr e2 with ⟨b, hb⟩
      exact (SimpleGraph.Adj.reachable ha).trans ((hinl a b).trans (SimpleGraph.Adj.reachable hb.symm))

private lemma oneStep_nontrivial {V : Type u} (H : SimpleGraph V) (hnt : Nontrivial V) :
    Nontrivial (V ⊕ {e : Sym2 V // e ∈ H.edgeSet}) := by
  rcases hnt with ⟨a, b, hab⟩
  exact ⟨Sum.inl a, Sum.inl b, fun h => hab (Sum.inl.inj h)⟩

private lemma oneStep_specMult_two_eq_zero {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableEq (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableRel (Audit.A3036.oneStep H).Adj]
    (hconn : H.Connected) (hnt : Nontrivial V) :
    Audit.A3036.specMult (Audit.A3036.oneStep H) 2 = 0 := by
  let H' := Audit.A3036.oneStep H
  have hconn' : H'.Connected := oneStep_connected H hconn
  have hnt' : Nontrivial (V ⊕ {e : Sym2 V // e ∈ H.edgeSet}) := oneStep_nontrivial H hnt
  have hdeg' : ∀ w, 0 < H'.degree w := degree_pos_of_connected_nontrivial H' hconn' hnt'
  rw [specMult_eq_finrank]
  have hbot : LinearMap.ker ((Audit.A3036.normLap H').mulVecLin - (2 : ℝ) • LinearMap.id) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hadd := (mem_ker_two_iff H' hdeg' x).mp hx
    let y : (V ⊕ {e : Sym2 V // e ∈ H.edgeSet}) → ℝ :=
      fun w => x w / Real.sqrt (H'.degree w : ℝ)
    obtain ⟨a0, b0, hab0⟩ := id hnt
    have ha0_deg : 0 < H.degree a0 := degree_pos_of_connected_nontrivial H hconn hnt a0
    rw [← H.card_neighborFinset_eq_degree] at ha0_deg
    rcases Finset.card_pos.mp ha0_deg with ⟨v0, hv0⟩
    have hadj0 : H.Adj a0 v0 := (H.mem_neighborFinset a0 v0).mp hv0
    let e0 : {e : Sym2 V // e ∈ H.edgeSet} := ⟨s(a0, v0), H.mem_edgeSet.mpr hadj0⟩
    have h1 : y (Sum.inl a0) + y (Sum.inl v0) = 0 := hadd (Sum.inl a0) (Sum.inl v0) hadj0
    have h2 : y (Sum.inl a0) + y (Sum.inr e0) = 0 :=
      hadd (Sum.inl a0) (Sum.inr e0) (by simp [H', Audit.A3036.oneStep, Audit.A3036.oneStepAdj, e0])
    have h3 : y (Sum.inl v0) + y (Sum.inr e0) = 0 :=
      hadd (Sum.inl v0) (Sum.inr e0) (by simp [H', Audit.A3036.oneStep, Audit.A3036.oneStepAdj, e0])
    have hy0 : y (Sum.inl a0) = 0 := by linarith
    have hy_all : ∀ w, y w = 0 := by
      intro w
      obtain ⟨p⟩ := hconn' (Sum.inl a0) w
      have hwalk : ∀ {p0 p1 : V ⊕ {e : Sym2 V // e ∈ H.edgeSet}} (_ : H'.Walk p0 p1),
          y p0 = 0 → y p1 = 0 := by
        intro p0 p1 q
        induction q with
        | nil => intro h; exact h
        | @cons a b c hab _ ih =>
          intro ha
          have hb : y b = 0 := by linarith [hadd a b hab]
          exact ih hb
      exact hwalk p hy0
    ext w
    have hsq : Real.sqrt (H'.degree w : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg' w)))
    have := hy_all w
    dsimp only [y] at this
    exact (div_eq_zero_iff.mp this).resolve_right hsq
  rw [hbot, finrank_bot]

private noncomputable def incEdges {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype {e : Sym2 V // e ∈ H.edgeSet}] (u : V) : Finset {e : Sym2 V // e ∈ H.edgeSet} :=
  Finset.univ.filter fun e => u ∈ e.1

private noncomputable def incEdgeEquiv {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    {v : V // v ∈ H.neighborFinset u} ≃ {e : {e : Sym2 V // e ∈ H.edgeSet} // u ∈ e.1} where
  toFun v := ⟨⟨s(u, v.1), H.mem_edgeSet.mpr ((H.mem_neighborFinset u v.1).mp v.2)⟩, by simp⟩
  invFun e :=
    ⟨Classical.choose (Sym2.mem_iff_exists.mp e.2), by
      have hEq : e.1.1 = s(u, Classical.choose (Sym2.mem_iff_exists.mp e.2)) :=
        Classical.choose_spec (Sym2.mem_iff_exists.mp e.2)
      have he : s(u, Classical.choose (Sym2.mem_iff_exists.mp e.2)) ∈ H.edgeSet := hEq ▸ e.1.2
      exact (H.mem_neighborFinset u _).mpr (H.mem_edgeSet.mp he)⟩
  left_inv v := by
    apply Subtype.ext
    have hspec : s(u, v.1) = s(u, Classical.choose (Sym2.mem_iff_exists.mp
        (show u ∈ s(u, v.1) by simp))) :=
      Classical.choose_spec (Sym2.mem_iff_exists.mp (show u ∈ s(u, v.1) by simp))
    have hne : u ≠ v.1 := H.ne_of_adj ((H.mem_neighborFinset u v.1).mp v.2)
    rcases Sym2.eq_iff.mp hspec with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · exact hEq.symm
    · exact absurd hEq.symm hne
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    exact (Classical.choose_spec (Sym2.mem_iff_exists.mp e.2)).symm

private lemma sum_incEdges_eq_sum_neighbors {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype {e : Sym2 V // e ∈ H.edgeSet}] (u : V)
    (g : {e : Sym2 V // e ∈ H.edgeSet} → ℝ) :
    ∑ e ∈ incEdges H u, g e =
      ∑ v ∈ H.neighborFinset u,
        if hv : H.Adj u v then g ⟨s(u, v), H.mem_edgeSet.mpr hv⟩ else 0 := by
  have hL : ∑ e ∈ incEdges H u, g e =
      ∑ e : {e : {e : Sym2 V // e ∈ H.edgeSet} // u ∈ e.1}, g e.1 := by
    unfold incEdges
    exact Finset.sum_subtype (Finset.univ.filter fun e : {e : Sym2 V // e ∈ H.edgeSet} => u ∈ e.1)
      (fun e => by simp) g
  have hR : (∑ v ∈ H.neighborFinset u,
        if hv : H.Adj u v then g ⟨s(u, v), H.mem_edgeSet.mpr hv⟩ else 0) =
      ∑ v : {v : V // v ∈ H.neighborFinset u},
        g ⟨s(u, v.1), H.mem_edgeSet.mpr ((H.mem_neighborFinset u v.1).mp v.2)⟩ := by
    rw [← Finset.sum_coe_sort (H.neighborFinset u)
      (fun v => if hv : H.Adj u v then g ⟨s(u, v), H.mem_edgeSet.mpr hv⟩ else 0)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv : H.Adj u v.1 := (H.mem_neighborFinset u v.1).mp v.2
    simp [hv]
  rw [hL, hR]
  exact (Equiv.sum_comp (incEdgeEquiv H u) (fun e => g e.1)).symm

private lemma card_incEdges {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype {e : Sym2 V // e ∈ H.edgeSet}] (u : V) :
    (incEdges H u).card = H.degree u := by
  have h1 : (incEdges H u).card = Fintype.card {e : {e : Sym2 V // e ∈ H.edgeSet} // u ∈ e.1} := by
    unfold incEdges
    exact (Fintype.card_subtype (fun e : {e : Sym2 V // e ∈ H.edgeSet} => u ∈ e.1)).symm
  have h2 : Fintype.card {v : V // v ∈ H.neighborFinset u} = H.degree u := by
    rw [Fintype.card_coe, H.card_neighborFinset_eq_degree]
  rw [h1, ← Fintype.card_congr (incEdgeEquiv H u), h2]

private lemma oneStep_degree_inl {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableEq (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableRel (Audit.A3036.oneStep H).Adj]
    (u : V) :
    (Audit.A3036.oneStep H).degree (Sum.inl u) = 2 * H.degree u := by
  classical
  let E := {e : Sym2 V // e ∈ H.edgeSet}
  rw [← (Audit.A3036.oneStep H).card_neighborFinset_eq_degree]
  have hset : (Audit.A3036.oneStep H).neighborFinset (Sum.inl u) =
      (H.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (incEdges H u).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl v =>
      simp [Audit.A3036.oneStep, Audit.A3036.oneStepAdj, SimpleGraph.mem_neighborFinset]
    | inr e =>
      simp [Audit.A3036.oneStep, Audit.A3036.oneStepAdj, incEdges]
  have hdisj : Disjoint
      ((H.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((incEdges H u).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, h⟩
    cases h
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    H.card_neighborFinset_eq_degree, card_incEdges H u, two_mul]

private lemma oneStep_degree_inr {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableEq (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableRel (Audit.A3036.oneStep H).Adj]
    (e : {e : Sym2 V // e ∈ H.edgeSet}) :
    (Audit.A3036.oneStep H).degree (Sum.inr e) = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : H.Adj a b := H.mem_edgeSet.mp he
    have hab : a ≠ b := H.ne_of_adj hadj
    rw [← (Audit.A3036.oneStep H).card_neighborFinset_eq_degree]
    have hset : (Audit.A3036.oneStep H).neighborFinset (Sum.inr ⟨s(a, b), he⟩) =
        {Sum.inl a, Sum.inl b} := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      cases x with
      | inl v =>
        simp [Audit.A3036.oneStep, Audit.A3036.oneStepAdj]
      | inr e' =>
        simp [Audit.A3036.oneStep, Audit.A3036.oneStepAdj]
    rw [hset, Finset.card_pair (fun h => hab (Sum.inl.inj h))]

private lemma sum_degrees_eq_two_mul_edgeCardVal {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ v : V, H.degree v = 2 * Audit.A3036.edgeCardVal H := by
  classical
  have h1 := H.sum_degrees_eq_twice_card_edges
  have h2 : H.edgeFinset.card = Audit.A3036.edgeCardVal H := by
    unfold Audit.A3036.edgeCardVal
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    rfl
  rw [h1, h2]

private lemma oneStep_edgeCardVal {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableEq (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableRel (Audit.A3036.oneStep H).Adj] :
    Audit.A3036.edgeCardVal (Audit.A3036.oneStep H) = 3 * Audit.A3036.edgeCardVal H := by
  classical
  let E := {e : Sym2 V // e ∈ H.edgeSet}
  have h2E' : 2 * Audit.A3036.edgeCardVal (Audit.A3036.oneStep H) =
      ∑ x : V ⊕ E, (Audit.A3036.oneStep H).degree x :=
    (sum_degrees_eq_two_mul_edgeCardVal (Audit.A3036.oneStep H)).symm
  have hsum : ∑ x : V ⊕ E, (Audit.A3036.oneStep H).degree x =
      (∑ u : V, (Audit.A3036.oneStep H).degree (Sum.inl u)) +
      (∑ e : E, (Audit.A3036.oneStep H).degree (Sum.inr e)) := by
    convert Fintype.sum_sum_type (fun x : V ⊕ E => (Audit.A3036.oneStep H).degree x)
  rw [hsum] at h2E'
  have hL : ∑ u : V, (Audit.A3036.oneStep H).degree (Sum.inl u) =
      4 * Audit.A3036.edgeCardVal H := by
    simp_rw [oneStep_degree_inl H, ← Finset.mul_sum, sum_degrees_eq_two_mul_edgeCardVal H]
    ring
  have hR : ∑ e : E, (Audit.A3036.oneStep H).degree (Sum.inr e) =
      2 * Audit.A3036.edgeCardVal H := by
    simp_rw [oneStep_degree_inr H, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [mul_comm, ← Nat.card_eq_fintype_card]
    rfl
  omega

private noncomputable def edgeSum {V : Type u} (f : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun a b => f a + f b, fun a b => add_comm (f a) (f b)⟩ e

private lemma edgeSum_mk {V : Type u} (f : V → ℝ) (a b : V) :
    edgeSum f s(a, b) = f a + f b := rfl

private lemma edgeSum_add {V : Type u} (f₁ f₂ : V → ℝ) (e : Sym2 V) :
    edgeSum (f₁ + f₂) e = edgeSum f₁ e + edgeSum f₂ e := by
  induction e using Sym2.ind with
  | _ a b => simp only [edgeSum_mk, Pi.add_apply]; ring

private lemma edgeSum_smul {V : Type u} (c : ℝ) (f : V → ℝ) (e : Sym2 V) :
    edgeSum (c • f) e = c * edgeSum f e := by
  induction e using Sym2.ind with
  | _ a b => simp only [edgeSum_mk, Pi.smul_apply, smul_eq_mul]; ring

private noncomputable def scaleVec {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (f : V → ℝ) (g : {e : Sym2 V // e ∈ H.edgeSet} → ℝ) :
    (V ⊕ {e : Sym2 V // e ∈ H.edgeSet}) → ℝ
  | Sum.inl u => Real.sqrt ((2 * H.degree u : ℕ) : ℝ) * f u
  | Sum.inr e => Real.sqrt (2 : ℝ) * g e

private lemma scaleVec_add {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (f₁ f₂ : V → ℝ) (g₁ g₂ : {e : Sym2 V // e ∈ H.edgeSet} → ℝ) :
    scaleVec H (f₁ + f₂) (g₁ + g₂) = scaleVec H f₁ g₁ + scaleVec H f₂ g₂ := by
  ext x
  cases x with
  | inl u => simp [scaleVec, mul_add]
  | inr e => simp [scaleVec, mul_add]

private lemma scaleVec_smul {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : ℝ) (f : V → ℝ) (g : {e : Sym2 V // e ∈ H.edgeSet} → ℝ) :
    scaleVec H (c • f) (c • g) = c • scaleVec H f g := by
  ext x
  cases x with
  | inl u => simp [scaleVec]; ring
  | inr e => simp [scaleVec]; ring

private lemma normLap_oneStep_scaleVec_inr {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableEq (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableRel (Audit.A3036.oneStep H).Adj]
    (hdeg : ∀ u : V, 0 < H.degree u)
    (f : V → ℝ) (g : {e : Sym2 V // e ∈ H.edgeSet} → ℝ)
    (e : {e : Sym2 V // e ∈ H.edgeSet}) :
    (Audit.A3036.normLap (Audit.A3036.oneStep H) *ᵥ scaleVec H f g) (Sum.inr e) =
      Real.sqrt 2 * (g e - edgeSum f e.1 / 2) := by
  classical
  let H' := Audit.A3036.oneStep H
  have hsub :
      (Audit.A3036.normLap H' *ᵥ scaleVec H f g) (Sum.inr e) =
        scaleVec H f g (Sum.inr e) -
        ∑ x ∈ H'.neighborFinset (Sum.inr e),
          (Real.sqrt ((H'.degree (Sum.inr e) * H'.degree x : ℕ) : ℝ))⁻¹ * scaleVec H f g x := by
    simp only [Matrix.mulVec, dotProduct, Audit.A3036.normLap_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  rw [hsub]
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : H.Adj a b := H.mem_edgeSet.mp he
    have hab : a ≠ b := H.ne_of_adj hadj
    have hnbr : H'.neighborFinset (Sum.inr ⟨s(a, b), he⟩) = {Sum.inl a, Sum.inl b} := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      cases x with
      | inl v => simp [H', Audit.A3036.oneStep, Audit.A3036.oneStepAdj]
      | inr e' => simp [H', Audit.A3036.oneStep, Audit.A3036.oneStepAdj]
    rw [hnbr, Finset.sum_pair (fun h => hab (Sum.inl.inj h))]
    have hterm : ∀ v : V,
        (Real.sqrt ((H'.degree (Sum.inr ⟨s(a, b), he⟩) * H'.degree (Sum.inl v) : ℕ) : ℝ))⁻¹ *
          scaleVec H f g (Sum.inl v) =
        Real.sqrt 2 * (f v / 2) := by
      intro v
      rw [oneStep_degree_inr H, oneStep_degree_inl H]
      dsimp only [scaleVec]
      have hdv : (0 : ℝ) < (H.degree v : ℝ) := Nat.cast_pos.mpr (hdeg v)
      have hsv : Real.sqrt (H.degree v : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdv)
      have h2 : Real.sqrt ((2 * (2 * H.degree v) : ℕ) : ℝ) = 2 * Real.sqrt (H.degree v : ℝ) := by
        rw [show ((2 * (2 * H.degree v) : ℕ) : ℝ) = (2 ^ 2 : ℝ) * (H.degree v : ℝ) by push_cast; ring]
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have h2v : Real.sqrt ((2 * H.degree v : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (H.degree v : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
      rw [h2, h2v]
      field_simp
    rw [hterm a, hterm b]
    dsimp only [scaleVec]
    rw [edgeSum_mk]
    ring

private lemma normLap_oneStep_scaleVec_inl {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableEq (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableRel (Audit.A3036.oneStep H).Adj]
    (hdeg : ∀ u : V, 0 < H.degree u)
    (f : V → ℝ) (g : {e : Sym2 V // e ∈ H.edgeSet} → ℝ)
    (u : V) :
    (Audit.A3036.normLap (Audit.A3036.oneStep H) *ᵥ scaleVec H f g) (Sum.inl u) =
      Real.sqrt ((2 * H.degree u : ℕ) : ℝ) *
        (f u - ((∑ v ∈ H.neighborFinset u, f v) +
          ∑ e ∈ @incEdges V _ _ H _ (Fintype.ofFinite _) u, g e) / (2 * (H.degree u : ℝ))) := by
  classical
  let H' := Audit.A3036.oneStep H
  let E := {e : Sym2 V // e ∈ H.edgeSet}
  have hsub :
      (Audit.A3036.normLap H' *ᵥ scaleVec H f g) (Sum.inl u) =
        scaleVec H f g (Sum.inl u) -
        ∑ x ∈ H'.neighborFinset (Sum.inl u),
          (Real.sqrt ((H'.degree (Sum.inl u) * H'.degree x : ℕ) : ℝ))⁻¹ * scaleVec H f g x := by
    simp only [Matrix.mulVec, dotProduct, Audit.A3036.normLap_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  rw [hsub]
  have hdu : (0 : ℝ) < (H.degree u : ℝ) := Nat.cast_pos.mpr (hdeg u)
  have hsu : Real.sqrt (H.degree u : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdu)
  have h2u : Real.sqrt ((2 * H.degree u : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (H.degree u : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
  have hset : H'.neighborFinset (Sum.inl u) =
      (H.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (@incEdges V _ _ H _ (Fintype.ofFinite _) u).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl v => simp [H', Audit.A3036.oneStep, Audit.A3036.oneStepAdj, SimpleGraph.mem_neighborFinset]
    | inr e => simp [H', Audit.A3036.oneStep, Audit.A3036.oneStepAdj, incEdges]
  have hdisj : Disjoint
      ((H.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((@incEdges V _ _ H _ (Fintype.ofFinite _) u).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, h⟩
    cases h
  rw [hset, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hV : ∀ v ∈ H.neighborFinset u,
      (Real.sqrt ((H'.degree (Sum.inl u) * H'.degree (Sum.inl v) : ℕ) : ℝ))⁻¹ *
        scaleVec H f g (Sum.inl v) =
      Real.sqrt ((2 * H.degree u : ℕ) : ℝ) * (f v / (2 * (H.degree u : ℝ))) := by
    intro v _
    rw [oneStep_degree_inl H u, oneStep_degree_inl H v]
    dsimp only [scaleVec]
    have hdv : (0 : ℝ) < (H.degree v : ℝ) := Nat.cast_pos.mpr (hdeg v)
    have hsv : Real.sqrt (H.degree v : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdv)
    have hprod : Real.sqrt (((2 * H.degree u) * (2 * H.degree v) : ℕ) : ℝ) =
        2 * Real.sqrt (H.degree u : ℝ) * Real.sqrt (H.degree v : ℝ) := by
      rw [show (((2 * H.degree u) * (2 * H.degree v) : ℕ) : ℝ) =
          (2 ^ 2 : ℝ) * ((H.degree u : ℝ) * (H.degree v : ℝ)) by push_cast; ring]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (le_of_lt hdu), mul_assoc]
    have h2v : Real.sqrt ((2 * H.degree v : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (H.degree v : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
    rw [hprod, h2v, h2u]
    field_simp
    rw [Real.sq_sqrt (le_of_lt hdu)]
    ring
  have hE : ∀ e ∈ @incEdges V _ _ H _ (Fintype.ofFinite _) u,
      (Real.sqrt ((H'.degree (Sum.inl u) * H'.degree (Sum.inr e) : ℕ) : ℝ))⁻¹ *
        scaleVec H f g (Sum.inr e) =
      Real.sqrt ((2 * H.degree u : ℕ) : ℝ) * (g e / (2 * (H.degree u : ℝ))) := by
    intro e _
    rw [oneStep_degree_inl H u, oneStep_degree_inr H e]
    dsimp only [scaleVec]
    have hprod : Real.sqrt (((2 * H.degree u) * 2 : ℕ) : ℝ) = 2 * Real.sqrt (H.degree u : ℝ) := by
      rw [show (((2 * H.degree u) * 2 : ℕ) : ℝ) = (2 ^ 2 : ℝ) * (H.degree u : ℝ) by push_cast; ring]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hprod, h2u]
    field_simp
    rw [Real.sq_sqrt (le_of_lt hdu)]
    ring
  rw [Finset.sum_congr rfl hV, Finset.sum_congr rfl hE]
  simp only [← Finset.mul_sum, ← Finset.sum_div]
  dsimp only [scaleVec]
  ring

private lemma specMult_oneStep_three_halves_ge {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableEq (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableRel (Audit.A3036.oneStep H).Adj]
    (hdeg : ∀ u : V, 0 < H.degree u) :
    Nat.card V ≤ Audit.A3036.specMult (Audit.A3036.oneStep H) (3 / 2) := by
  classical
  let H' := Audit.A3036.oneStep H
  let E := {e : Sym2 V // e ∈ H.edgeSet}
  rw [specMult_eq_finrank]
  let φ : (V → ℝ) →ₗ[ℝ] LinearMap.ker ((Audit.A3036.normLap H').mulVecLin - (3 / 2 : ℝ) • LinearMap.id) :=
    { toFun := fun f =>
        ⟨scaleVec H f (fun e => -edgeSum f e.1), by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
            LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
          ext x
          cases x with
          | inr e =>
            rw [normLap_oneStep_scaleVec_inr H hdeg]
            simp only [Pi.smul_apply, smul_eq_mul, scaleVec]
            ring
          | inl u =>
            rw [normLap_oneStep_scaleVec_inl H hdeg]
            have hsum_inc :
                ∑ e ∈ @incEdges V _ _ H _ (Fintype.ofFinite _) u, (-edgeSum f e.1) =
                  -((H.degree u : ℝ) * f u + ∑ v ∈ H.neighborFinset u, f v) := by
              rw [@sum_incEdges_eq_sum_neighbors V _ _ H _ (Fintype.ofFinite _) u]
              have h1 : ∀ v ∈ H.neighborFinset u,
                  (if hv : H.Adj u v then -edgeSum f (⟨s(u, v), H.mem_edgeSet.mpr hv⟩ : E).1 else 0) =
                    -(f u + f v) := by
                intro v hv
                have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp hv
                simp [hadj, edgeSum_mk]
              rw [Finset.sum_congr rfl h1]
              simp only [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
                Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul]
            rw [hsum_inc]
            have hdu0 : (H.degree u : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hdeg u))
            simp only [Pi.smul_apply, smul_eq_mul, scaleVec]
            field_simp
            ring⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext
        change scaleVec H (f₁ + f₂) (fun e : E => -edgeSum (f₁ + f₂) e.1) =
          scaleVec H f₁ (fun e : E => -edgeSum f₁ e.1) +
          scaleVec H f₂ (fun e : E => -edgeSum f₂ e.1)
        have hg : (fun e : E => -edgeSum (f₁ + f₂) e.1) =
            (fun e : E => -edgeSum f₁ e.1) + (fun e : E => -edgeSum f₂ e.1) := by
          ext e; simp [edgeSum_add]; ring
        rw [hg, scaleVec_add]
      map_smul' := fun c f => by
        apply Subtype.ext
        change scaleVec H (c • f) (fun e : E => -edgeSum (c • f) e.1) =
          c • scaleVec H f (fun e : E => -edgeSum f e.1)
        have hg : (fun e : E => -edgeSum (c • f) e.1) =
            c • (fun e : E => -edgeSum f e.1) := by
          ext e; simp [edgeSum_smul]
        rw [hg, scaleVec_smul] }
  have hinj : Function.Injective φ := by
    intro f₁ f₂ hEq
    have hval := congrArg Subtype.val hEq
    ext u
    have hu := congrFun hval (Sum.inl u)
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, scaleVec] at hu
    have hpos : Real.sqrt ((2 * H.degree u : ℕ) : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := hdeg u; omega)))
    exact mul_left_cancel₀ hpos hu
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hle

private lemma specMult_oneStep_one_ge {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableEq (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableRel (Audit.A3036.oneStep H).Adj]
    (hdeg : ∀ u : V, 0 < H.degree u) :
    Nat.card V ≤ Audit.A3036.edgeCardVal H + Audit.A3036.specMult H 2 ∧
    (Audit.A3036.edgeCardVal H + Audit.A3036.specMult H 2) - Nat.card V ≤
      Audit.A3036.specMult (Audit.A3036.oneStep H) 1 := by
  classical
  let H' := Audit.A3036.oneStep H
  let E := {e : Sym2 V // e ∈ H.edgeSet}
  let : Fintype E := Fintype.ofFinite E
  let M : Matrix V E ℝ := fun u e => if u ∈ e.1 then 1 else 0
  have hM_app : ∀ (g : E → ℝ) (u : V),
      (M.mulVecLin g) u = ∑ e ∈ incEdges H u, g e := by
    intro g u
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    simp only [M, ite_mul, one_mul, zero_mul, incEdges, Finset.sum_filter]
    convert rfl
  have hMT_app : ∀ (f : V → ℝ) (e : E),
      (Mᵀ.mulVecLin f) e = edgeSum f e.1 := by
    intro f ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := H.ne_of_adj (H.mem_edgeSet.mp he)
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      simp only [Matrix.transpose_apply]
      simp only [M, ite_mul, one_mul, zero_mul, edgeSum_mk]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun u : V => u ∈ s(a, b)) = {a, b} := by
        ext u; simp
      rw [hfilt, Finset.sum_pair hab]
  have hkerMT : Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = Audit.A3036.specMult H 2 := by
    rw [specMult_eq_finrank]
    let ψ : LinearMap.ker Mᵀ.mulVecLin ≃ₗ[ℝ]
        LinearMap.ker ((Audit.A3036.normLap H).mulVecLin - (2 : ℝ) • LinearMap.id) :=
      { toFun := fun f =>
          ⟨fun u => Real.sqrt (H.degree u : ℝ) * f.1 u, by
            rw [mem_ker_two_iff H hdeg]
            intro u v hadj
            have hsu : Real.sqrt (H.degree u : ℝ) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u)))
            have hsv : Real.sqrt (H.degree v : ℝ) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v)))
            rw [mul_div_cancel_left₀ _ hsu, mul_div_cancel_left₀ _ hsv]
            have hf0 := congrFun (LinearMap.mem_ker.mp f.2) ⟨s(u, v), H.mem_edgeSet.mpr hadj⟩
            rw [hMT_app, edgeSum_mk] at hf0
            exact hf0⟩
        map_add' := fun f₁ f₂ => by apply Subtype.ext; ext u; simp [mul_add]
        map_smul' := fun c f => by apply Subtype.ext; ext u; simp; ring
        invFun := fun x =>
          ⟨fun u => x.1 u / Real.sqrt (H.degree u : ℝ), by
            rw [LinearMap.mem_ker]
            ext ⟨e, he⟩
            rw [hMT_app]
            induction e using Sym2.ind with
            | _ a b =>
              have hadj : H.Adj a b := H.mem_edgeSet.mp he
              rw [edgeSum_mk]
              exact (mem_ker_two_iff H hdeg x.1).mp x.2 a b hadj⟩
        left_inv := fun f => by
          apply Subtype.ext; ext u
          have hsu : Real.sqrt (H.degree u : ℝ) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u)))
          exact mul_div_cancel_left₀ _ hsu
        right_inv := fun x => by
          apply Subtype.ext; ext u
          have hsu : Real.sqrt (H.degree u : ℝ) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u)))
          exact mul_div_cancel₀ _ hsu }
    exact ψ.finrank_eq
  have hrankM := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hrankMT := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hrankM hrankMT
  have hreq : Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.range M.mulVecLin) := Matrix.rank_transpose M
  have hcardE : Nat.card E = Audit.A3036.edgeCardVal H := rfl
  rw [hcardE] at hrankM
  rw [hreq, hkerMT] at hrankMT
  have hdim_ker :
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) + Nat.card V =
        Audit.A3036.edgeCardVal H + Audit.A3036.specMult H 2 := by
    omega
  constructor
  · omega
  · rw [specMult_eq_finrank (Audit.A3036.oneStep H) 1]
    let φ : LinearMap.ker M.mulVecLin →ₗ[ℝ]
        LinearMap.ker ((Audit.A3036.normLap H').mulVecLin - (1 : ℝ) • LinearMap.id) :=
      { toFun := fun g =>
          ⟨scaleVec H 0 g.1, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
              LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
            ext x
            cases x with
            | inr e =>
              rw [normLap_oneStep_scaleVec_inr H hdeg]
              have h0 : edgeSum (0 : V → ℝ) e.1 = 0 := by
                rcases e with ⟨e, _⟩
                induction e using Sym2.ind with
                | _ a b => simp [edgeSum_mk]
              simp [h0, scaleVec]
            | inl u =>
              rw [normLap_oneStep_scaleVec_inl H hdeg]
              have hg0 : ∑ e ∈ incEdges H u, g.1 e = 0 := by
                have := congrFun (LinearMap.mem_ker.mp g.2) u
                rwa [hM_app] at this
              have hcongr : ∑ e ∈ @incEdges V _ _ H _ (Fintype.ofFinite _) u, g.1 e = 0 := by
                convert hg0
              simp [hcongr, scaleVec]⟩
        map_add' := fun g₁ g₂ => by
          apply Subtype.ext
          have := scaleVec_add H 0 0 g₁.1 g₂.1
          simpa using this
        map_smul' := fun c g => by
          apply Subtype.ext
          have := scaleVec_smul H c 0 g.1
          simpa using this }
    have hinj : Function.Injective φ := by
      intro g₁ g₂ hEq
      have hval := congrArg Subtype.val hEq
      apply Subtype.ext
      ext e
      have he := congrFun hval (Sum.inr e)
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, scaleVec] at he
      have h2 : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      exact mul_left_cancel₀ h2 he
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    dsimp only [H'] at hle
    omega

private lemma specMult_oneStep_other_ge {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableEq (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableRel (Audit.A3036.oneStep H).Adj]
    (hdeg : ∀ u : V, 0 < H.degree u) {μ : ℝ} (hμ : μ ≠ 1) :
    Audit.A3036.specMult H (2 * μ) ≤ Audit.A3036.specMult (Audit.A3036.oneStep H) μ := by
  classical
  let H' := Audit.A3036.oneStep H
  let E := {e : Sym2 V // e ∈ H.edgeSet}
  rw [specMult_eq_finrank, specMult_eq_finrank]
  have h1μ : (1 : ℝ) - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  let mkF : (V → ℝ) → (V → ℝ) := fun z u => z u / Real.sqrt (H.degree u : ℝ)
  let mkG : (V → ℝ) → (E → ℝ) := fun z e => edgeSum (mkF z) e.1 / (2 * (1 - μ))
  have hsum_nbr : ∀ (z : V → ℝ),
      z ∈ LinearMap.ker ((Audit.A3036.normLap H).mulVecLin - (2 * μ) • LinearMap.id) →
      ∀ u : V, ∑ v ∈ H.neighborFinset u, mkF z v = (1 - 2 * μ) * (H.degree u : ℝ) * mkF z u := by
    intro z hz u
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hz
    have hu := congrFun hz u
    simp only [Matrix.mulVec, dotProduct, Audit.A3036.normLap_apply, Pi.smul_apply, smul_eq_mul] at hu
    have hdu : (0 : ℝ) < (H.degree u : ℝ) := Nat.cast_pos.mpr (hdeg u)
    have hsu : Real.sqrt (H.degree u : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdu)
    have hsub :
        ∑ v : V,
          ((if u = v then (1 : ℝ) else 0) -
            if H.Adj u v then (Real.sqrt ((H.degree u * H.degree v : ℕ) : ℝ))⁻¹ else 0) * z v =
        z u - ∑ v ∈ H.neighborFinset u,
          (Real.sqrt ((H.degree u * H.degree v : ℕ) : ℝ))⁻¹ * z v := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    rw [hsub] at hu
    have hterm :
        ∑ v ∈ H.neighborFinset u, (Real.sqrt ((H.degree u * H.degree v : ℕ) : ℝ))⁻¹ * z v =
          (Real.sqrt (H.degree u : ℝ))⁻¹ * ∑ v ∈ H.neighborFinset u, mkF z v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [mkF]
      rw [Nat.cast_mul, Real.sqrt_mul (le_of_lt hdu), mul_inv, mul_assoc, div_eq_inv_mul]
    rw [hterm] at hu
    dsimp only [mkF]
    have hsq_u : Real.sqrt (H.degree u : ℝ) * Real.sqrt (H.degree u : ℝ) = (H.degree u : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hdu)
    have hmul := congrArg (fun t => Real.sqrt (H.degree u : ℝ) * t) hu
    simp only [mul_sub, mul_inv_cancel_left₀ hsu] at hmul
    have hzu : Real.sqrt (H.degree u : ℝ) * z u = (H.degree u : ℝ) * (z u / Real.sqrt (H.degree u : ℝ)) := by
      field_simp
      rw [Real.sq_sqrt (le_of_lt hdu)]
      ring
    have hzu2 : Real.sqrt (H.degree u : ℝ) * (2 * μ * z u) =
        2 * μ * (H.degree u : ℝ) * (z u / Real.sqrt (H.degree u : ℝ)) := by
      field_simp
      rw [Real.sq_sqrt (le_of_lt hdu)]
      ring
    linarith
  let φ : LinearMap.ker ((Audit.A3036.normLap H).mulVecLin - (2 * μ) • LinearMap.id) →ₗ[ℝ]
      LinearMap.ker ((Audit.A3036.normLap H').mulVecLin - μ • LinearMap.id) :=
    { toFun := fun z =>
        ⟨scaleVec H (mkF z.1) (mkG z.1), by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
            LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
          ext x
          cases x with
          | inr e =>
            rw [normLap_oneStep_scaleVec_inr H hdeg]
            simp only [Pi.smul_apply, smul_eq_mul, scaleVec, mkG]
            field_simp
            ring
          | inl u =>
            rw [normLap_oneStep_scaleVec_inl H hdeg]
            have hnbr := hsum_nbr z.1 z.2 u
            have hsum_inc :
                ∑ e ∈ @incEdges V _ _ H _ (Fintype.ofFinite _) u, mkG z.1 e =
                  (H.degree u : ℝ) * mkF z.1 u := by
              rw [@sum_incEdges_eq_sum_neighbors V _ _ H _ (Fintype.ofFinite _) u]
              have h1 : ∀ v ∈ H.neighborFinset u,
                  (if hv : H.Adj u v then mkG z.1 ⟨s(u, v), H.mem_edgeSet.mpr hv⟩ else 0) =
                    (mkF z.1 u + mkF z.1 v) / (2 * (1 - μ)) := by
                intro v hv
                have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp hv
                simp [hadj, mkG, edgeSum_mk]
              rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_add_distrib,
                Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul, hnbr]
              field_simp
              ring
            rw [hnbr, hsum_inc]
            have hdu0 : (H.degree u : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hdeg u))
            simp only [Pi.smul_apply, smul_eq_mul, scaleVec]
            field_simp
            ring⟩
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext
        have hf : mkF (z₁.1 + z₂.1) = mkF z₁.1 + mkF z₂.1 := by
          ext u; simp [mkF, add_div]
        have hg : mkG (z₁.1 + z₂.1) = mkG z₁.1 + mkG z₂.1 := by
          ext e; simp [mkG, hf, edgeSum_add, add_div]
        change scaleVec H (mkF (z₁.1 + z₂.1)) (mkG (z₁.1 + z₂.1)) =
          scaleVec H (mkF z₁.1) (mkG z₁.1) + scaleVec H (mkF z₂.1) (mkG z₂.1)
        rw [hf, hg, scaleVec_add]
      map_smul' := fun c z => by
        apply Subtype.ext
        have hf : mkF (c • z.1) = c • mkF z.1 := by
          ext u; simp [mkF, mul_div_assoc]
        have hg : mkG (c • z.1) = c • mkG z.1 := by
          ext e; simp [mkG, hf, edgeSum_smul, mul_div_assoc]
        change scaleVec H (mkF (c • z.1)) (mkG (c • z.1)) =
          c • scaleVec H (mkF z.1) (mkG z.1)
        rw [hf, hg, scaleVec_smul] }
  have hinj : Function.Injective φ := by
    intro z₁ z₂ hEq
    have hval := congrArg Subtype.val hEq
    apply Subtype.ext
    ext u
    have hu := congrFun hval (Sum.inl u)
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, scaleVec, mkF] at hu
    have hdu : (0 : ℝ) < (H.degree u : ℝ) := Nat.cast_pos.mpr (hdeg u)
    have hsu : Real.sqrt (H.degree u : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdu)
    have hpos : Real.sqrt ((2 * H.degree u : ℕ) : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := hdeg u; omega)))
    have hdiv := mul_left_cancel₀ hpos hu
    exact div_left_inj₀ hsu |>.mp hdiv
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma oneStep_specMS {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableEq (V ⊕ {e : Sym2 V // e ∈ H.edgeSet})]
    [DecidableRel (Audit.A3036.oneStep H).Adj]
    (hconn : H.Connected) (hnt : Nontrivial V) :
    Audit.A3036.specMS (Audit.A3036.oneStep H) =
      Multiset.map (fun x => x / 2) ((Audit.A3036.specMS H).filter fun x => x ≠ 2) +
      Multiset.replicate (Nat.card V) (3 / 2) +
      Multiset.replicate ((Audit.A3036.edgeCardVal H + Audit.A3036.specMult H 2) - Nat.card V) 1 := by
  let H' := Audit.A3036.oneStep H
  let E := {e : Sym2 V // e ∈ H.edgeSet}
  have hdeg : ∀ u : V, 0 < H.degree u := degree_pos_of_connected_nontrivial H hconn hnt
  let T : Multiset ℝ :=
    Multiset.map (fun x => x / 2) ((Audit.A3036.specMS H).filter fun x => x ≠ 2) +
    Multiset.replicate (Nat.card V) (3 / 2) +
    Multiset.replicate ((Audit.A3036.edgeCardVal H + Audit.A3036.specMult H 2) - Nat.card V) 1
  have hcount_map : ∀ μ : ℝ,
      (Multiset.map (fun x => x / 2) ((Audit.A3036.specMS H).filter fun x => x ≠ 2)).count μ =
        if μ = 1 then 0 else Audit.A3036.specMult H (2 * μ) := by
    intro μ
    have hinj : Function.Injective (fun x : ℝ => x / 2) := fun a b h => by linarith
    have hpre : ((fun x : ℝ => x / 2) (2 * μ)) = μ := by ring
    rw [← hpre, Multiset.count_map_eq_count' _ _ hinj, Multiset.count_filter]
    by_cases hμ1 : μ = 1
    · subst hμ1; norm_num
    · have h2μ : (2 : ℝ) * μ ≠ 2 := fun h => hμ1 (by linarith)
      simp [hμ1, h2μ, count_specMS]
  have h3_zero : Audit.A3036.specMult H 3 = 0 := by
    unfold Audit.A3036.specMult
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hle := specEig_le_two H hdeg i
    linarith
  have h_one := specMult_oneStep_one_ge H hdeg
  have h_32 := specMult_oneStep_three_halves_ge H hdeg
  have hle : T ≤ Audit.A3036.specMS H' := by
    rw [Multiset.le_iff_count]
    intro μ
    rw [count_specMS H' μ]
    dsimp only [T]
    simp only [Multiset.count_add, Multiset.count_replicate, hcount_map]
    by_cases hμ1 : μ = 1
    · subst hμ1
      have hne1 : (3 / 2 : ℝ) ≠ 1 := by norm_num
      simp only [↓reduceIte, hne1, zero_add]
      exact h_one.2
    · by_cases hμ32 : μ = 3 / 2
      · subst hμ32
        have h23 : (2 : ℝ) * (3 / 2) = 3 := by norm_num
        have hne2 : (1 : ℝ) ≠ 3 / 2 := by norm_num
        rw [h23, h3_zero]
        simp only [hμ1, ↓reduceIte, hne2, zero_add, add_zero]
        exact h_32
      · simp only [hμ1, ↓reduceIte, Ne.symm hμ1, Ne.symm hμ32, add_zero]
        exact specMult_oneStep_other_ge H hdeg hμ1
  have hcard_le : (Audit.A3036.specMS H').card ≤ T.card := by
    have hL : (Audit.A3036.specMS H').card = Nat.card V + Audit.A3036.edgeCardVal H := by
      unfold Audit.A3036.specMS
      rw [Multiset.card_map, Finset.card_val, Finset.card_univ, ← Nat.card_eq_fintype_card,
        Nat.card_sum]
      rfl
    have hfilt : ((Audit.A3036.specMS H).filter fun x => x ≠ 2).card +
        Audit.A3036.specMult H 2 = Nat.card V := by
      have hpart : ((Audit.A3036.specMS H).filter fun x => x ≠ 2).card +
          ((Audit.A3036.specMS H).filter fun x => ¬ x ≠ 2).card = (Audit.A3036.specMS H).card := by
        rw [← Multiset.card_add, Multiset.filter_add_not]
      have hnot : (Audit.A3036.specMS H).filter (fun x : ℝ => ¬ x ≠ 2) =
          (Audit.A3036.specMS H).filter (fun x : ℝ => 2 = x) := by
        congr 1; ext x; simp [eq_comm]
      have hcnt : ((Audit.A3036.specMS H).filter (fun x : ℝ => 2 = x)).card =
          Audit.A3036.specMult H 2 := by
        rw [← Multiset.count_eq_card_filter_eq, count_specMS]
      have htot : (Audit.A3036.specMS H).card = Nat.card V := by
        unfold Audit.A3036.specMS
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, ← Nat.card_eq_fintype_card]
      rw [hnot, hcnt, htot] at hpart
      exact hpart
    have hT : T.card = ((Audit.A3036.specMS H).filter fun x => x ≠ 2).card + Nat.card V +
        ((Audit.A3036.edgeCardVal H + Audit.A3036.specMult H 2) - Nat.card V) := by
      dsimp only [T]
      simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    have hge := h_one.1
    omega
  exact (Multiset.eq_of_le_of_card_le hle hcard_le).symm

private lemma triGraph_invariants {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hconn : G.Connected) (hnt : Nontrivial α) :
    ∀ k : ℕ,
      (Audit.A3036.triGraph G k).Connected ∧
      Nontrivial (Audit.A3036.triType G k) ∧
      Audit.A3036.edgeCardVal (Audit.A3036.triGraph G k) = 3 ^ k * Audit.A3036.edgeCardVal G ∧
      2 * Nat.card (Audit.A3036.triType G k) =
        2 * Nat.card α + (3 ^ k - 1) * Audit.A3036.edgeCardVal G := by
  intro k
  induction k with
  | zero =>
    refine ⟨hconn, hnt,
      by change Audit.A3036.edgeCardVal G = 1 * Audit.A3036.edgeCardVal G; simp,
      by change 2 * Nat.card α = 2 * Nat.card α + 0 * Audit.A3036.edgeCardVal G; simp⟩
  | succ k ih =>
    rcases ih with ⟨hc, hn, he, hv⟩
    refine ⟨oneStep_connected (Audit.A3036.triGraph G k) hc,
      oneStep_nontrivial (Audit.A3036.triGraph G k) hn, ?_, ?_⟩
    · change Audit.A3036.edgeCardVal (Audit.A3036.oneStep (Audit.A3036.triGraph G k)) = _
      have hstep := @oneStep_edgeCardVal (Audit.A3036.triType G k) _ _ (Audit.A3036.triGraph G k) _
        (Audit.A3036.triTypeFintype G (k + 1))
        (Audit.A3036.triTypeDecEq G (k + 1))
        (Audit.A3036.triGraphDecRel G (k + 1))
      rw [hstep, he, pow_succ']
      ring
    · have hcard : Nat.card (Audit.A3036.triType G (k + 1)) =
          Nat.card (Audit.A3036.triType G k) + Audit.A3036.edgeCardVal (Audit.A3036.triGraph G k) :=
        Audit.A3036.prove_claim_15 (Audit.A3036.triGraph G k)
      have h3ge : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      have h3pow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
      have h3mul : (3 ^ (k + 1) - 1) * Audit.A3036.edgeCardVal G =
          (3 ^ k - 1) * Audit.A3036.edgeCardVal G + 2 * (3 ^ k * Audit.A3036.edgeCardVal G) := by
        rw [← Nat.mul_assoc, ← Nat.add_mul]
        congr 1
        omega
      rw [hcard, he, h3mul]
      omega

private lemma pow_three_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    omega

theorem solution : Audit.A3036.claim_3 := by
  intro α _ _ G _ hconn hnt
  constructor
  · exact @oneStep_specMS α _ _ G _
      (Audit.A3036.triTypeFintype G 1)
      (Audit.A3036.triTypeDecEq G 1)
      (Audit.A3036.triGraphDecRel G 1)
      hconn hnt
  · intro k hk
    have hinv := triGraph_invariants G hconn hnt k
    rcases hinv with ⟨hck, hnk, hek, hvk⟩
    have hstep := @oneStep_specMS (Audit.A3036.triType G k) _ _ (Audit.A3036.triGraph G k) _
      (Audit.A3036.triTypeFintype G (k + 1))
      (Audit.A3036.triTypeDecEq G (k + 1))
      (Audit.A3036.triGraphDecRel G (k + 1))
      hck hnk
    have hspec2 : Audit.A3036.specMult (Audit.A3036.triGraph G k) 2 = 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
      have hinvm := triGraph_invariants G hconn hnt m
      exact @oneStep_specMult_two_eq_zero (Audit.A3036.triType G m) _ _ (Audit.A3036.triGraph G m) _
        (Audit.A3036.triTypeFintype G (m + 1))
        (Audit.A3036.triTypeDecEq G (m + 1))
        (Audit.A3036.triGraphDecRel G (m + 1))
        hinvm.1 hinvm.2.1
    have hfilt : (Audit.A3036.specMS (Audit.A3036.triGraph G k)).filter (fun x => x ≠ 2) =
        Audit.A3036.specMS (Audit.A3036.triGraph G k) := by
      rw [Multiset.filter_eq_self]
      intro x hx h2
      subst h2
      have hpos : 0 < (Audit.A3036.specMS (Audit.A3036.triGraph G k)).count 2 :=
        Multiset.count_pos.mpr hx
      rw [count_specMS, hspec2] at hpos
      omega
    have hodd := pow_three_odd k
    have h3ge : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hnat :
        (Audit.A3036.edgeCardVal (Audit.A3036.triGraph G k) +
          Audit.A3036.specMult (Audit.A3036.triGraph G k) 2) -
          Nat.card (Audit.A3036.triType G k) =
        (((3 ^ k + 1) / 2) * Audit.A3036.edgeCardVal G) - Nat.card α := by
      rw [hspec2, add_zero, hek]
      have hdiv_sub : 2 * ((3 ^ k - 1) / 2) = 3 ^ k - 1 := by omega
      have hdiv_add : 2 * ((3 ^ k + 1) / 2) = 3 ^ k + 1 := by omega
      have hsum_div : (3 ^ k + 1) / 2 + (3 ^ k - 1) / 2 = 3 ^ k := by omega
      have hvk' : Nat.card (Audit.A3036.triType G k) =
          Nat.card α + ((3 ^ k - 1) / 2) * Audit.A3036.edgeCardVal G := by
        have h1 : 2 * Nat.card (Audit.A3036.triType G k) =
            2 * (Nat.card α + ((3 ^ k - 1) / 2) * Audit.A3036.edgeCardVal G) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, hdiv_sub]
          exact hvk
        omega
      have hek' : 3 ^ k * Audit.A3036.edgeCardVal G =
          ((3 ^ k + 1) / 2) * Audit.A3036.edgeCardVal G +
          ((3 ^ k - 1) / 2) * Audit.A3036.edgeCardVal G := by
        rw [← Nat.add_mul, hsum_div]
      rw [hvk', hek']
      omega
    rw [hfilt, hnat] at hstep
    exact hstep

end Sub.S6212
