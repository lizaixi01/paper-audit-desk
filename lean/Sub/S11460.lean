import Mathlib
import Audit.A3801

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11460

/- 定理五按交的余维分壳，中心不作坐标变换。零维与零半径用空组和空积，
环境维数等于中心维数时只剩零壳。超过商空间维数的壳没有无关组，
与高斯系数的零分支相符。全程不增加半径或维数假设。 -/

open Audit.A3801 Submodule
open scoped BigOperators

variable {K W Y : Type} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup Y] [Module K Y]

/-- 经线性映射后仍线性无关的有序组。 -/
abbrev a29Transversal (f : W →ₗ[K] Y) (i : ℕ) :=
  {s : Fin i → W // LinearIndependent K (f ∘ s)}

/-- 选取像中每个向量的一个原像。所有提升与核中向量组一一对应，包括空组。 -/
noncomputable def a29Split (f : W →ₗ[K] Y) (i : ℕ) :
    a29Transversal f i ≃ NkIndependent K (LinearMap.range f) i × (Fin i → LinearMap.ker f) := by
  classical
  let g := f.rangeRestrict
  have hs : Function.Surjective g := LinearMap.range_eq_top.mp f.range_rangeRestrict
  let r := Function.surjInv hs
  have hr (y : LinearMap.range f) : f (r y) = y.val :=
    congrArg Subtype.val (Function.surjInv_eq hs y)
  let project (s : a29Transversal f i) : NkIndependent K (LinearMap.range f) i :=
    ⟨g ∘ s.val, LinearIndependent.of_comp (LinearMap.range f).subtype s.property⟩
  let diff (s : a29Transversal f i) (j : Fin i) : LinearMap.ker f :=
    ⟨s.val j - r (g (s.val j)), by
      rw [LinearMap.mem_ker, map_sub, hr]
      exact sub_self _⟩
  let lift (p : NkIndependent K (LinearMap.range f) i × (Fin i → LinearMap.ker f)) :
      Fin i → W := fun j => r (p.1.val j) + (p.2 j).val
  have hl (p : NkIndependent K (LinearMap.range f) i × (Fin i → LinearMap.ker f)) :
      f ∘ lift p = (LinearMap.range f).subtype ∘ p.1.val := by
    funext j
    change f (r (p.1.val j) + (p.2 j).val) = (p.1.val j).val
    rw [map_add, hr, LinearMap.mem_ker.mp (p.2 j).property, add_zero]
  refine ⟨fun s => (project s, diff s), fun p => ⟨lift p, ?_⟩, ?_, ?_⟩
  · rw [hl]
    exact p.1.property.map' _ (LinearMap.ker_eq_bot.mpr (LinearMap.range f).subtype_injective)
  · intro s
    apply Subtype.ext
    funext j
    exact add_sub_cancel _ _
  · intro p
    have hp (j : Fin i) : g (lift p j) = p.1.val j := Subtype.ext (congrFun (hl p) j)
    apply Prod.ext
    · exact Subtype.ext (funext hp)
    · funext j
      apply Subtype.ext
      change lift p j - r (g (lift p j)) = (p.2 j).val
      rw [hp]
      exact add_sub_cancel_left _ _

/-- 对任意映射计数。若组长超过像的维数，格拉斯曼集合为空，等式仍成立。 -/
theorem a29TransversalCard [Fintype K] [Module.Finite K W] (f : W →ₗ[K] Y) (i : ℕ) :
    Nat.card (a29Transversal f i) =
      Nat.card (nkGrassmann (K := K) (W := LinearMap.range f) i) *
        (∏ j : Fin i, (Fintype.card K ^ i - Fintype.card K ^ j.val)) *
        Fintype.card K ^ (Module.finrank K (LinearMap.ker f) * i) := by
  classical
  let : Finite (LinearMap.ker f) := Module.finite_of_finite K
  let : Fintype (LinearMap.ker f) := Fintype.ofFinite _
  rw [Nat.card_congr (a29Split f i), Nat.card_prod, Nat.card_fun, Nat.card_fin,
    nkNatCardIndependentGrassmann, Nat.card_eq_fintype_card (α := LinearMap.ker f),
    Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker f), pow_mul]


/-- 限制到任意子空间后，商映射的核就是与中心的交。 -/
theorem a29Ker (V U : Submodule K W) :
    Module.finrank K (LinearMap.ker (V.mkQ.comp U.subtype)) =
      Module.finrank K ↥(U ⊓ V) := by
  rw [LinearMap.ker_comp, ker_mkQ, ← finrank_map_subtype_eq U, map_comap_subtype]

variable [Module.Finite K W]

theorem a29Rank (V U : Submodule K W) :
    Module.finrank K ↥(U.map V.mkQ) + Module.finrank K ↥(U ⊓ V) = Module.finrank K U := by
  have h := (V.mkQ.comp U.subtype).finrank_range_add_finrank_ker
  rwa [a29Ker, LinearMap.range_comp, range_subtype] at h

/-- 商中无关保证原组张成的空间与中心相交为零。 -/
theorem a29Span {V : Submodule K W} {i : ℕ} (s : a29Transversal V.mkQ i) :
    Module.finrank K ↥(span K (Set.range s.val)) = i ∧ span K (Set.range s.val) ⊓ V = ⊥ := by
  have d : Module.finrank K ↥(span K (Set.range s.val)) = i := by
    simpa using finrank_span_eq_card (LinearIndependent.of_comp V.mkQ s.property)
  have e : Module.finrank K ↥((span K (Set.range s.val)).map V.mkQ) = i := by
    rw [map_span, ← Set.range_comp]
    simpa using finrank_span_eq_card s.property
  have h := a29Rank V (span K (Set.range s.val))
  rw [e, d] at h
  exact ⟨d, Submodule.finrank_eq_zero.mp (by omega)⟩

/-- 壳以交的维数刻画，使用时下标至多为中心维数。 -/
abbrev a29Shell (V : Submodule K W) (ell i : ℕ) :=
  {U : Submodule K W // Module.finrank K U = ell ∧ Module.finrank K ↥(U ⊓ V) = ell - i}

abbrev a29Data (V : Submodule K W) (ell i : ℕ) :=
  nkGrassmann (K := K) (W := V) (ell - i) × a29Transversal V.mkQ i

/-- 交空间加上横截组张成的空间。模律保证取交可恢复第一个参数。 -/
noncomputable def a29Join (V : Submodule K W) {ell i : ℕ} (hi : i ≤ ell)
    (p : a29Data V ell i) : a29Shell V ell i := by
  let A := p.1.val.map V.subtype
  let B := span K (Set.range p.2.val)
  have hA : A ≤ V := map_subtype_le _ _
  have dA : Module.finrank K A = ell - i := (finrank_map_subtype_eq _ _).trans p.1.property
  obtain ⟨dB,hB⟩ := a29Span p.2
  have hBA : B ⊓ A = ⊥ := le_bot_iff.mp ((inf_le_inf_left B hA).trans hB.le)
  refine ⟨A ⊔ B, ?_, ?_⟩
  · have h := finrank_sup_add_finrank_inf_eq A B
    rw [inf_comm A B, hBA, finrank_bot, dA, dB] at h
    omega
  · rw [sup_inf_assoc_of_le B hA, hB, sup_bot_eq]
    exact dA

theorem a29JoinInf (V : Submodule K W) {ell i : ℕ} (hi : i ≤ ell) (p : a29Data V ell i) :
    (a29Join V hi p).val ⊓ V = p.1.val.map V.subtype := by
  change (p.1.val.map V.subtype ⊔ span K (Set.range p.2.val)) ⊓ V = _
  rw [sup_inf_assoc_of_le _ (map_subtype_le _ _), (a29Span p.2).2, sup_bot_eq]

/-- 任意中心和壳内任意子空间的纤维。逆向从纤维中读出各个向量，
正向由交空间及子空间内的横截组重建，维数相同保证得到整个子空间。 -/
noncomputable def a29Fiber (V : Submodule K W) {ell i : ℕ} (hi : i ≤ ell)
    (U : a29Shell V ell i) :
    {p : a29Data V ell i // a29Join V hi p = U} ≃
      a29Transversal (V.mkQ.comp U.val.subtype) i := by
  let A : nkGrassmann (K := K) (W := V) (ell - i) :=
    ⟨U.val.comap V.subtype, by
      rw [← finrank_map_subtype_eq V, map_comap_subtype, inf_comm]
      exact U.property.2⟩
  have hA : A.val.map V.subtype = U.val ⊓ V := (map_comap_subtype _ _).trans (inf_comm _ _)
  let embed (s : a29Transversal (V.mkQ.comp U.val.subtype) i) : a29Data V ell i :=
    (A, ⟨U.val.subtype ∘ s.val, s.property⟩)
  have hj (s : a29Transversal (V.mkQ.comp U.val.subtype) i) : a29Join V hi (embed s) = U := by
    apply Subtype.ext
    apply Submodule.eq_of_le_of_finrank_eq _ ((a29Join V hi (embed s)).property.1.trans U.property.1.symm)
    change A.val.map V.subtype ⊔ span K (Set.range (U.val.subtype ∘ s.val)) ≤ U.val
    rw [hA]
    refine sup_le inf_le_left (span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact (s.val j).property
  let F := {p : a29Data V ell i // a29Join V hi p = U}
  have inside (p : F) (j : Fin i) : p.val.2.val j ∈ U.val := by
    have he : (a29Join V hi p.val).val = U.val := congrArg Subtype.val p.property
    rw [← he]
    exact (show span K (Set.range p.val.2.val) ≤ (a29Join V hi p.val).val from le_sup_right)
      (subset_span (Set.mem_range_self j))
  refine ⟨fun p => ⟨fun j => ⟨p.val.2.val j, inside p j⟩, p.val.2.property⟩,
    fun s => ⟨embed s, hj s⟩, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Submodule.map_injective_of_injective V.subtype_injective
      change A.val.map V.subtype = p.val.1.val.map V.subtype
      rw [hA, ← a29JoinInf V hi p.val, p.property]
    · exact Subtype.ext rfl
  · intro s
    exact Subtype.ext (funext (fun _ => Subtype.ext rfl))

variable [Fintype K]

/-- 无论环境维数如何，固定维数的壳都是有限的。 -/
theorem a29Finite (V : Submodule K W) (ell i : ℕ) : Finite (a29Shell V ell i) := by
  let : Finite (nkGrassmann (K := K) (W := W) ell) := nkFiniteGrassmann ell
  let g : a29Shell V ell i → nkGrassmann (K := K) (W := W) ell :=
    fun U => ⟨U.val, U.property.1⟩
  exact Finite.of_injective g (fun _ _ h =>
    Subtype.ext (congrArg (fun T : nkGrassmann (K := K) (W := W) ell => T.val) h))

/-- 像的维数恰等于组长，像中能选的满维子空间只有全空间，零维亦然。 -/
theorem a29FiberCard (V : Submodule K W) {ell i : ℕ} (hi : i ≤ ell) (U : a29Shell V ell i) :
    Nat.card {p : a29Data V ell i // a29Join V hi p = U} =
      (∏ j : Fin i, (Fintype.card K ^ i - Fintype.card K ^ j.val)) *
        Fintype.card K ^ ((ell - i) * i) := by
  let f := V.mkQ.comp U.val.subtype
  have hk : Module.finrank K (LinearMap.ker f) = ell - i := (a29Ker V U.val).trans U.property.2
  have hd : Module.finrank K (LinearMap.range f) = i := by
    have h := f.finrank_range_add_finrank_ker
    rw [hk, U.property.1] at h
    omega
  have hc : Nat.card (nkGrassmann (K := K) (W := LinearMap.range f) i) = 1 := by
    let z : nkGrassmann (K := K) (W := LinearMap.range f) i :=
      ⟨⊤, by rw [finrank_top, hd]⟩
    let : Unique (nkGrassmann (K := K) (W := LinearMap.range f) i) :=
      { default := z
        uniq := fun G => Subtype.ext (eq_top_of_finrank_eq (G.property.trans hd.symm)) }
    exact Nat.card_unique
  rw [Nat.card_congr (a29Fiber V hi U), a29TransversalCard f, hk, hc, one_mul]

/-- 由两种计数消去有序基数和交空间中的提升数。空积为一，
消去的两个因子始终严格为正，不要求壳本身非空。 -/
theorem a29ShellCard (V : Submodule K W) {ell i : ℕ} (hd : Module.finrank K V = ell)
    (hi : i ≤ ell) :
    Nat.card (a29Shell V ell i) =
      Fintype.card K ^ (i^2) *
        Nat.card (nkGrassmann (K := K) (W := V) (ell-i)) *
        Nat.card (nkGrassmann (K := K) (W := LinearMap.range V.mkQ) i) := by
  classical
  let : Finite W := Module.finite_of_finite K
  let : Finite (nkGrassmann (K := K) (W := V) (ell-i)) := nkFiniteGrassmann _
  let : Finite (a29Shell V ell i) := a29Finite V ell i
  let : Fintype (a29Shell V ell i) := Fintype.ofFinite _
  let q := Fintype.card K
  let D := ∏ j : Fin i, (q ^ i - q ^ j.val)
  have hq : 1 < q := Fintype.one_lt_card
  have hp : 0 < D := Finset.prod_pos fun j _ => Nat.sub_pos_of_lt (pow_lt_pow_right₀ hq j.isLt)
  have h : Nat.card (a29Data V ell i) = Nat.card (a29Shell V ell i) * (D * q^((ell-i)*i)) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (a29Join V hi)), Nat.card_sigma]
    simp only [a29FiberCard V hi, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card (α := a29Shell V ell i)]
    rfl
  have e : q ^ (ell*i) = q ^ (i^2) * q ^ ((ell-i)*i) := by
    rw [← pow_add, pow_two, ← Nat.add_mul, Nat.add_sub_of_le hi]
  unfold a29Data at h
  rw [Nat.card_prod, a29TransversalCard, ker_mkQ, hd, e] at h
  apply Nat.mul_right_cancel (show 0 < D * q ^ ((ell-i)*i) by positivity)
  rw [← h]
  dsimp only [q,D]
  ring

/-- 大于环境维数时没有相应子空间，正好对应高斯系数的零分支。
此处也涵盖商空间为零且组长为正的情形。 -/
theorem a29GrassAll (i : ℕ) :
    (Nat.card (nkGrassmann (K := K) (W := W) i) : ℝ) =
      nkGaussian (Fintype.card K) (Module.finrank K W) i := by
  by_cases hi : i ≤ Module.finrank K W
  · exact nkGrassmannCount i hi
  · have h : IsEmpty (nkGrassmann (K := K) (W := W) i) :=
      ⟨fun G => hi (G.property ▸ G.val.finrank_le)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl h), Nat.cast_zero]
    simp [nkGaussian, hi]

/-- 利用中心的对偶消去交维数，商映射的秩由秩零度公式给出。
当壳下标超过商维数时，等式两边均为零。 -/
theorem a29Term (V : Submodule K W) {N ell i : ℕ}
    (hN : Module.finrank K W = N) (hd : Module.finrank K V = ell) (hi : i ≤ ell) :
    (Nat.card (a29Shell V ell i) : ℝ) =
      (Fintype.card K : ℝ) ^ (i^2) * nkGaussian (Fintype.card K) ell i *
        nkGaussian (Fintype.card K) (N-ell) i := by
  have hr : Module.finrank K (LinearMap.range V.mkQ) = N-ell := by
    have h := V.mkQ.finrank_range_add_finrank_ker
    rw [ker_mkQ, hd, hN] at h
    omega
  have hs := nkGrassmannGaussianSymm (K := K) (W := V) i (by rwa [hd])
  rw [hd] at hs
  rw [a29ShellCard V hd hi, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, a29GrassAll,
    a29GrassAll, hd, hr, ← hs]

/-- 球与所有壳的不交并等势。交的余维确定唯一壳号，等号处的边界计入球内。 -/
noncomputable def a29Decompose (V : Submodule K W) {ell t : ℕ}
    (hd : Module.finrank K V = ell) (ht : t ≤ ell) :
    nkSphere V ell t ≃ Σ i : Fin (t+1), a29Shell V ell i.val := by
  let g (p : Σ i : Fin (t+1), a29Shell V ell i.val) : nkSphere V ell t :=
    ⟨p.2.val, p.2.property.1, by
      have h := ncDistanceDim p.2.val V
      rw [hd, p.2.property.1, p.2.property.2] at h
      have := p.1.isLt
      omega⟩
  refine (Equiv.ofBijective g ⟨?_, ?_⟩).symm
  · rintro ⟨i,U⟩ ⟨j,T⟩ h
    have e : U.val = T.val := congrArg (fun Z : nkSphere V ell t => Z.val) h
    have d := U.property.2
    rw [e, T.property.2] at d
    have he : i = j := Fin.ext (by omega)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext e)
  · intro U
    have h := ncDistanceDim U.val V
    rw [hd, U.property.1] at h
    have d := U.property.2
    have b := finrank_mono (show U.val ⊓ V ≤ V from inf_le_right)
    let i : Fin (t+1) := ⟨ell - Module.finrank K ↥(U.val ⊓ V), by omega⟩
    refine ⟨⟨i, U.val, U.property.1, ?_⟩, Subtype.ext rfl⟩
    dsimp [i]
    omega

/-- 定理五。固定任意中心，按交的余维对闭球分壳求和。
零维和零半径时只计中心，满维中心的其余壳以及超出商维数的壳均为空。 -/
theorem prove_claim_5 : Audit.A3801.claim_5 := by
  intro K W _ _ _ _ _ N ell t V hN hd ht
  let (j : Fin (t+1)) : Finite (a29Shell V ell j.val) := a29Finite V ell j.val
  rw [Nat.card_congr (a29Decompose V hd ht), Nat.card_sigma, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  exact a29Term V hN hd (Nat.le_trans (Nat.le_of_lt_succ j.isLt) ht)

end Sub.S11460
