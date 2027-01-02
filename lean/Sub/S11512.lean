import Mathlib
import Audit.A3801

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11512

/- 对两个中心按公共交、各自补空间、和空间的补空间分解，逐块搬运。
ℓ = 0 时只有零子空间；k = 0 时两个中心重合，允许各块维数为零。
i 或 j 超出可行范围时交点集合为空，双射仍成立。
若距离 2k 不可达，就取 c = 0，此时没有满足前提的中心对。 -/

open Module Audit.A3801

/-- 选取适合中心对的直和坐标。前两块之和为 A，第一、三块之和为 B。 -/
theorem a32Frame {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (A B : Submodule K W) :
    ∃ (U V T : Submodule K W) (f : (((↥(A ⊓ B) × U) × V) × T) ≃ₗ[K] W),
      (A ⊓ B) ⊔ U = A ∧ (A ⊓ B) ⊔ V = B ∧
      finrank K ↥(A ⊓ B) + finrank K U = finrank K A ∧
      finrank K ↥(A ⊓ B) + finrank K V = finrank K B ∧
      ∀ i u v t, f (((i, u), v), t) = (i : W) + (u : W) + (v : W) + (t : W) := by
  let I := A ⊓ B
  obtain ⟨U, hu, hU⟩ := IsModularLattice.exists_disjoint_and_sup_eq (show I ≤ A from inf_le_left)
  obtain ⟨V, hv, hV⟩ := IsModularLattice.exists_disjoint_and_sup_eq (show I ≤ B from inf_le_right)
  obtain ⟨T, ht⟩ := (A ⊔ B).exists_isCompl
  have dU := Submodule.finrank_sup_add_finrank_inf_eq I U
  have dV := Submodule.finrank_sup_add_finrank_inf_eq I V
  rw [hU, hu.eq_bot, finrank_bot, add_zero] at dU
  rw [hV, hv.eq_bot, finrank_bot, add_zero] at dV
  have dT := Submodule.finrank_add_eq_of_isCompl ht
  have dAB := Submodule.finrank_sup_add_finrank_inf_eq A B
  have dim : finrank K (((I × U) × V) × T) = finrank K W := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]
    change finrank K ↥(A ⊔ B) + finrank K I = _ at dAB
    omega
  let s := ((I.subtype.coprod U.subtype).coprod V.subtype).coprod T.subtype
  have hs : Function.Surjective s := by
    have hab : A ⊔ V = A ⊔ B := by
      calc
        A ⊔ V = (A ⊔ I) ⊔ V := by rw [sup_eq_left.mpr (show I ≤ A from inf_le_left)]
        _ = A ⊔ B := by rw [sup_assoc, hV]
    rw [← LinearMap.range_eq_top]
    simp only [s, LinearMap.range_coprod, Submodule.range_subtype, hU, hab, ht.sup_eq_top]
  have hinj : Function.Injective s :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr hs
  exact ⟨U, V, T, LinearEquiv.ofBijective s ⟨hinj, hs⟩, hU, hV, dU.symm, dV.symm,
    fun _ _ _ _ => rfl⟩

/-- 相应中心及其交的维数相同，即可用同一个线性自同构同时搬运两个中心。 -/
theorem a32Move {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (A B A' B' : Submodule K W)
    (hA : finrank K A = finrank K A') (hB : finrank K B = finrank K B')
    (hI : finrank K ↥(A ⊓ B) = finrank K ↥(A' ⊓ B')) :
    ∃ e : W ≃ₗ[K] W, A.map e.toLinearMap = A' ∧ B.map e.toLinearMap = B' := by
  obtain ⟨U, V, T, f, hU, hV, dU, dV, hf⟩ := a32Frame A B
  obtain ⟨U', V', T', g, hU', hV', dU', dV', hg⟩ := a32Frame A' B'
  have du : finrank K U = finrank K U' := by omega
  have dv : finrank K V = finrank K V' := by omega
  have dt : finrank K T = finrank K T' := by
    have df := f.finrank_eq
    have dg := g.finrank_eq
    simp only [Module.finrank_prod] at df dg
    omega
  let a := LinearEquiv.ofFinrankEq _ _ hI
  let b := LinearEquiv.ofFinrankEq _ _ du
  let c := LinearEquiv.ofFinrankEq _ _ dv
  let d := LinearEquiv.ofFinrankEq _ _ dt
  let e := (f.symm.trans (((a.prodCongr b).prodCongr c).prodCongr d)).trans g
  have he (i : ↥(A ⊓ B)) (u : U) (v : V) (t : T) :
      e ((i : W) + (u : W) + (v : W) + (t : W)) =
        (a i : W) + (b u : W) + (c v : W) + (d t : W) := by
    rw [← hf, ← hg]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply]
  refine ⟨e, Submodule.eq_of_le_of_finrank_eq ?_ ((e.finrank_map_eq A).trans hA),
    Submodule.eq_of_le_of_finrank_eq ?_ ((e.finrank_map_eq B).trans hB)⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hU] at hx
    obtain ⟨i, hi, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
    have eq : e (i + u) = (a ⟨i, hi⟩ : W) + (b ⟨u, hu⟩ : W) := by
      simpa using he ⟨i, hi⟩ ⟨u, hu⟩ 0 0
    change e (i + u) ∈ A'
    rw [eq]
    exact hU'.le (Submodule.add_mem_sup (a ⟨i, hi⟩).property (b ⟨u, hu⟩).property)
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hV] at hx
    obtain ⟨i, hi, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    have eq : e (i + v) = (a ⟨i, hi⟩ : W) + (c ⟨v, hv⟩ : W) := by
      simpa using he ⟨i, hi⟩ 0 ⟨v, hv⟩ 0
    change e (i + v) ∈ B'
    rw [eq]
    exact hV'.le (Submodule.add_mem_sup (a ⟨i, hi⟩).property (c ⟨v, hv⟩).property)

/-- 线性自同构保持和空间、交空间及其维数，因而保持距离。 -/
theorem a32Distance {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (e : W ≃ₗ[K] W) (A B : Submodule K W) :
    ncDistance (A.map e.toLinearMap) (B.map e.toLinearMap) = ncDistance A B := by
  unfold ncDistance
  rw [← Submodule.map_sup, ← Submodule.map_inf e.toLinearMap e.injective,
    e.finrank_map_eq, e.finrank_map_eq]

/-- 同距离中心对的交点集合由同一个自同构双射对应，包括交点集合为空的情况。 -/
theorem a32Card {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ℓ i j : ℕ) (A B A' B' : Submodule K W)
    (hA : finrank K A = finrank K A') (hB : finrank K B = finrank K B')
    (hd : ncDistance A B = ncDistance A' B') :
    Nat.card {C : Submodule K W // finrank K C = ℓ ∧
      ncDistance A C = 2*i ∧ ncDistance C B = 2*j} =
    Nat.card {C : Submodule K W // finrank K C = ℓ ∧
      ncDistance A' C = 2*i ∧ ncDistance C B' = 2*j} := by
  have hI : finrank K ↥(A ⊓ B) = finrank K ↥(A' ⊓ B') := by
    have h := ncDistanceDim A B
    have h' := ncDistanceDim A' B'
    omega
  obtain ⟨e, rfl, rfl⟩ := a32Move A B A' B' hA hB hI
  refine Nat.card_congr (Equiv.subtypeEquiv (Submodule.orderIsoMapComap e).toEquiv ?_)
  intro C
  change _ ↔ finrank K (C.map e.toLinearMap) = ℓ ∧
    ncDistance (A.map e.toLinearMap) (C.map e.toLinearMap) = 2*i ∧
    ncDistance (C.map e.toLinearMap) (B.map e.toLinearMap) = 2*j
  rw [e.finrank_map_eq, a32Distance, a32Distance]

/-- 在给定维数和距离下任选一对中心定义公共计数。
ℓ = 0 时仅有零子空间，k = 0 时中心重合，两种情形都允许零维直和项。
i 或 j 超出可行范围时交点集合为空，计数为零。
若距离 2k 不可达，则取 c = 0，任意候选中心对都会与不存在性矛盾。 -/
theorem prove_claim_46 : Audit.A3801.claim_46 := by
  unfold Audit.A3801.claim_46 ncPrintedGrassmannScheme
  intro K W _ _ _ _ _ ℓ i j k _hℓ
  by_cases h : ∃ A B : Submodule K W, finrank K A = ℓ ∧ finrank K B = ℓ ∧ ncDistance A B = 2*k
  · obtain ⟨A₀, B₀, ha, hb, hd⟩ := h
    refine ⟨Nat.card {C : Submodule K W // finrank K C = ℓ ∧
      ncDistance A₀ C = 2*i ∧ ncDistance C B₀ = 2*j}, ?_⟩
    intro A B hA hB hAB
    exact a32Card ℓ i j A B A₀ B₀ (hA.trans ha.symm) (hB.trans hb.symm) (hAB.trans hd.symm)
  · refine ⟨0, ?_⟩
    intro A B hA hB hAB
    exact (h ⟨A, B, hA, hB, hAB⟩).elim

end Sub.S11512
