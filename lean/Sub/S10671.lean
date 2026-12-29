import Mathlib
import Audit.A9116

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10671

/- 原文的有限域 F_q 用抽象域 F 表示，带有 Field 和 Fintype 实例，
   基数满足 card F = q = p^m，其中 p 是奇素数，m 为正。原文前提 n ≤ q
   保证有足够的非零元素供 n − 1 个取值点使用。α 非零、两两不同和各 v 非零
   都是显式假设。命题 3.6 固定 t = 1，η 可任取，包括零。
   原文的两种可能写成析取 isMDSOne ∨ isNMDSOne。前者指任取 k 列线性无关。
   后者按引理 2.1 要求任取 k − 1 列线性无关、存在 k 列线性相关、
   任取 k + 1 列满秩。满秩用列的线性组合映射为满射表示。
   当 k = n 时，没有大小为 k + 1 的列集，最后一项自然成立。 -/

variable {F : Type} [Field F] {n k : ℕ}
  {alpha : Fin (n - 1) → F} {v : Fin n → F} {eta : F}

-- 前 n − 1 列称为普通列。取从次数 d 开始的连续行，将各点的 d 次幂
-- 并入非零列乘子，剩下的范德蒙德矩阵因取值点两两不同而可逆。
lemma regularCoeffs (ha : Function.Injective alpha) (ha0 : ∀ i, alpha i ≠ 0)
    (hv : ∀ i, v i ≠ 0) {S : Finset (Fin n)} (T : Finset S) (d : ℕ)
    (hsize : d + T.card ≤ k) (hreg : ∀ j ∈ T, j.1.val < n - 1) (c : S → F)
    (h : ∀ i : Fin k, d ≤ i.val →
      ∑ j ∈ T, c j * Audit.A9116.mgrsGenOne k n alpha v eta i j.1 = 0) :
    ∀ j ∈ T, c j = 0 := by
  let e := (Fintype.equivFin T).symm
  let idx : Fin (Fintype.card T) → Fin (n - 1) :=
    fun a => ⟨(e a).1.1.val, hreg (e a).1 (e a).2⟩
  have hinj : Function.Injective idx := by
    intro a b hab
    have hval := congrArg Fin.val hab
    exact e.injective (Subtype.ext (Subtype.ext (Fin.ext hval)))
  let w := fun a => c (e a).1 * v (e a).1.1 * alpha (idx a) ^ d
  have hw : w = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (ha.comp hinj)
    intro r
    have hr : r.val < T.card := by simpa using r.isLt
    let i : Fin k := ⟨d + r.val, by omega⟩
    let g : S → F := fun j => c j * Audit.A9116.mgrsGenOne k n alpha v eta i j.1
    calc
      _ = ∑ a, g (e a).1 := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [g, Audit.A9116.mgrsGenOne, Matrix.of_apply, dite_eq_left (hreg _ (e a).2),
          i, w, Function.comp_apply, idx, pow_add, mul_assoc]
      _ = ∑ j ∈ T, g j := by
        rw [e.sum_comp (fun j : T => g j.1), Finset.sum_coe_sort]
      _ = 0 := h i (Nat.le_add_right _ _)
  intro j hj
  obtain ⟨a, he⟩ := e.surjective ⟨j, hj⟩
  have hz : w a = 0 := congrFun hw a
  have he' : (e a).1 = j := congrArg Subtype.val he
  rw [← he']
  have hcv := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (ha0 _))
  exact (mul_eq_zero.mp hcv).resolve_right (hv _)

-- 全是普通列时，从第零行开始即可。
lemma regularIndependent (ha : Function.Injective alpha) (ha0 : ∀ i, alpha i ≠ 0)
    (hv : ∀ i, v i ≠ 0) {S : Finset (Fin n)} (hs : S.card ≤ k)
    (hreg : ∀ j : S, j.1.val < n - 1) :
    LinearIndependent F (fun j : S => fun i : Fin k =>
      Audit.A9116.mgrsGenOne k n alpha v eta i j.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  apply regularCoeffs (eta := eta) ha ha0 hv Finset.univ 0 (k := k)
    (by simpa using hs) (fun b _ => hreg b) c _ j (Finset.mem_univ j)
  intro i _
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc i

-- 若选入末列，次数至少为二的行在该列全为零，剩余列用上面的结论。
-- 最后再看第零行，单独确定末列的系数。
lemma smallIndependent (ha : Function.Injective alpha) (ha0 : ∀ i, alpha i ≠ 0)
    (hv : ∀ i, v i ≠ 0) (hk : 2 ≤ k) (S : Finset (Fin n)) (hs : S.card = k - 1) :
    LinearIndependent F (fun j : S => fun i : Fin k =>
      Audit.A9116.mgrsGenOne k n alpha v eta i j.1) := by
  by_cases hreg : ∀ j : S, j.1.val < n - 1
  · exact regularIndependent ha ha0 hv (le_trans hs.le (Nat.sub_le _ _)) hreg
  obtain ⟨z, hz⟩ := not_forall.mp hreg
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hrow (i : Fin k) :
      ∑ j : S, c j * Audit.A9116.mgrsGenOne k n alpha v eta i j.1 = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc i
  let T := (Finset.univ : Finset S).erase z
  have hsize : 2 + T.card ≤ k := by
    simp only [T, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
      Fintype.card_coe]
    omega
  have hreg' : ∀ j ∈ T, j.1.val < n - 1 := by
    intro j hj
    have hne : j.1.val ≠ z.1.val :=
      fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext (Fin.ext h))
    omega
  have hzero : ∀ j ∈ T, c j = 0 := by
    apply regularCoeffs (eta := eta) ha ha0 hv T 2 hsize hreg' c
    intro i hi
    refine (Finset.sum_erase Finset.univ ?_).trans (hrow i)
    have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    simp [Audit.A9116.mgrsGenOne, hz, hi0, hi1]
  have hother (j : S) (hj : j ≠ z) : c j = 0 :=
    hzero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  intro j
  by_cases hj : j = z
  · subst j
    have h0 := hrow ⟨0, by omega⟩
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
      (fun b _ hb => by rw [hother b hb, zero_mul])] at h0
    simpa [Audit.A9116.mgrsGenOne, hz, hv z.1] using h0
  · exact hother j hj

-- 任取 k + 1 列，去掉可能出现的末列后仍可取出 k 个普通列。
-- 它们线性无关，数目等于空间维数，故原来的列也张成整个空间。
lemma largeSurjective (ha : Function.Injective alpha) (ha0 : ∀ i, alpha i ≠ 0)
    (hv : ∀ i, v i ≠ 0) (hk : 2 ≤ k) (hkn : k ≤ n)
    (S : Finset (Fin n)) (hs : S.card = k + 1) :
    Function.Surjective (fun c : S → F =>
      fun i : Fin k => ∑ j : S, c j * Audit.A9116.mgrsGenOne k n alpha v eta i j.1) := by
  let z : Fin n := ⟨n - 1, by omega⟩
  have hcard : k ≤ (S.erase z).card := by
    by_cases hz : z ∈ S
    · rw [Finset.card_erase_of_mem hz, hs]
      exact le_rfl
    · rw [Finset.erase_eq_of_notMem hz, hs]
      exact Nat.le_succ _
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq hcard
  have hreg : ∀ j : T, j.1.val < n - 1 := by
    intro j
    have hne : j.1.val ≠ n - 1 := fun h => (Finset.mem_erase.mp (hT j.2)).1 (Fin.ext h)
    omega
  let col := fun (j : Fin n) (i : Fin k) => Audit.A9116.mgrsGenOne k n alpha v eta i j
  have hind : LinearIndependent F (fun j : T => col j.1) :=
    regularIndependent ha ha0 hv ht.le hreg
  have : Nonempty T := (Finset.card_pos.mp (show 0 < T.card by omega)).to_subtype
  have hspan : Submodule.span F (Set.range fun j : T => col j.1) = ⊤ :=
    hind.span_eq_top_of_card_eq_finrank (by simp [ht])
  have hsub : (Set.range fun j : T => col j.1) ⊆ Set.range fun j : S => col j.1 := by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.1, (Finset.mem_erase.mp (hT j.2)).2⟩, rfl⟩
  intro y
  have hy : y ∈ Submodule.span F (Set.range fun j : S => col j.1) :=
    Submodule.span_mono hsub (by rw [hspan]; exact Submodule.mem_top)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
  refine ⟨c, ?_⟩
  funext i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] using congrFun hc i

-- 若全称的线性无关条件不成立，其反例正好给出引理 2.1 所需的相关列组。
-- [REPAIR] SAFE_GENERALIZATION: 原文第 256 行要求 n 个点互异，第 258 行只在前 n−1 个点求值。故省去 α_n 及其互异条件。由第 381 行，前 n−1 个点均非零，补 α_n = 0 即可恢复原假设，所得码不变。
-- [REPAIR] TYPO_FIX: 第 260 行的 v_{n+1} 是下标笔误。第 256 行只给出 n 个非零乘子，第 258 行末坐标用 v_n，故按 v_n ≠ 0 处理。
-- [REPAIR] SAFE_GENERALIZATION: 引理 2.1 的列判据沿用名义参数 k。若 k = n，则没有 k+1 列。若全部 k 列相关而任意 k−1 列独立，秩恰为 k−1。取行基不改变列间的线性关系，故按实际维数 k−1 由引理 2.1(2) 得到 MDS，原析取仍成立。
theorem prove_claim_1 : Audit.A9116.claim_1 := by
  intro q n k F _ _ _ _ hk hkn _ alpha v eta ha ha0 hv
  by_cases hm : Audit.A9116.isMDSOne (Audit.A9116.mgrsGenOne k n alpha v eta)
  · exact Or.inl hm
  · right
    refine ⟨smallIndependent ha ha0 hv hk, ?_, largeSurjective ha ha0 hv hk hkn⟩
    unfold Audit.A9116.isMDSOne at hm
    obtain ⟨S, hS⟩ := not_forall.mp hm
    exact ⟨S, not_imp.mp hS⟩

end Sub.S10671
