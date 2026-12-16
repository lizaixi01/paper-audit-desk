import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5082

open scoped BigOperators

/-- An abstract simplicial complex on vertex set Fin n, closed under nonempty subsets. -/
structure SimplicialComplex (n : ℕ) where
  simplices : Finset (Finset (Fin n))
  down_closed : ∀ τ ∈ simplices, ∀ σ ⊆ τ, σ.Nonempty → σ ∈ simplices

/-- The k-simplices of K, i.e., (k + 1)-element sets in K. -/
def SimplicialComplex.simplicesOfDim {n : ℕ} (K : SimplicialComplex n) (k : ℕ) :
    Finset (Finset (Fin n)) :=
  K.simplices.filter (fun s => s.card = k + 1)

/-- The clique complex K_G of an undirected graph G on Fin n. -/
noncomputable def cliqueComplex {n : ℕ} (G : SimpleGraph (Fin n)) : SimplicialComplex n where
  simplices :=
    letI := Classical.decPred (fun s : Finset (Fin n) => s.Nonempty ∧ G.IsClique (s : Set (Fin n)))
    Finset.univ.filter (fun s : Finset (Fin n) => s.Nonempty ∧ G.IsClique (s : Set (Fin n)))
  down_closed := by
    intro τ hτ σ hστ hσne
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact ⟨hσne, fun x hx y hy hxy => hτ.2 (hστ hx) (hστ hy) hxy⟩

/-- The 3-clique complex K_G^3 = (V, E, T(E)) of an undirected graph G on Fin n. -/
noncomputable def cliqueComplex3 {n : ℕ} (G : SimpleGraph (Fin n)) : SimplicialComplex n where
  simplices :=
    letI := Classical.decPred
      (fun s : Finset (Fin n) => s.Nonempty ∧ s.card ≤ 3 ∧ G.IsClique (s : Set (Fin n)))
    Finset.univ.filter
      (fun s : Finset (Fin n) => s.Nonempty ∧ s.card ≤ 3 ∧ G.IsClique (s : Set (Fin n)))
  down_closed := by
    intro τ hτ σ hστ hσne
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact ⟨hσne, le_trans (Finset.card_le_card hστ) hτ.2.1,
      fun x hx y hy hxy => hτ.2.2 (hστ hx) (hστ hy) hxy⟩

/-- Space C^k(K, ℝ) of k-dimensional cochains on K (Definition 4.1). -/
def Cochain {n : ℕ} (K : SimplicialComplex n) (k : ℕ) :
    Submodule ℝ ((Fin (k + 1) → Fin n) → ℝ) where
  carrier := {f |
    (∀ (t : Fin (k + 1) → Fin n) (σ : Equiv.Perm (Fin (k + 1))),
      f (t ∘ σ) = (Equiv.Perm.sign σ : ℝ) * f t) ∧
    (∀ (t : Fin (k + 1) → Fin n),
      Finset.image t Finset.univ ∉ K.simplicesOfDim k → f t = 0)}
  add_mem' := by
    intro f g hf hg
    refine ⟨fun t σ => ?_, fun t ht => ?_⟩
    · simp [hf.1 t σ, hg.1 t σ, mul_add]
    · simp [hf.2 t ht, hg.2 t ht]
  zero_mem' := by
    refine ⟨fun t σ => by simp, fun t _ => rfl⟩
  smul_mem' := by
    intro c f hf
    refine ⟨fun t σ => ?_, fun t ht => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hf.1 t σ]
      ring
    · simp [hf.2 t ht]

/-- Raw coboundary formula on (k + 2)-tuples of vertices (Definition 4.2). -/
noncomputable def coboundaryRaw {n : ℕ} (K : SimplicialComplex n) (k : ℕ)
    (f : (Fin (k + 1) → Fin n) → ℝ) (t : Fin (k + 2) → Fin n) : ℝ :=
  if Finset.image t Finset.univ ∈ K.simplicesOfDim (k + 1) then
    ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * f (t ∘ j.succAbove)
  else 0

lemma succAbove_val_eq {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    (j.succAbove i : ℕ) = if (i : ℕ) < (j : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  by_cases h : i.castSucc < j
  · have h' : (i : ℕ) < (j : ℕ) := h
    rw [Fin.succAbove_of_castSucc_lt j i h]
    simp [h']
  · have hle : j ≤ i.castSucc := le_of_not_gt h
    have h' : ¬ ((i : ℕ) < (j : ℕ)) := h
    rw [Fin.succAbove_of_le_castSucc j i hle]
    simp [h']

lemma swap_fin_val {m : ℕ} (a b x : Fin m) :
    ((Equiv.swap a b x : Fin m) : ℕ) =
      if (x : ℕ) = (a : ℕ) then (b : ℕ) else if (x : ℕ) = (b : ℕ) then (a : ℕ) else (x : ℕ) := by
  by_cases h1 : x = a
  · subst h1
    simp [Equiv.swap_apply_left]
  · have h1' : (x : ℕ) ≠ (a : ℕ) := fun h => h1 (Fin.ext h)
    by_cases h2 : x = b
    · subst h2
      simp [Equiv.swap_apply_right, h1']
    · have h2' : (x : ℕ) ≠ (b : ℕ) := fun h => h2 (Fin.ext h)
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1', h2']

lemma coboundaryRaw_swap_succ {n : ℕ} (K : SimplicialComplex n) (k : ℕ)
    (f : Cochain K k) (t : Fin (k + 2) → Fin n) (r : Fin (k + 1)) :
    coboundaryRaw K k f.1 (t ∘ Equiv.swap r.castSucc r.succ) = -coboundaryRaw K k f.1 t := by
  have himg :
      Finset.image (t ∘ Equiv.swap r.castSucc r.succ) Finset.univ =
        Finset.image t Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Equiv.swap r.castSucc r.succ a, rfl⟩
    · rintro ⟨a, rfl⟩
      refine ⟨Equiv.swap r.castSucc r.succ a, ?_⟩
      simp
  unfold coboundaryRaw
  rw [himg]
  split_ifs with hmem
  · rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.swap r.castSucc r.succ) _ _ (fun j => ?_)
    by_cases hj1 : j = r.castSucc
    · subst hj1
      have hcomp :
          (t ∘ Equiv.swap r.castSucc r.succ) ∘ r.castSucc.succAbove = t ∘ r.succ.succAbove := by
        funext i
        simp only [Function.comp_apply]
        congr 1
        apply Fin.ext
        rw [swap_fin_val, succAbove_val_eq, succAbove_val_eq]
        simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      rw [Equiv.swap_apply_left, hcomp]
      simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
      ring
    · by_cases hj2 : j = r.succ
      · subst hj2
        have hcomp :
            (t ∘ Equiv.swap r.castSucc r.succ) ∘ r.succ.succAbove = t ∘ r.castSucc.succAbove := by
          funext i
          simp only [Function.comp_apply]
          congr 1
          apply Fin.ext
          rw [swap_fin_val, succAbove_val_eq, succAbove_val_eq]
          simp only [Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> omega
        rw [Equiv.swap_apply_right, hcomp]
        simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
        have hj1' : (j : ℕ) ≠ (r : ℕ) := fun h => hj1 (Fin.ext h)
        have hj2' : (j : ℕ) ≠ (r : ℕ) + 1 := fun h => hj2 (Fin.ext h)
        by_cases hjlt : (j : ℕ) < (r : ℕ)
        · let a : Fin (k + 1) := ⟨r.1 - 1, by omega⟩
          let b : Fin (k + 1) := r
          have hab : a ≠ b := by
            intro h
            have := congrArg Fin.val h
            dsimp [a, b] at this
            omega
          have hcomp :
              (t ∘ Equiv.swap r.castSucc r.succ) ∘ j.succAbove =
                (t ∘ j.succAbove) ∘ Equiv.swap a b := by
            funext i
            simp only [Function.comp_apply]
            congr 1
            apply Fin.ext
            rw [swap_fin_val, succAbove_val_eq, succAbove_val_eq, swap_fin_val]
            simp only [a, b, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> omega
          rw [hcomp, f.2.1 (t ∘ j.succAbove) (Equiv.swap a b), Equiv.Perm.sign_swap hab]
          simp
        · have hjgt : (r : ℕ) + 1 < (j : ℕ) := by omega
          let a : Fin (k + 1) := r
          let b : Fin (k + 1) := ⟨r.1 + 1, by omega⟩
          have hab : a ≠ b := by
            intro h
            have := congrArg Fin.val h
            dsimp [a, b] at this
            omega
          have hcomp :
              (t ∘ Equiv.swap r.castSucc r.succ) ∘ j.succAbove =
                (t ∘ j.succAbove) ∘ Equiv.swap a b := by
            funext i
            simp only [Function.comp_apply]
            congr 1
            apply Fin.ext
            rw [swap_fin_val, succAbove_val_eq, succAbove_val_eq, swap_fin_val]
            simp only [a, b, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> omega
          rw [hcomp, f.2.1 (t ∘ j.succAbove) (Equiv.swap a b), Equiv.Perm.sign_swap hab]
          simp
  · simp

lemma coboundaryRaw_swap {n : ℕ} (K : SimplicialComplex n) (k : ℕ)
    (f : Cochain K k) (t : Fin (k + 2) → Fin n) (a b : Fin (k + 2)) (hab : a ≠ b) :
    coboundaryRaw K k f.1 (t ∘ Equiv.swap a b) = -coboundaryRaw K k f.1 t := by
  suffices h : ∀ d : ℕ, ∀ x y : Fin (k + 2), y.1 = x.1 + d + 1 →
      ∀ s : Fin (k + 2) → Fin n,
        coboundaryRaw K k f.1 (s ∘ Equiv.swap x y) = -coboundaryRaw K k f.1 s by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact h (b.1 - a.1 - 1) a b (by omega) t
    · rw [Equiv.swap_comm]
      exact h (a.1 - b.1 - 1) b a (by omega) t
  intro d
  induction d with
  | zero =>
    intro x y hxy s
    have hxlt : x.1 < k + 1 := by omega
    let r : Fin (k + 1) := ⟨x.1, hxlt⟩
    have hx : x = r.castSucc := by ext; rfl
    have hy : y = r.succ := by ext; simpa [r] using hxy
    rw [hx, hy]
    exact coboundaryRaw_swap_succ K k f s r
  | succ d ih =>
    intro x y hxy s
    have hmlt : x.1 + d + 1 < k + 2 := by omega
    let m : Fin (k + 2) := ⟨x.1 + d + 1, hmlt⟩
    have hmlt' : m.1 < k + 1 := by simp only [m]; omega
    let r : Fin (k + 1) := ⟨m.1, hmlt'⟩
    have hm : m = r.castSucc := by ext; rfl
    have hy : y = r.succ := by ext; simp only [r, m, Fin.val_succ]; omega
    have hconj : Equiv.swap x y = Equiv.swap m y * Equiv.swap x m * Equiv.swap m y := by
      ext z
      have hxm : x ≠ m := by intro h; have := congrArg Fin.val h; dsimp [m] at this; omega
      have hmy : m ≠ y := by intro h; have := congrArg Fin.val h; dsimp [m] at this; omega
      have hxy' : x ≠ y := by intro h; have := congrArg Fin.val h; omega
      by_cases hzx : z = x
      · subst hzx
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxm hxy', Equiv.swap_apply_left]
      · by_cases hzy : z = y
        · subst hzy
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hxm hxy']
        · by_cases hzm : z = m
          · subst hzm
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy') (Ne.symm hmy)]
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy,
              Equiv.swap_apply_of_ne_of_ne hzm hzy, Equiv.swap_apply_of_ne_of_ne hzx hzm]
    have hcomp1 :
        s ∘ (Equiv.swap m y * Equiv.swap x m * Equiv.swap m y) =
          ((s ∘ Equiv.swap m y) ∘ Equiv.swap x m) ∘ Equiv.swap m y := rfl
    rw [hconj, hcomp1, hm, hy, coboundaryRaw_swap_succ, ← hm, ih x m rfl, hm,
      coboundaryRaw_swap_succ]
    ring

lemma coboundaryRaw_mem {n : ℕ} (K : SimplicialComplex n) (k : ℕ) (f : Cochain K k) :
    coboundaryRaw K k f.1 ∈ Cochain K (k + 1) := by
  refine ⟨fun t σ => ?_, fun t ht => ?_⟩
  · revert t
    refine Equiv.Perm.swap_induction_on σ ?_ ?_
    · intro t; simp
    · intro τ a b hab ih t
      have hcomp : t ∘ (Equiv.swap a b * τ) = (t ∘ Equiv.swap a b) ∘ τ := rfl
      rw [hcomp, ih (t ∘ Equiv.swap a b), coboundaryRaw_swap K k f t a b hab,
        map_mul, Equiv.Perm.sign_swap hab]
      simp only [Units.val_mul, Int.cast_mul, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one]
      ring
  · unfold coboundaryRaw
    simp [ht]

/-- The k-th coboundary operator δ_k : C^k(K, ℝ) → C^{k+1}(K, ℝ) (Definition 4.2). -/
noncomputable def coboundary {n : ℕ} (K : SimplicialComplex n) (k : ℕ) :
    Cochain K k →ₗ[ℝ] Cochain K (k + 1) where
  toFun f := ⟨coboundaryRaw K k f.1, coboundaryRaw_mem K k f⟩
  map_add' f g := by
    apply Subtype.ext
    funext t
    change coboundaryRaw K k (f.1 + g.1) t = coboundaryRaw K k f.1 t + coboundaryRaw K k g.1 t
    unfold coboundaryRaw
    split_ifs
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · simp
  map_smul' c f := by
    apply Subtype.ext
    funext t
    change coboundaryRaw K k (c • f.1) t = c * coboundaryRaw K k f.1 t
    unfold coboundaryRaw
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    · simp

/-- Real inner product on a real vector space E. -/
structure InnerProd (E : Type*) [AddCommGroup E] [Module ℝ E] where
  inner : E → E → ℝ
  symm : ∀ x y : E, inner y x = inner x y
  nonneg : ∀ x : E, 0 ≤ inner x x
  definite : ∀ x : E, inner x x = 0 → x = 0
  add_left : ∀ x y z : E, inner (x + y) z = inner x z + inner y z
  smul_left : ∀ (c : ℝ) (x y : E), inner (c • x) y = c * inner x y

/-- Riesz map E →ₗ[ℝ] Dual ℝ E induced by a real inner product. -/
def InnerProd.toDual {E : Type*} [AddCommGroup E] [Module ℝ E] (ip : InnerProd E) :
    E →ₗ[ℝ] Module.Dual ℝ E where
  toFun y :=
    { toFun := fun x => ip.inner x y
      map_add' := fun x1 x2 => ip.add_left x1 x2 y
      map_smul' := fun c x => by simpa [smul_eq_mul] using ip.smul_left c x y }
  map_add' y1 y2 := by
    ext x
    change ip.inner x (y1 + y2) = ip.inner x y1 + ip.inner x y2
    rw [← ip.symm x (y1 + y2), ip.add_left, ip.symm x y1, ip.symm x y2]
  map_smul' c y := by
    ext x
    change ip.inner x (c • y) = c * ip.inner x y
    rw [← ip.symm x (c • y), ip.smul_left, ip.symm x y]

/-- Riesz isomorphism E ≃ₗ[ℝ] Dual ℝ E on a finite-dimensional real vector space. -/
noncomputable def InnerProd.toDualEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (ip : InnerProd E) : E ≃ₗ[ℝ] Module.Dual ℝ E :=
  ip.toDual.linearEquivOfInjective (by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h0 : ip.toDual y y = 0 := by rw [hy]; rfl
    exact ip.definite y h0) Subspace.dual_finrank_eq.symm

/-- Adjoint T* : F →ₗ[ℝ] E of a linear map T : E →ₗ[ℝ] F with respect to inner products ipE, ipF. -/
noncomputable def InnerProd.adjoint {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F) (T : E →ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  ipE.toDualEquiv.symm.toLinearMap.comp (T.dualMap.comp ipF.toDual)

/-- The adjoint coboundary operator δ_k* : C^{k+1}(K, ℝ) → C^k(K, ℝ) for inner products on C^m. -/
noncomputable def coboundaryAdjoint {n : ℕ} (K : SimplicialComplex n)
    (ip : ∀ m : ℕ, InnerProd (Cochain K m)) (k : ℕ) :
    Cochain K (k + 1) →ₗ[ℝ] Cochain K k :=
  InnerProd.adjoint (ip k) (ip (k + 1)) (coboundary K k)

/-- The k-dimensional combinatorial Laplacian Δ_k (Definition 4.5). -/
noncomputable def laplacian {n : ℕ} (K : SimplicialComplex n)
    (ip : ∀ m : ℕ, InnerProd (Cochain K m)) :
    (k : ℕ) → Cochain K k →ₗ[ℝ] Cochain K k
  | 0 => (coboundaryAdjoint K ip 0).comp (coboundary K 0)
  | k + 1 =>
    (coboundaryAdjoint K ip (k + 1)).comp (coboundary K (k + 1)) +
    (coboundary K k).comp (coboundaryAdjoint K ip k)

/-- Image of δ_{k-1} in C^k(K, ℝ) (zero subspace when k = 0). -/
noncomputable def prevCoboundaryRange {n : ℕ} (K : SimplicialComplex n) :
    (k : ℕ) → Submodule ℝ (Cochain K k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (coboundary K k)

/-- Kernel of δ_{k-1}* in C^k(K, ℝ) (whole space when k = 0). -/
noncomputable def prevAdjointKer {n : ℕ} (K : SimplicialComplex n)
    (ip : ∀ m : ℕ, InnerProd (Cochain K m)) :
    (k : ℕ) → Submodule ℝ (Cochain K k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (coboundaryAdjoint K ip k)

/-- The k-th Betti number β_k(K) = dim_ℝ H^k(K, ℝ) = dim_ℝ (ker δ_k) - dim_ℝ (im δ_{k-1}). -/
noncomputable def bettiNumber {n : ℕ} (K : SimplicialComplex n) : ℕ → ℕ
  | 0 => Module.finrank ℝ (LinearMap.ker (coboundary K 0))
  | k + 1 =>
    Module.finrank ℝ (LinearMap.ker (coboundary K (k + 1))) -
      Module.finrank ℝ (LinearMap.range (coboundary K k))

/-- Standard unweighted Euclidean inner product on C^m(K, ℝ): ∑_{σ ∈ Σ_m} f(σ) g(σ). -/
noncomputable def unweightedInnerProd {n : ℕ} (K : SimplicialComplex n) (m : ℕ) :
    InnerProd (Cochain K m) where
  inner f g := (1 / ((m + 1).factorial : ℝ)) * ∑ t : Fin (m + 1) → Fin n, f.1 t * g.1 t
  symm f g := by
    congr 1
    refine Finset.sum_congr rfl (fun t _ => mul_comm _ _)
  nonneg f := by
    apply mul_nonneg
    · positivity
    · exact Finset.sum_nonneg (fun t _ => mul_self_nonneg _)
  definite f hf := by
    have hsum : ∑ t : Fin (m + 1) → Fin n, f.1 t * f.1 t = 0 := by
      have h1 : (1 / ((m + 1).factorial : ℝ)) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hf).resolve_left h1
    apply Subtype.ext
    funext t
    have hterm : f.1 t * f.1 t = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_self_nonneg (f.1 s))).mp hsum t
        (Finset.mem_univ t)
    exact mul_self_eq_zero.mp hterm
  add_left f g h := by
    simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  smul_left c f g := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring

/-- Weighted inner product on C^1(K, ℝ): ⟨X, Y⟩_w = ∑_{{i,j} ∈ E} w_{ij} X_{ij} Y_{ij}. -/
noncomputable def weightedInnerProd1 {n : ℕ} (K : SimplicialComplex n)
    (w : Fin n → Fin n → ℝ)
    (hw_pos : ∀ i j : Fin n, ({i, j} : Finset (Fin n)) ∈ K.simplicesOfDim 1 → 0 < w i j) :
    InnerProd (Cochain K 1) where
  inner X Y := (1 / 2 : ℝ) * ∑ t : Fin 2 → Fin n, w (t 0) (t 1) * X.1 t * Y.1 t
  symm X Y := by
    congr 1
    refine Finset.sum_congr rfl (fun t _ => by ring)
  nonneg X := by
    apply mul_nonneg (by norm_num)
    refine Finset.sum_nonneg (fun t _ => ?_)
    by_cases hmem : Finset.image t Finset.univ ∈ K.simplicesOfDim 1
    · have himg : Finset.image t Finset.univ = ({t 0, t 1} : Finset (Fin n)) := by
        ext x
        simp [Fin.exists_fin_two, eq_comm]
      rw [himg] at hmem
      have hw := le_of_lt (hw_pos (t 0) (t 1) hmem)
      have hsq : 0 ≤ X.1 t * X.1 t := mul_self_nonneg _
      nlinarith
    · rw [X.2.2 t hmem]
      simp
  definite X hX := by
    have hsum : ∑ t : Fin 2 → Fin n, w (t 0) (t 1) * X.1 t * X.1 t = 0 := by
      have h1 : (1 / 2 : ℝ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hX).resolve_left h1
    have hnn : ∀ t ∈ (Finset.univ : Finset (Fin 2 → Fin n)),
        0 ≤ w (t 0) (t 1) * X.1 t * X.1 t := by
      intro t _
      by_cases hmem : Finset.image t Finset.univ ∈ K.simplicesOfDim 1
      · have himg : Finset.image t Finset.univ = ({t 0, t 1} : Finset (Fin n)) := by
          ext x
          simp [Fin.exists_fin_two, eq_comm]
        rw [himg] at hmem
        have hw := le_of_lt (hw_pos (t 0) (t 1) hmem)
        have hsq : 0 ≤ X.1 t * X.1 t := mul_self_nonneg _
        nlinarith
      · rw [X.2.2 t hmem]
        simp
    apply Subtype.ext
    funext t
    by_cases hmem : Finset.image t Finset.univ ∈ K.simplicesOfDim 1
    · have himg : Finset.image t Finset.univ = ({t 0, t 1} : Finset (Fin n)) := by
        ext x
        simp [Fin.exists_fin_two, eq_comm]
      have hw : 0 < w (t 0) (t 1) := hw_pos (t 0) (t 1) (himg ▸ hmem)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum t (Finset.mem_univ t)
      have hmul : w (t 0) (t 1) * (X.1 t * X.1 t) = 0 := by linarith
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hw))
    · exact X.2.2 t hmem
  add_left X Y Z := by
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun t _ => by ring)
  smul_left c X Y := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => by ring)

/-- Family of inner products from Section 5.1: weighted on C^1, unweighted on C^0, C^2, ... -/
noncomputable def weightedGraphInnerProd {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℝ)
    (hw_pos : ∀ i j : Fin n, G.Adj i j → 0 < w i j) :
    ∀ m : ℕ, InnerProd (Cochain (cliqueComplex G) m)
  | 1 => weightedInnerProd1 (cliqueComplex G) w (by
      intro i j hmem
      classical
      simp only [SimplicialComplex.simplicesOfDim, cliqueComplex, Finset.mem_filter,
        Finset.mem_univ, true_and] at hmem
      have hne : i ≠ j := by
        intro h
        subst h
        simp at hmem
      have hclq := hmem.1.2
      exact hw_pos i j (hclq (by simp) (by simp) hne))
  | m => unweightedInnerProd (cliqueComplex G) m

/-- Combinatorial divergence operator div = -δ_0* (Definition 4.3). -/
noncomputable def divergence {n : ℕ} (K : SimplicialComplex n)
    (ip : ∀ m : ℕ, InnerProd (Cochain K m)) :
    Cochain K 1 →ₗ[ℝ] Cochain K 0 :=
  -(coboundaryAdjoint K ip 0)

/-- Standard basis 0-cochain at vertex j on a clique complex. -/
noncomputable def basis0 {n : ℕ} (G : SimpleGraph (Fin n)) (j : Fin n) :
    Cochain (cliqueComplex G) 0 :=
  ⟨fun t => if t 0 = j then 1 else 0, by
    refine ⟨fun t σ => ?_, fun t ht => ?_⟩
    · have hσ : σ = 1 := by
        ext i
        have h1 : (σ i : ℕ) < 1 := (σ i).2
        have h2 : (i : ℕ) < 1 := i.2
        omega
      subst hσ
      simp only [map_one, Units.val_one, Int.cast_one, one_mul]
      rfl
    · exfalso
      apply ht
      classical
      have himg : Finset.image t Finset.univ = ({t 0} : Finset (Fin n)) := by
        ext x
        simp [eq_comm]
      rw [himg]
      simp [SimplicialComplex.simplicesOfDim, cliqueComplex]⟩

/-- The four Penrose axioms defining the Moore-Penrose pseudoinverse on inner product spaces. -/
def IsMoorePenrose {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F)
    (T : E →ₗ[ℝ] F) (T_dag : F →ₗ[ℝ] E) : Prop :=
  T.comp (T_dag.comp T) = T ∧
  T_dag.comp (T.comp T_dag) = T_dag ∧
  (∀ y1 y2 : F, ipF.inner (T (T_dag y1)) y2 = ipF.inner y1 (T (T_dag y2))) ∧
  (∀ x1 x2 : E, ipE.inner (T_dag (T x1)) x2 = ipE.inner x1 (T_dag (T x2)))

/-- Characterization of orthogonal projection of x onto subspace U with respect to inner product ipE. -/
def IsOrthogonalProj {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ipE : InnerProd E) (U : Submodule ℝ E) (x p : E) : Prop :=
  p ∈ U ∧ ∀ u ∈ U, ipE.inner (x - p) u = 0

/-- Erdős-Rényi probability Pr_{G ~ G(n, p)}[P G] on SimpleGraph (Fin n). -/
noncomputable def erProb (n : ℕ) (p : ℝ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  letI := Classical.decPred P
  ∑ G : SimpleGraph (Fin n),
    letI := Classical.decRel G.Adj
    if P G then
      p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card)
    else 0

/-- Weighted l1-norm on edge flows: ‖Z‖_{1,w} = ∑_{{i,j} ∈ E} w_{ij} |Z_{ij}|. -/
noncomputable def l1NormWeighted {n : ℕ} (w : Fin n → Fin n → ℝ)
    (Z : (Fin 2 → Fin n) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, w i j * |Z ![i, j]|

/-- Unweighted l1-norm on edge flows: ‖Z‖_1 = ∑_{{i,j} ∈ E} |Z_{ij}|. -/
noncomputable def l1NormUnweighted {n : ℕ} (Z : (Fin 2 → Fin n) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |Z ![i, j]|

/-- Binary sign function from Section 2: sign(x) = 1 if x ≥ 0, -1 if x < 0. -/
noncomputable def binarySign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Skew-symmetric permutation matrix P^σ_{ij} = sign(σ(j) - σ(i)) for i ≠ j, 0 for i = j. -/
noncomputable def permSkewMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  if i = j then 0 else binarySign ((σ j : ℝ) - (σ i : ℝ))

/-- Space A of n × n real skew-symmetric matrices. -/
def SkewMat (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {X | ∀ i j : Fin n, X i j = -X j i}

/-- Kemeny model class M_K from Theorem 7.1 (i). -/
def kemenyClass (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {X ∈ SkewMat n | ∃ s : Fin n → ℝ, ∀ i j : Fin n, i ≠ j → X i j = binarySign (s j - s i)}

/-- Convex hull K_1 of skew-symmetric permutation matrices from Theorem 7.1 (ii). -/
def kemenyPolytope (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {X | ∃ μ : Equiv.Perm (Fin n) → ℝ,
    (∀ σ, 0 ≤ μ σ) ∧
    (∑ σ : Equiv.Perm (Fin n), μ σ = 1) ∧
    (∀ i j : Fin n, X i j = ∑ σ : Equiv.Perm (Fin n), μ σ * permSkewMatrix σ i j)}

/-- Transitive pairwise region K_2 as printed in Theorem 7.1 (iii). -/
def transitiveRegionPrinted {n : ℕ} (w : Fin n → Fin n → ℝ) : Set (Fin n → Fin n → ℝ) :=
  {X ∈ SkewMat n | ∃ s : Fin n → ℝ, ∀ i j : Fin n, 0 < w i j → 0 ≤ (s j - s i) * X i j}

/-- Feedback arc sets of the directed graph with edges {(i, j) | 0 < Ybar i j}. -/
def IsFeedbackArcSet {n : ℕ} (Ybar : Fin n → Fin n → ℝ) (F : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ F, 0 < Ybar e.1 e.2) ∧
  ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, 0 < Ybar i j → (i, j) ∉ F → σ i < σ j

/-- Pairwise ranking matrix Y^σ_{ij} = sign(σ(i) - σ(j)) for i ≠ j (Section 7.1). -/
noncomputable def permRanking {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  if i = j then 0 else binarySign ((σ i : ℝ) - (σ j : ℝ))

/-- Kemeny distance d_K(σ, τ) = (1/4) ∑_{i, j} |Y^σ_{ij} - Y^τ_{ij}| (Section 7.1). -/
noncomputable def kemenyDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |permRanking σ i j - permRanking τ i j|

/-- Total Kemeny objective ∑_α d_K(σ, τ_α) for a voting profile (eq. (33)). -/
noncomputable def kemenyObj {n m : ℕ} (profile : Fin m → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ α : Fin m, kemenyDist σ (profile α)

/-- Borda count score s_B(i) = -∑_{α, k} Y^α_{ik} (eq. (35)). -/
noncomputable def bordaScore {n m : ℕ} (profile : Fin m → Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  -∑ α : Fin m, ∑ k : Fin n, permRanking (profile α) i k

/-- Lemma 4.4 (Closedness): δ_{k+1} ∘ δ_k = 0. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (K : SimplicialComplex n) (k : ℕ),
    (coboundary K (k + 1)).comp (coboundary K k) = 0

/-- Lemma 4.6: Δ_k is positive semidefinite and dim ker(Δ_k) = β_k(K). -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (K : SimplicialComplex n)
    (ip : ∀ m : ℕ, InnerProd (Cochain K m)) (k : ℕ),
    (∀ f g : Cochain K k, (ip k).inner (laplacian K ip k f) g = (ip k).inner f (laplacian K ip k g)) ∧
    (∀ f : Cochain K k, 0 ≤ (ip k).inner f (laplacian K ip k f)) ∧
    Module.finrank ℝ (LinearMap.ker (laplacian K ip k)) = bettiNumber K k

/-- Theorem 4.7 (Hodge Decomposition Theorem). -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (K : SimplicialComplex n)
    (ip : ∀ m : ℕ, InnerProd (Cochain K m)) (k : ℕ),
    let U1 := prevCoboundaryRange K k
    let U2 := LinearMap.ker (laplacian K ip k)
    let U3 := LinearMap.range (coboundaryAdjoint K ip k)
    (∀ u ∈ U1, ∀ v ∈ U2, (ip k).inner u v = 0) ∧
    (∀ u ∈ U1, ∀ w ∈ U3, (ip k).inner u w = 0) ∧
    (∀ v ∈ U2, ∀ w ∈ U3, (ip k).inner v w = 0) ∧
    U1 ⊔ U2 ⊔ U3 = ⊤ ∧
    U2 = LinearMap.ker (coboundary K k) ⊓ prevAdjointKer K ip k

/-- Theorem 4.8 (Helmholtz Decomposition Theorem) on the clique complex K_G of an unweighted graph G. -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let K := cliqueComplex G
    let ip := fun m : ℕ => unweightedInnerProd K m
    let grad := coboundary K 0
    let curl := coboundary K 1
    let curl_adj := coboundaryAdjoint K ip 1
    let div := divergence K ip
    let Δ1 := laplacian K ip 1
    let U1 := LinearMap.range grad
    let U2 := LinearMap.ker Δ1
    let U3 := LinearMap.range curl_adj
    (∀ u ∈ U1, ∀ v ∈ U2, (ip 1).inner u v = 0) ∧
    (∀ u ∈ U1, ∀ w ∈ U3, (ip 1).inner u w = 0) ∧
    (∀ v ∈ U2, ∀ w ∈ U3, (ip 1).inner v w = 0) ∧
    U1 ⊔ U2 ⊔ U3 = ⊤ ∧
    U2 = LinearMap.ker curl ⊓ LinearMap.ker div

/-- Theorem 5.1 (i) as printed, including the printed diagonal entry ∑_i w_{ii} of [Δ_0]_{ij}. -/
def claim_5 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ)
    (_hw_sym : ∀ i j : Fin n, w i j = w j i)
    (_hw_nonneg : ∀ i j : Fin n, 0 ≤ w i j)
    (hw_edge : ∀ i j : Fin n, 0 < w i j ↔ G.Adj i j)
    (Ybar : Cochain (cliqueComplex G) 1),
    let K := cliqueComplex G
    let ip := weightedGraphInnerProd G w (fun i j h => (hw_edge i j).mpr h)
    let δ0 := coboundary K 0
    let div := divergence K ip
    let Δ0 := laplacian K ip 0
    (∀ s : Cochain K 0,
      (∀ s' : Cochain K 0,
        (ip 1).inner (δ0 s - Ybar) (δ0 s - Ybar) ≤
          (ip 1).inner (δ0 s' - Ybar) (δ0 s' - Ybar)) →
      Δ0 s = -div Ybar) ∧
    (∀ Δ0_dag : Cochain K 0 →ₗ[ℝ] Cochain K 0,
      IsMoorePenrose (ip 0) (ip 0) Δ0 Δ0_dag →
      let s_star := -(Δ0_dag (div Ybar))
      (∀ s' : Cochain K 0,
        (ip 1).inner (δ0 s_star - Ybar) (δ0 s_star - Ybar) ≤
          (ip 1).inner (δ0 s' - Ybar) (δ0 s' - Ybar)) ∧
      (∀ s : Cochain K 0,
        (∀ s' : Cochain K 0,
          (ip 1).inner (δ0 s - Ybar) (δ0 s - Ybar) ≤
            (ip 1).inner (δ0 s' - Ybar) (δ0 s' - Ybar)) →
        (ip 0).inner s_star s_star ≤ (ip 0).inner s s)) ∧
    (∀ i : Fin n,
      (div Ybar).1 ![i] =
        letI := Classical.decRel G.Adj
        ∑ j : Fin n, if G.Adj i j then w i j * Ybar.1 ![i, j] else 0) ∧
    (∀ i j : Fin n,
      (Δ0 (basis0 G j)).1 ![i] =
        letI := Classical.decRel G.Adj
        if j = i then ∑ k : Fin n, w k k
        else if G.Adj i j then -w i j
        else 0)

/-- Theorem 5.1 (ii): residual R* is divergence-free and decomposes orthogonally into curl and harmonic projections. -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ)
    (_hw_sym : ∀ i j : Fin n, w i j = w j i)
    (_hw_nonneg : ∀ i j : Fin n, 0 ≤ w i j)
    (hw_edge : ∀ i j : Fin n, 0 < w i j ↔ G.Adj i j)
    (Ybar : Cochain (cliqueComplex G) 1),
    let K := cliqueComplex G
    let ip := weightedGraphInnerProd G w (fun i j h => (hw_edge i j).mpr h)
    let δ0 := coboundary K 0
    let curl := coboundary K 1
    let curl_adj := coboundaryAdjoint K ip 1
    let div := divergence K ip
    let Δ0 := laplacian K ip 0
    let Δ1 := laplacian K ip 1
    (∃ Δ0_dag, IsMoorePenrose (ip 0) (ip 0) Δ0 Δ0_dag) ∧
    (∃ curl_dag, IsMoorePenrose (ip 1) (ip 2) curl curl_dag) ∧
    (∃ Δ1_dag, IsMoorePenrose (ip 1) (ip 1) Δ1 Δ1_dag) ∧
    (∀ Δ0_dag, IsMoorePenrose (ip 0) (ip 0) Δ0 Δ0_dag →
      let s_star := -(Δ0_dag (div Ybar))
      let R_star := Ybar - δ0 s_star
      div R_star = 0 ∧
      ∃ p_curl p_harm : Cochain K 1,
        IsOrthogonalProj (ip 1) (LinearMap.range curl_adj) Ybar p_curl ∧
        IsOrthogonalProj (ip 1) (LinearMap.ker Δ1) Ybar p_harm ∧
        R_star = p_curl + p_harm ∧
        (ip 1).inner p_curl p_harm = 0) ∧
    (∀ curl_dag, IsMoorePenrose (ip 1) (ip 2) curl curl_dag →
      ∀ X : Cochain K 1,
        IsOrthogonalProj (ip 1) (LinearMap.range curl_adj) X (curl_dag (curl X))) ∧
    (∀ Δ1_dag, IsMoorePenrose (ip 1) (ip 1) Δ1 Δ1_dag →
      ∀ X : Cochain K 1,
        IsOrthogonalProj (ip 1) (LinearMap.ker Δ1) X (X - Δ1_dag (Δ1 X)))

/-- Theorem 5.2: On the 3-clique complex K_G^3, if β_1(K_G^3) = 0 then every curl-free edge flow is a gradient flow. -/
def claim_7 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let K3 := cliqueComplex3 G
    bettiNumber K3 1 = 0 →
    ∀ X : Cochain K3 1,
      (∀ i j k : Fin n,
        ({i, j, k} : Finset (Fin n)) ∈ K3.simplicesOfDim 2 →
        (coboundary K3 1 X).1 ![i, j, k] = 0) →
      ∃ s : Cochain K3 0, X = coboundary K3 0 s

/-- Theorem 5.3 (Kahle 2006) as printed: β_1(K_G) = 0 a.a.s. outside 1/n^2 ≪ p ≪ 1/n. -/
def claim_8 : Prop :=
  ∀ p : ℕ → ℝ, (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
    (Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * p n) Filter.atTop (nhds 0) ∨
     Filter.Tendsto (fun n : ℕ => (n : ℝ) * p n) Filter.atTop Filter.atTop) →
    Filter.Tendsto
      (fun n : ℕ => erProb n (p n) (fun G => bettiNumber (cliqueComplex G) 1 = 0))
      Filter.atTop (nhds 1)

/-- Proposition 6.1: Strong LP duality for l1-projection onto gradient flows with positive symmetric weights. -/
def claim_9 : Prop :=
  ∀ (n : ℕ) (w : Fin n → Fin n → ℝ)
    (_hw_sym : ∀ i j : Fin n, w i j = w j i)
    (hw_pos : ∀ i j : Fin n, 0 < w i j)
    (Ybar : Cochain (cliqueComplex (⊤ : SimpleGraph (Fin n))) 1),
    let G : SimpleGraph (Fin n) := ⊤
    let K := cliqueComplex G
    let ip := weightedGraphInnerProd G w (fun i j _ => hw_pos i j)
    let grad := coboundary K 0
    let div := divergence K ip
    ∃ (s_opt : Cochain K 0) (X_opt : Cochain K 1),
      (∀ i j : Fin n, |X_opt.1 ![i, j]| ≤ 1) ∧
      div X_opt = 0 ∧
      (∀ s : Cochain K 0,
        l1NormWeighted w (grad s_opt - Ybar).1 ≤ l1NormWeighted w (grad s - Ybar).1) ∧
      (∀ X : Cochain K 1,
        (∀ i j : Fin n, |X.1 ![i, j]| ≤ 1) →
        div X = 0 →
        (ip 1).inner X Ybar ≤ (ip 1).inner X_opt Ybar) ∧
      l1NormWeighted w (grad s_opt - Ybar).1 = (ip 1).inner X_opt Ybar

/-- Proposition 6.2: Strong LP duality for unweighted l1-minimization onto curl flows. -/
def claim_10 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ)
    (_hw_sym : ∀ i j : Fin n, w i j = w j i)
    (_hw_nonneg : ∀ i j : Fin n, 0 ≤ w i j)
    (hw_edge : ∀ i j : Fin n, 0 < w i j ↔ G.Adj i j)
    (Rstar : Cochain (cliqueComplex G) 1),
    let K := cliqueComplex G
    let ip := weightedGraphInnerProd G w (fun i j h => (hw_edge i j).mpr h)
    let curl := coboundary K 1
    let curl_adj := coboundaryAdjoint K ip 1
    ∃ (Φ_opt : Cochain K 2) (X_opt : Cochain K 1),
      (∀ i j : Fin n, G.Adj i j → |X_opt.1 ![i, j]| ≤ (w i j)⁻¹) ∧
      curl X_opt = 0 ∧
      (∀ Φ : Cochain K 2,
        l1NormUnweighted (curl_adj Φ_opt - Rstar).1 ≤
          l1NormUnweighted (curl_adj Φ - Rstar).1) ∧
      (∀ X : Cochain K 1,
        (∀ i j : Fin n, G.Adj i j → |X.1 ![i, j]| ≤ (w i j)⁻¹) →
        curl X = 0 →
        (ip 1).inner X Rstar ≤ (ip 1).inner X_opt Rstar) ∧
      l1NormUnweighted (curl_adj Φ_opt - Rstar).1 = (ip 1).inner X_opt Rstar

/-- Theorem 7.1: Equivalence of the four optimization problems (i)-(iv) when Y^α_{ij} ∈ {±1}, with K_2 as printed. -/
def claim_11 : Prop :=
  ∀ (n m : ℕ)
    (w_alpha : Fin m → Fin n → Fin n → ℝ)
    (Y_alpha : Fin m → Fin n → Fin n → ℝ),
    (∀ α i j, w_alpha α i j = w_alpha α j i) →
    (∀ α i j, 0 ≤ w_alpha α i j) →
    (∀ α i, w_alpha α i i = 0) →
    (∀ α i j, Y_alpha α i j = -Y_alpha α j i) →
    (∀ α i j, i ≠ j → Y_alpha α i j = 1 ∨ Y_alpha α i j = -1) →
    let w : Fin n → Fin n → ℝ := fun i j => ∑ α : Fin m, w_alpha α i j
    let Ybar : Fin n → Fin n → ℝ :=
      fun i j => if 0 < w i j then (∑ α : Fin m, w_alpha α i j * Y_alpha α i j) / w i j else 0
    let obj_i : (Fin n → Fin n → ℝ) → ℝ :=
      fun X => ∑ α : Fin m, ∑ i : Fin n, ∑ j : Fin n, w_alpha α i j * (X i j - Y_alpha α i j) ^ 2
    let obj_ii : (Fin n → Fin n → ℝ) → ℝ :=
      fun X => (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, w i j * X i j * Ybar i j
    let obj_iii : (Fin n → Fin n → ℝ) → ℝ :=
      fun X => (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, w i j * |X i j - Ybar i j|
    let fasWeight : Finset (Fin n × Fin n) → ℝ :=
      fun F => ∑ e ∈ F, w e.1 e.2 * Ybar e.1 e.2
    ∃ (X1 X2 X3 : Fin n → Fin n → ℝ) (F : Finset (Fin n × Fin n)),
      X1 ∈ kemenyClass n ∧
      (∀ X ∈ kemenyClass n, obj_i X1 ≤ obj_i X) ∧
      X2 ∈ kemenyPolytope n ∧
      (∀ X ∈ kemenyPolytope n, obj_ii X ≤ obj_ii X2) ∧
      X3 ∈ transitiveRegionPrinted w ∧
      (∀ X ∈ transitiveRegionPrinted w, obj_iii X3 ≤ obj_iii X) ∧
      IsFeedbackArcSet Ybar F ∧
      (∀ F', IsFeedbackArcSet Ybar F' → fasWeight F ≤ fasWeight F') ∧
      obj_i X1 = (2 * ∑ α : Fin m, ∑ i : Fin n, ∑ j : Fin n, w_alpha α i j) - 4 * obj_ii X2 ∧
      obj_ii X2 =
        (∑ i : Fin n, ∑ j : Fin n, if 0 < Ybar i j then w i j * Ybar i j else 0) -
          2 * fasWeight F ∧
      obj_iii X3 = fasWeight F

/-- Theorem 7.2 (Saari-Merlin 2000) as printed: order constraints and realizability between Kemeny and Borda. -/
def claim_12 : Prop :=
  (∀ (n m : ℕ) (hn : 2 ≤ n) (_hm : 1 ≤ m)
      (profile : Fin m → Equiv.Perm (Fin n))
      (σ_K σ_B : Equiv.Perm (Fin n)),
      (∀ σ : Equiv.Perm (Fin n), σ ≠ σ_K → kemenyObj profile σ_K < kemenyObj profile σ) →
      (∀ i j : Fin n, σ_B i < σ_B j ↔ bordaScore profile j < bordaScore profile i) →
      let kWin := σ_K.symm ⟨0, by omega⟩
      let kLose := σ_K.symm ⟨n - 1, by omega⟩
      let bWin := σ_B.symm ⟨0, by omega⟩
      let bLose := σ_B.symm ⟨n - 1, by omega⟩
      σ_B kWin < σ_B kLose ∧ σ_K bWin < σ_K bLose) ∧
  (∀ (n : ℕ) (hn : 2 ≤ n) (σ_K σ_B : Equiv.Perm (Fin n)),
      let kWin := σ_K.symm ⟨0, by omega⟩
      let kLose := σ_K.symm ⟨n - 1, by omega⟩
      let bWin := σ_B.symm ⟨0, by omega⟩
      let bLose := σ_B.symm ⟨n - 1, by omega⟩
      σ_B kWin < σ_B kLose →
      σ_K bWin < σ_K bLose →
      ∃ (m : ℕ) (_hm : 1 ≤ m) (profile : Fin m → Equiv.Perm (Fin n)),
        (∀ σ : Equiv.Perm (Fin n), σ ≠ σ_K → kemenyObj profile σ_K < kemenyObj profile σ) ∧
        (∀ i j : Fin n, σ_B i < σ_B j ↔ bordaScore profile j < bordaScore profile i))

end Audit.A5082
