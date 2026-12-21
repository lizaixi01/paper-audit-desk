import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9127

-- Basic Euclidean vector, support, restriction, and matrix helpers

noncomputable def l2NormSq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (x i) ^ 2

noncomputable def l2Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (l2NormSq x)

def restrictVec {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (Ω : Finset ι) : ι → ℝ :=
  fun i => if i ∈ Ω then x i else 0

def subCols {ι κ : Type*} (Φ : Matrix κ ι ℝ) (Ω : Finset ι) : Matrix κ Ω ℝ :=
  fun r c => Φ r c.1

def IsMoorePenrose {κ τ : Type*} [Fintype κ] [Fintype τ]
    (A : Matrix κ τ ℝ) (P : Matrix τ κ ℝ) : Prop :=
  A * P * A = A ∧ P * A * P = P ∧
  (A * P).transpose = A * P ∧ (P * A).transpose = P * A

-- Union-of-subspaces and structured sparsity model definitions

structure SubspaceModel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  supports : Finset (Finset ι)
  supports_nonempty : supports.Nonempty

def inSubspaceModel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SubspaceModel ι) (x : ι → ℝ) : Prop :=
  ∃ Ω ∈ S.supports, ∀ i, i ∉ Ω → x i = 0

def subspaceOrderSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SubspaceModel ι) (B : ℕ) : Set (ι → ℝ) :=
  {x | ∃ f : Fin B → (ι → ℝ), (∀ r, inSubspaceModel S (f r)) ∧ x = ∑ r, f r}

def isSupportOfSubspaceOrderSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SubspaceModel ι) (B : ℕ) (Ω : Finset ι) : Prop :=
  ∃ T : Fin B → Finset ι, (∀ r, T r ∈ S.supports) ∧ Ω = Finset.univ.biUnion T

structure StructuredModel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  supports : ℕ → Finset (Finset ι)
  supports_nonempty : ∀ K, (supports K).Nonempty
  card_eq : ∀ K, K ≤ Fintype.card ι → ∀ Ω ∈ supports K, Ω.card = K
  supports_gt : ∀ K, Fintype.card ι < K → supports K = {Finset.univ}

def toSubspaceModel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (K : ℕ) : SubspaceModel ι where
  supports := M.supports K
  supports_nonempty := M.supports_nonempty K

def modelSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (K : ℕ) : Set (ι → ℝ) :=
  {x | inSubspaceModel (toSubspaceModel M K) x}

def orderSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (K B : ℕ) : Set (ι → ℝ) :=
  subspaceOrderSum (toSubspaceModel M K) B

def isSupportOfOrderSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (K B : ℕ) (Ω : Finset ι) : Prop :=
  isSupportOfSubspaceOrderSum (toSubspaceModel M K) B Ω

def HasSetRIP {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Set (ι → ℝ)) (Φ : Matrix κ ι ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x ∈ S, (1 - δ) * l2NormSq x ≤ l2NormSq (Matrix.mulVec Φ x) ∧
    l2NormSq (Matrix.mulVec Φ x) ≤ (1 + δ) * l2NormSq x

def IsBestApproxSet {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (approx : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ x, approx x ∈ S ∧ ∀ z ∈ S, l2Norm (x - approx x) ≤ l2Norm (x - z)

def IsModelApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (approx : (ι → ℝ) → ℕ → (ι → ℝ)) : Prop :=
  ∀ K, IsBestApproxSet (modelSet M K) (fun x => approx x K)

def residualSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (approx : (ι → ℝ) → ℕ → (ι → ℝ)) (j K : ℕ) : Set (ι → ℝ) :=
  {u | ∃ x, u = approx x (j * K) - approx x ((j - 1) * K)}

-- Binary wavelet tree model definitions

abbrev isRootedTree {N : ℕ} (S : Finset (Fin N)) : Prop :=
  ∀ k : Fin N, k ∈ S → k.1 ≠ 0 → ⟨(k.1 - 1) / 2, by omega⟩ ∈ S

def treeSupports (N K : ℕ) : Finset (Finset (Fin N)) :=
  if K ≤ N then
    ((Finset.univ : Finset (Fin N)).powersetCard K).filter (fun S => isRootedTree S)
  else
    {Finset.univ}

def treeModel (N : ℕ) : StructuredModel (Fin N) where
  supports := treeSupports N
  supports_nonempty := by
    intro K
    unfold treeSupports
    split_ifs with hK
    · refine ⟨Finset.univ.filter (fun i : Fin N => i.1 < K), ?_⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · have hcard : (Finset.univ.filter (fun i : Fin N => i.1 < K)).card =
            (Finset.range K).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_range.mpr hi.2
          · intro i₁ _ i₂ _ h
            exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
        simpa using hcard
      · intro k hk hne
        rw [Finset.mem_filter] at hk ⊢
        have hk2 : k.1 < K := hk.2
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
    · simp
  card_eq := by
    intro K hK Ω hΩ
    simp only [Fintype.card_fin] at hK
    unfold treeSupports at hΩ
    rw [if_pos hK, Finset.mem_filter, Finset.mem_powersetCard] at hΩ
    exact hΩ.1.2
  supports_gt := by
    intro K hK
    simp only [Fintype.card_fin] at hK
    unfold treeSupports
    rw [if_neg (by omega)]

-- =========================================================================
-- Claim 1 (Proposition 2): Faithful statement without nestedness S1 ⊆ S2
-- =========================================================================

/-- Proposition 2: For the binary wavelet tree model and 1 ≤ j ≤ ceil(N/K),
    the residual set R_{j,K} = { u = A(x, jK) - A(x, (j-1)K) | x ∈ ℝ^N }
    (without assuming nested optimal supports S₁ ⊆ S₂) is covered by at most
    (2e)^{K(2j+1)} / ((Kj+K+1)(Kj+1)) subspaces of dimension at most K. -/
def claim_1 : Prop :=
  ∀ (N K j : ℕ), 1 ≤ N → 1 ≤ K → 1 ≤ j → j ≤ (N + K - 1) / K →
    ∃ (approx : (Fin N → ℝ) → ℕ → (Fin N → ℝ)),
      IsModelApprox (treeModel N) approx ∧
      ∃ (F : Finset (Submodule ℝ (Fin N → ℝ))),
        (∀ W ∈ F, Module.finrank ℝ W ≤ K) ∧
        residualSet approx j K ⊆ ⋃ W ∈ F, (W : Set (Fin N → ℝ)) ∧
        (F.card : ℝ) ≤
          (2 * Real.exp 1) ^ (K * (2 * j + 1)) /
            (((K * j + K + 1 : ℕ) : ℝ) * ((K * j + 1 : ℕ) : ℝ))

private lemma l2NormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma l2Norm_le_iff {ι : Type*} [Fintype ι] {x y : ι → ℝ} :
    l2Norm x ≤ l2Norm y ↔ l2NormSq x ≤ l2NormSq y := by
  unfold l2Norm
  exact Real.sqrt_le_sqrt_iff (l2NormSq_nonneg y)

private lemma tree4_2_cases (Ω : Finset (Fin 4)) (hΩ : Ω ∈ treeSupports 4 2) :
    Ω = ({0, 1} : Finset (Fin 4)) ∨ Ω = ({0, 2} : Finset (Fin 4)) := by
  unfold treeSupports at hΩ
  rw [if_pos (by omega), Finset.mem_filter, Finset.mem_powersetCard] at hΩ
  obtain ⟨⟨_, hcard⟩, htree⟩ := hΩ
  have h0 : (0 : Fin 4) ∈ Ω := by
    by_contra h0
    have h1 : (1 : Fin 4) ∉ Ω := fun h => h0 (htree 1 h (by decide))
    have h2 : (2 : Fin 4) ∉ Ω := fun h => h0 (htree 2 h (by decide))
    have h3 : (3 : Fin 4) ∉ Ω := fun h => h1 (htree 3 h (by decide))
    have hemp : Ω = ∅ := by
      ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    simp [hemp] at hcard
  have h3 : (3 : Fin 4) ∉ Ω := by
    intro h3
    have h1 : (1 : Fin 4) ∈ Ω := htree 3 h3 (by decide)
    have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊆ Ω := by
      intro i hi; fin_cases hi <;> assumption
    have hle := Finset.card_le_card hsub
    have h3c : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
    omega
  by_cases h1 : (1 : Fin 4) ∈ Ω
  · left
    have h2 : (2 : Fin 4) ∉ Ω := by
      intro h2
      have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Ω := by
        intro i hi; fin_cases hi <;> assumption
      have hle := Finset.card_le_card hsub
      have h3c : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      omega
    ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  · right
    have h2 : (2 : Fin 4) ∈ Ω := by
      by_contra h2
      have hsub : Ω ⊆ ({0} : Finset (Fin 4)) := by
        intro i hi; fin_cases i <;> simp_all
      have hle := Finset.card_le_card hsub
      simp at hle; omega
    ext i; fin_cases i <;> simp [h0, h1, h2, h3]

private lemma tree4_3_cases (Ω : Finset (Fin 4)) (hΩ : Ω ∈ treeSupports 4 3) :
    Ω = ({0, 1, 2} : Finset (Fin 4)) ∨ Ω = ({0, 1, 3} : Finset (Fin 4)) := by
  unfold treeSupports at hΩ
  rw [if_pos (by omega), Finset.mem_filter, Finset.mem_powersetCard] at hΩ
  obtain ⟨⟨_, hcard⟩, htree⟩ := hΩ
  have h0 : (0 : Fin 4) ∈ Ω := by
    by_contra h0
    have h1 : (1 : Fin 4) ∉ Ω := fun h => h0 (htree 1 h (by decide))
    have h2 : (2 : Fin 4) ∉ Ω := fun h => h0 (htree 2 h (by decide))
    have h3 : (3 : Fin 4) ∉ Ω := fun h => h1 (htree 3 h (by decide))
    have hemp : Ω = ∅ := by
      ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    simp [hemp] at hcard
  have h1 : (1 : Fin 4) ∈ Ω := by
    by_contra h1
    have h3 : (3 : Fin 4) ∉ Ω := fun h => h1 (htree 3 h (by decide))
    have hsub : Ω ⊆ ({0, 2} : Finset (Fin 4)) := by
      intro i hi; fin_cases i <;> simp_all
    have hle := Finset.card_le_card hsub
    have h2c : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    omega
  by_cases h2 : (2 : Fin 4) ∈ Ω
  · left
    have h3 : (3 : Fin 4) ∉ Ω := by
      intro h3
      have hsub : Ω = Finset.univ := by
        ext i; fin_cases i <;> simp [h0, h1, h2, h3]
      simp [hsub] at hcard
    ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  · right
    have h3 : (3 : Fin 4) ∈ Ω := by
      by_contra h3
      have hsub : Ω ⊆ ({0, 1} : Finset (Fin 4)) := by
        intro i hi; fin_cases i <;> simp_all
      have hle := Finset.card_le_card hsub
      have h2c : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      omega
    ext i; fin_cases i <;> simp [h0, h1, h2, h3]

private def witnessX (m : ℕ) : Fin 4 → ℝ :=
  fun i => if i = 2 then 1 else if i = 3 then (m : ℝ) + 2 else 0

private def witnessU (m : ℕ) : Fin 4 → ℝ :=
  fun i => if i = 2 then -1 else if i = 3 then (m : ℝ) + 2 else 0

private lemma best_tree2_witness (approx : (Fin 4 → ℝ) → ℕ → (Fin 4 → ℝ))
    (happrox : IsModelApprox (treeModel 4) approx) (m : ℕ) :
    approx (witnessX m) 2 = fun i => if i = 2 then 1 else 0 := by
  set z : Fin 4 → ℝ := fun i => if i = 2 then 1 else 0
  set y : Fin 4 → ℝ := approx (witnessX m) 2
  have hz_mem : z ∈ modelSet (treeModel 4) 2 := by
    refine ⟨{0, 2}, ?_, ?_⟩
    · change ({0, 2} : Finset (Fin 4)) ∈ treeSupports 4 2
      unfold treeSupports
      rw [if_pos (by omega), Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by decide⟩, ?_⟩
      intro k hk hne
      fin_cases k <;> simp_all
    · intro i hi
      fin_cases i <;> simp [z] at hi ⊢
  obtain ⟨hy_mem, hy_opt⟩ := happrox 2 (witnessX m)
  obtain ⟨Ω, hΩ, hy0⟩ := hy_mem
  have hle : l2NormSq (witnessX m - y) ≤ l2NormSq (witnessX m - z) :=
    l2Norm_le_iff.mp (hy_opt z hz_mem)
  have hz_norm : l2NormSq (witnessX m - z) = ((m : ℝ) + 2) ^ 2 := by
    simp [l2NormSq, Fin.sum_univ_four, witnessX, z]
  rcases tree4_2_cases Ω hΩ with hΩ1 | hΩ2
  · subst hΩ1
    have hy2 : y 2 = 0 := hy0 2 (by decide)
    have hy3 : y 3 = 0 := hy0 3 (by decide)
    have hy_norm : l2NormSq (witnessX m - y) =
        (y 0) ^ 2 + (y 1) ^ 2 + 1 + ((m : ℝ) + 2) ^ 2 := by
      simp [l2NormSq, Fin.sum_univ_four, witnessX, hy2, hy3]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  · subst hΩ2
    have hy1 : y 1 = 0 := hy0 1 (by decide)
    have hy3 : y 3 = 0 := hy0 3 (by decide)
    have hy_norm : l2NormSq (witnessX m - y) =
        (y 0) ^ 2 + (1 - y 2) ^ 2 + ((m : ℝ) + 2) ^ 2 := by
      simp [l2NormSq, Fin.sum_univ_four, witnessX, hy1, hy3]
    have hy0_eq : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (1 - y 2)]
    have hy2_eq : y 2 = 1 := by nlinarith [sq_nonneg (y 0), sq_nonneg (1 - y 2)]
    ext i
    fin_cases i <;> simp [z, hy0_eq, hy1, hy2_eq, hy3]

private lemma best_tree3_witness (approx : (Fin 4 → ℝ) → ℕ → (Fin 4 → ℝ))
    (happrox : IsModelApprox (treeModel 4) approx) (m : ℕ) :
    approx (witnessX m) 3 = fun i => if i = 3 then (m : ℝ) + 2 else 0 := by
  set z : Fin 4 → ℝ := fun i => if i = 3 then (m : ℝ) + 2 else 0
  set y : Fin 4 → ℝ := approx (witnessX m) 3
  have hz_mem : z ∈ modelSet (treeModel 4) 3 := by
    refine ⟨{0, 1, 3}, ?_, ?_⟩
    · change ({0, 1, 3} : Finset (Fin 4)) ∈ treeSupports 4 3
      unfold treeSupports
      rw [if_pos (by omega), Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by decide⟩, ?_⟩
      intro k hk hne
      fin_cases k <;> simp_all
    · intro i hi
      fin_cases i <;> simp [z] at hi ⊢
  obtain ⟨hy_mem, hy_opt⟩ := happrox 3 (witnessX m)
  obtain ⟨Ω, hΩ, hy0⟩ := hy_mem
  have hle : l2NormSq (witnessX m - y) ≤ l2NormSq (witnessX m - z) :=
    l2Norm_le_iff.mp (hy_opt z hz_mem)
  have hz_norm : l2NormSq (witnessX m - z) = 1 := by
    simp [l2NormSq, Fin.sum_univ_four, witnessX, z]
  rcases tree4_3_cases Ω hΩ with hΩ1 | hΩ2
  · subst hΩ1
    have hy3 : y 3 = 0 := hy0 3 (by decide)
    have hy_norm : l2NormSq (witnessX m - y) =
        (y 0) ^ 2 + (y 1) ^ 2 + (1 - y 2) ^ 2 + ((m : ℝ) + 2) ^ 2 := by
      simp [l2NormSq, Fin.sum_univ_four, witnessX, hy3]
    have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (1 - y 2)]
  · subst hΩ2
    have hy2 : y 2 = 0 := hy0 2 (by decide)
    have hy_norm : l2NormSq (witnessX m - y) =
        (y 0) ^ 2 + (y 1) ^ 2 + 1 + ((m : ℝ) + 2 - y 3) ^ 2 := by
      simp [l2NormSq, Fin.sum_univ_four, witnessX, hy2]
    have hy0_eq : y 0 = 0 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg ((m : ℝ) + 2 - y 3)]
    have hy1_eq : y 1 = 0 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg ((m : ℝ) + 2 - y 3)]
    have hy3_eq : y 3 = (m : ℝ) + 2 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg ((m : ℝ) + 2 - y 3)]
    ext i
    fin_cases i <;> simp [z, hy0_eq, hy1_eq, hy2, hy3_eq]

private lemma witnessU_mem_residual (approx : (Fin 4 → ℝ) → ℕ → (Fin 4 → ℝ))
    (happrox : IsModelApprox (treeModel 4) approx) (m : ℕ) :
    witnessU m ∈ residualSet approx 3 1 := by
  refine ⟨witnessX m, ?_⟩
  change witnessU m = approx (witnessX m) 3 - approx (witnessX m) 2
  rw [best_tree3_witness approx happrox m, best_tree2_witness approx happrox m]
  ext i
  fin_cases i <;> simp [witnessU]

private lemma witnessU_ne_in_dim_le_one (W : Submodule ℝ (Fin 4 → ℝ))
    (hdim : Module.finrank ℝ W ≤ 1) {m₁ m₂ : ℕ}
    (h₁ : witnessU m₁ ∈ W) (h₂ : witnessU m₂ ∈ W) : m₁ = m₂ := by
  by_contra hne
  have hli : LinearIndependent ℝ ![((⟨witnessU m₁, h₁⟩) : W), (⟨witnessU m₂, h₂⟩ : W)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval : g 0 • witnessU m₁ + g 1 • witnessU m₂ = 0 := by
      have := congrArg Subtype.val hg
      simpa [Fin.sum_univ_two] using this
    have hc2 : g 0 * (-1) + g 1 * (-1) = 0 := by
      have := congrFun hval 2
      simpa [witnessU] using this
    have hc3 : g 0 * ((m₁ : ℝ) + 2) + g 1 * ((m₂ : ℝ) + 2) = 0 := by
      have := congrFun hval 3
      simpa [witnessU] using this
    have hg1 : g 1 = -g 0 := by linarith
    have hmul : g 0 * ((m₁ : ℝ) - (m₂ : ℝ)) = 0 := by
      calc g 0 * ((m₁ : ℝ) - (m₂ : ℝ))
          = g 0 * ((m₁ : ℝ) + 2) + (-g 0) * ((m₂ : ℝ) + 2) := by ring
        _ = g 0 * ((m₁ : ℝ) + 2) + g 1 * ((m₂ : ℝ) + 2) := by rw [hg1]
        _ = 0 := hc3
    have hdiff_ne : (m₁ : ℝ) - (m₂ : ℝ) ≠ 0 := by
      intro hsub
      apply hne
      exact_mod_cast sub_eq_zero.mp hsub
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hmul).resolve_right hdiff_ne
    intro i
    fin_cases i
    · exact hg0
    · change g 1 = 0
      linarith
  have hcard_le := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard_le
  omega

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  obtain ⟨approx, happrox, F, hdim, hcov, _⟩ :=
    h 4 1 3 (by omega) (by omega) (by omega) (by omega)
  have hpick : ∀ m : Fin (F.card + 1), ∃ W : { W // W ∈ F }, witnessU m.1 ∈ W.1 := by
    intro m
    have hmem := hcov (witnessU_mem_residual approx happrox m.1)
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨W, hWF, hWU⟩ := hmem
    exact ⟨⟨W, hWF⟩, hWU⟩
  choose f hf using hpick
  have hlt : Fintype.card { W // W ∈ F } < Fintype.card (Fin (F.card + 1)) := by
    simp
  obtain ⟨m₁, m₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have h₁ : witnessU m₁.1 ∈ (f m₁).1 := hf m₁
  have h₂ : witnessU m₂.1 ∈ (f m₁).1 := by
    rw [heq]
    exact hf m₂
  have hm_eq : m₁.1 = m₂.1 :=
    witnessU_ne_in_dim_le_one (f m₁).1 (hdim (f m₁).1 (f m₁).2) h₁ h₂
  exact hne (Fin.ext hm_eq)

-- =========================================================================
-- Claim 2 (Lemma 5): Faithful as-printed statement keeping unbound T
-- =========================================================================

/-- Lemma 5 (Estimation, as printed): Let Λ be a support corresponding to a subspace
    in M_K^3, and define the least squares signal estimate b by b|_T = Φ_T† y,
    b|_{T^C} = 0 (keeping the printed symbol T distinct from Λ). -/
def claim_2 : Prop :=
  ∀ (N Mdim K : ℕ) (M : StructuredModel (Fin N))
    (Φ : Matrix (Fin Mdim) (Fin N) ℝ) (x : Fin N → ℝ) (n : Fin Mdim → ℝ)
    (Λ T : Finset (Fin N)) (b : Fin N → ℝ) (δ : ℝ),
    δ ≤ (0.1 : ℝ) →
    HasSetRIP (orderSum M K 4) Φ δ →
    x ∈ modelSet M K →
    isSupportOfOrderSum M K 3 Λ →
    (∀ j, j ∉ T → b j = 0) →
    (∃ P : Matrix T (Fin Mdim) ℝ, IsMoorePenrose (subCols Φ T) P ∧
      ∀ j (hj : j ∈ T), b j = Matrix.mulVec P (Matrix.mulVec Φ x + n) ⟨j, hj⟩) →
    l2Norm (x - b) ≤ (1.112 : ℝ) * l2Norm (restrictVec x Λᶜ) + (1.06 : ℝ) * l2Norm n

private def stdSparseModel2 : StructuredModel (Fin 2) where
  supports := fun k =>
    if k ≤ 2 then (Finset.univ : Finset (Fin 2)).powersetCard k else {Finset.univ}
  supports_nonempty := by
    intro k
    split_ifs with hk
    · rw [Finset.powersetCard_nonempty]
      simpa using hk
    · simp
  card_eq := by
    intro k hk Ω hΩ
    simp only [Fintype.card_fin] at hk
    rw [if_pos hk, Finset.mem_powersetCard] at hΩ
    exact hΩ.2
  supports_gt := by
    intro k hk
    simp only [Fintype.card_fin] at hk
    rw [if_neg (by omega)]

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let n : Fin 2 → ℝ := 0
  let Λ : Finset (Fin 2) := {0}
  let T : Finset (Fin 2) := {1}
  let b : Fin 2 → ℝ := 0
  have hrip : HasSetRIP (orderSum stdSparseModel2 1 4) Φ 0 := by
    refine ⟨le_refl 0, ?_⟩
    intro v _
    simp [Φ]
  have h0_mem : ({0} : Finset (Fin 2)) ∈ stdSparseModel2.supports 1 := by
    change ({0} : Finset (Fin 2)) ∈
      if 1 ≤ 2 then (Finset.univ : Finset (Fin 2)).powersetCard 1 else {Finset.univ}
    rw [if_pos (by omega), Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by decide⟩
  have hx : x ∈ modelSet stdSparseModel2 1 := by
    refine ⟨{0}, h0_mem, ?_⟩
    intro i hi
    fin_cases i <;> simp [x] at hi ⊢
  have hΛ : isSupportOfOrderSum stdSparseModel2 1 3 Λ := by
    refine ⟨fun _ => {0}, fun _ => h0_mem, ?_⟩
    ext i
    simp [Λ]
  have hb0 : ∀ j, j ∉ T → b j = 0 := fun _ _ => rfl
  have hbP : ∃ P : Matrix T (Fin 2) ℝ, IsMoorePenrose (subCols Φ T) P ∧
      ∀ j (hj : j ∈ T), b j = Matrix.mulVec P (Matrix.mulVec Φ x + n) ⟨j, hj⟩ := by
    let A : Matrix (Fin 2) T ℝ := subCols Φ T
    let P : Matrix T (Fin 2) ℝ := A.transpose
    have hPA : P * A = 1 := by
      ext c₁ c₂
      have hc1 : c₁.1 = 1 := Finset.mem_singleton.mp c₁.2
      have hc2 : c₂.1 = 1 := Finset.mem_singleton.mp c₂.2
      have hce : c₁ = c₂ := Subtype.ext (hc1.trans hc2.symm)
      subst hce
      simp [P, A, subCols, Φ, Matrix.mul_apply, Fin.sum_univ_two, hc1, Matrix.one_apply]
    have hMP : IsMoorePenrose A P := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.mul_assoc, hPA, Matrix.mul_one]
      · rw [hPA, Matrix.one_mul]
      · simp [P, Matrix.transpose_mul]
      · rw [hPA]; simp
    refine ⟨P, hMP, ?_⟩
    intro j hj
    have hj1 : j = 1 := Finset.mem_singleton.mp hj
    subst hj1
    simp [b, P, A, subCols, Φ, x, n, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hbound := h 2 2 1 stdSparseModel2 Φ x n Λ T b 0 (by norm_num) hrip hx hΛ hb0 hbP
  have hlhs : l2Norm (x - b) = 1 := by
    simp [l2Norm, l2NormSq, Fin.sum_univ_two, x, b]
  have htail : l2Norm (restrictVec x Λᶜ) = 0 := by
    simp [l2Norm, l2NormSq, Fin.sum_univ_two, restrictVec, x, Λ]
  have hn : l2Norm n = 0 := by
    simp [l2Norm, l2NormSq, Fin.sum_univ_two, n]
  rw [hlhs, htail, hn] at hbound
  norm_num at hbound

end Audit.A9127
