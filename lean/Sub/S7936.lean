import Audit.A7119

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7936

open Finset BigOperators

def kSubsets (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powersetCard k

/-- A matching in F is a subfamily of pairwise disjoint sets. -/
def isMatching (F M : Finset (Finset ℕ)) : Prop :=
  M ⊆ F ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

/-- Matching number nu(F): maximum cardinality of a matching in F. -/
noncomputable def matchNum (F : Finset (Finset ℕ)) : ℕ :=
  (F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)).sup Finset.card

/-- Maximum size m(n, k, s) of a k-graph on [n] with nu(F) < s + 1. -/

def shiftLt (A B : Finset ℕ) : Prop :=
  ∃ (k : ℕ) (hA : A.card = k) (hB : B.card = k),
    A ≠ B ∧ ∀ i : Fin k, A.orderEmbOfFin hA i ≤ B.orderEmbOfFin hB i

/-- Initial (shifted) k-uniform family on [n]. -/
def isInitial (n k : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  F ⊆ kSubsets n k ∧ ∀ G A, A ∈ F → G ⊆ Finset.Icc 1 n → shiftLt G A → G ∈ F

/-- Immediate shadow ∂G of a k-graph G. -/
def shadow (k : ℕ) (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  G.biUnion (fun A => A.powersetCard (k - 1))

/-- Slice F(S) := {A \ S : A ∈ F, A ∩ [s+1] = S}. -/
def slice (s : ℕ) (F : Finset (Finset ℕ)) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = S)).image (fun A => A \ S)

/-- Largest i with 1 ≤ i < k and |F ∩ [i(s+1)-1]| ≥ i + 1 (0 if none). -/
def iIndex (k s : ℕ) (F : Finset ℕ) : ℕ :=
  ((Finset.Ico 1 k).filter (fun i => i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card)).sup id

/-- Tail T(F) := F \ [i_F(s+1)-1]. -/
def tail (k s : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F \ Finset.Icc 1 (iIndex k s F * (s + 1) - 1)

/-- Subfamily G_i of sets with i_F = i. -/
def partGi (k s i : ℕ) (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  G.filter (fun F => iIndex k s F = i)

/-- Restricted shadow ∂_res H := {F' ∈ ∂H : ∃ F ∈ H, T(F) ⊆ F' ⊆ F}. -/
def resShadow (k s : ℕ) (H : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (shadow k H).filter (fun F' => ∃ F ∈ H, tail k s F ⊆ F' ∧ F' ⊆ F)

/-- Subfamily G_+[T] := {F ∈ G : T(F) = T}. -/
def partGPlusT (k s : ℕ) (G : Finset (Finset ℕ)) (T : Finset ℕ) : Finset (Finset ℕ) :=
  G.filter (fun F => tail k s F = T)

-- ==================== CLAIMS (CLUSTER 1) ====================

/-- Lemma 3 (Frankl): Shifting preserves size and does not increase matching number. -/
def claim_3 : Prop :=
  ∀ m k : ℕ, ∀ F₀ : Finset (Finset ℕ), F₀ ⊆ kSubsets m k →
    ∃ F : Finset (Finset ℕ), isInitial m k F ∧ F.card = F₀.card ∧ matchNum F ≤ matchNum F₀

/-- Proposition 4: Initial F with nu(F) ≤ s avoids (s+1, ..., k(s+1)) and satisfies (6). -/
def claim_4 : Prop :=
  ∀ m k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ F : Finset (Finset ℕ),
    isInitial m k F → matchNum F ≤ s →
      ((Finset.Icc 1 k).image (fun j => j * (s + 1))) ∉ F ∧
      ∀ A ∈ F, ∃ i, 1 ≤ i ∧ i ≤ k ∧ i ≤ (A ∩ Finset.Icc 1 (i * (s + 1) - 1)).card

/-- Lemma 5 (Frankl): s * |∂F(∅)| ≥ |F(∅)| for initial F with nu(F) ≤ s. -/
def claim_5 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ F : Finset (Finset ℕ),
    isInitial n k F → matchNum F ≤ s →
      (slice s F ∅).card ≤ s * (shadow k (slice s F ∅)).card

/-- Proposition 6: nu(∂F(∅)) ≤ s for initial F with nu(F) ≤ s. -/
def claim_6 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ F : Finset (Finset ℕ),
    isInitial n k F → matchNum F ≤ s →
      matchNum (shadow k (slice s F ∅)) ≤ s

/-- Corollary 7: for initial G ⊆ ([m] choose k) with k ≥ 2 and nu(∂G) ≤ s, every F ∈ G has 1 ≤ i < k with |F ∩ [i(s+1)-1]| ≥ i+1. -/

def claim_8 : Prop :=
  ∀ m k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ G : Finset (Finset ℕ),
    isInitial m k G → matchNum (shadow k G) ≤ s →
      (∀ i, 1 ≤ i → i < k →
        ((resShadow k s (partGi k s i G)).card : ℝ) ≥
          ((i + 1 : ℝ) / ((i * s : ℕ) : ℝ)) * ((partGi k s i G).card : ℝ)) ∧
      (∀ i j, 1 ≤ i → i < k → 1 ≤ j → j < k → i ≠ j →
        Disjoint (resShadow k s (partGi k s i G)) (resShadow k s (partGi k s j G)))

/-- Claim 9: ∂_res G_+[T] and ∂_res G_+[T'] are disjoint for T ≠ T'. -/
def claim_9 : Prop :=
  ∀ m k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ G : Finset (Finset ℕ),
    isInitial m k G → matchNum (shadow k G) ≤ s →
      ∀ T T' : Finset ℕ, T ⊆ Finset.Icc 1 m → T' ⊆ Finset.Icc 1 m → T ≠ T' →
        Disjoint (resShadow k s (partGPlusT k s G T)) (resShadow k s (partGPlusT k s G T'))

/-- All ordered t-matchings of l-subsets of [m]. -/

private theorem matchNum_le_iff {F : Finset (Finset ℕ)} {s : ℕ} :
    matchNum F ≤ s ↔ ∀ M, isMatching F M → M.card ≤ s := by
  unfold matchNum isMatching
  rw [Finset.sup_le_iff]
  constructor
  · intro h M ⟨hMF, hdisj⟩
    exact h M (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMF, hdisj⟩)
  · intro h M hM
    rcases Finset.mem_filter.mp hM with ⟨hMF, hdisj⟩
    exact h M ⟨Finset.mem_powerset.mp hMF, hdisj⟩

private theorem card_le_matchNum {F M : Finset (Finset ℕ)} (hM : isMatching F M) :
    M.card ≤ matchNum F := by
  unfold matchNum
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM.2⟩)


private theorem mem_kSubsets {n k : ℕ} {A : Finset ℕ} :
    A ∈ kSubsets n k ↔ A ⊆ Finset.Icc 1 n ∧ A.card = k := by
  simp [kSubsets, Finset.mem_powersetCard]

private theorem shiftLt_of_replace {A : Finset ℕ} {a b : ℕ}
    (hb : b ∈ A) (ha : a ∉ A) (hab : a < b) :
    shiftLt (insert a (A.erase b)) A := by
  set B := insert a (A.erase b)
  have hcard : B.card = A.card := by
    have h1 : a ∉ A.erase b := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hb]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, hb⟩)
  have hne : B ≠ A := by
    intro h
    have : a ∈ A := h ▸ Finset.mem_insert_self a _
    exact ha this
  refine ⟨A.card, hcard, rfl, hne, ?_⟩
  intro idx
  by_contra hlt
  push_neg at hlt
  set x := A.orderEmbOfFin rfl idx
  set y := B.orderEmbOfFin hcard idx
  have hxy : x < y := hlt
  -- Count elements of A ≤ x vs elements of B < y
  have hAcount : (A.filter (· ≤ x)).card = idx.1 + 1 := by
    have hbij : (A.filter (· ≤ x)) = (Finset.univ.filter (fun j : Fin A.card => j ≤ idx)).image (A.orderEmbOfFin rfl) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzA, hzx⟩
        have hmem : z ∈ Set.range (A.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hzA
        rcases hmem with ⟨j, rfl⟩
        exact ⟨j, (A.orderEmbOfFin rfl).le_iff_le.mp hzx, rfl⟩
      · rintro ⟨j, hji, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem A rfl j, (A.orderEmbOfFin rfl).monotone hji⟩
    rw [hbij, Finset.card_image_of_injective _ (A.orderEmbOfFin rfl).injective]
    rw [show Finset.univ.filter (fun j : Fin A.card => j ≤ idx) = Finset.Iic idx by ext; simp]
    simp [Fin.card_Iic]
  have hBcount : (B.filter (· < y)).card = idx.1 := by
    have hbij : (B.filter (· < y)) = (Finset.univ.filter (fun j : Fin A.card => j < idx)).image (B.orderEmbOfFin hcard) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzB, hzy⟩
        have hmem : z ∈ Set.range (B.orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hzB
        rcases hmem with ⟨j, rfl⟩
        exact ⟨j, (B.orderEmbOfFin hcard).lt_iff_lt.mp hzy, rfl⟩
      · rintro ⟨j, hji, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem B hcard j, (B.orderEmbOfFin hcard).strictMono hji⟩
    rw [hbij, Finset.card_image_of_injective _ (B.orderEmbOfFin hcard).injective]
    rw [show Finset.univ.filter (fun j : Fin A.card => j < idx) = Finset.Iio idx by ext; simp]
    simp [Fin.card_Iio]
  -- Show (A.filter (· ≤ x)).card ≤ (B.filter (· < y)).card, contradiction!
  have hle : (A.filter (· ≤ x)).card ≤ (B.filter (· < y)).card := by
    by_cases hbx : b ≤ x
    · have hsub : insert a ((A.filter (· ≤ x)).erase b) ⊆ B.filter (· < y) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hza | hz'
        · subst hza; exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self z _, by omega⟩
        · rcases Finset.mem_erase.mp hz' with ⟨hzb, hzA⟩
          rcases Finset.mem_filter.mp hzA with ⟨hzA', hzx⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzb, hzA'⟩), by omega⟩
      have hcard_eq : (insert a ((A.filter (· ≤ x)).erase b)).card = (A.filter (· ≤ x)).card := by
        have hnot : a ∉ (A.filter (· ≤ x)).erase b := fun h =>
          ha (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
        have hmem : b ∈ A.filter (· ≤ x) := Finset.mem_filter.mpr ⟨hb, hbx⟩
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, hmem⟩)
      rw [← hcard_eq]
      exact Finset.card_le_card hsub
    · -- b > x, so every element of A.filter (· ≤ x) is ≠ b, hence in B.filter (· < y)
      have hsub : A.filter (· ≤ x) ⊆ B.filter (· < y) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzA, hzx⟩
        have hzb : z ≠ b := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzb, hzA⟩), by omega⟩
      exact Finset.card_le_card hsub
  omega

-- Single (i,j)-shift on a set and on a family
private def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

private def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∉ F then shiftSet i j A else A)

private theorem shiftSet_card {i j : ℕ} {A : Finset ℕ} : (shiftSet i j A).card = A.card := by
  unfold shiftSet
  split_ifs with h
  · have hnot : i ∉ A.erase j := fun hm => h.2 (Finset.mem_of_mem_erase hm)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem h.1]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, h.1⟩)
  · rfl

private theorem shiftSet_subset_Icc {m i j : ℕ} {A : Finset ℕ}
    (hi : i ∈ Finset.Icc 1 m) (hA : A ⊆ Finset.Icc 1 m) :
    shiftSet i j A ⊆ Finset.Icc 1 m := by
  unfold shiftSet
  split_ifs with h
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hi
    · exact hA (Finset.mem_of_mem_erase hx')
  · exact hA

private theorem shiftFam_subset {m k i j : ℕ} {F : Finset (Finset ℕ)}
    (hi : i ∈ Finset.Icc 1 m) (hF : F ⊆ kSubsets m k) :
    shiftFam i j F ⊆ kSubsets m k := by
  intro B hB
  rcases Finset.mem_image.mp hB with ⟨A, hAF, rfl⟩
  have hAk := mem_kSubsets.mp (hF hAF)
  by_cases hSA : shiftSet i j A ∉ F
  · rw [if_pos hSA]
    exact mem_kSubsets.mpr ⟨shiftSet_subset_Icc hi hAk.1, by rw [shiftSet_card, hAk.2]⟩
  · rw [if_neg hSA]
    exact hF hAF

private theorem shiftFam_card {i j : ℕ} {F : Finset (Finset ℕ)} (hij : i ≠ j) :
    (shiftFam i j F).card = F.card := by
  unfold shiftFam
  apply Finset.card_image_of_injOn
  intro A hA B hB hEq
  have hAF : A ∈ F := Finset.mem_coe.mp hA
  have hBF : B ∈ F := Finset.mem_coe.mp hB
  dsimp only at hEq
  by_cases hSA : shiftSet i j A ∉ F <;> by_cases hSB : shiftSet i j B ∉ F
  · rw [if_pos hSA, if_pos hSB] at hEq
    have hAcond : j ∈ A ∧ i ∉ A := by
      by_contra hc; apply hSA; simp [shiftSet, hc, hAF]
    have hBcond : j ∈ B ∧ i ∉ B := by
      by_contra hc; apply hSB; simp [shiftSet, hc, hBF]
    simp only [shiftSet, if_pos hAcond, if_pos hBcond] at hEq
    ext x
    by_cases hxi : x = i
    · subst hxi; simp [hAcond.2, hBcond.2]
    · by_cases hxj : x = j
      · subst hxj; simp [hAcond.1, hBcond.1]
      · have h1 := Finset.ext_iff.mp hEq x
        simp [Finset.mem_insert, Finset.mem_erase, hxi, hxj] at h1
        exact h1
  · rw [if_pos hSA, if_neg hSB] at hEq
    exact absurd (hEq ▸ hBF) hSA
  · rw [if_neg hSA, if_pos hSB] at hEq
    exact absurd (hEq.symm ▸ hAF) hSB
  · rw [if_neg hSA, if_neg hSB] at hEq
    exact hEq

private theorem shiftFam_matchNum_le {i j : ℕ} {F : Finset (Finset ℕ)} (hij : i ≠ j) :
    matchNum (shiftFam i j F) ≤ matchNum F := by
  rw [matchNum_le_iff]
  intro M hM
  -- Any B ∈ M \ F must have i ∈ B, j ∉ B, and insert j (B.erase i) ∈ F
  have hnotF : ∀ B ∈ M, B ∉ F → i ∈ B ∧ j ∉ B ∧ insert j (B.erase i) ∈ F := by
    intro B hBM hBF
    have hBS := hM.1 hBM
    rcases Finset.mem_image.mp hBS with ⟨A, hAF, hEq⟩
    by_cases hSA : shiftSet i j A ∉ F
    · rw [if_pos hSA] at hEq
      have hAcond : j ∈ A ∧ i ∉ A := by
        by_contra hc; apply hSA; simp [shiftSet, hc, hAF]
      rw [← hEq]
      simp only [shiftSet, if_pos hAcond]
      refine ⟨Finset.mem_insert_self i _, ?_, ?_⟩
      · simp [Finset.mem_insert, Finset.mem_erase, hij.symm]
      · have : insert j ((insert i (A.erase j)).erase i) = A := by
          ext x
          by_cases hxj : x = j
          · subst hxj; simp [hAcond.1]
          · by_cases hxi : x = i
            · subst hxi; simp [hij, hAcond.2]
            · simp [Finset.mem_insert, Finset.mem_erase, hxj, hxi]
        rw [this]; exact hAF
    · rw [if_neg hSA] at hEq
      exact absurd (hEq ▸ hAF) hBF
  by_cases hall : M ⊆ F
  · exact card_le_matchNum ⟨hall, hM.2⟩
  · -- There is a unique B1 ∈ M with B1 ∉ F (since all such contain i and M is pairwise disjoint)
    obtain ⟨B1, hB1M, hB1F⟩ : ∃ B1 ∈ M, B1 ∉ F := by
      by_contra h; push_neg at h; exact hall h
    have hB1info := hnotF B1 hB1M hB1F
    have huniq : ∀ B ∈ M, B ≠ B1 → B ∈ F := by
      intro B hBM hne
      by_contra hBF
      have hiB := (hnotF B hBM hBF).1
      exact Finset.disjoint_left.mp (hM.2 B hBM B1 hB1M hne) hiB hB1info.1
    set A1 := insert j (B1.erase i)
    have hA1F : A1 ∈ F := hB1info.2.2
    by_cases hjM : ∃ B2 ∈ M, j ∈ B2
    · obtain ⟨B2, hB2M, hjB2⟩ := hjM
      have hne12 : B2 ≠ B1 := fun h => hB1info.2.1 (h ▸ hjB2)
      have hB2F : B2 ∈ F := huniq B2 hB2M hne12
      have hiB2 : i ∉ B2 := Finset.disjoint_left.mp (hM.2 B1 hB1M B2 hB2M hne12.symm) hB1info.1
      -- Since B2 ∈ shiftFam i j F and j ∈ B2, i ∉ B2, we must have shiftSet i j B2 ∈ F!
      set A2 := insert i (B2.erase j)
      have hA2F : A2 ∈ F := by
        have hB2S := hM.1 hB2M
        rcases Finset.mem_image.mp hB2S with ⟨A, hAF, hEq⟩
        by_cases hSA : shiftSet i j A ∉ F
        · rw [if_pos hSA] at hEq
          have hAcond : j ∈ A ∧ i ∉ A := by
            by_contra hc; apply hSA; simp [shiftSet, hc, hAF]
          have hjnot : j ∉ shiftSet i j A := by
            simp [shiftSet, if_pos hAcond, Finset.mem_insert, Finset.mem_erase, hij.symm]
          exact absurd (hEq ▸ hjB2) hjnot
        · rw [if_neg hSA] at hEq
          subst hEq
          have hS : shiftSet i j A ∈ F := not_not.mp hSA
          simpa [shiftSet, hjB2, hiB2] using hS
      -- Replace B1, B2 by A1, A2 in M!
      set M0 := (M.erase B1).erase B2
      set M' := insert A1 (insert A2 M0)
      have hA1A2_disj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · rcases Finset.mem_insert.mp hx2 with h | hx2'
          · exact hij h.symm
          · exact (Finset.mem_erase.mp hx2').1 rfl
        · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
          · exact (Finset.mem_erase.mp hx1').1 rfl
          · exact Finset.disjoint_left.mp (hM.2 B1 hB1M B2 hB2M hne12.symm)
              (Finset.mem_of_mem_erase hx1') (Finset.mem_of_mem_erase hx2')
      have hA1_M0 : ∀ C ∈ M0, Disjoint A1 C := by
        intro C hCM0
        have hCM : C ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hCM0)
        have hCne1 : C ≠ B1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hCM0)).1
        have hCne2 : C ≠ B2 := (Finset.mem_erase.mp hCM0).1
        rw [Finset.disjoint_left]
        intro x hx1 hxC
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact Finset.disjoint_left.mp (hM.2 B2 hB2M C hCM hCne2.symm) hjB2 hxC
        · exact Finset.disjoint_left.mp (hM.2 B1 hB1M C hCM hCne1.symm) (Finset.mem_of_mem_erase hx1') hxC
      have hA2_M0 : ∀ C ∈ M0, Disjoint A2 C := by
        intro C hCM0
        have hCM : C ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hCM0)
        have hCne1 : C ≠ B1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hCM0)).1
        have hCne2 : C ≠ B2 := (Finset.mem_erase.mp hCM0).1
        rw [Finset.disjoint_left]
        intro x hx2 hxC
        rcases Finset.mem_insert.mp hx2 with rfl | hx2'
        · exact Finset.disjoint_left.mp (hM.2 B1 hB1M C hCM hCne1.symm) hB1info.1 hxC
        · exact Finset.disjoint_left.mp (hM.2 B2 hB2M C hCM hCne2.symm) (Finset.mem_of_mem_erase hx2') hxC
      have hA1_ne_A2 : A1 ≠ A2 := by
        intro h
        have hjA1 : j ∈ A1 := Finset.mem_insert_self j _
        exact Finset.disjoint_left.mp hA1A2_disj hjA1 (h ▸ hjA1)
      have hA1_not_M0 : A1 ∉ M0 := by
        intro h
        have hjA1 : j ∈ A1 := Finset.mem_insert_self j _
        exact Finset.disjoint_left.mp (hA1_M0 A1 h) hjA1 hjA1
      have hA2_not_M0 : A2 ∉ M0 := by
        intro h
        have hiA2 : i ∈ A2 := Finset.mem_insert_self i _
        exact Finset.disjoint_left.mp (hA2_M0 A2 h) hiA2 hiA2
      have hM'match : isMatching F M' := by
        refine ⟨?_, ?_⟩
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hA1F
          · rcases Finset.mem_insert.mp hC' with rfl | hC''
            · exact hA2F
            · exact huniq C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC''))
                (Finset.mem_erase.mp (Finset.mem_of_mem_erase hC'')).1
        · intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hX' <;>
          rcases Finset.mem_insert.mp hY with rfl | hY'
          · exact absurd rfl hXY
          · rcases Finset.mem_insert.mp hY' with rfl | hY''
            · exact hA1A2_disj
            · exact hA1_M0 Y hY''
          · rcases Finset.mem_insert.mp hX' with rfl | hX''
            · exact hA1A2_disj.symm
            · exact (hA1_M0 X hX'').symm
          · rcases Finset.mem_insert.mp hX' with rfl | hX'' <;>
            rcases Finset.mem_insert.mp hY' with rfl | hY''
            · exact absurd rfl hXY
            · exact hA2_M0 Y hY''
            · exact (hA2_M0 X hX'').symm
            · exact hM.2 X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX''))
                Y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY'')) hXY
      have hcard' : M'.card = M.card := by
        have hA1not : A1 ∉ insert A2 M0 := by
          simp [Finset.mem_insert, hA1_ne_A2, hA1_not_M0]
        rw [Finset.card_insert_of_notMem hA1not, Finset.card_insert_of_notMem hA2_not_M0]
        have hB2mem' : B2 ∈ M.erase B1 := Finset.mem_erase.mpr ⟨hne12, hB2M⟩
        rw [Finset.card_erase_of_mem hB2mem', Finset.card_erase_of_mem hB1M]
        have h2le : 2 ≤ M.card := by
          have : ({B1, B2} : Finset (Finset ℕ)) ⊆ M := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hB1M; exact hB2M
          have hc := Finset.card_le_card this
          rwa [Finset.card_pair hne12.symm] at hc
        omega
      rw [← hcard']
      exact card_le_matchNum hM'match
    · -- No set in M contains j: replace B1 by A1
      push_neg at hjM
      set M0 := M.erase B1
      set M' := insert A1 M0
      have hA1_M0 : ∀ C ∈ M0, Disjoint A1 C := by
        intro C hCM0
        have hCM := Finset.mem_of_mem_erase hCM0
        have hCne := (Finset.mem_erase.mp hCM0).1
        rw [Finset.disjoint_left]
        intro x hx1 hxC
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact hjM C hCM hxC
        · exact Finset.disjoint_left.mp (hM.2 B1 hB1M C hCM hCne.symm) (Finset.mem_of_mem_erase hx1') hxC
      have hA1_not_M0 : A1 ∉ M0 := by
        intro h
        have hjA1 : j ∈ A1 := Finset.mem_insert_self j _
        exact Finset.disjoint_left.mp (hA1_M0 A1 h) hjA1 hjA1
      have hM'match : isMatching F M' := by
        refine ⟨?_, ?_⟩
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hA1F
          · exact huniq C (Finset.mem_of_mem_erase hC') (Finset.mem_erase.mp hC').1
        · intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hX' <;>
          rcases Finset.mem_insert.mp hY with rfl | hY'
          · exact absurd rfl hXY
          · exact hA1_M0 Y hY'
          · exact (hA1_M0 X hX').symm
          · exact hM.2 X (Finset.mem_of_mem_erase hX') Y (Finset.mem_of_mem_erase hY') hXY
      have hcard' : M'.card = M.card := by
        rw [Finset.card_insert_of_notMem hA1_not_M0, Finset.card_erase_of_mem hB1M]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨B1, hB1M⟩)
      rw [← hcard']
      exact card_le_matchNum hM'match

private def famWeight (F : Finset (Finset ℕ)) : ℕ :=
  ∑ A ∈ F, ∑ x ∈ A, x

private theorem shiftFam_weight_lt {i j : ℕ} {F : Finset (Finset ℕ)}
    (hij : i < j) (hch : ∃ A ∈ F, shiftSet i j A ∉ F) :
    famWeight (shiftFam i j F) < famWeight F := by
  unfold famWeight shiftFam
  have hinj : Set.InjOn (fun A => if shiftSet i j A ∉ F then shiftSet i j A else A) F := by
    intro A hA B hB hEq
    have hAF : A ∈ F := Finset.mem_coe.mp hA
    have hBF : B ∈ F := Finset.mem_coe.mp hB
    dsimp only at hEq
    by_cases hSA : shiftSet i j A ∉ F <;> by_cases hSB : shiftSet i j B ∉ F
    · rw [if_pos hSA, if_pos hSB] at hEq
      have hAcond : j ∈ A ∧ i ∉ A := by by_contra hc; apply hSA; simp [shiftSet, hc, hAF]
      have hBcond : j ∈ B ∧ i ∉ B := by by_contra hc; apply hSB; simp [shiftSet, hc, hBF]
      simp only [shiftSet, if_pos hAcond, if_pos hBcond] at hEq
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [hAcond.2, hBcond.2]
      · by_cases hxj : x = j
        · subst hxj; simp [hAcond.1, hBcond.1]
        · have h1 := Finset.ext_iff.mp hEq x
          simp [Finset.mem_insert, Finset.mem_erase, hxi, hxj] at h1
          exact h1
    · rw [if_pos hSA, if_neg hSB] at hEq; exact absurd (hEq ▸ hBF) hSA
    · rw [if_neg hSA, if_pos hSB] at hEq; exact absurd (hEq.symm ▸ hAF) hSB
    · rw [if_neg hSA, if_neg hSB] at hEq; exact hEq
  rw [Finset.sum_image hinj]
  apply Finset.sum_lt_sum
  · intro A hA
    by_cases hSA : shiftSet i j A ∉ F
    · rw [if_pos hSA]
      have hAcond : j ∈ A ∧ i ∉ A := by by_contra hc; apply hSA; simp [shiftSet, hc, hA]
      simp only [shiftSet, if_pos hAcond]
      have hnot : i ∉ A.erase j := fun hm => hAcond.2 (Finset.mem_of_mem_erase hm)
      rw [Finset.sum_insert hnot]
      have hsum := Finset.add_sum_erase A (fun x => x) hAcond.1
      omega
    · rw [if_neg hSA]
  · rcases hch with ⟨A, hAF, hSA⟩
    refine ⟨A, hAF, ?_⟩
    rw [if_pos hSA]
    have hAcond : j ∈ A ∧ i ∉ A := by by_contra hc; apply hSA; simp [shiftSet, hc, hAF]
    simp only [shiftSet, if_pos hAcond]
    have hnot : i ∉ A.erase j := fun hm => hAcond.2 (Finset.mem_of_mem_erase hm)
    rw [Finset.sum_insert hnot]
    have hsum := Finset.add_sum_erase A (fun x => x) hAcond.1
    omega

private theorem sum_eq_sum_orderEmbOfFin {A : Finset ℕ} {k : ℕ} (hA : A.card = k) :
    ∑ x ∈ A, x = ∑ idx : Fin k, A.orderEmbOfFin hA idx := by
  have hEq : A = Finset.univ.image (A.orderEmbOfFin hA) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hz; have : z ∈ Set.range (A.orderEmbOfFin hA) := by rw [Finset.range_orderEmbOfFin]; exact hz
      exact this
    · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem A hA j
  conv_lhs => rw [hEq]
  rw [Finset.sum_image (fun _ _ _ _ h => (A.orderEmbOfFin hA).injective h)]

private theorem isInitial_of_shift_closed {m k : ℕ} {F : Finset (Finset ℕ)}
    (hFsub : F ⊆ kSubsets m k)
    (hclosed : ∀ i j, 1 ≤ i → i < j → j ≤ m → ∀ A ∈ F, shiftSet i j A ∈ F) :
    isInitial m k F := by
  refine ⟨hFsub, ?_⟩
  suffices h : ∀ d : ℕ, ∀ G A : Finset ℕ, A ∈ F → G ⊆ Finset.Icc 1 m → shiftLt G A →
      (∑ x ∈ A, x) - (∑ x ∈ G, x) ≤ d → G ∈ F by
    intro G A hAF hG hlt
    exact h _ G A hAF hG hlt le_rfl
  intro d
  induction d with
  | zero =>
    intro G A hAF hG hlt hd
    rcases hlt with ⟨k', hGcard, hAcard, hne, hle⟩
    have hsum_eq : ∑ idx : Fin k', G.orderEmbOfFin hGcard idx = ∑ idx : Fin k', A.orderEmbOfFin hAcard idx := by
      have hG := sum_eq_sum_orderEmbOfFin hGcard
      have hA := sum_eq_sum_orderEmbOfFin hAcard
      have hsum_le : ∑ idx : Fin k', G.orderEmbOfFin hGcard idx ≤ ∑ idx : Fin k', A.orderEmbOfFin hAcard idx :=
        Finset.sum_le_sum (fun idx _ => hle idx)
      omega
    have hall_eq : ∀ idx : Fin k', G.orderEmbOfFin hGcard idx = A.orderEmbOfFin hAcard idx := by
      intro idx
      by_contra hneq
      have hlt' : G.orderEmbOfFin hGcard idx < A.orderEmbOfFin hAcard idx :=
        lt_of_le_of_ne (hle idx) hneq
      have hstrict : ∑ j : Fin k', G.orderEmbOfFin hGcard j < ∑ j : Fin k', A.orderEmbOfFin hAcard j :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨idx, Finset.mem_univ idx, hlt'⟩
      omega
    exfalso; apply hne
    ext z
    constructor
    · intro hz
      have : z ∈ Set.range (G.orderEmbOfFin hGcard) := by rw [Finset.range_orderEmbOfFin]; exact hz
      rcases this with ⟨idx, rfl⟩
      rw [hall_eq idx]; exact Finset.orderEmbOfFin_mem A hAcard idx
    · intro hz
      have : z ∈ Set.range (A.orderEmbOfFin hAcard) := by rw [Finset.range_orderEmbOfFin]; exact hz
      rcases this with ⟨idx, rfl⟩
      rw [← hall_eq idx]; exact Finset.orderEmbOfFin_mem G hGcard idx
  | succ d ih =>
    intro G A hAF hG hlt hd
    rcases hlt with ⟨k', hGcard, hAcard, hne, hle⟩
    -- Find smallest index r where g_r < a_r
    have hex : ∃ idx : Fin k', G.orderEmbOfFin hGcard idx < A.orderEmbOfFin hAcard idx := by
      by_contra hall
      push_neg at hall
      apply hne
      ext z
      have heq : ∀ idx, G.orderEmbOfFin hGcard idx = A.orderEmbOfFin hAcard idx :=
        fun idx => le_antisymm (hle idx) (hall idx)
      constructor
      · intro hz
        have : z ∈ Set.range (G.orderEmbOfFin hGcard) := by rw [Finset.range_orderEmbOfFin]; exact hz
        rcases this with ⟨idx, rfl⟩; rw [heq idx]; exact Finset.orderEmbOfFin_mem A hAcard idx
      · intro hz
        have : z ∈ Set.range (A.orderEmbOfFin hAcard) := by rw [Finset.range_orderEmbOfFin]; exact hz
        rcases this with ⟨idx, rfl⟩; rw [← heq idx]; exact Finset.orderEmbOfFin_mem G hGcard idx
    set S := Finset.univ.filter (fun idx : Fin k' => G.orderEmbOfFin hGcard idx < A.orderEmbOfFin hAcard idx)
    have hSne : S.Nonempty := by
      rcases hex with ⟨idx, hidx⟩; exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩
    set r := S.min' hSne
    have hrS : r ∈ S := Finset.min'_mem S hSne
    have hrlt : G.orderEmbOfFin hGcard r < A.orderEmbOfFin hAcard r := (Finset.mem_filter.mp hrS).2
    have hbefore : ∀ t : Fin k', t < r → G.orderEmbOfFin hGcard t = A.orderEmbOfFin hAcard t := by
      intro t ht
      apply le_antisymm (hle t)
      by_contra hlt'
      push_neg at hlt'
      have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
      exact not_le_of_gt ht (Finset.min'_le S t htS)
    set g_r := G.orderEmbOfFin hGcard r
    set a_r := A.orderEmbOfFin hAcard r
    have hg_not_A : g_r ∉ A := by
      intro hmem
      have : g_r ∈ Set.range (A.orderEmbOfFin hAcard) := by rw [Finset.range_orderEmbOfFin]; exact hmem
      rcases this with ⟨t, ht⟩
      rcases lt_trichotomy t r with htr | rfl | hrt
      · have := hbefore t htr
        have hltg : G.orderEmbOfFin hGcard t < G.orderEmbOfFin hGcard r := (G.orderEmbOfFin hGcard).strictMono htr
        omega
      · omega
      · have hlta : A.orderEmbOfFin hAcard r < A.orderEmbOfFin hAcard t := (A.orderEmbOfFin hAcard).strictMono hrt
        omega
    have ha_mem_A : a_r ∈ A := Finset.orderEmbOfFin_mem A hAcard r
    have hg_mem_G : g_r ∈ G := Finset.orderEmbOfFin_mem G hGcard r
    have hg1 : 1 ≤ g_r := (Finset.mem_Icc.mp (hG hg_mem_G)).1
    have ha_m : a_r ≤ m := (Finset.mem_Icc.mp ((mem_kSubsets.mp (hFsub hAF)).1 ha_mem_A)).2
    set A' := insert g_r (A.erase a_r)
    have hA'F : A' ∈ F := by
      have := hclosed g_r a_r hg1 hrlt ha_m A hAF
      simpa [shiftSet, ha_mem_A, hg_not_A] using this
    by_cases hGA' : G = A'
    · exact hGA' ▸ hA'F
    · -- Show G ≺ A' and sum A' < sum A
      have hA'card : A'.card = k' := by
        have hnot : g_r ∉ A.erase a_r := fun h => hg_not_A (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem ha_mem_A, hAcard]
        exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 r))
      -- Compute the order embedding of A' explicitly!
      let f : Fin k' → ℕ := fun idx => if idx = r then g_r else A.orderEmbOfFin hAcard idx
      have hf_mono : StrictMono f := by
        intro u v huv
        dsimp only [f]
        by_cases hu : u = r <;> by_cases hv : v = r
        · exact absurd (hu.trans hv.symm) (ne_of_lt huv)
        · rw [if_pos hu, if_neg hv]; subst hu
          exact lt_trans hrlt ((A.orderEmbOfFin hAcard).strictMono huv)
        · rw [if_neg hu, if_pos hv]; subst hv
          rw [← hbefore u huv]
          exact (G.orderEmbOfFin hGcard).strictMono huv
        · rw [if_neg hu, if_neg hv]
          exact (A.orderEmbOfFin hAcard).strictMono huv
      have hf_range : ∀ z, z ∈ A' ↔ ∃ idx, f idx = z := by
        intro z
        constructor
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ⟨r, by simp [f]⟩
          · rcases Finset.mem_erase.mp hz' with ⟨hzne, hzA⟩
            have : z ∈ Set.range (A.orderEmbOfFin hAcard) := by rw [Finset.range_orderEmbOfFin]; exact hzA
            rcases this with ⟨idx, rfl⟩
            have hidxr : idx ≠ r := fun h => hzne (by rw [h])
            exact ⟨idx, by simp [f, hidxr]⟩
        · rintro ⟨idx, rfl⟩
          dsimp only [f]
          split_ifs with h
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem A hAcard idx⟩)
            intro heq; exact h ((A.orderEmbOfFin hAcard).injective heq)
      have hf_eq : ∀ idx, A'.orderEmbOfFin hA'card idx = f idx := by
        have heq : f = ⇑(A'.orderEmbOfFin hA'card) :=
          Finset.orderEmbOfFin_unique hA'card (fun idx => (hf_range (f idx)).mpr ⟨idx, rfl⟩) hf_mono
        exact fun idx => (congrFun heq idx).symm
      have hGltA' : shiftLt G A' := by
        refine ⟨k', hGcard, hA'card, hGA', ?_⟩
        intro idx
        rw [hf_eq idx]
        dsimp only [f]
        split_ifs with h
        · subst h; exact le_rfl
        · exact hle idx
      have hsumA' : ∑ x ∈ A', x < ∑ x ∈ A, x := by
        have hnot : g_r ∉ A.erase a_r := fun h => hg_not_A (Finset.mem_of_mem_erase h)
        rw [Finset.sum_insert hnot]
        have hsum := Finset.add_sum_erase A (fun x => x) ha_mem_A
        omega
      have hsumG_le : ∑ x ∈ G, x ≤ ∑ x ∈ A', x := by
        rw [sum_eq_sum_orderEmbOfFin hGcard, sum_eq_sum_orderEmbOfFin hA'card]
        apply Finset.sum_le_sum
        intro idx _
        rw [hf_eq idx]; dsimp only [f]; split_ifs with h
        · subst h; exact le_rfl
        · exact hle idx
      exact ih G A' hA'F hG hGltA' (by omega)

theorem port3526_prove_claim_3 : claim_3 := by
  intro m k F₀ hF₀
  -- Strong induction on famWeight F₀
  suffices h : ∀ w : ℕ, ∀ F₁ : Finset (Finset ℕ), F₁ ⊆ kSubsets m k → famWeight F₁ ≤ w →
      ∃ F : Finset (Finset ℕ), isInitial m k F ∧ F.card = F₁.card ∧ matchNum F ≤ matchNum F₁ by
    exact h (famWeight F₀) F₀ hF₀ le_rfl
  intro w
  induction w with
  | zero =>
    intro F₁ hF₁ hw
    refine ⟨F₁, isInitial_of_shift_closed hF₁ ?_, rfl, le_rfl⟩
    intro i j hi hij hjm A hAF
    by_contra hnot
    have hlt := shiftFam_weight_lt hij ⟨A, hAF, hnot⟩
    omega
  | succ w ih =>
    intro F₁ hF₁ hw
    by_cases hclosed : ∀ i j, 1 ≤ i → i < j → j ≤ m → ∀ A ∈ F₁, shiftSet i j A ∈ F₁
    · exact ⟨F₁, isInitial_of_shift_closed hF₁ hclosed, rfl, le_rfl⟩
    · push_neg at hclosed
      rcases hclosed with ⟨i, j, hi, hij, hjm, A, hAF, hnot⟩
      have hi_mem : i ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hi, by omega⟩
      have hsub := shiftFam_subset (j := j) hi_mem hF₁
      have hlt := shiftFam_weight_lt hij ⟨A, hAF, hnot⟩
      obtain ⟨F, hinit, hcard, hnu⟩ := ih (shiftFam i j F₁) hsub (by omega)
      refine ⟨F, hinit, ?_, ?_⟩
      · rw [hcard, shiftFam_card (ne_of_lt hij)]
      · exact le_trans hnu (shiftFam_matchNum_le (ne_of_lt hij))

theorem port3526_prove_claim_4 : claim_4 := by
  intro m k s hk hs F ⟨hFsub, hFinit⟩ hnu
  set B := (Finset.Icc 1 k).image (fun j => j * (s + 1))
  have hBnot : B ∉ F := by
    intro hBF
    -- Define F_i = {i + (j-1)*(s+1) : 1 ≤ j ≤ k} for i ∈ Icc 1 (s+1)
    let Fi : ℕ → Finset ℕ := fun i => (Finset.Icc 1 k).image (fun j => i + (j - 1) * (s + 1))
    have hB_eq : Fi (s + 1) = B := by
      ext x; simp only [Fi, B, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
        exact ⟨j, ⟨hj1, hjk⟩, by cases j with | zero => omega | succ j' => simp only [Nat.add_sub_cancel]; ring⟩
      · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
        exact ⟨j, ⟨hj1, hjk⟩, by cases j with | zero => omega | succ j' => simp only [Nat.add_sub_cancel]; ring⟩
    have hFi_card : ∀ i, (Fi i).card = k := by
      intro i
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        have h1 : (a - 1) * (s + 1) = (b - 1) * (s + 1) := Nat.add_left_cancel hab
        have h2 : a - 1 = b - 1 := Nat.eq_of_mul_eq_mul_right (by omega) h1
        omega
    have hFi_mem : ∀ i ∈ Finset.Icc 1 (s + 1), Fi i ∈ F := by
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, his⟩
      by_cases heq : i = s + 1
      · subst heq; rwa [hB_eq]
      · have hlt : i < s + 1 := lt_of_le_of_ne his heq
        have hBsub : B ⊆ Finset.Icc 1 m := (mem_kSubsets.mp (hFsub hBF)).1
        have hFisub : Fi i ⊆ Finset.Icc 1 m := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          have hjB : j * (s + 1) ∈ B := Finset.mem_image.mpr ⟨j, hj, rfl⟩
          have hjm := (Finset.mem_Icc.mp (hBsub hjB)).2
          rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
          have hle : i + (j - 1) * (s + 1) ≤ j * (s + 1) := by
            cases j with | zero => omega | succ j' => simp only [Nat.add_sub_cancel]; nlinarith
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        apply hFinit (Fi i) B hBF hFisub
        refine ⟨k, hFi_card i, by rw [← hB_eq]; exact hFi_card (s + 1), ?_, ?_⟩
        · intro hEq
          have hi_in : i ∈ Fi i := Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, by simp⟩
          rw [hEq] at hi_in
          rcases Finset.mem_image.mp hi_in with ⟨j, hj, hjEq⟩
          have hj1 := (Finset.mem_Icc.mp hj).1
          have : s + 1 ≤ j * (s + 1) := by nlinarith
          omega
        · -- Compute orderEmbOfFin of Fi i and B explicitly
          let embI : Fin k → ℕ := fun idx => i + idx.1 * (s + 1)
          let embB : Fin k → ℕ := fun idx => (idx.1 + 1) * (s + 1)
          have hmonoI : StrictMono embI := fun u v huv => by
            dsimp only [embI]; nlinarith [Fin.lt_def.mp huv]
          have hmonoB : StrictMono embB := fun u v huv => by
            dsimp only [embB]; nlinarith [Fin.lt_def.mp huv]
          have hmemI : ∀ idx : Fin k, embI idx ∈ Fi i := fun idx =>
            Finset.mem_image.mpr ⟨idx.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [embI]⟩
          have hmemB : ∀ idx : Fin k, embB idx ∈ B := fun idx =>
            Finset.mem_image.mpr ⟨idx.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
          have hEqI : embI = ⇑((Fi i).orderEmbOfFin (hFi_card i)) :=
            Finset.orderEmbOfFin_unique (hFi_card i) hmemI hmonoI
          have hEqB : embB = ⇑(B.orderEmbOfFin (by rw [← hB_eq]; exact hFi_card (s + 1))) :=
            Finset.orderEmbOfFin_unique (by rw [← hB_eq]; exact hFi_card (s + 1)) hmemB hmonoB
          intro idx
          rw [← congrFun hEqI idx, ← congrFun hEqB idx]
          dsimp only [embI, embB]
          nlinarith
    -- The s+1 sets Fi 1, ..., Fi (s+1) are pairwise disjoint!
    set M := (Finset.Icc 1 (s + 1)).image Fi
    have hFi_disj : ∀ i₁ ∈ Finset.Icc 1 (s + 1), ∀ i₂ ∈ Finset.Icc 1 (s + 1),
        i₁ ≠ i₂ → Disjoint (Fi i₁) (Fi i₂) := by
      intro i₁ hi₁ i₂ hi₂ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, hj₂, hEq⟩
      rcases Finset.mem_Icc.mp hi₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_Icc.mp hi₂ with ⟨h2a, h2b⟩
      have hmod : (i₂ + (j₂ - 1) * (s + 1)) % (s + 1) = (i₁ + (j₁ - 1) * (s + 1)) % (s + 1) :=
        congrArg (· % (s + 1)) hEq
      simp only [Nat.add_mul_mod_self_right] at hmod
      have h1 : i₁ - 1 < s + 1 := by omega
      have h2 : i₂ - 1 < s + 1 := by omega
      have hmod' : (i₂ - 1 + 1) % (s + 1) = (i₁ - 1 + 1) % (s + 1) := by
        rwa [Nat.sub_add_cancel h2a, Nat.sub_add_cancel h1a]
      -- Direct mod check
      by_cases h1s : i₁ = s + 1 <;> by_cases h2s : i₂ = s + 1
      · exact hne (h1s.trans h2s.symm)
      · subst h1s; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · subst h2s; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hne hmod.symm
    have hMmatch : isMatching F M := by
      refine ⟨?_, ?_⟩
      · intro X hX
        rcases Finset.mem_image.mp hX with ⟨i, hi, rfl⟩
        exact hFi_mem i hi
      · intro X hX Y hY hXY
        rcases Finset.mem_image.mp hX with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hY with ⟨i₂, hi₂, rfl⟩
        exact hFi_disj i₁ hi₁ i₂ hi₂ (fun h => hXY (by rw [h]))
    have hMcard : M.card = s + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro i₁ hi₁ i₂ hi₂ hEq
        by_contra hne
        have hd := hFi_disj i₁ hi₁ i₂ hi₂ hne
        have hpos : (Fi i₁).Nonempty := Finset.card_pos.mp (by rw [hFi_card]; omega)
        rcases hpos with ⟨x, hx⟩
        exact Finset.disjoint_left.mp hd hx (hEq ▸ hx)
    have := card_le_matchNum hMmatch
    omega
  refine ⟨hBnot, ?_⟩
  intro A hAF
  by_contra hall
  push_neg at hall
  have hAk := mem_kSubsets.mp (hFsub hAF)
  -- Show a_{j} ≥ (j+1)*(s+1) for every j : Fin k
  have hge : ∀ idx : Fin k, (idx.1 + 1) * (s + 1) ≤ A.orderEmbOfFin hAk.2 idx := by
    intro idx
    by_contra hlt
    push_neg at hlt
    have hcard_ge : idx.1 + 1 ≤ (A ∩ Finset.Icc 1 ((idx.1 + 1) * (s + 1) - 1)).card := by
      have hsub : (Finset.univ.filter (fun j : Fin k => j ≤ idx)).image (A.orderEmbOfFin hAk.2) ⊆
          A ∩ Finset.Icc 1 ((idx.1 + 1) * (s + 1) - 1) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
        have hjle : j ≤ idx := (Finset.mem_filter.mp hj).2
        have hmemA := Finset.orderEmbOfFin_mem A hAk.2 j
        have hge1 := (Finset.mem_Icc.mp (hAk.1 hmemA)).1
        have hle' : A.orderEmbOfFin hAk.2 j ≤ A.orderEmbOfFin hAk.2 idx :=
          (A.orderEmbOfFin hAk.2).monotone hjle
        exact Finset.mem_inter.mpr ⟨hmemA, Finset.mem_Icc.mpr ⟨hge1, by omega⟩⟩
      have hcard_img : ((Finset.univ.filter (fun j : Fin k => j ≤ idx)).image (A.orderEmbOfFin hAk.2)).card =
          idx.1 + 1 := by
        rw [Finset.card_image_of_injective _ (A.orderEmbOfFin hAk.2).injective]
        rw [show Finset.univ.filter (fun j : Fin k => j ≤ idx) = Finset.Iic idx by ext; simp]
        simp [Fin.card_Iic]
      calc idx.1 + 1 = ((Finset.univ.filter (fun j : Fin k => j ≤ idx)).image (A.orderEmbOfFin hAk.2)).card := hcard_img.symm
        _ ≤ (A ∩ Finset.Icc 1 ((idx.1 + 1) * (s + 1) - 1)).card := Finset.card_le_card hsub
    have := hall (idx.1 + 1) (by omega) (by omega)
    omega
  have hBsub : B ⊆ Finset.Icc 1 m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    let idx : Fin k := ⟨j - 1, by omega⟩
    have h1 := hge idx
    have h2 : idx.1 + 1 = j := by dsimp [idx]; omega
    rw [h2] at h1
    have hmem := Finset.orderEmbOfFin_mem A hAk.2 idx
    have hm := (Finset.mem_Icc.mp (hAk.1 hmem)).2
    exact Finset.mem_Icc.mpr ⟨by nlinarith, by omega⟩
  by_cases hBA : B = A
  · exact hBnot (hBA ▸ hAF)
  · have hBcard : B.card = k := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_right (by omega) hab
    have hBltA : shiftLt B A := by
      refine ⟨k, hBcard, hAk.2, hBA, ?_⟩
      let embB : Fin k → ℕ := fun idx => (idx.1 + 1) * (s + 1)
      have hmonoB : StrictMono embB := fun u v huv => by
        dsimp only [embB]; nlinarith [Fin.lt_def.mp huv]
      have hmemB : ∀ idx : Fin k, embB idx ∈ B := fun idx =>
        Finset.mem_image.mpr ⟨idx.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      have hEqB : embB = ⇑(B.orderEmbOfFin hBcard) :=
        Finset.orderEmbOfFin_unique hBcard hmemB hmonoB
      intro idx
      rw [← congrFun hEqB idx]
      exact hge idx
    exact hBnot (hFinit B A hAF hBsub hBltA)

theorem port3526_prove_claim_6 : claim_6 := by
  intro n k s hk hs F ⟨hFsub, hFinit⟩ hnu
  rw [matchNum_le_iff]
  intro M ⟨hMsub, hMdisj⟩
  by_contra hgt
  push_neg at hgt
  -- Take s+1 distinct elements of M via orderEmb or Finset.exists_subset_card_eq
  obtain ⟨M₀, hM₀sub, hM₀card⟩ := Finset.exists_subset_card_eq hgt
  -- If k = 1, shadow 1 (slice s F ∅) ⊆ {∅}, so M₀.card ≤ 1 < s + 1, contradiction!
  by_cases hk1 : k = 1
  · subst hk1
    have hsub1 : M₀ ⊆ {∅} := by
      intro G hG
      have hGs := hMsub (hM₀sub hG)
      rcases Finset.mem_biUnion.mp hGs with ⟨A, _, hGA⟩
      have hcard0 := (Finset.mem_powersetCard.mp hGA).2
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp hcard0)
    have := Finset.card_le_card hsub1
    simp only [Finset.card_singleton] at this
    omega
  · -- k ≥ 2; enumerate M₀ as G_0, ..., G_s using Finset.equivFinOfCardEq
    let e := M₀.equivFinOfCardEq hM₀card
    -- For each r : Fin (s + 1), G_r = (e.symm r).1 ∈ shadow k (slice s F ∅),
    -- so there is A_r ∈ F with A_r ∩ [s+1] = ∅ and G_r ⊆ A_r and |G_r| = k - 1.
    -- Thus A_r = insert x_r G_r for some x_r > s + 1, x_r ∉ G_r.
    have hex : ∀ r : Fin (s + 1), ∃ x : ℕ, s + 1 < x ∧ x ∉ (e.symm r).1 ∧
        insert x (e.symm r).1 ∈ F ∧ (e.symm r).1 ∩ Finset.Icc 1 (s + 1) = ∅ := by
      intro r
      have hGmem : (e.symm r).1 ∈ shadow k (slice s F ∅) := hMsub (hM₀sub (e.symm r).2)
      rcases Finset.mem_biUnion.mp hGmem with ⟨A, hAslice, hGA⟩
      rcases Finset.mem_image.mp hAslice with ⟨A', hA'filt, hA'eq⟩
      simp only [Finset.sdiff_empty] at hA'eq
      subst hA'eq
      rcases Finset.mem_filter.mp hA'filt with ⟨hA'F, hA'disj⟩
      rcases Finset.mem_powersetCard.mp hGA with ⟨hGsubA', hGcard⟩
      have hA'card : A'.card = k := (mem_kSubsets.mp (hFsub hA'F)).2
      have hdiff_card : (A' \ (e.symm r).1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hGsubA', hA'card, hGcard]; omega
      rcases Finset.card_eq_one.mp hdiff_card with ⟨x, hxEq⟩
      have hxA' : x ∈ A' := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).1
      have hxnotG : x ∉ (e.symm r).1 := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).2
      have hA'eq_ins : insert x (e.symm r).1 = A' := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxA'
          · exact hGsubA' hz'
        · intro hz
          by_cases hzG : z ∈ (e.symm r).1
          · exact Finset.mem_insert_of_mem hzG
          · have : z ∈ A' \ (e.symm r).1 := Finset.mem_sdiff.mpr ⟨hz, hzG⟩
            rw [hxEq, Finset.mem_singleton] at this
            subst this; exact Finset.mem_insert_self z _
      have hx_gt : s + 1 < x := by
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp ((mem_kSubsets.mp (hFsub hA'F)).1 hxA')).1
        by_contra hle
        push_neg at hle
        have : x ∈ A' ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.mpr ⟨hxA', Finset.mem_Icc.mpr ⟨hx1, hle⟩⟩
        rw [hA'disj] at this
        exact Finset.notMem_empty x this
      have hGdisj : (e.symm r).1 ∩ Finset.Icc 1 (s + 1) = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hzG hzI
        have : z ∈ A' ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.mpr ⟨hGsubA' hzG, hzI⟩
        rw [hA'disj] at this; exact Finset.notMem_empty z this
      exact ⟨x, hx_gt, hxnotG, hA'eq_ins.symm ▸ hA'F, hGdisj⟩
    -- Define H_r = insert (r.1 + 1) (e.symm r).1; all are in F and pairwise disjoint!
    let H : Fin (s + 1) → Finset ℕ := fun r => insert (r.1 + 1) (e.symm r).1
    have hHF : ∀ r, H r ∈ F := by
      intro r
      obtain ⟨x, hxgt, hxnotG, hAxF, hGdisj⟩ := hex r
      have hr_notG : r.1 + 1 ∉ (e.symm r).1 := by
        intro hmem
        have : r.1 + 1 ∈ (e.symm r).1 ∩ Finset.Icc 1 (s + 1) :=
          Finset.mem_inter.mpr ⟨hmem, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        rw [hGdisj] at this; exact Finset.notMem_empty _ this
      have hHr_eq : H r = insert (r.1 + 1) ((insert x (e.symm r).1).erase x) := by
        simp [H, Finset.erase_insert hxnotG]
      have hAxsub := (mem_kSubsets.mp (hFsub hAxF)).1
      have hHrsub : H r ⊆ Finset.Icc 1 n := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · have hxle := (Finset.mem_Icc.mp (hAxsub (Finset.mem_insert_self x _))).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact hAxsub (Finset.mem_insert_of_mem hz')
      have hlt : shiftLt (H r) (insert x (e.symm r).1) := by
        rw [hHr_eq]
        exact shiftLt_of_replace (Finset.mem_insert_self x _)
          (fun h => by
            rcases Finset.mem_insert.mp h with h1 | h2
            · omega
            · exact hr_notG h2)
          (by omega)
      exact hFinit (H r) (insert x (e.symm r).1) hAxF hHrsub hlt
    have hHdisj : ∀ r₁ r₂ : Fin (s + 1), r₁ ≠ r₂ → Disjoint (H r₁) (H r₂) := by
      intro r₁ r₂ hne
      obtain ⟨_, _, _, _, hG1disj⟩ := hex r₁
      obtain ⟨_, _, _, _, hG2disj⟩ := hex r₂
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1' <;>
      rcases Finset.mem_insert.mp hz2 with h2 | hz2'
      · exact hne (Fin.ext (by omega))
      · have : r₁.1 + 1 ∈ (e.symm r₂).1 ∩ Finset.Icc 1 (s + 1) :=
          Finset.mem_inter.mpr ⟨hz2', Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        rw [hG2disj] at this; exact Finset.notMem_empty _ this
      · rw [h2] at hz1'
        have : r₂.1 + 1 ∈ (e.symm r₁).1 ∩ Finset.Icc 1 (s + 1) :=
          Finset.mem_inter.mpr ⟨hz1', Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        rw [hG1disj] at this; exact Finset.notMem_empty _ this
      · have hneG : (e.symm r₁).1 ≠ (e.symm r₂).1 := fun h => hne (e.symm.injective (Subtype.ext h))
        exact Finset.disjoint_left.mp (hMdisj _ (hM₀sub (e.symm r₁).2) _ (hM₀sub (e.symm r₂).2) hneG) hz1' hz2'
    set M' := Finset.univ.image H
    have hM'match : isMatching F M' := by
      refine ⟨?_, ?_⟩
      · intro X hX; rcases Finset.mem_image.mp hX with ⟨r, _, rfl⟩; exact hHF r
      · intro X hX Y hY hXY
        rcases Finset.mem_image.mp hX with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hY with ⟨r₂, _, rfl⟩
        exact hHdisj r₁ r₂ (fun h => hXY (by rw [h]))
    have hM'card : M'.card = s + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ hEq
        by_contra hne
        exact Finset.disjoint_left.mp (hHdisj r₁ r₂ hne) (Finset.mem_insert_self _ _) (hEq ▸ Finset.mem_insert_self _ _)
    have := card_le_matchNum hM'match
    omega

private theorem shadow_isInitial {m k : ℕ} {G : Finset (Finset ℕ)}
    (hk : 1 ≤ k) (hG : isInitial m k G) :
    isInitial m (k - 1) (shadow k G) := by
  have hsub : shadow k G ⊆ kSubsets m (k - 1) := by
    intro H hH
    rcases Finset.mem_biUnion.mp hH with ⟨A, hAG, hHA⟩
    rcases Finset.mem_powersetCard.mp hHA with ⟨hHsubA, hHcard⟩
    exact mem_kSubsets.mpr ⟨Finset.Subset.trans hHsubA (mem_kSubsets.mp (hG.1 hAG)).1, hHcard⟩
  apply isInitial_of_shift_closed hsub
  intro i j hi hij hjm H hH
  rcases Finset.mem_biUnion.mp hH with ⟨A, hAG, hHA⟩
  rcases Finset.mem_powersetCard.mp hHA with ⟨hHsubA, hHcard⟩
  have hAcard := (mem_kSubsets.mp (hG.1 hAG)).2
  have hAsub := (mem_kSubsets.mp (hG.1 hAG)).1
  unfold shiftSet
  split_ifs with hcond
  · rcases hcond with ⟨hjH, hiH⟩
    by_cases hiA : i ∈ A
    · -- i ∈ A and j ∈ H ⊆ A, so insert i (H.erase j) ⊆ A and has card k-1!
      refine Finset.mem_biUnion.mpr ⟨A, hAG, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hiA
        · exact hHsubA (Finset.mem_of_mem_erase hz')
      · have hnot : i ∉ H.erase j := fun h => hiH (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hjH, hHcard]
        have hpos : 0 < H.card := Finset.card_pos.mpr ⟨j, hjH⟩
        omega
    · -- i ∉ A and j ∈ A, so A' = insert i (A.erase j) ∈ G by initiality!
      set A' := insert i (A.erase j)
      have hjA : j ∈ A := hHsubA hjH
      have hA'sub : A' ⊆ Finset.Icc 1 m := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hzi | hz'
        · subst hzi; exact Finset.mem_Icc.mpr ⟨hi, by omega⟩
        · exact hAsub (Finset.mem_of_mem_erase hz')
      have hA'G : A' ∈ G := hG.2 A' A hAG hA'sub (shiftLt_of_replace hjA hiA hij)
      refine Finset.mem_biUnion.mpr ⟨A', hA'G, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with hzi | hz'
        · rw [hzi]; exact Finset.mem_insert_self i _
        · rcases Finset.mem_erase.mp hz' with ⟨hzj, hzH⟩
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzj, hHsubA hzH⟩)
      · have hnot : i ∉ H.erase j := fun h => hiH (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hjH, hHcard]
        have hpos : 0 < H.card := Finset.card_pos.mpr ⟨j, hjH⟩
        omega
  · exact hH

private theorem cor22_ge_two :
    ∀ m k s : ℕ, 2 ≤ k → 1 ≤ s → ∀ G : Finset (Finset ℕ),
      isInitial m k G → matchNum (shadow k G) ≤ s →
        ∀ F ∈ G, ∃ i, 1 ≤ i ∧ i < k ∧ i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card := by
  intro m k s hk hs G hGinit hnu F hFG
  have hshInit := shadow_isInitial (by omega) hGinit
  have hFcard : F.card = k := (mem_kSubsets.mp (hGinit.1 hFG)).2
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  set j := F.min' hFne
  have hjF : j ∈ F := Finset.min'_mem F hFne
  set F' := F.erase j
  have hF'sh : F' ∈ shadow k G := by
    refine Finset.mem_biUnion.mpr ⟨F, hFG, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset j F, ?_⟩⟩
    rw [Finset.card_erase_of_mem hjF, hFcard]
  obtain ⟨_, hprop4⟩ := port3526_prove_claim_4 m (k - 1) s (by omega) hs (shadow k G) hshInit hnu
  obtain ⟨i, hi1, hik, hicard⟩ := hprop4 F' hF'sh
  refine ⟨i, hi1, by omega, ?_⟩
  -- Since i ≥ 1 and |F' ∩ [i(s+1)-1]| ≥ i ≥ 1, there is y ∈ F' with y ≤ i(s+1)-1, so j ≤ y ≤ i(s+1)-1!
  have hne' : (F' ∩ Finset.Icc 1 (i * (s + 1) - 1)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨y, hy⟩ := hne'
  rcases Finset.mem_inter.mp hy with ⟨hyF', hyI⟩
  have hjy : j ≤ y := Finset.min'_le F y (Finset.mem_of_mem_erase hyF')
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp ((mem_kSubsets.mp (hGinit.1 hFG)).1 hjF)).1
  have hjI : j ∈ Finset.Icc 1 (i * (s + 1) - 1) :=
    Finset.mem_Icc.mpr ⟨hj1, le_trans hjy (Finset.mem_Icc.mp hyI).2⟩
  have heq : F ∩ Finset.Icc 1 (i * (s + 1) - 1) = insert j (F' ∩ Finset.Icc 1 (i * (s + 1) - 1)) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, F', Finset.mem_erase]
    constructor
    · rintro ⟨hzF, hzI⟩
      by_cases hzj : z = j
      · left; exact hzj
      · right; exact ⟨⟨hzj, hzF⟩, hzI⟩
    · rintro (rfl | ⟨⟨_, hzF⟩, hzI⟩)
      · exact ⟨hjF, hjI⟩
      · exact ⟨hzF, hzI⟩
  have hnot : j ∉ F' ∩ Finset.Icc 1 (i * (s + 1) - 1) := by
    simp [F', Finset.mem_inter, Finset.mem_erase]
  rw [heq, Finset.card_insert_of_notMem hnot]
  omega


private theorem iIndex_spec {m k s : ℕ} {G : Finset (Finset ℕ)}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (hGinit : isInitial m k G) (hnu : matchNum (shadow k G) ≤ s)
    {F : Finset ℕ} (hFG : F ∈ G) :
    1 ≤ iIndex k s F ∧ iIndex k s F < k ∧
    (F ∩ Finset.Icc 1 (iIndex k s F * (s + 1) - 1)).card = iIndex k s F + 1 ∧
    (∀ j, iIndex k s F < j → j < k → (F ∩ Finset.Icc 1 (j * (s + 1) - 1)).card ≤ j) ∧
    (tail k s F).card = k - iIndex k s F - 1 := by
  set S := (Finset.Ico 1 k).filter (fun i => i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi1, hik, hic⟩ := cor22_ge_two m k s hk hs G hGinit hnu F hFG
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hik⟩, hic⟩⟩
  have hmem : iIndex k s F ∈ S := by
    obtain ⟨i, hiS, hiEq⟩ := Finset.exists_mem_eq_sup S hSne id
    change S.sup id ∈ S
    rw [hiEq]
    exact hiS
  have hle_sup : ∀ j ∈ S, j ≤ iIndex k s F := fun j hj => Finset.le_sup (f := id) hj
  rcases Finset.mem_filter.mp hmem with ⟨hIco, hge⟩
  rcases Finset.mem_Ico.mp hIco with ⟨hi1, hik⟩
  have hmax : ∀ j, iIndex k s F < j → j < k → (F ∩ Finset.Icc 1 (j * (s + 1) - 1)).card ≤ j := by
    intro j hgt hjk
    by_contra hc
    push_neg at hc
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hjk⟩, hc⟩
    have := hle_sup j hjS
    omega
  have hFcard : F.card = k := (mem_kSubsets.mp (hGinit.1 hFG)).2
  have heq : (F ∩ Finset.Icc 1 (iIndex k s F * (s + 1) - 1)).card = iIndex k s F + 1 := by
    apply le_antisymm _ hge
    by_cases hlast : iIndex k s F + 1 = k
    · have := Finset.card_le_card (Finset.inter_subset_left (s₁ := F) (s₂ := Finset.Icc 1 (iIndex k s F * (s + 1) - 1)))
      omega
    · have hlt : iIndex k s F + 1 < k := by omega
      have hm := hmax (iIndex k s F + 1) (by omega) hlt
      have hsub : F ∩ Finset.Icc 1 (iIndex k s F * (s + 1) - 1) ⊆
          F ∩ Finset.Icc 1 ((iIndex k s F + 1) * (s + 1) - 1) := by
        apply Finset.inter_subset_inter_left
        apply Finset.Icc_subset_Icc_right
        have : iIndex k s F * (s + 1) ≤ (iIndex k s F + 1) * (s + 1) :=
          Nat.mul_le_mul_right (s + 1) (Nat.le_succ _)
        omega
      exact le_trans (Finset.card_le_card hsub) hm
  have htail_card : (tail k s F).card = k - iIndex k s F - 1 := by
    unfold tail
    have hadd := Finset.card_sdiff_add_card_inter F (Finset.Icc 1 (iIndex k s F * (s + 1) - 1))
    rw [heq, hFcard] at hadd
    omega
  exact ⟨hi1, hik, heq, hmax, htail_card⟩

theorem port3526_prove_claim_9 : claim_9 := by
  intro m k s hk hs G hGinit hnu T T' _ _ hne
  by_cases hk1 : k = 1
  · subst hk1
    rw [Finset.disjoint_left]
    intro A hA _
    rcases Finset.mem_filter.mp hA with ⟨hAsh, ⟨F, hFG, hTF, _⟩⟩
    rcases Finset.mem_biUnion.mp hAsh with ⟨B, _, hAB⟩
    have hA0 : A.card = 0 := (Finset.mem_powersetCard.mp hAB).2
    have hF1 : F.card = 1 := (mem_kSubsets.mp (hGinit.1 (Finset.mem_filter.mp hFG).1)).2
    have hi0 : iIndex 1 s F = 0 := by simp [iIndex]
    have hTFcard : (tail 1 s F).card = 1 := by simp [tail, hi0, hF1]
    have := Finset.card_le_card hTF
    omega
  · have hk2 : 2 ≤ k := by omega
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    rcases Finset.mem_filter.mp hA1 with ⟨hAsh1, ⟨F1, hF1mem, hT1A, hAF1⟩⟩
    rcases Finset.mem_filter.mp hA2 with ⟨_, ⟨F2, hF2mem, hT2A, hAF2⟩⟩
    rcases Finset.mem_filter.mp hF1mem with ⟨hF1G, hT1eq⟩
    rcases Finset.mem_filter.mp hF2mem with ⟨hF2G, hT2eq⟩
    have hAcard : A.card = k - 1 := by
      rcases Finset.mem_biUnion.mp hAsh1 with ⟨B, _, hAB⟩
      exact (Finset.mem_powersetCard.mp hAB).2
    have hspec1 := iIndex_spec hk2 hs hGinit hnu hF1G
    have hspec2 := iIndex_spec hk2 hs hGinit hnu hF2G
    -- WLOG consider |T1| = |T2|, |T2| < |T1|, |T1| < |T2|
    -- Key helper: if |T'| < |T| and T, T' ⊆ A ⊆ F1, F2 then contradiction!
    have hlt_contra : ∀ (X Y : Finset ℕ), X ∈ G → Y ∈ G →
        tail k s X ⊆ A → A ⊆ X → tail k s Y ⊆ A → A ⊆ Y →
        (tail k s Y).card < (tail k s X).card → False := by
      intro X Y hXG hYG hTXA hAX hTYA hAY hlt
      have hspX := iIndex_spec hk2 hs hGinit hnu hXG
      have hspY := iIndex_spec hk2 hs hGinit hnu hYG
      have hi_lt : iIndex k s X < iIndex k s Y := by omega
      -- Every element of tail k s Y is > iIndex k s Y * (s+1) - 1 ≥ iIndex k s X * (s+1) - 1
      -- Wait: X \ [i_Y*(s+1)-1] ⊆ X \ [i_X*(s+1)-1] = tail X ⊆ A ⊆ Y, so X \ [i_Y*(s+1)-1] ⊆ Y \ [i_Y*(s+1)-1] = tail Y!
      have hsub : X \ Finset.Icc 1 (iIndex k s Y * (s + 1) - 1) ⊆ tail k s Y := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzX, hznotI⟩
        have hznotIX : z ∉ Finset.Icc 1 (iIndex k s X * (s + 1) - 1) := by
          intro hmem
          apply hznotI
          have hmul : iIndex k s X * (s + 1) ≤ iIndex k s Y * (s + 1) :=
            Nat.mul_le_mul_right (s + 1) (le_of_lt hi_lt)
          exact Finset.Icc_subset_Icc_right (by omega) hmem
        have hzTX : z ∈ tail k s X := Finset.mem_sdiff.mpr ⟨hzX, hznotIX⟩
        have hzY : z ∈ Y := hAY (hTXA hzTX)
        exact Finset.mem_sdiff.mpr ⟨hzY, hznotI⟩
      have hcard_sdiff : (X \ Finset.Icc 1 (iIndex k s Y * (s + 1) - 1)).card ≤ k - iIndex k s Y - 1 := by
        rw [← hspY.2.2.2.2]
        exact Finset.card_le_card hsub
      have hXcard : X.card = k := (mem_kSubsets.mp (hGinit.1 hXG)).2
      have hadd := Finset.card_sdiff_add_card_inter X (Finset.Icc 1 (iIndex k s Y * (s + 1) - 1))
      have hmaxX := hspX.2.2.2.1 (iIndex k s Y) hi_lt hspY.2.1
      omega
    rcases lt_trichotomy T.card T'.card with hlt | heq | hgt
    · exact hlt_contra F2 F1 hF2G hF1G hT2A hAF2 hT1A hAF1 (by rwa [hT1eq, hT2eq])
    · -- Same card => same iIndex => T = A \ [i*(s+1)-1] = T'!!
      have hi_eq : iIndex k s F1 = iIndex k s F2 := by
        have h1 := hspec1.2.2.2.2; have h2 := hspec2.2.2.2.2
        rw [hT1eq] at h1; rw [hT2eq] at h2; omega
      -- Since T ⊆ A ⊆ F1 and T = F1 \ [i*(s+1)-1], T = A \ [i*(s+1)-1]!
      have hTA : T = A \ Finset.Icc 1 (iIndex k s F1 * (s + 1) - 1) := by
        ext z
        constructor
        · intro hz
          have hz1 : z ∈ tail k s F1 := hT1eq.symm ▸ hz
          exact Finset.mem_sdiff.mpr ⟨hT1A hz1, (Finset.mem_sdiff.mp hz1).2⟩
        · intro hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hznot⟩
          rw [← hT1eq]
          exact Finset.mem_sdiff.mpr ⟨hAF1 hzA, hznot⟩
      have hT'A : T' = A \ Finset.Icc 1 (iIndex k s F2 * (s + 1) - 1) := by
        ext z
        constructor
        · intro hz
          have hz2 : z ∈ tail k s F2 := hT2eq.symm ▸ hz
          exact Finset.mem_sdiff.mpr ⟨hT2A hz2, (Finset.mem_sdiff.mp hz2).2⟩
        · intro hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hznot⟩
          rw [← hT2eq]
          exact Finset.mem_sdiff.mpr ⟨hAF2 hzA, hznot⟩
      exact hne (by rw [hTA, hT'A, hi_eq])
    · exact hlt_contra F1 F2 hF1G hF2G hT1A hAF1 hT2A hAF2 (by rwa [hT1eq, hT2eq])

theorem port3526_prove_claim_8 : claim_8 := by
  intro m k s hk hs G hGinit hnu
  have hdisj_T := port3526_prove_claim_9 m k s hk hs G hGinit hnu
  -- First prove disjointness of resShadow (partGi i) and resShadow (partGi j)
  have hdisj_ij : ∀ i j, 1 ≤ i → i < k → 1 ≤ j → j < k → i ≠ j →
      Disjoint (resShadow k s (partGi k s i G)) (resShadow k s (partGi k s j G)) := by
    intro i j hi1 hik hj1 hjk hij
    have hk2 : 2 ≤ k := by omega
    rw [Finset.disjoint_left]
    intro A hAi hAj
    rcases Finset.mem_filter.mp hAi with ⟨hAsh1, ⟨F1, hF1i, hT1A, hAF1⟩⟩
    rcases Finset.mem_filter.mp hAj with ⟨hAsh2, ⟨F2, hF2j, hT2A, hAF2⟩⟩
    rcases Finset.mem_filter.mp hF1i with ⟨hF1G, hiF1⟩
    rcases Finset.mem_filter.mp hF2j with ⟨hF2G, hjF2⟩
    have hsp1 := iIndex_spec hk2 hs hGinit hnu hF1G
    have hsp2 := iIndex_spec hk2 hs hGinit hnu hF2G
    have hTne : tail k s F1 ≠ tail k s F2 := by
      intro hEq
      have hc := congrArg Finset.card hEq
      rw [hsp1.2.2.2.2, hsp2.2.2.2.2, hiF1, hjF2] at hc
      omega
    have hT1sub : tail k s F1 ⊆ Finset.Icc 1 m :=
      Finset.Subset.trans Finset.sdiff_subset (mem_kSubsets.mp (hGinit.1 hF1G)).1
    have hT2sub : tail k s F2 ⊆ Finset.Icc 1 m :=
      Finset.Subset.trans Finset.sdiff_subset (mem_kSubsets.mp (hGinit.1 hF2G)).1
    have hA1 : A ∈ resShadow k s (partGPlusT k s G (tail k s F1)) := by
      refine Finset.mem_filter.mpr ⟨?_, ⟨F1, Finset.mem_filter.mpr ⟨hF1G, rfl⟩, hT1A, hAF1⟩⟩
      rcases Finset.mem_biUnion.mp hAsh1 with ⟨B, _, hAB⟩
      exact Finset.mem_biUnion.mpr ⟨F1, Finset.mem_filter.mpr ⟨hF1G, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨hAF1, (Finset.mem_powersetCard.mp hAB).2⟩⟩
    have hA2 : A ∈ resShadow k s (partGPlusT k s G (tail k s F2)) := by
      refine Finset.mem_filter.mpr ⟨?_, ⟨F2, Finset.mem_filter.mpr ⟨hF2G, rfl⟩, hT2A, hAF2⟩⟩
      rcases Finset.mem_biUnion.mp hAsh2 with ⟨B, _, hAB⟩
      exact Finset.mem_biUnion.mpr ⟨F2, Finset.mem_filter.mpr ⟨hF2G, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨hAF2, (Finset.mem_powersetCard.mp hAB).2⟩⟩
    exact Finset.disjoint_left.mp (hdisj_T _ _ hT1sub hT2sub hTne) hA1 hA2
  refine ⟨?_, hdisj_ij⟩
  intro i hi1 hik
  have hk2 : 2 ≤ k := by omega
  -- Prove natural number version: (i + 1) * |G_i| ≤ (i * s) * |∂_res G_i|
  suffices hnat : (i + 1) * (partGi k s i G).card ≤ (i * s) * (resShadow k s (partGi k s i G)).card by
    have his_pos : (0 : ℝ) < ((i * s : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (by omega))
    rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ his_pos]
    have hcast : ((i + 1 : ℕ) : ℝ) * ((partGi k s i G).card : ℝ) ≤
        ((resShadow k s (partGi k s i G)).card : ℝ) * ((i * s : ℕ) : ℝ) := by
      exact_mod_cast (by linarith : (i + 1) * (partGi k s i G).card ≤ (resShadow k s (partGi k s i G)).card * (i * s))
    simpa [Nat.cast_add, Nat.cast_one] using hcast
  -- Partition G_i by T = tail k s F
  set Ts := (partGi k s i G).image (tail k s)
  have hGi_eq : partGi k s i G = Ts.biUnion (fun T => partGPlusT k s (partGi k s i G) T) := by
    ext F
    simp only [Finset.mem_biUnion, Ts, Finset.mem_image, partGPlusT, Finset.mem_filter]
    constructor
    · intro hF; exact ⟨tail k s F, ⟨F, hF, rfl⟩, hF, rfl⟩
    · rintro ⟨T, _, hF, _⟩; exact hF
  have hGi_card : (partGi k s i G).card = ∑ T ∈ Ts, (partGPlusT k s (partGi k s i G) T).card := by
    conv_lhs => rw [hGi_eq]
    rw [Finset.card_biUnion]
    intro T1 _ T2 _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro F h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsh_sub : Ts.biUnion (fun T => resShadow k s (partGPlusT k s (partGi k s i G) T)) ⊆
      resShadow k s (partGi k s i G) := by
    intro A hA
    rcases Finset.mem_biUnion.mp hA with ⟨T, _, hAT⟩
    rcases Finset.mem_filter.mp hAT with ⟨hAsh, ⟨F, hFT, hTFA, hAF⟩⟩
    have hFi := (Finset.mem_filter.mp hFT).1
    rcases Finset.mem_biUnion.mp hAsh with ⟨B, _, hAB⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨F, hFi,
      Finset.mem_powersetCard.mpr ⟨hAF, (Finset.mem_powersetCard.mp hAB).2⟩⟩, ⟨F, hFi, hTFA, hAF⟩⟩
  have hsh_disj : (Ts : Set (Finset ℕ)).PairwiseDisjoint (fun T => resShadow k s (partGPlusT k s (partGi k s i G) T)) := by
    intro T1 hT1 T2 hT2 hne
    rcases Finset.mem_image.mp hT1 with ⟨F1, hF1, rfl⟩
    rcases Finset.mem_image.mp hT2 with ⟨F2, hF2, rfl⟩
    have hT1sub : tail k s F1 ⊆ Finset.Icc 1 m :=
      Finset.Subset.trans Finset.sdiff_subset (mem_kSubsets.mp (hGinit.1 (Finset.mem_filter.mp hF1).1)).1
    have hT2sub : tail k s F2 ⊆ Finset.Icc 1 m :=
      Finset.Subset.trans Finset.sdiff_subset (mem_kSubsets.mp (hGinit.1 (Finset.mem_filter.mp hF2).1)).1
    have hsub1 : resShadow k s (partGPlusT k s (partGi k s i G) (tail k s F1)) ⊆
        resShadow k s (partGPlusT k s G (tail k s F1)) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAsh, ⟨F, hFT, hTFA, hAF⟩⟩
      rcases Finset.mem_filter.mp hFT with ⟨hFi, hFeq⟩
      have hFG := (Finset.mem_filter.mp hFi).1
      rcases Finset.mem_biUnion.mp hAsh with ⟨B, _, hAB⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨F, Finset.mem_filter.mpr ⟨hFG, hFeq⟩,
        Finset.mem_powersetCard.mpr ⟨hAF, (Finset.mem_powersetCard.mp hAB).2⟩⟩,
        ⟨F, Finset.mem_filter.mpr ⟨hFG, hFeq⟩, hTFA, hAF⟩⟩
    have hsub2 : resShadow k s (partGPlusT k s (partGi k s i G) (tail k s F2)) ⊆
        resShadow k s (partGPlusT k s G (tail k s F2)) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAsh, ⟨F, hFT, hTFA, hAF⟩⟩
      rcases Finset.mem_filter.mp hFT with ⟨hFi, hFeq⟩
      have hFG := (Finset.mem_filter.mp hFi).1
      rcases Finset.mem_biUnion.mp hAsh with ⟨B, _, hAB⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨F, Finset.mem_filter.mpr ⟨hFG, hFeq⟩,
        Finset.mem_powersetCard.mpr ⟨hAF, (Finset.mem_powersetCard.mp hAB).2⟩⟩,
        ⟨F, Finset.mem_filter.mpr ⟨hFG, hFeq⟩, hTFA, hAF⟩⟩
    exact Disjoint.mono hsub1 hsub2 (hdisj_T _ _ hT1sub hT2sub hne)
  have hsh_card : ∑ T ∈ Ts, (resShadow k s (partGPlusT k s (partGi k s i G) T)).card ≤
      (resShadow k s (partGi k s i G)).card := by
    rw [← Finset.card_biUnion hsh_disj]
    exact Finset.card_le_card hsh_sub
  rw [hGi_card, Finset.mul_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left (i * s) hsh_card)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T hT
  -- Double counting for fixed T ∈ Ts!
  set HT := partGPlusT k s (partGi k s i G) T
  set ST := resShadow k s HT
  -- Count pairs (F, A) with F ∈ HT, A ∈ ST, A ⊆ F
  -- Each F ∈ HT has F \ T ⊆ [i*(s+1)-1] of size i + 1, so removing any x ∈ F \ T gives A ∈ ST (i+1 choices!)
  have hleft : (i + 1) * HT.card ≤ ∑ F ∈ HT, (ST.filter (fun A => A ⊆ F)).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hFi, hFT⟩
    rcases Finset.mem_filter.mp hFi with ⟨hFG, hiF⟩
    have hsp := iIndex_spec hk2 hs hGinit hnu hFG
    set H := F ∩ Finset.Icc 1 (i * (s + 1) - 1)
    have hHcard : H.card = i + 1 := by simpa [H, hiF] using hsp.2.2.1
    have hFcard : F.card = k := (mem_kSubsets.mp (hGinit.1 hFG)).2
    have himg_sub : H.image (fun x => F.erase x) ⊆ ST.filter (fun A => A ⊆ F) := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨x, hxH, rfl⟩
      have hxF : x ∈ F := (Finset.mem_inter.mp hxH).1
      have hxI : x ∈ Finset.Icc 1 (i * (s + 1) - 1) := (Finset.mem_inter.mp hxH).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ⟨F, hF, ?_, Finset.erase_subset x F⟩⟩, Finset.erase_subset x F⟩
      · refine Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset x F, ?_⟩⟩
        rw [Finset.card_erase_of_mem hxF, hFcard]
      · intro z hz
        have hzx : z ≠ x := by
          intro h; subst h
          have := (Finset.mem_sdiff.mp hz).2
          rw [hiF] at this; exact this hxI
        exact Finset.mem_erase.mpr ⟨hzx, (Finset.mem_sdiff.mp hz).1⟩
    have hcard_img : (H.image (fun x => F.erase x)).card = H.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hEq
      dsimp only at hEq
      have hxF := (Finset.mem_inter.mp hx).1
      have hyF := (Finset.mem_inter.mp hy).1
      by_contra hxy
      have : x ∈ F.erase y := Finset.mem_erase.mpr ⟨hxy, hxF⟩
      rw [← hEq] at this
      exact (Finset.mem_erase.mp this).1 rfl
    rw [← hHcard, ← hcard_img]
    exact Finset.card_le_card himg_sub
  -- Each A ∈ ST is contained in at most i*s sets F ∈ HT (since F = insert x A with x ∈ [i*(s+1)-1] \ A, and |A ∩ [i*(s+1)-1]| = i!)
  have hright : ∑ A ∈ ST, (HT.filter (fun F => A ⊆ F)).card ≤ (i * s) * ST.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAsh, ⟨F0, hF0T, hTF0A, hAF0⟩⟩
    rcases Finset.mem_biUnion.mp hAsh with ⟨_, _, hAB⟩
    have hAcard : A.card = k - 1 := (Finset.mem_powersetCard.mp hAB).2
    rcases Finset.mem_filter.mp hF0T with ⟨hF0i, hF0Teq⟩
    rcases Finset.mem_filter.mp hF0i with ⟨hF0G, hiF0⟩
    have hsp0 := iIndex_spec hk2 hs hGinit hnu hF0G
    -- Notice A ∩ [i(s+1)-1] has cardinality i (since T ⊆ A ⊆ F0, T = F0 \ [i(s+1)-1], |T| = k - i - 1, |A| = k - 1)
    have hAinter : (A ∩ Finset.Icc 1 (i * (s + 1) - 1)).card = i := by
      have hsdiff : A \ Finset.Icc 1 (i * (s + 1) - 1) = tail k s F0 := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hznot⟩
          unfold tail; rw [hiF0]; exact Finset.mem_sdiff.mpr ⟨hAF0 hzA, hznot⟩
        · intro hz
          have hzA : z ∈ A := hTF0A hz
          have hznot : z ∉ Finset.Icc 1 (i * (s + 1) - 1) := by
            rw [← hiF0]; exact (Finset.mem_sdiff.mp hz).2
          exact Finset.mem_sdiff.mpr ⟨hzA, hznot⟩
      have hadd := Finset.card_sdiff_add_card_inter A (Finset.Icc 1 (i * (s + 1) - 1))
      rw [hsdiff, hsp0.2.2.2.2, hiF0, hAcard] at hadd
      omega
    -- Map each F ∈ HT.filter (A ⊆ ·) to the unique x ∈ F \ A, via an injection into [i(s+1)-1] \ A!
    have hinj_map : (HT.filter (fun F => A ⊆ F)).card ≤ (Finset.Icc 1 (i * (s + 1) - 1) \ A).card := by
      have hsub_img : HT.filter (fun F => A ⊆ F) ⊆
          (Finset.Icc 1 (i * (s + 1) - 1) \ A).image (fun x => insert x A) := by
        intro F hF
        rcases Finset.mem_filter.mp hF with ⟨hFT, hAF⟩
        rcases Finset.mem_filter.mp hFT with ⟨hFi, hFTeq⟩
        rcases Finset.mem_filter.mp hFi with ⟨hFG, hiF⟩
        have hFcard : F.card = k := (mem_kSubsets.mp (hGinit.1 hFG)).2
        have hdiff1 : (F \ A).card = 1 := by
          rw [Finset.card_sdiff_of_subset hAF, hFcard, hAcard]; omega
        rcases Finset.card_eq_one.mp hdiff1 with ⟨x, hxEq⟩
        have hxF : x ∈ F := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).1
        have hxnotA : x ∉ A := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).2
        have hxI : x ∈ Finset.Icc 1 (i * (s + 1) - 1) := by
          by_contra hnotI
          have hxT : x ∈ tail k s F := by
            unfold tail; rw [hiF]; exact Finset.mem_sdiff.mpr ⟨hxF, hnotI⟩
          rw [hFTeq, ← hF0Teq] at hxT
          exact hxnotA (hTF0A hxT)
        refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxI, hxnotA⟩, ?_⟩
        ext z
        constructor
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxF
          · exact hAF hz'
        · intro hz
          by_cases hzA : z ∈ A
          · exact Finset.mem_insert_of_mem hzA
          · have : z ∈ F \ A := Finset.mem_sdiff.mpr ⟨hz, hzA⟩
            rw [hxEq, Finset.mem_singleton] at this
            subst this; exact Finset.mem_insert_self z _
      exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
    have hbound : (Finset.Icc 1 (i * (s + 1) - 1) \ A).card ≤ i * s := by
      have hadd := Finset.card_sdiff_add_card_inter (Finset.Icc 1 (i * (s + 1) - 1)) A
      rw [Finset.inter_comm, hAinter, Nat.card_Icc] at hadd
      have : i * (s + 1) - 1 + 1 - 1 = i * (s + 1) - 1 := by omega
      have hmul : i * (s + 1) = i * s + i := by ring
      omega
    exact le_trans hinj_map hbound
  -- Swap sums
  have hswap : ∑ F ∈ HT, (ST.filter (fun A => A ⊆ F)).card = ∑ A ∈ ST, (HT.filter (fun F => A ⊆ F)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  omega

theorem port3526_prove_claim_5 : claim_5 := by
  intro n k s hk hs F hFinit hnu
  set F0 := slice s F ∅
  -- Case k = 1: if F0 is empty, 0 ≤ 0; if nonempty, shadow has ∅ so card ≥ 1, and |F0| ≤ |F| ≤ s since all 1-sets are pairwise disjoint!
  by_cases hk1 : k = 1
  · subst hk1
    by_cases hne : F0.Nonempty
    · obtain ⟨A, hAF0⟩ := hne
      have hsh1 : 1 ≤ (shadow 1 F0).card := by
        refine Finset.card_pos.mpr ⟨∅, Finset.mem_biUnion.mpr ⟨A, hAF0, ?_⟩⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.empty_subset A, by simp⟩
      have hF0subF : F0 ⊆ F := by
        intro X hX
        rcases Finset.mem_image.mp hX with ⟨Y, hY, rfl⟩
        simpa using (Finset.mem_filter.mp hY).1
      have hF0match : isMatching F F0 := by
        refine ⟨hF0subF, ?_⟩
        intro X hX Y hY hXY
        have hXc : X.card = 1 := (mem_kSubsets.mp (hFinit.1 (hF0subF hX))).2
        have hYc : Y.card = 1 := (mem_kSubsets.mp (hFinit.1 (hF0subF hY))).2
        rcases Finset.card_eq_one.mp hXc with ⟨x, rfl⟩
        rcases Finset.card_eq_one.mp hYc with ⟨y, rfl⟩
        rw [Finset.disjoint_singleton]
        intro h; exact hXY (by rw [h])
      have hle : F0.card ≤ s := le_trans (card_le_matchNum hF0match) hnu
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  · -- k ≥ 2: shift F0 down by (s+1) to get an initial family G on [n - (s+1)] with nu(∂G) ≤ s!
    have hk2 : 2 ≤ k := by omega
    have hF0_elements : ∀ A ∈ F0, A ∈ F ∧ A ⊆ Finset.Icc (s + 2) n ∧ A.card = k := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨A', hA'f, rfl⟩
      simp only [Finset.sdiff_empty]
      rcases Finset.mem_filter.mp hA'f with ⟨hA'F, hA'disj⟩
      have hAk := mem_kSubsets.mp (hFinit.1 hA'F)
      refine ⟨hA'F, ?_, hAk.2⟩
      intro x hx
      rcases Finset.mem_Icc.mp (hAk.1 hx) with ⟨hx1, hxn⟩
      have hxgt : s + 1 < x := by
        by_contra hle; push_neg at hle
        have : x ∈ A' ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨hx1, hle⟩⟩
        rw [hA'disj] at this; exact Finset.notMem_empty x this
      exact Finset.mem_Icc.mpr ⟨by omega, hxn⟩
    let down : Finset ℕ → Finset ℕ := fun A => A.image (fun x => x - (s + 1))
    let up : Finset ℕ → Finset ℕ := fun B => B.image (fun x => x + (s + 1))
    have hdown_up : ∀ B, down (up B) = B := by
      intro B; ext x; simp [down, up]
    have hup_down : ∀ A, A ⊆ Finset.Icc (s + 2) n → up (down A) = A := by
      intro A hA
      ext x
      simp only [up, down, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hzA, rfl⟩, rfl⟩
        have hz := (Finset.mem_Icc.mp (hA hzA)).1
        rwa [Nat.sub_add_cancel (by omega)]
      · intro hxA
        have hx := (Finset.mem_Icc.mp (hA hxA)).1
        exact ⟨x - (s + 1), ⟨x, hxA, rfl⟩, Nat.sub_add_cancel (by omega)⟩
    have hdown_card : ∀ A, A ⊆ Finset.Icc (s + 2) n → (down A).card = A.card := by
      intro A hA
      apply Finset.card_image_of_injOn
      intro x hx y hy hEq
      dsimp only at hEq
      have hx1 := (Finset.mem_Icc.mp (hA hx)).1
      have hy1 := (Finset.mem_Icc.mp (hA hy)).1
      omega
    set G := F0.image down
    have hGcard : G.card = F0.card := by
      apply Finset.card_image_of_injOn
      intro A hA B hB hEq
      have hAsub := (hF0_elements A hA).2.1
      have hBsub := (hF0_elements B hB).2.1
      rw [← hup_down A hAsub, ← hup_down B hBsub, hEq]
    have hGsub : G ⊆ kSubsets (n - (s + 1)) k := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAF0, rfl⟩
      have hAinfo := hF0_elements A hAF0
      refine mem_kSubsets.mpr ⟨?_, by rw [hdown_card A hAinfo.2.1, hAinfo.2.2]⟩
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxA, rfl⟩
      rcases Finset.mem_Icc.mp (hAinfo.2.1 hxA) with ⟨hx1, hxn⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hGinit : isInitial (n - (s + 1)) k G := by
      apply isInitial_of_shift_closed hGsub
      intro i j hi hij hjm B hBG
      rcases Finset.mem_image.mp hBG with ⟨A, hAF0, rfl⟩
      have hAinfo := hF0_elements A hAF0
      unfold shiftSet
      split_ifs with hcond
      · rcases hcond with ⟨hjB, hiB⟩
        -- Apply (i + s + 1, j + s + 1)-shift to A in F!
        have hjA : j + (s + 1) ∈ A := by
          rcases Finset.mem_image.mp hjB with ⟨x, hxA, hxEq⟩
          have hx1 := (Finset.mem_Icc.mp (hAinfo.2.1 hxA)).1
          have : x = j + (s + 1) := by omega
          rwa [← this]
        have hiA : i + (s + 1) ∉ A := by
          intro hmem
          apply hiB
          exact Finset.mem_image.mpr ⟨i + (s + 1), hmem, Nat.add_sub_cancel i (s + 1)⟩
        set A' := insert (i + (s + 1)) (A.erase (j + (s + 1)))
        have hA'sub : A' ⊆ Finset.Icc (s + 2) n := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · exact hAinfo.2.1 (Finset.mem_of_mem_erase hz')
        have hA'F : A' ∈ F := hFinit.2 A' A hAinfo.1
          (fun z hz => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hA'sub hz)).1; omega,
            (Finset.mem_Icc.mp (hA'sub hz)).2⟩)
          (shiftLt_of_replace hjA hiA (by omega))
        have hA'F0 : A' ∈ F0 := by
          refine Finset.mem_image.mpr ⟨A', Finset.mem_filter.mpr ⟨hA'F, ?_⟩, by simp⟩
          ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hzA' hzI
          have h1 := (Finset.mem_Icc.mp (hA'sub hzA')).1
          have h2 := (Finset.mem_Icc.mp hzI).2
          omega
        have hdownA' : down A' = insert i ((down A).erase j) := by
          ext y
          simp only [down, A', Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨x, rfl | ⟨hxne, hxA⟩, rfl⟩
            · left; omega
            · right
              have hx1 := (Finset.mem_Icc.mp (hAinfo.2.1 hxA)).1
              exact ⟨by omega, x, hxA, rfl⟩
          · rintro (hyi | ⟨hyne, x, hxA, rfl⟩)
            · rw [hyi]; exact ⟨i + (s + 1), Or.inl rfl, by omega⟩
            · have hx1 := (Finset.mem_Icc.mp (hAinfo.2.1 hxA)).1
              exact ⟨x, Or.inr ⟨by omega, hxA⟩, rfl⟩
        rw [← hdownA']
        exact Finset.mem_image.mpr ⟨A', hA'F0, rfl⟩
      · exact hBG
    have hshG_eq : shadow k G = (shadow k F0).image down := by
      ext H
      simp only [shadow, G, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨B, ⟨A, hAF0, rfl⟩, hHB, hHcard⟩
        have hAinfo := hF0_elements A hAF0
        refine ⟨up H, ⟨A, hAF0, ?_, ?_⟩, hdown_up H⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hyH, rfl⟩
          rcases Finset.mem_image.mp (hHB hyH) with ⟨z, hzA, hzEq⟩
          have hz1 := (Finset.mem_Icc.mp (hAinfo.2.1 hzA)).1
          have : z = y + (s + 1) := by omega
          rwa [← this]
        · rw [Finset.card_image_of_injective _ (fun u v h => by omega), hHcard]
      · rintro ⟨H', ⟨A, hAF0, hH'A, hH'card⟩, rfl⟩
        have hAinfo := hF0_elements A hAF0
        refine ⟨down A, ⟨A, hAF0, rfl⟩, Finset.image_subset_image hH'A, ?_⟩
        rw [hdown_card H' (Finset.Subset.trans hH'A hAinfo.2.1), hH'card]
    have hshG_card : (shadow k G).card = (shadow k F0).card := by
      rw [hshG_eq]
      apply Finset.card_image_of_injOn
      intro H1 hH1 H2 hH2 hEq
      have hsub1 : H1 ⊆ Finset.Icc (s + 2) n := by
        rcases Finset.mem_biUnion.mp hH1 with ⟨A, hAF0, hHA⟩
        exact Finset.Subset.trans (Finset.mem_powersetCard.mp hHA).1 (hF0_elements A hAF0).2.1
      have hsub2 : H2 ⊆ Finset.Icc (s + 2) n := by
        rcases Finset.mem_biUnion.mp hH2 with ⟨A, hAF0, hHA⟩
        exact Finset.Subset.trans (Finset.mem_powersetCard.mp hHA).1 (hF0_elements A hAF0).2.1
      rw [← hup_down H1 hsub1, ← hup_down H2 hsub2, hEq]
    have hnuG : matchNum (shadow k G) ≤ s := by
      have hnuF0 := port3526_prove_claim_6 n k s hk hs F hFinit hnu
      rw [matchNum_le_iff]
      intro M ⟨hMsub, hMdisj⟩
      set M' := M.image up
      have hM'match : isMatching (shadow k F0) M' := by
        refine ⟨?_, ?_⟩
        · intro X hX
          rcases Finset.mem_image.mp hX with ⟨H, hHM, rfl⟩
          have hHsh := hMsub hHM
          rw [hshG_eq] at hHsh
          rcases Finset.mem_image.mp hHsh with ⟨H', hH'sh, rfl⟩
          have hsub' : H' ⊆ Finset.Icc (s + 2) n := by
            rcases Finset.mem_biUnion.mp hH'sh with ⟨A, hAF0, hHA⟩
            exact Finset.Subset.trans (Finset.mem_powersetCard.mp hHA).1 (hF0_elements A hAF0).2.1
          rwa [hup_down H' hsub']
        · intro X hX Y hY hXY
          rcases Finset.mem_image.mp hX with ⟨H1, hH1, rfl⟩
          rcases Finset.mem_image.mp hY with ⟨H2, hH2, rfl⟩
          have hne : H1 ≠ H2 := fun h => hXY (by rw [h])
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rcases Finset.mem_image.mp hz1 with ⟨x1, hx1, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨x2, hx2, hxEq⟩
          have : x1 = x2 := by omega
          exact Finset.disjoint_left.mp (hMdisj H1 hH1 H2 hH2 hne) hx1 (this ▸ hx2)
      have hM'card : M'.card = M.card := by
        apply Finset.card_image_of_injOn
        intro H1 _ H2 _ hEq
        rw [← hdown_up H1, ← hdown_up H2, hEq]
      rw [← hM'card]
      exact le_trans (card_le_matchNum hM'match) hnuF0
    -- Now apply Lemma 8 (port3526_prove_claim_8) to G!
    obtain ⟨hineq, hdisj⟩ := port3526_prove_claim_8 (n - (s + 1)) k s hk hs G hGinit hnuG
    -- G = biUnion_{i=1}^{k-1} partGi k s i G
    have hG_part : G.card = ∑ i ∈ Finset.Ico 1 k, (partGi k s i G).card := by
      have hEq : G = (Finset.Ico 1 k).biUnion (fun i => partGi k s i G) := by
        ext A
        simp only [Finset.mem_biUnion, Finset.mem_Ico, partGi, Finset.mem_filter]
        constructor
        · intro hAG
          have hsp := iIndex_spec hk2 hs hGinit hnuG hAG
          exact ⟨iIndex k s A, ⟨hsp.1, hsp.2.1⟩, hAG, rfl⟩
        · rintro ⟨_, _, hAG, _⟩; exact hAG
      conv_lhs => rw [hEq]
      rw [Finset.card_biUnion]
      intro i _ j _ hij
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro A h1 h2
      exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsh_sum : ∑ i ∈ Finset.Ico 1 k, (resShadow k s (partGi k s i G)).card ≤ (shadow k G).card := by
      have hpw : (Finset.Ico 1 k : Set ℕ).PairwiseDisjoint (fun i => resShadow k s (partGi k s i G)) := by
        intro i hi j hj hij
        rcases Finset.mem_Ico.mp hi with ⟨hi1, hik⟩
        rcases Finset.mem_Ico.mp hj with ⟨hj1, hjk⟩
        exact hdisj i j hi1 hik hj1 hjk hij
      rw [← Finset.card_biUnion hpw]
      apply Finset.card_le_card
      intro A hA
      rcases Finset.mem_biUnion.mp hA with ⟨i, _, hAi⟩
      have hAsh := (Finset.mem_filter.mp hAi).1
      rcases Finset.mem_biUnion.mp hAsh with ⟨B, hBi, hAB⟩
      exact Finset.mem_biUnion.mpr ⟨B, (Finset.mem_filter.mp hBi).1, hAB⟩
    have hstep : ∀ i ∈ Finset.Ico 1 k, (partGi k s i G).card ≤ s * (resShadow k s (partGi k s i G)).card := by
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hik⟩
      have hr := hineq i hi1 hik
      have his_pos : (0 : ℝ) < ((i * s : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
      rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ his_pos] at hr
      have hnat : (i + 1) * (partGi k s i G).card ≤ (resShadow k s (partGi k s i G)).card * (i * s) := by
        have hcast : ((i + 1 : ℕ) : ℝ) * ((partGi k s i G).card : ℝ) ≤
            ((resShadow k s (partGi k s i G)).card : ℝ) * ((i * s : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hr
        exact_mod_cast hcast
      have hle1 : i * (partGi k s i G).card ≤ i * (s * (resShadow k s (partGi k s i G)).card) := by
        have : i * (partGi k s i G).card ≤ (i + 1) * (partGi k s i G).card :=
          Nat.mul_le_mul_right _ (Nat.le_succ i)
        linarith
      exact Nat.le_of_mul_le_mul_left hle1 (by omega)
    rw [← hGcard, ← hshG_card, hG_part]
    calc ∑ i ∈ Finset.Ico 1 k, (partGi k s i G).card
        ≤ ∑ i ∈ Finset.Ico 1 k, s * (resShadow k s (partGi k s i G)).card := Finset.sum_le_sum hstep
      _ = s * ∑ i ∈ Finset.Ico 1 k, (resShadow k s (partGi k s i G)).card := (Finset.mul_sum _ _ _).symm
      _ ≤ s * (shadow k G).card := Nat.mul_le_mul_left s hsh_sum


def multiDeg (H : Multiset (Finset ℕ)) (v : ℕ) : ℕ :=
  (H.filter (fun e => v ∈ e)).card

/-- Maximum degree Δ(H) of a multihypergraph H on [n]. -/
def multiMaxDeg (n : ℕ) (H : Multiset (Finset ℕ)) : ℕ :=
  (Finset.Icc 1 n).sup (multiDeg H)

/-- Average degree d(H) of a multihypergraph H on [n]. -/

def multiCodeg (H : Multiset (Finset ℕ)) (v w : ℕ) : ℕ :=
  (H.filter (fun e => v ∈ e ∧ w ∈ e)).card

/-- Theorem 1 (Main Theorem): m(n,k,s) = C(n,k) - C(n-s,k) for n ≥ (5/3)sk - (2/3)s and s ≥ s₀. -/

noncomputable def multiMinDeg (n : ℕ) (H : Multiset (Finset ℕ)) : ℕ :=
  if h : (Finset.Icc 1 n).Nonempty then
    (Finset.Icc 1 n).inf' h (multiDeg H)
  else 0

/-- Theorem 31 (Pippenger-Spencer, as printed): For any k ∈ ℕ and δ > 0 there exist n₀ and ε > 0
    such that for any n ≥ n₀ and any n-vertex r-uniform multihypergraph H with δ(H) ≥ (1 - ε)Δ(H)
    and pairwise codegrees ≤ εΔ(H), H can be partitioned into at most (1 + δ)Δ(H) matchings. -/
def claim_50 : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 1 ≤ k → 0 < δ →
    ∃ (n₀ : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ (n r : ℕ) (H : Multiset (Finset ℕ)),
        n₀ ≤ n → 1 ≤ n → 1 ≤ r → (∀ e ∈ H, e ∈ kSubsets n r) →
        (1 - ε) * (multiMaxDeg n H : ℝ) ≤ (multiMinDeg n H : ℝ) →
        (∀ v ∈ Finset.Icc 1 n, ∀ w ∈ Finset.Icc 1 n, v ≠ w →
          (multiCodeg H v w : ℝ) ≤ ε * (multiMaxDeg n H : ℝ)) →
        ∃ (t : ℕ) (M : Fin t → Finset (Finset ℕ)),
          (t : ℝ) ≤ (1 + δ) * (multiMaxDeg n H : ℝ) ∧
          (∀ i, ∀ A ∈ M i, ∀ B ∈ M i, A ≠ B → Disjoint A B) ∧
          (∑ i : Fin t, (M i).val) = H

/-- Canonical representatives of points/lines in the projective plane PG(2, ZMod q). -/
def pgVec (q : ℕ) : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit) → Fin 3 → ZMod q
  | Sum.inl (x, y) => ![1, x, y]
  | Sum.inr (Sum.inl y) => ![0, 1, y]
  | Sum.inr (Sum.inr ()) => ![0, 0, 1]

def pgDot {q : ℕ} (u v : Fin 3 → ZMod q) : ZMod q :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def pgCross {q : ℕ} (u v : Fin 3 → ZMod q) : Fin 3 → ZMod q :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def pgNorm (q : ℕ) [Fact q.Prime] (v : Fin 3 → ZMod q) :
    (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit) :=
  if v 0 ≠ 0 then Sum.inl ((v 0)⁻¹ * v 1, (v 0)⁻¹ * v 2)
  else if v 1 ≠ 0 then Sum.inr (Sum.inl ((v 1)⁻¹ * v 2))
  else Sum.inr (Sum.inr ())

lemma pgDot_comm {q : ℕ} (u v : Fin 3 → ZMod q) : pgDot u v = pgDot v u := by
  unfold pgDot
  ring

lemma pgDot_cross_left {q : ℕ} (u v : Fin 3 → ZMod q) : pgDot u (pgCross u v) = 0 := by
  unfold pgDot pgCross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma pgDot_cross_right {q : ℕ} (u v : Fin 3 → ZMod q) : pgDot v (pgCross u v) = 0 := by
  unfold pgDot pgCross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma pgCross_bac_cab {q : ℕ} (u v w : Fin 3 → ZMod q) :
    pgCross (pgCross u v) w = fun j => pgDot u w * v j - pgDot v w * u j := by
  ext j
  fin_cases j <;> simp [pgCross, pgDot] <;> ring

lemma pgDot_smul_right {q : ℕ} (c : ZMod q) (u v : Fin 3 → ZMod q) :
    pgDot u (fun j => c * v j) = c * pgDot u v := by
  unfold pgDot
  ring

lemma pgCross_smul_left {q : ℕ} (c : ZMod q) (u v : Fin 3 → ZMod q) :
    pgCross (fun j => c * u j) v = fun j => c * pgCross u v j := by
  ext j
  fin_cases j <;> simp [pgCross] <;> ring

lemma pgVec_pgNorm {q : ℕ} [Fact q.Prime] (v : Fin 3 → ZMod q) (hv : v ≠ 0) :
    ∃ c : ZMod q, c ≠ 0 ∧ pgVec q (pgNorm q v) = fun j => c * v j := by
  unfold pgNorm
  by_cases h0 : v 0 ≠ 0
  · refine ⟨(v 0)⁻¹, inv_ne_zero h0, ?_⟩
    rw [if_pos h0]
    ext j
    fin_cases j
    · simp [pgVec, inv_mul_cancel₀ h0]
    · simp [pgVec]
    · simp [pgVec]
  · rw [if_neg h0]
    push_neg at h0
    by_cases h1 : v 1 ≠ 0
    · refine ⟨(v 1)⁻¹, inv_ne_zero h1, ?_⟩
      rw [if_pos h1]
      ext j
      fin_cases j
      · simp [pgVec, h0]
      · simp [pgVec, inv_mul_cancel₀ h1]
      · simp [pgVec]
    · rw [if_neg h1]
      push_neg at h1
      have h2 : v 2 ≠ 0 := by
        intro h2z
        apply hv
        ext j
        fin_cases j <;> simp [h0, h1, h2z]
      refine ⟨(v 2)⁻¹, inv_ne_zero h2, ?_⟩
      ext j
      fin_cases j
      · simp [pgVec, h0]
      · simp [pgVec, h1]
      · simp [pgVec, inv_mul_cancel₀ h2]

lemma pgCross_ne_zero_of_ne {q : ℕ} [Fact q.Prime]
    (p₁ p₂ : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)) (hne : p₁ ≠ p₂) :
    pgCross (pgVec q p₁) (pgVec q p₂) ≠ 0 := by
  intro hzero
  have h0 : pgCross (pgVec q p₁) (pgVec q p₂) 0 = 0 := congrFun hzero 0
  have h1 : pgCross (pgVec q p₁) (pgVec q p₂) 1 = 0 := congrFun hzero 1
  have h2 : pgCross (pgVec q p₁) (pgVec q p₂) 2 = 0 := congrFun hzero 2
  rcases p₁ with ⟨x₁, y₁⟩ | y₁ | ⟨⟩ <;> rcases p₂ with ⟨x₂, y₂⟩ | y₂ | ⟨⟩
  · simp [pgCross, pgVec] at h1 h2
    have hx : x₁ = x₂ := by
      have : x₂ - x₁ = 0 := by simpa using h2
      exact (sub_eq_zero.mp this).symm
    have hy : y₁ = y₂ := by
      have : y₁ - y₂ = 0 := by simpa using h1
      exact sub_eq_zero.mp this
    exact hne (by simp [hx, hy])
  · simp [pgCross, pgVec] at h2
  · simp [pgCross, pgVec] at h1
  · simp [pgCross, pgVec] at h2
  · simp [pgCross, pgVec] at h0
    have hy : y₁ = y₂ := (sub_eq_zero.mp (by simpa using h0)).symm
    exact hne (by simp [hy])
  · simp [pgCross, pgVec] at h0
  · simp [pgCross, pgVec] at h1
  · simp [pgCross, pgVec] at h0
  · exact hne rfl

lemma pg_unique_common {q : ℕ} [Fact q.Prime]
    (p₁ p₂ l : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)) (hne : p₁ ≠ p₂)
    (h1 : pgDot (pgVec q p₁) (pgVec q l) = 0)
    (h2 : pgDot (pgVec q p₂) (pgVec q l) = 0) :
    l = pgNorm q (pgCross (pgVec q p₁) (pgVec q p₂)) := by
  set w := pgCross (pgVec q p₁) (pgVec q p₂)
  have hw_ne : w ≠ 0 := pgCross_ne_zero_of_ne p₁ p₂ hne
  obtain ⟨c, hcne, hcvec⟩ := pgVec_pgNorm w hw_ne
  by_contra hne_l
  have hcross_ne : pgCross (pgVec q (pgNorm q w)) (pgVec q l) ≠ 0 :=
    pgCross_ne_zero_of_ne (pgNorm q w) l (Ne.symm hne_l)
  have hcross_zero : pgCross w (pgVec q l) = 0 := by
    rw [pgCross_bac_cab, h1, h2]
    ext j
    simp
  apply hcross_ne
  rw [hcvec, pgCross_smul_left, hcross_zero]
  ext j
  simp

lemma pg_exists_common {q : ℕ} [Fact q.Prime]
    (p₁ p₂ : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)) (hne : p₁ ≠ p₂) :
    pgDot (pgVec q p₁) (pgVec q (pgNorm q (pgCross (pgVec q p₁) (pgVec q p₂)))) = 0 ∧
    pgDot (pgVec q p₂) (pgVec q (pgNorm q (pgCross (pgVec q p₁) (pgVec q p₂)))) = 0 := by
  set w := pgCross (pgVec q p₁) (pgVec q p₂)
  obtain ⟨c, _, hcvec⟩ := pgVec_pgNorm w (pgCross_ne_zero_of_ne p₁ p₂ hne)
  rw [hcvec, pgDot_smul_right, pgDot_smul_right, pgDot_cross_left, pgDot_cross_right]
  simp

lemma pg_line_card (q : ℕ) [Fact q.Prime]
    (l : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)) :
    (Finset.univ.filter (fun p : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit) =>
      pgDot (pgVec q p) (pgVec q l) = 0)).card = q + 1 := by
  let S := Finset.univ.filter (fun p : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit) =>
    pgDot (pgVec q p) (pgVec q l) = 0)
  let A : Finset (ZMod q × ZMod q) :=
    Finset.univ.filter (fun xy : ZMod q × ZMod q =>
      pgDot (pgVec q (Sum.inl xy)) (pgVec q l) = 0)
  let B : Finset (ZMod q) :=
    Finset.univ.filter (fun y : ZMod q =>
      pgDot (pgVec q (Sum.inr (Sum.inl y))) (pgVec q l) = 0)
  let C : Finset Unit :=
    Finset.univ.filter (fun _ : Unit =>
      pgDot (pgVec q (Sum.inr (Sum.inr ()))) (pgVec q l) = 0)
  let P := (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)
  let fA : ZMod q × ZMod q → P := Sum.inl
  let fB : ZMod q → P := fun y => Sum.inr (Sum.inl y)
  let fC : Unit → P := fun u => Sum.inr (Sum.inr u)
  have hS_split : S.card = A.card + B.card + C.card := by
    have hAB : Disjoint (A.image fA) (B.image fB) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩
      dsimp only [fA, fB] at h
      cases h
    have hABC : Disjoint (A.image fA ∪ B.image fB) (C.image fC) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp hz1 with hzA | hzB
      · rcases Finset.mem_image.mp hzA with ⟨_, _, h⟩
        dsimp only [fA, fC] at h
        cases h
      · rcases Finset.mem_image.mp hzB with ⟨_, _, h⟩
        dsimp only [fB, fC] at h
        cases h
    have hSeq : S = (A.image fA ∪ B.image fB) ∪ C.image fC := by
      ext p
      simp only [Finset.mem_union, Finset.mem_image]
      rcases p with ⟨x, y⟩ | y | ⟨⟩
      · constructor
        · intro hp
          left; left
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
        · rintro ((⟨xy, hxy, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)
          · dsimp only [fA] at h
            cases h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩
          · dsimp only [fB] at h; cases h
          · dsimp only [fC] at h; cases h
      · constructor
        · intro hp
          left; right
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
        · rintro ((⟨_, _, h⟩ | ⟨y', hy', h⟩) | ⟨_, _, h⟩)
          · dsimp only [fA] at h; cases h
          · dsimp only [fB] at h
            cases h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy').2⟩
          · dsimp only [fC] at h; cases h
      · constructor
        · intro hp
          right
          exact ⟨(), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
        · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨⟨⟩, hu, _⟩)
          · dsimp only [fA] at h; cases h
          · dsimp only [fB] at h; cases h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    rw [hSeq, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))]
    rw [Finset.card_image_of_injective _ (fun _ _ _ => Subsingleton.elim _ _)]
  change S.card = q + 1
  rw [hS_split]
  rcases l with ⟨a, b⟩ | b | ⟨⟩
  · by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        have hA : A = ∅ := by
          ext ⟨x, y⟩
          simp [A, pgDot, pgVec]
        have hB : B = Finset.univ := by
          ext y
          simp [B, pgDot, pgVec]
        have hC : C = Finset.univ := by
          ext u
          simp [C, pgDot, pgVec]
        rw [hA, hB, hC]
        simp [ZMod.card]
      · have hA : A.card = q := by
          have hAeq : A = Finset.univ.image (fun x : ZMod q => (x, -b⁻¹)) := by
            ext ⟨x, y⟩
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Prod.mk.injEq]
            constructor
            · intro h
              refine ⟨x, rfl, ?_⟩
              have h1 : 1 + y * b = 0 := by
                simpa [pgDot, pgVec] using h
              have h2 : y * b = -1 := eq_neg_of_add_eq_zero_right h1
              calc
                -b⁻¹ = (-1) * b⁻¹ := by ring
                _ = (y * b) * b⁻¹ := by rw [h2]
                _ = y := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
            · rintro ⟨x', rfl, rfl⟩
              have hmul : -b⁻¹ * b = -1 := by
                rw [neg_mul, inv_mul_cancel₀ hb]
              simp only [pgDot, pgVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              calc
                1 * 1 + x' * 0 + -b⁻¹ * b = 1 + (-1) := by rw [one_mul, mul_zero, add_zero, hmul]
                _ = 0 := by ring
          rw [hAeq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_univ, ZMod.card]
        have hB : B = {0} := by
          ext y
          simp [B, pgDot, pgVec, hb]
        have hC : C = ∅ := by
          ext u
          simp [C, pgDot, pgVec, hb]
        rw [hA, hB, hC]
        simp
    · have hA : A.card = q := by
        have hAeq : A = Finset.univ.image (fun y : ZMod q => (-(1 + y * b) * a⁻¹, y)) := by
          ext ⟨x, y⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.mk.injEq]
          constructor
          · intro h
            refine ⟨y, ?_, rfl⟩
            have h1 : x * a = -(1 + y * b) := by
              have : 1 + x * a + y * b = 0 := by
                simpa [pgDot, pgVec] using h
              have h2 : x * a + (1 + y * b) = 0 := by linear_combination this
              exact eq_neg_of_add_eq_zero_left h2
            calc
              -(1 + y * b) * a⁻¹ = (x * a) * a⁻¹ := by rw [h1]
              _ = x := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
          · rintro ⟨y', rfl, rfl⟩
            have hmul : -(1 + y' * b) * a⁻¹ * a = -(1 + y' * b) := by
              rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
            simp only [pgDot, pgVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            calc
              1 * 1 + -(1 + y' * b) * a⁻¹ * a + y' * b
                  = 1 + -(1 + y' * b) + y' * b := by rw [one_mul, hmul]
              _ = 0 := by ring
        rw [hAeq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_univ, ZMod.card]
      by_cases hb : b = 0
      · subst hb
        have hB : B = ∅ := by
          ext y
          simp [B, pgDot, pgVec, ha]
        have hC : C = Finset.univ := by
          ext u
          simp [C, pgDot, pgVec]
        rw [hA, hB, hC]
        simp
      · have hB : B = {-a * b⁻¹} := by
          ext y
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            have h1 : y * b = -a := by
              have : a + y * b = 0 := by
                simpa [pgDot, pgVec] using h
              exact eq_neg_of_add_eq_zero_right this
            calc
              y = (y * b) * b⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
              _ = -a * b⁻¹ := by rw [h1]
          · rintro rfl
            have hmul : -a * b⁻¹ * b = -a := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
            simp only [pgDot, pgVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            calc
              0 * 1 + 1 * a + -a * b⁻¹ * b = a + -a := by rw [zero_mul, one_mul, zero_add, hmul]
              _ = 0 := by ring
        have hC : C = ∅ := by
          ext u
          simp [C, pgDot, pgVec, hb]
        rw [hA, hB, hC]
        simp
  · have hA : A.card = q := by
      have hAeq : A = Finset.univ.image (fun y : ZMod q => (-(y * b), y)) := by
        ext ⟨x, y⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · intro h
          refine ⟨y, ?_, rfl⟩
          have : x + y * b = 0 := by
            simpa [pgDot, pgVec] using h
          exact (eq_neg_of_add_eq_zero_left this).symm
        · rintro ⟨y', rfl, rfl⟩
          simp only [pgDot, pgVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
      rw [hAeq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_univ, ZMod.card]
    by_cases hb : b = 0
    · subst hb
      have hB : B = ∅ := by
        ext y
        simp [B, pgDot, pgVec]
      have hC : C = Finset.univ := by
        ext u
        simp [C, pgDot, pgVec]
      rw [hA, hB, hC]
      simp
    · have hB : B = {-b⁻¹} := by
        ext y
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          have h1 : y * b = -1 := by
            have : 1 + y * b = 0 := by
              simpa [pgDot, pgVec] using h
            exact eq_neg_of_add_eq_zero_right this
          calc
            y = (y * b) * b⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
            _ = (-1) * b⁻¹ := by rw [h1]
            _ = -b⁻¹ := by ring
        · rintro rfl
          have hmul : -b⁻¹ * b = -1 := by rw [neg_mul, inv_mul_cancel₀ hb]
          simp only [pgDot, pgVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc
            0 * 0 + 1 * 1 + -b⁻¹ * b = 1 + -1 := by rw [zero_mul, one_mul, zero_add, hmul]
            _ = 0 := by ring
      have hC : C = ∅ := by
        ext u
        simp [C, pgDot, pgVec, hb]
      rw [hA, hB, hC]
      simp
  · have hA : A.card = q := by
      have hAeq : A = Finset.univ.image (fun x : ZMod q => (x, (0 : ZMod q))) := by
        ext ⟨x, y⟩
        simp [A, pgDot, pgVec, eq_comm]
      rw [hAeq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, ZMod.card]
    have hB : B = {0} := by
      ext y
      simp [B, pgDot, pgVec]
    have hC : C = ∅ := by
      ext u
      simp [C, pgDot, pgVec]
    rw [hA, hB, hC]
    simp

theorem port3526_refute_claim_50 : ¬ claim_50 := by
  intro hclaim
  obtain ⟨n₀, ε, hεpos, hmain⟩ := hclaim 2 1 (by omega) (by norm_num)
  let Nmin : ℕ := max (max n₀ (Nat.ceil (1 / ε) + 1)) 3
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes Nmin
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have hq3 : 3 ≤ q := le_trans (le_max_right _ _) hq_ge
  have hqn0 : n₀ ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq_ge
  have hqε : Nat.ceil (1 / ε) + 1 ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq_ge
  let n : ℕ := q * q + q + 1
  let r : ℕ := q + 1
  have hn_ge : n₀ ≤ n := by
    have : q ≤ q * q := Nat.le_mul_self q
    omega
  have hn1 : 1 ≤ n := by omega
  have hr1 : 1 ≤ r := by omega
  let P := (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)
  have hcardP : Fintype.card P = n := by
    simp only [P, n, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_unit]
    omega
  let eP : P ≃ Fin n := Fintype.equivFinOfCardEq hcardP
  let toNat : P → ℕ := fun p => (eP p).1 + 1
  have htoNat_inj : Function.Injective toNat := by
    intro a b hab
    dsimp only [toNat] at hab
    have h1 : (eP a).1 = (eP b).1 := by omega
    exact eP.injective (Fin.ext h1)
  have htoNat_mem : ∀ p : P, toNat p ∈ Finset.Icc 1 n := by
    intro p
    dsimp only [toNat]
    exact Finset.mem_Icc.mpr ⟨by omega, (eP p).2⟩
  have htoNat_surj : ∀ v ∈ Finset.Icc 1 n, ∃ p : P, toNat p = v := by
    intro v hv
    rcases Finset.mem_Icc.mp hv with ⟨hv1, hvn⟩
    refine ⟨eP.symm ⟨v - 1, by omega⟩, ?_⟩
    simp only [toNat, Equiv.apply_symm_apply]
    omega
  let pgEdge : P → Finset ℕ := fun l =>
    (Finset.univ.filter (fun p : P => pgDot (pgVec q p) (pgVec q l) = 0)).image toNat
  have hmem_pgEdge : ∀ (p l : P), toNat p ∈ pgEdge l ↔ pgDot (pgVec q p) (pgVec q l) = 0 := by
    intro p l
    simp only [pgEdge, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p', hp', heq⟩
      have hpp : p' = p := htoNat_inj heq
      rwa [← hpp]
    · intro h
      exact ⟨p, h, rfl⟩
  have hpgEdge_sub : ∀ l : P, pgEdge l ∈ kSubsets n r := by
    intro l
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      exact htoNat_mem p
    · rw [Finset.card_image_of_injective _ htoNat_inj]
      exact pg_line_card q l
  have hpgEdge_inj : Function.Injective pgEdge := by
    intro l₁ l₂ heq
    by_contra hne
    have hcard : (Finset.univ.filter (fun p : P => pgDot (pgVec q p) (pgVec q l₁) = 0)).card = q + 1 :=
      pg_line_card q l₁
    have hcard_ge2 : 1 < (Finset.univ.filter (fun p : P => pgDot (pgVec q p) (pgVec q l₁) = 0)).card := by
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp hcard_ge2
    have hdot₁₁ : pgDot (pgVec q p₁) (pgVec q l₁) = 0 := (Finset.mem_filter.mp hp₁).2
    have hdot₂₁ : pgDot (pgVec q p₂) (pgVec q l₁) = 0 := (Finset.mem_filter.mp hp₂).2
    have hdot₁₂ : pgDot (pgVec q p₁) (pgVec q l₂) = 0 := by
      have : toNat p₁ ∈ pgEdge l₁ := (hmem_pgEdge p₁ l₁).mpr hdot₁₁
      rw [heq] at this
      exact (hmem_pgEdge p₁ l₂).mp this
    have hdot₂₂ : pgDot (pgVec q p₂) (pgVec q l₂) = 0 := by
      have : toNat p₂ ∈ pgEdge l₁ := (hmem_pgEdge p₂ l₁).mpr hdot₂₁
      rw [heq] at this
      exact (hmem_pgEdge p₂ l₂).mp this
    have hl₁ := pg_unique_common p₁ p₂ l₁ hp12 hdot₁₁ hdot₂₁
    have hl₂ := pg_unique_common p₁ p₂ l₂ hp12 hdot₁₂ hdot₂₂
    exact hne (hl₁.trans hl₂.symm)
  let Hfin : Finset (Finset ℕ) := Finset.univ.image pgEdge
  let H : Multiset (Finset ℕ) := Hfin.val
  have hH_card : H.card = n := by
    change Hfin.card = n
    rw [Finset.card_image_of_injective _ hpgEdge_inj, Finset.card_univ, hcardP]
  have hH_unif : ∀ e ∈ H, e ∈ kSubsets n r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
    exact hpgEdge_sub l
  have hdeg_eq : ∀ v ∈ Finset.Icc 1 n, multiDeg H v = r := by
    intro v hv
    obtain ⟨p, rfl⟩ := htoNat_surj v hv
    unfold multiDeg
    change (Hfin.filter (fun e => toNat p ∈ e)).card = q + 1
    have hfilt : Hfin.filter (fun e => toNat p ∈ e) =
        (Finset.univ.filter (fun l : P => pgDot (pgVec q l) (pgVec q p) = 0)).image pgEdge := by
      ext e
      simp only [Hfin, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨l, rfl⟩, hmem⟩
        exact ⟨l, by rw [pgDot_comm]; exact (hmem_pgEdge p l).mp hmem, rfl⟩
      · rintro ⟨l, hdot, rfl⟩
        exact ⟨⟨l, rfl⟩, (hmem_pgEdge p l).mpr (by rw [pgDot_comm]; exact hdot)⟩
    rw [hfilt, Finset.card_image_of_injective _ hpgEdge_inj]
    exact pg_line_card q p
  have hmaxDeg : multiMaxDeg n H = r := by
    unfold multiMaxDeg
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun v hv => le_of_eq (hdeg_eq v hv)
    · obtain ⟨v, hv⟩ := hne
      calc
        r = multiDeg H v := (hdeg_eq v hv).symm
        _ ≤ (Finset.Icc 1 n).sup (multiDeg H) := Finset.le_sup hv
  have hminDeg : multiMinDeg n H = r := by
    unfold multiMinDeg
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
    rw [dif_pos hne]
    refine le_antisymm ?_ ?_
    · have ⟨v, hv⟩ := hne
      calc
        (Finset.Icc 1 n).inf' hne (multiDeg H) ≤ multiDeg H v := Finset.inf'_le _ hv
        _ = r := hdeg_eq v hv
    · exact Finset.le_inf' hne _ fun v hv => le_of_eq (hdeg_eq v hv).symm
  have hcodeg_eq : ∀ v ∈ Finset.Icc 1 n, ∀ w ∈ Finset.Icc 1 n, v ≠ w → multiCodeg H v w = 1 := by
    intro v hv w hw hvw
    obtain ⟨p₁, rfl⟩ := htoNat_surj v hv
    obtain ⟨p₂, rfl⟩ := htoNat_surj w hw
    have hp12 : p₁ ≠ p₂ := fun h => hvw (by rw [h])
    unfold multiCodeg
    change (Hfin.filter (fun e => toNat p₁ ∈ e ∧ toNat p₂ ∈ e)).card = 1
    let l0 := pgNorm q (pgCross (pgVec q p₁) (pgVec q p₂))
    have hfilt : Hfin.filter (fun e => toNat p₁ ∈ e ∧ toNat p₂ ∈ e) = {pgEdge l0} := by
      ext e
      simp only [Hfin, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨l, rfl⟩, h1, h2⟩
        have hl := pg_unique_common p₁ p₂ l hp12
          ((hmem_pgEdge p₁ l).mp h1) ((hmem_pgEdge p₂ l).mp h2)
        rw [hl]
      · rintro rfl
        have hcom := pg_exists_common p₁ p₂ hp12
        exact ⟨⟨l0, rfl⟩, (hmem_pgEdge p₁ l0).mpr hcom.1, (hmem_pgEdge p₂ l0).mpr hcom.2⟩
    rw [hfilt, Finset.card_singleton]
  have hmin_cond : (1 - ε) * (multiMaxDeg n H : ℝ) ≤ (multiMinDeg n H : ℝ) := by
    rw [hmaxDeg, hminDeg]
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    nlinarith
  have hcodeg_cond : ∀ v ∈ Finset.Icc 1 n, ∀ w ∈ Finset.Icc 1 n, v ≠ w →
      (multiCodeg H v w : ℝ) ≤ ε * (multiMaxDeg n H : ℝ) := by
    intro v hv w hw hvw
    rw [hcodeg_eq v hv w hw hvw, hmaxDeg]
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hqε
    have h3 : 1 / ε ≤ (r : ℝ) := by
      have : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show q ≤ r by omega)
      linarith
    have h4 : (1 : ℝ) ≤ ε * (r : ℝ) := by
      have := (div_le_iff₀ hεpos).mp h3
      linarith
    simpa using h4
  obtain ⟨t, M, ht_le, hM_disj, hM_part⟩ :=
    hmain n r H hn_ge hn1 hr1 hH_unif hmin_cond hcodeg_cond
  have hM_card_le1 : ∀ i : Fin t, (M i).card ≤ 1 := by
    intro i
    by_contra hgt
    have hlt1 : 1 < (M i).card := by omega
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hlt1
    have hA_in_H : A ∈ H := by
      rw [← hM_part]
      exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hA⟩
    have hB_in_H : B ∈ H := by
      rw [← hM_part]
      exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hB⟩
    rcases Finset.mem_image.mp hA_in_H with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hB_in_H with ⟨l₂, _, rfl⟩
    have hl12 : l₁ ≠ l₂ := fun h => hAB (by rw [h])
    let p0 := pgNorm q (pgCross (pgVec q l₁) (pgVec q l₂))
    have hcom := pg_exists_common l₁ l₂ hl12
    have hp0_l1 : toNat p0 ∈ pgEdge l₁ := (hmem_pgEdge p0 l₁).mpr (by rw [pgDot_comm]; exact hcom.1)
    have hp0_l2 : toNat p0 ∈ pgEdge l₂ := (hmem_pgEdge p0 l₂).mpr (by rw [pgDot_comm]; exact hcom.2)
    exact Finset.disjoint_left.mp (hM_disj i _ hA _ hB hAB) hp0_l1 hp0_l2
  have hn_le_t : n ≤ t := by
    have hsum_card : H.card = ∑ i : Fin t, (M i).card := by
      rw [← hM_part, Multiset.card_sum]
      rfl
    rw [hH_card] at hsum_card
    calc
      n = ∑ i : Fin t, (M i).card := hsum_card
      _ ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun i _ => hM_card_le1 i
      _ = t := by simp
  rw [hmaxDeg] at ht_le
  have hnt_r : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hn_le_t
  have h2r : (1 + (1 : ℝ)) * (r : ℝ) < (n : ℝ) := by
    have hnat : 2 * r < n := by
      have : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3
      omega
    have hnat_r : ((2 * r : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hnat
    push_cast at hnat_r
    linarith
  linarith

-- Bridge: the A3526 notion of initial family agrees with Audit.A7119.p1806Initial.
lemma initial_iff (m k : ℕ) (F : Finset (Finset ℕ)) :
    isInitial m k F ↔ Audit.A7119.p1806Initial m k F := by
  unfold isInitial Audit.A7119.p1806Initial kSubsets Audit.A7119.p1806KSubsets
    shiftLt Audit.A7119.p1806ShiftLt
  constructor
  · rintro ⟨hsub, hcl⟩
    exact ⟨hsub, fun G A hA hG hlt => hcl G A hA (Finset.mem_powersetCard.mp hG).1 hlt⟩
  · rintro ⟨hsub, hcl⟩
    exact ⟨hsub, fun G A hA hGsub hlt => by
      have hAcard : A.card = k := (Finset.mem_powersetCard.mp (hsub hA)).2
      have hGcard : G.card = k := by
        rcases hlt with ⟨k', hGk, hAk, _⟩
        omega
      exact hcl G A hA (Finset.mem_powersetCard.mpr ⟨hGsub, hGcard⟩) hlt⟩

theorem prove_claim_1 : Audit.A7119.claim_1 := by
  intro m k F₀ hF₀
  obtain ⟨F, hinit, hcard, hnu⟩ := port3526_prove_claim_3 m k F₀ hF₀
  exact ⟨F, (initial_iff m k F).mp hinit, hcard, hnu⟩

theorem prove_claim_2 : Audit.A7119.claim_2 := by
  intro n k s hk F hinit hnu
  by_cases hs : 1 ≤ s
  · have hinit' : isInitial n k F := (initial_iff n k F).mpr hinit
    have h := port3526_prove_claim_5 n k s hk hs F hinit' hnu
    simpa only [slice, shadow, Audit.A7119.p1806Slice, Audit.A7119.p1806Shadow] using h
  · have hs0 : s = 0 := by omega
    subst hs0
    have hFempty : F = ∅ := by
      by_contra hne
      obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 : 1 ≤ Audit.A7119.p1806MatchNum F := by
        unfold Audit.A7119.p1806MatchNum
        have hmem : {A} ∈ F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) := by
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
          exact ⟨hA, fun a ha b hb hab => absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hab⟩
        have hle := Finset.le_sup (f := Finset.card) hmem
        simpa using hle
      omega
    subst hFempty
    simp [Audit.A7119.p1806Slice, Audit.A7119.p1806Shadow]

theorem refute_claim_3 : ¬ Audit.A7119.claim_3 := by
  intro hclaim
  obtain ⟨n₀, ε, hεpos, hmain⟩ := hclaim 2 1 (by norm_num)
  let Nmin : ℕ := max (max n₀ (Nat.ceil (1 / ε) + 1)) 3
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes Nmin
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have hq3 : 3 ≤ q := le_trans (le_max_right _ _) hq_ge
  have hqn0 : n₀ ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq_ge
  have hqε : Nat.ceil (1 / ε) + 1 ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq_ge
  let n : ℕ := q * q + q + 1
  let r : ℕ := q + 1
  have hn_ge : n₀ ≤ n := by
    have : q ≤ q * q := Nat.le_mul_self q
    omega
  have hn1 : 1 ≤ n := by omega
  have hr1 : 1 ≤ r := by omega
  let P := (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)
  have hcardP : Fintype.card P = n := by
    simp only [P, n, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_unit]
    omega
  let eP : P ≃ Fin n := Fintype.equivFinOfCardEq hcardP
  let toNat : P → ℕ := fun p => (eP p).1 + 1
  have htoNat_inj : Function.Injective toNat := by
    intro a b hab
    dsimp only [toNat] at hab
    have h1 : (eP a).1 = (eP b).1 := by omega
    exact eP.injective (Fin.ext h1)
  have htoNat_mem : ∀ p : P, toNat p ∈ Finset.Icc 1 n := by
    intro p
    dsimp only [toNat]
    exact Finset.mem_Icc.mpr ⟨by omega, (eP p).2⟩
  have htoNat_surj : ∀ v ∈ Finset.Icc 1 n, ∃ p : P, toNat p = v := by
    intro v hv
    rcases Finset.mem_Icc.mp hv with ⟨hv1, hvn⟩
    refine ⟨eP.symm ⟨v - 1, by omega⟩, ?_⟩
    simp only [toNat, Equiv.apply_symm_apply]
    omega
  let pgEdge : P → Finset ℕ := fun l =>
    (Finset.univ.filter (fun p : P => pgDot (pgVec q p) (pgVec q l) = 0)).image toNat
  have hmem_pgEdge : ∀ (p l : P), toNat p ∈ pgEdge l ↔ pgDot (pgVec q p) (pgVec q l) = 0 := by
    intro p l
    simp only [pgEdge, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p', hp', heq⟩
      have hpp : p' = p := htoNat_inj heq
      rwa [← hpp]
    · intro h
      exact ⟨p, h, rfl⟩
  have hpgEdge_sub : ∀ l : P, pgEdge l ∈ kSubsets n r := by
    intro l
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      exact htoNat_mem p
    · rw [Finset.card_image_of_injective _ htoNat_inj]
      exact pg_line_card q l
  have hpgEdge_inj : Function.Injective pgEdge := by
    intro l₁ l₂ heq
    by_contra hne
    have hcard : (Finset.univ.filter (fun p : P => pgDot (pgVec q p) (pgVec q l₁) = 0)).card = q + 1 :=
      pg_line_card q l₁
    have hcard_ge2 : 1 < (Finset.univ.filter (fun p : P => pgDot (pgVec q p) (pgVec q l₁) = 0)).card := by
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp hcard_ge2
    have hdot₁₁ : pgDot (pgVec q p₁) (pgVec q l₁) = 0 := (Finset.mem_filter.mp hp₁).2
    have hdot₂₁ : pgDot (pgVec q p₂) (pgVec q l₁) = 0 := (Finset.mem_filter.mp hp₂).2
    have hdot₁₂ : pgDot (pgVec q p₁) (pgVec q l₂) = 0 := by
      have : toNat p₁ ∈ pgEdge l₁ := (hmem_pgEdge p₁ l₁).mpr hdot₁₁
      rw [heq] at this
      exact (hmem_pgEdge p₁ l₂).mp this
    have hdot₂₂ : pgDot (pgVec q p₂) (pgVec q l₂) = 0 := by
      have : toNat p₂ ∈ pgEdge l₁ := (hmem_pgEdge p₂ l₁).mpr hdot₂₁
      rw [heq] at this
      exact (hmem_pgEdge p₂ l₂).mp this
    have hl₁ := pg_unique_common p₁ p₂ l₁ hp12 hdot₁₁ hdot₂₁
    have hl₂ := pg_unique_common p₁ p₂ l₂ hp12 hdot₁₂ hdot₂₂
    exact hne (hl₁.trans hl₂.symm)
  let Hfin : Finset (Finset ℕ) := Finset.univ.image pgEdge
  let H : Multiset (Finset ℕ) := Hfin.val
  have hH_card : H.card = n := by
    change Hfin.card = n
    rw [Finset.card_image_of_injective _ hpgEdge_inj, Finset.card_univ, hcardP]
  have hH_unif : ∀ e ∈ H, e ∈ kSubsets n r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
    exact hpgEdge_sub l
  have hH_unif' : ∀ e ∈ H, e ⊆ Finset.Icc 1 n ∧ e.card = r := by
    intro e he
    exact Finset.mem_powersetCard.mp (hH_unif e he)
  have hdeg_eq : ∀ v ∈ Finset.Icc 1 n, multiDeg H v = r := by
    intro v hv
    obtain ⟨p, rfl⟩ := htoNat_surj v hv
    unfold multiDeg
    change (Hfin.filter (fun e => toNat p ∈ e)).card = q + 1
    have hfilt : Hfin.filter (fun e => toNat p ∈ e) =
        (Finset.univ.filter (fun l : P => pgDot (pgVec q l) (pgVec q p) = 0)).image pgEdge := by
      ext e
      simp only [Hfin, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨l, rfl⟩, hmem⟩
        exact ⟨l, by rw [pgDot_comm]; exact (hmem_pgEdge p l).mp hmem, rfl⟩
      · rintro ⟨l, hdot, rfl⟩
        exact ⟨⟨l, rfl⟩, (hmem_pgEdge p l).mpr (by rw [pgDot_comm]; exact hdot)⟩
    rw [hfilt, Finset.card_image_of_injective _ hpgEdge_inj]
    exact pg_line_card q p
  have hmaxDeg : multiMaxDeg n H = r := by
    unfold multiMaxDeg
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun v hv => le_of_eq (hdeg_eq v hv)
    · obtain ⟨v, hv⟩ := hne
      calc
        r = multiDeg H v := (hdeg_eq v hv).symm
        _ ≤ (Finset.Icc 1 n).sup (multiDeg H) := Finset.le_sup hv
  have hminDeg : multiMinDeg n H = r := by
    unfold multiMinDeg
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
    rw [dif_pos hne]
    refine le_antisymm ?_ ?_
    · have ⟨v, hv⟩ := hne
      calc
        (Finset.Icc 1 n).inf' hne (multiDeg H) ≤ multiDeg H v := Finset.inf'_le _ hv
        _ = r := hdeg_eq v hv
    · exact Finset.le_inf' hne _ fun v hv => le_of_eq (hdeg_eq v hv).symm
  have hcodeg_eq : ∀ v ∈ Finset.Icc 1 n, ∀ w ∈ Finset.Icc 1 n, v ≠ w → multiCodeg H v w = 1 := by
    intro v hv w hw hvw
    obtain ⟨p₁, rfl⟩ := htoNat_surj v hv
    obtain ⟨p₂, rfl⟩ := htoNat_surj w hw
    have hp12 : p₁ ≠ p₂ := fun h => hvw (by rw [h])
    unfold multiCodeg
    change (Hfin.filter (fun e => toNat p₁ ∈ e ∧ toNat p₂ ∈ e)).card = 1
    let l0 := pgNorm q (pgCross (pgVec q p₁) (pgVec q p₂))
    have hfilt : Hfin.filter (fun e => toNat p₁ ∈ e ∧ toNat p₂ ∈ e) = {pgEdge l0} := by
      ext e
      simp only [Hfin, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨l, rfl⟩, h1, h2⟩
        have hl := pg_unique_common p₁ p₂ l hp12
          ((hmem_pgEdge p₁ l).mp h1) ((hmem_pgEdge p₂ l).mp h2)
        rw [hl]
      · rintro rfl
        have hcom := pg_exists_common p₁ p₂ hp12
        exact ⟨⟨l0, rfl⟩, (hmem_pgEdge p₁ l0).mpr hcom.1, (hmem_pgEdge p₂ l0).mpr hcom.2⟩
    rw [hfilt, Finset.card_singleton]
  have hmin_cond : (1 - ε) * (multiMaxDeg n H : ℝ) ≤ (multiMinDeg n H : ℝ) := by
    rw [hmaxDeg, hminDeg]
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    nlinarith
  have hcodeg_cond : ∀ v ∈ Finset.Icc 1 n, ∀ w ∈ Finset.Icc 1 n, v ≠ w →
      (multiCodeg H v w : ℝ) ≤ ε * (multiMaxDeg n H : ℝ) := by
    intro v hv w hw hvw
    rw [hcodeg_eq v hv w hw hvw, hmaxDeg]
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hqε
    have h3 : 1 / ε ≤ (r : ℝ) := by
      have : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show q ≤ r by omega)
      linarith
    have h4 : (1 : ℝ) ≤ ε * (r : ℝ) := by
      have := (div_le_iff₀ hεpos).mp h3
      linarith
    simpa using h4
  obtain ⟨t, M, ht_le, hM_disj, hM_part⟩ :=
    hmain n r H hn_ge hr1 hH_unif' hmin_cond hcodeg_cond
  have hM_card_le1 : ∀ i : Fin t, (M i).card ≤ 1 := by
    intro i
    by_contra hgt
    have hlt1 : 1 < (M i).card := by omega
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hlt1
    have hA_in_H : A ∈ H := by
      rw [← hM_part]
      exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hA⟩
    have hB_in_H : B ∈ H := by
      rw [← hM_part]
      exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hB⟩
    rcases Finset.mem_image.mp hA_in_H with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hB_in_H with ⟨l₂, _, rfl⟩
    have hl12 : l₁ ≠ l₂ := fun h => hAB (by rw [h])
    let p0 := pgNorm q (pgCross (pgVec q l₁) (pgVec q l₂))
    have hcom := pg_exists_common l₁ l₂ hl12
    have hp0_l1 : toNat p0 ∈ pgEdge l₁ := (hmem_pgEdge p0 l₁).mpr (by rw [pgDot_comm]; exact hcom.1)
    have hp0_l2 : toNat p0 ∈ pgEdge l₂ := (hmem_pgEdge p0 l₂).mpr (by rw [pgDot_comm]; exact hcom.2)
    exact Finset.disjoint_left.mp (hM_disj i _ hA _ hB hAB) hp0_l1 hp0_l2
  have hn_le_t : n ≤ t := by
    have hsum_card : H.card = ∑ i : Fin t, (M i).card := by
      rw [← hM_part, Multiset.card_sum]
      rfl
    rw [hH_card] at hsum_card
    calc
      n = ∑ i : Fin t, (M i).card := hsum_card
      _ ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun i _ => hM_card_le1 i
      _ = t := by simp
  have hmaxDeg' : Audit.A7119.p1806MultiMaxDeg n H = r := hmaxDeg
  rw [hmaxDeg'] at ht_le
  have hnt_r : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hn_le_t
  have h2r : (1 + (1 : ℝ)) * (r : ℝ) < (n : ℝ) := by
    have hnat : 2 * r < n := by
      have : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3
      omega
    have hnat_r : ((2 * r : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hnat
    push_cast at hnat_r
    linarith
  linarith

end Sub.S7936
