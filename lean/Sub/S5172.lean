import Mathlib
import Audit.A5082

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5172

open Audit.A5082
open scoped BigOperators

-- ============================================================
-- Claim 1 (Lemma 4.4: Closedness δ_{k+1} ∘ δ_k = 0)
-- ============================================================

def doubleFaceInv (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) : Fin (k + 3) × Fin (k + 2) :=
  if h : (p.2 : ℕ) < (p.1 : ℕ) then
    (p.2.castSucc, ⟨(p.1 : ℕ) - 1, by omega⟩)
  else
    (p.2.succ, ⟨(p.1 : ℕ), by omega⟩)

lemma doubleFaceInv_invol (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) :
    doubleFaceInv k (doubleFaceInv k p) = p := by
  rcases p with ⟨j, i⟩
  unfold doubleFaceInv
  by_cases h : (i : ℕ) < (j : ℕ)
  · simp only [h, dite_true, Fin.val_castSucc]
    have h2 : ¬ ((j : ℕ) - 1 < (i : ℕ)) := by omega
    simp only [h2, dite_false]
    ext <;> simp <;> omega
  · simp only [h, dite_false, Fin.val_succ]
    have h2 : (j : ℕ) < (i : ℕ) + 1 := by omega
    simp only [h2, dite_true]
    ext <;> simp

lemma doubleFaceInv_succAbove (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) (x : Fin (k + 1)) :
    p.1.succAbove (p.2.succAbove x) =
      (doubleFaceInv k p).1.succAbove ((doubleFaceInv k p).2.succAbove x) := by
  rcases p with ⟨j, i⟩
  apply Fin.ext
  unfold doubleFaceInv
  by_cases h : (i : ℕ) < (j : ℕ)
  · simp only [h, dite_true]
    rw [succAbove_val_eq, succAbove_val_eq, succAbove_val_eq, succAbove_val_eq]
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  · simp only [h, dite_false]
    rw [succAbove_val_eq, succAbove_val_eq, succAbove_val_eq, succAbove_val_eq]
    simp only [Fin.val_succ]
    split_ifs <;> omega

lemma doubleFaceInv_sign (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) :
    (-1 : ℝ) ^ ((doubleFaceInv k p).1 : ℕ) * (-1 : ℝ) ^ ((doubleFaceInv k p).2 : ℕ) =
      -((-1 : ℝ) ^ (p.1 : ℕ) * (-1 : ℝ) ^ (p.2 : ℕ)) := by
  rcases p with ⟨j, i⟩
  unfold doubleFaceInv
  rw [← pow_add, ← pow_add]
  by_cases h : (i : ℕ) < (j : ℕ)
  · simp only [h, dite_true, Fin.val_castSucc]
    have heq : (j : ℕ) + (i : ℕ) = ((i : ℕ) + ((j : ℕ) - 1)) + 1 := by omega
    rw [heq, pow_succ]
    ring
  · simp only [h, dite_false, Fin.val_succ]
    have heq : ((i : ℕ) + 1) + (j : ℕ) = ((j : ℕ) + (i : ℕ)) + 1 := by omega
    rw [heq, pow_succ]
    ring

theorem prove_claim_1 : Audit.A5082.claim_1 := by
  intro n K k
  ext f t
  change coboundaryRaw K (k + 1) (coboundaryRaw K k f.1) t = 0
  unfold coboundaryRaw
  split_ifs with hmem
  · have hmem_face : ∀ j : Fin (k + 3),
        Finset.image (t ∘ j.succAbove) Finset.univ ∈ K.simplicesOfDim (k + 1) := by
      intro j
      simp only [SimplicialComplex.simplicesOfDim, Finset.mem_filter] at hmem ⊢
      have hinj_t : Function.Injective t := by
        have hc : (Finset.image t Finset.univ).card = (Finset.univ : Finset (Fin (k + 3))).card := by
          rw [hmem.2, Finset.card_univ, Fintype.card_fin]
        intro a b hab
        exact Finset.card_image_iff.mp hc (Finset.mem_univ a) (Finset.mem_univ b) hab
      have hinj_comp : Function.Injective (t ∘ j.succAbove) :=
        hinj_t.comp (Fin.succAbove_right_injective)
      have hsub : Finset.image (t ∘ j.succAbove) Finset.univ ⊆ Finset.image t Finset.univ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact Finset.mem_image.mpr ⟨j.succAbove a, Finset.mem_univ _, rfl⟩
      have hne : (Finset.image (t ∘ j.succAbove) Finset.univ).Nonempty :=
        ⟨(t ∘ j.succAbove) 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      refine ⟨K.down_closed _ hmem.1 _ hsub hne, ?_⟩
      rw [Finset.card_image_of_injective _ hinj_comp, Finset.card_univ, Fintype.card_fin]
    have hsimp :
        ∑ j : Fin (k + 3), (-1 : ℝ) ^ (j : ℕ) *
            (if Finset.image (t ∘ j.succAbove) Finset.univ ∈ K.simplicesOfDim (k + 1) then
              ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * f.1 ((t ∘ j.succAbove) ∘ i.succAbove)
            else 0) =
        ∑ p : Fin (k + 3) × Fin (k + 2),
          (-1 : ℝ) ^ (p.1 : ℕ) * (-1 : ℝ) ^ (p.2 : ℕ) * f.1 (fun x => t (p.1.succAbove (p.2.succAbove x))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hmem_face j, ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc]
      rfl
    rw [hsimp]
    let e : Equiv.Perm (Fin (k + 3) × Fin (k + 2)) :=
      ⟨doubleFaceInv k, doubleFaceInv k, doubleFaceInv_invol k, doubleFaceInv_invol k⟩
    have hneg :
        (∑ p : Fin (k + 3) × Fin (k + 2),
          (-1 : ℝ) ^ (p.1 : ℕ) * (-1 : ℝ) ^ (p.2 : ℕ) *
            f.1 (fun x => t (p.1.succAbove (p.2.succAbove x)))) =
        -(∑ p : Fin (k + 3) × Fin (k + 2),
          (-1 : ℝ) ^ (p.1 : ℕ) * (-1 : ℝ) ^ (p.2 : ℕ) *
            f.1 (fun x => t (p.1.succAbove (p.2.succAbove x)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv e _ _ fun p => ?_
      change (-1 : ℝ) ^ (p.1 : ℕ) * (-1 : ℝ) ^ (p.2 : ℕ) *
            f.1 (fun x => t (p.1.succAbove (p.2.succAbove x))) =
        -((-1 : ℝ) ^ ((doubleFaceInv k p).1 : ℕ) * (-1 : ℝ) ^ ((doubleFaceInv k p).2 : ℕ) *
            f.1 (fun x => t ((doubleFaceInv k p).1.succAbove ((doubleFaceInv k p).2.succAbove x))))
      have harg : (fun x => t ((doubleFaceInv k p).1.succAbove ((doubleFaceInv k p).2.succAbove x))) =
          (fun x => t (p.1.succAbove (p.2.succAbove x))) := by
        funext x; rw [← doubleFaceInv_succAbove]
      rw [harg, doubleFaceInv_sign]
      ring
    linarith
  · rfl


-- ============================================================
-- Claim 12 (Theorem 7.2: FALSE as printed for n = 5, m = 13)
-- ============================================================

def mkPerm5 (f g : Fin 5 → Fin 5) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    Equiv.Perm (Fin 5) :=
  ⟨f, g, hgf, hfg⟩

def ceP0 : Equiv.Perm (Fin 5) := 1
def ceP1 : Equiv.Perm (Fin 5) := mkPerm5 ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3] (by decide) (by decide)
def ceP2 : Equiv.Perm (Fin 5) := mkPerm5 ![3, 4, 0, 1, 2] ![2, 3, 4, 0, 1] (by decide) (by decide)
def ceP3 : Equiv.Perm (Fin 5) := mkPerm5 ![2, 3, 0, 4, 1] ![2, 4, 0, 1, 3] (by decide) (by decide)
def ceP4 : Equiv.Perm (Fin 5) := mkPerm5 ![1, 2, 3, 0, 4] ![3, 0, 1, 2, 4] (by decide) (by decide)
def ceP5 : Equiv.Perm (Fin 5) := mkPerm5 ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3] (by decide) (by decide)
def ceSigmaB : Equiv.Perm (Fin 5) := mkPerm5 ![1, 4, 0, 2, 3] ![2, 0, 3, 4, 1] (by decide) (by decide)

def ceProfile : Fin 13 → Equiv.Perm (Fin 5) :=
  ![ceP0, ceP0, ceP0, ceP1, ceP1, ceP2, ceP2, ceP2, ceP2, ceP2, ceP3, ceP4, ceP5]

def permSignInt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  if i = j then 0 else if σ i < σ j then -1 else 1

lemma permRanking_eq_int {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permRanking σ i j = (permSignInt σ i j : ℝ) := by
  unfold permRanking permSignInt binarySign
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ite_false]
    by_cases hlt : σ i < σ j
    · have hlt' : ¬ (0 ≤ ((σ i : ℝ) - (σ j : ℝ))) := by
        have : (σ i : ℝ) < (σ j : ℝ) := Nat.cast_lt.mpr hlt
        linarith
      simp [hlt, hlt']
    · have hge : (σ j : ℕ) ≤ (σ i : ℕ) := le_of_not_gt hlt
      have hge' : 0 ≤ ((σ i : ℝ) - (σ j : ℝ)) := by
        have : (σ j : ℝ) ≤ (σ i : ℝ) := Nat.cast_le.mpr hge
        linarith
      simp [hlt, hge']

lemma kemenyDist_eq_invCount {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    kemenyDist σ τ = ∑ i : Fin n, ∑ j : Fin n, if σ i < σ j ∧ τ j < τ i then (1 : ℝ) else 0 := by
  unfold kemenyDist
  have hpoint : ∀ i j : Fin n,
      |permRanking σ i j - permRanking τ i j| =
        (if σ i < σ j ∧ τ j < τ i then (2 : ℝ) else 0) +
        (if σ j < σ i ∧ τ i < τ j then (2 : ℝ) else 0) := by
    intro i j
    rw [permRanking_eq_int, permRanking_eq_int]
    unfold permSignInt
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false]
      have hneσ : σ i ≠ σ j := fun h => hij (σ.injective h)
      have hneτ : τ i ≠ τ j := fun h => hij (τ.injective h)
      rcases lt_or_gt_of_ne hneσ with hσ | hσ <;> rcases lt_or_gt_of_ne hneτ with hτ | hτ
      · simp [hσ, hτ, not_lt_of_gt hσ, not_lt_of_gt hτ]
      · simp only [hσ, hτ, not_lt_of_gt hσ, not_lt_of_gt hτ, ite_true, ite_false, and_self,
          and_false, add_zero]
        norm_num
      · simp only [hσ, hτ, not_lt_of_gt hσ, not_lt_of_gt hτ, ite_true, ite_false, and_self,
          and_false, zero_add]
        norm_num
      · simp [hσ, hτ, not_lt_of_gt hσ, not_lt_of_gt hτ]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, |permRanking σ i j - permRanking τ i j| =
      4 * ∑ i : Fin n, ∑ j : Fin n, if σ i < σ j ∧ τ j < τ i then (1 : ℝ) else 0 := by
    simp_rw [hpoint, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, if σ j < σ i ∧ τ i < τ j then (2 : ℝ) else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if σ i < σ j ∧ τ j < τ i then (2 : ℝ) else 0) := by
      rw [Finset.sum_comm]
    rw [hswap, ← two_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsum]
  ring

def ceInvMat : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 6, 6, 7],
    ![13, 0, 6, 6, 7],
    ![7, 7, 0, 1, 3],
    ![7, 7, 12, 0, 4],
    ![6, 6, 10, 9, 0]]

def ceInvCount (i j : Fin 5) : ℕ :=
  ∑ α : Fin 13, if ceProfile α j < ceProfile α i then 1 else 0

lemma ceInvCount_eq : ∀ i j : Fin 5, ceInvCount i j = ceInvMat i j := by decide

def ceBordaInt (i : Fin 5) : ℤ :=
  -∑ α : Fin 13, ∑ k : Fin 5, permSignInt (ceProfile α) i k

lemma ceBorda_order : ∀ i j : Fin 5, ceSigmaB i < ceSigmaB j ↔ ceBordaInt j < ceBordaInt i := by
  decide

def ceKemenyScore5 (a b c d e : Fin 5) : ℕ :=
  let f : Fin 5 → Fin 5 := ![a, b, c, d, e]
  ∑ i : Fin 5, ∑ j : Fin 5, if f i < f j then ceInvMat i j else 0

lemma ceKemeny_unique_nat :
    ∀ a b c d e : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e →
      b ≠ c → b ≠ d → b ≠ e →
      c ≠ d → c ≠ e → d ≠ e →
      ¬ (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ e = 4) →
      46 < ceKemenyScore5 a b c d e := by
  decide

lemma ceKemeny_val_one : ceKemenyScore5 0 1 2 3 4 = 46 := by decide

theorem refute_claim_12 : ¬ Audit.A5082.claim_12 := by
  intro h
  have h1 := h.1 5 13 (by omega) (by omega) ceProfile 1 ceSigmaB
  have hkem : ∀ σ : Equiv.Perm (Fin 5), σ ≠ 1 → kemenyObj ceProfile 1 < kemenyObj ceProfile σ := by
    have hobj : ∀ σ : Equiv.Perm (Fin 5),
        kemenyObj ceProfile σ = (ceKemenyScore5 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) : ℝ) := by
      intro σ
      unfold kemenyObj ceKemenyScore5
      simp_rw [kemenyDist_eq_invCount]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin 5,
          (∑ α : Fin 13, ∑ j : Fin 5, if σ i < σ j ∧ ceProfile α j < ceProfile α i then (1 : ℝ) else 0) =
          ∑ j : Fin 5, if σ i < σ j then (ceInvMat i j : ℝ) else 0 := by
        intro i
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : σ i < σ j
        · simp only [hlt, true_and, ite_true, ← ceInvCount_eq i j, ceInvCount, Nat.cast_sum,
            Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        · simp [hlt]
      simp_rw [hinner]
      have hf : (![σ 0, σ 1, σ 2, σ 3, σ 4] : Fin 5 → Fin 5) = fun x => σ x := by
        funext x; fin_cases x <;> rfl
      rw [hf]
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    intro σ hne
    rw [hobj 1, hobj σ]
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [ceKemeny_val_one]
    exact Nat.cast_lt.mpr (ceKemeny_unique_nat (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (by
        rintro ⟨h0, h1, h2, h3, h4⟩
        apply hne
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3, h4]))
  have hbor : ∀ i j : Fin 5, ceSigmaB i < ceSigmaB j ↔ bordaScore ceProfile j < bordaScore ceProfile i := by
    intro i j
    have hb : ∀ x : Fin 5, bordaScore ceProfile x = (ceBordaInt x : ℝ) := by
      intro x
      unfold bordaScore ceBordaInt
      simp_rw [permRanking_eq_int]
      push_cast
      rfl
    rw [hb i, hb j, Int.cast_lt]
    exact ceBorda_order i j
  have hres := (h1 hkem hbor).2
  have hbwin : ceSigmaB.symm ⟨0, by omega⟩ = (2 : Fin 5) := rfl
  have hblose : ceSigmaB.symm ⟨5 - 1, by omega⟩ = (1 : Fin 5) := rfl
  rw [hbwin, hblose] at hres
  simp only [Equiv.Perm.coe_one, id_eq] at hres
  exact absurd hres (by decide)

end Sub.S5172
