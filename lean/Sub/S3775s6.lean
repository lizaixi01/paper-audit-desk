import Mathlib
import Audit.A3775
import Audit.A3775s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3775s6

-- keep trailing defs: claim_7 fThm2 claim_8 claim_9

private lemma xi_eq_pow (q : ℕ) (x : ZMod q) :
    Audit.A3775.xi q x = (Audit.A3775s6.ξ q) ^ x.val := by
  unfold Audit.A3775.xi Audit.A3775s6.ξ
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma accf_eq (L : ℕ) (A B : Fin L → ℂ) (u : ℤ) :
    Audit.A3775.accf L A B u = Audit.A3775s6.ACCF1 L A B u := by
  unfold Audit.A3775.accf Audit.A3775s6.ACCF1
  by_cases h1 : 0 ≤ u ∧ u < (L : ℤ)
  · rw [if_pos h1, dif_pos h1, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi1 : i.val + u.toNat < L := by have := i.isLt; omega
    have hi2 : i.val < L := by have := i.isLt; omega
    simp [Audit.A3775.seqAt, hi1, hi2]
  · rw [if_neg h1, dif_neg h1]
    by_cases h2 : -(L : ℤ) < u ∧ u < 0
    · rw [if_pos h2, dif_pos h2, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi1 : i.val < L := by have := i.isLt; omega
      have hi2 : i.val + (-u).toNat < L := by have := i.isLt; omega
      simp [Audit.A3775.seqAt, hi1, hi2]
    · rw [if_neg h2, dif_neg h2]

private lemma isZCP_iff (q L Z : ℕ) (a b : Fin L → ZMod q) :
    Audit.A3775.IsZCP L Z (fun i => Audit.A3775.xi q (a i))
        (fun i => Audit.A3775.xi q (b i)) ↔
      Audit.A3775s6.IsZCP q L Z a b := by
  have hseq : ∀ c : Fin L → ZMod q,
      (fun i => Audit.A3775.xi q (c i)) = Audit.A3775s6.seqC q L c :=
    fun c => funext fun i => xi_eq_pow q (c i)
  simp only [Audit.A3775.IsZCP, Audit.A3775s6.IsZCP, Audit.A3775s6.AACF1, accf_eq, hseq]

private lemma aacf2_eq (L₁ L₂ : ℕ) (C : Fin L₁ → Fin L₂ → ℂ) (u₁ u₂ : ℤ) :
    Audit.A3775.aacf2 L₁ L₂ C u₁ u₂ = Audit.A3775s6.AACF2 L₁ L₂ C u₁ u₂ := by
  unfold Audit.A3775.aacf2 Audit.A3775s6.AACF2 Audit.A3775s6.ACCF2
  by_cases h1p : 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ) <;>
  by_cases h1n : -(L₁ : ℤ) < u₁ ∧ u₁ < 0 <;>
  by_cases h2p : 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) <;>
  by_cases h2n : -(L₂ : ℤ) < u₂ ∧ u₂ < 0
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rw [if_pos ⟨h1p.1, h1p.2, h2p.1, h2p.2⟩, dif_pos h1p, dif_pos h2p]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hi1 : i.val + u₁.toNat < L₁ := by have := i.isLt; omega
    have hi2 : i.val < L₁ := by have := i.isLt; omega
    have hg1 : g.val + u₂.toNat < L₂ := by have := g.isLt; omega
    have hg2 : g.val < L₂ := by have := g.isLt; omega
    simp [Audit.A3775.arrAt, hi1, hi2, hg1, hg2]
  · rw [if_neg (by omega), if_pos ⟨h1p.1, h1p.2, h2n.1, h2n.2⟩, dif_pos h1p, dif_neg h2p, dif_pos h2n]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hi1 : i.val + u₁.toNat < L₁ := by have := i.isLt; omega
    have hi2 : i.val < L₁ := by have := i.isLt; omega
    have hg1 : g.val < L₂ := by have := g.isLt; omega
    have hg2 : g.val + (-u₂).toNat < L₂ := by have := g.isLt; omega
    simp [Audit.A3775.arrAt, hi1, hi2, hg1, hg2]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        dif_pos h1p, dif_neg h2p, dif_neg h2n]
  · exfalso; omega
  · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1n.1, h1n.2, h2p.1, h2p.2⟩,
        dif_neg h1p, dif_pos h1n, dif_pos h2p]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hi1 : i.val < L₁ := by have := i.isLt; omega
    have hi2 : i.val + (-u₁).toNat < L₁ := by have := i.isLt; omega
    have hg1 : g.val + u₂.toNat < L₂ := by have := g.isLt; omega
    have hg2 : g.val < L₂ := by have := g.isLt; omega
    simp [Audit.A3775.arrAt, hi1, hi2, hg1, hg2]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos ⟨h1n.1, h1n.2, h2n.1, h2n.2⟩, dif_neg h1p, dif_pos h1n, dif_neg h2p, dif_pos h2n]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hi1 : i.val < L₁ := by have := i.isLt; omega
    have hi2 : i.val + (-u₁).toNat < L₁ := by have := i.isLt; omega
    have hg1 : g.val < L₂ := by have := g.isLt; omega
    have hg2 : g.val + (-u₂).toNat < L₂ := by have := g.isLt; omega
    simp [Audit.A3775.arrAt, hi1, hi2, hg1, hg2]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        dif_neg h1p, dif_pos h1n, dif_neg h2p, dif_neg h2n]
  · exfalso; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        dif_neg h1p, dif_neg h1n]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        dif_neg h1p, dif_neg h1n]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        dif_neg h1p, dif_neg h1n]

private lemma isZCAP_iff (q L₁ L₂ Z₁ Z₂ : ℕ) (c d : Fin L₁ → Fin L₂ → ZMod q) :
    Audit.A3775.IsZCAP L₁ L₂ Z₁ Z₂ (fun i g => Audit.A3775.xi q (c i g))
        (fun i g => Audit.A3775.xi q (d i g)) ↔
      Audit.A3775s6.IsZCAP q L₁ L₂ Z₁ Z₂ c d := by
  have harr : ∀ e : Fin L₁ → Fin L₂ → ZMod q,
      (fun i g => Audit.A3775.xi q (e i g)) = Audit.A3775s6.arrC q L₁ L₂ e :=
    fun e => funext fun i => funext fun g => xi_eq_pow q (e i g)
  simp only [Audit.A3775.IsZCAP, Audit.A3775s6.IsZCAP, aacf2_eq, harr]

private lemma sArr_eq (q L₁ L₂ : ℕ) (a b : Fin L₁ → ZMod 2) (c d : Fin L₂ → ZMod q) :
    (fun i g => c g - (d (Fin.rev g) + c g) * (((a i + b i : ZMod 2).val : ℕ) : ZMod q)
        + Audit.A3775.half q * ((a i).val : ZMod q)) =
      Audit.A3775s6.sArr q L₁ L₂ a b c d := by
  funext i g
  simp only [Audit.A3775s6.sArr, Audit.A3775s6.revSeq, Audit.A3775.half, ZMod.val_add]
  have hrev : d (Fin.rev g) = d ⟨L₂ - 1 - g.val, by have := g.isLt; omega⟩ := by
    congr 1; ext; simp [Fin.val_rev]; omega
  rw [hrev]

private lemma tArr_eq (q L₁ L₂ : ℕ) (a b : Fin L₁ → ZMod 2) (c d : Fin L₂ → ZMod q) :
    (fun i g => d g - (d (Fin.rev g) + c g) * (((a i + b i : ZMod 2).val : ℕ) : ZMod q)
        + Audit.A3775.half q * ((a i).val : ZMod q)) =
      Audit.A3775s6.tArr q L₁ L₂ a b c d := by
  funext i g
  simp only [Audit.A3775s6.tArr, Audit.A3775s6.revSeq, Audit.A3775.half, ZMod.val_add]
  have hrev : d (Fin.rev g) = d ⟨L₂ - 1 - g.val, by have := g.isLt; omega⟩ := by
    congr 1; ext; simp [Fin.val_rev]; omega
  rw [hrev]

theorem solution : Audit.A3775.claim_6 ↔ Audit.A3775s6.claim_1 := by
  constructor
  · intro h q L₁ Z₁ L₂ Z₂ N hq heven _ a b c d hab hcd
    have h1 := h q L₁ Z₁ L₂ Z₂ hq heven a b c d
      ((isZCP_iff 2 L₁ Z₁ a b).mpr hab)
      ((isZCP_iff q L₂ Z₂ c d).mpr hcd)
      (Audit.A3775s6.sArr q L₁ L₂ a b c d)
      (Audit.A3775s6.tArr q L₁ L₂ a b c d)
      (fun i g => by rw [← sArr_eq])
      (fun i g => by rw [← tArr_eq])
    refine ⟨(isZCAP_iff q L₁ L₂ Z₁ Z₂ _ _).mp h1.1, fun hL1 hL2 => ?_⟩
    exact (isZCAP_iff q L₁ L₂ L₁ L₂ _ _).mp (h1.2 hL1 hL2)
  · intro h q L₁ Z₁ L₂ Z₂ hq heven a b c d hab hcd s t hs ht
    have h1 := h q L₁ Z₁ L₂ Z₂ (L₁ * L₂) hq heven rfl a b c d
      ((isZCP_iff 2 L₁ Z₁ a b).mp hab)
      ((isZCP_iff q L₂ Z₂ c d).mp hcd)
    have hs' : s = Audit.A3775s6.sArr q L₁ L₂ a b c d := by
      funext i g
      rw [hs i g, ← sArr_eq]
    have ht' : t = Audit.A3775s6.tArr q L₁ L₂ a b c d := by
      funext i g
      rw [ht i g, ← tArr_eq]
    subst hs' ht'
    refine ⟨(isZCAP_iff q L₁ L₂ Z₁ Z₂ _ _).mpr h1.1, fun hL1 hL2 => ?_⟩
    exact (isZCAP_iff q L₁ L₂ L₁ L₂ _ _).mpr (h1.2 hL1 hL2)

end Sub.S3775s6
