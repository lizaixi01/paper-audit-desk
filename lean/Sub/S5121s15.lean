import Mathlib
import Audit.A5121
import Audit.A5121s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5121s15

-- Revalidation of the structural proof in Sub.S8232 originally submitted by manganese-ds.
open scoped Classical

private lemma card_grid {n r : ℕ} (hdvd : r + 1 ∣ n) :
    Fintype.card (Audit.A5121.Grid (n / (r + 1)) r) = n := by
  simp [Audit.A5121.Grid, Nat.div_mul_cancel hdvd]

private lemma optimalLen_iff {n k r d : ℕ} (hr : 0 < r) :
    Audit.A5121.optimalLen n k r d ↔ n + 2 = k + (k + r - 1) / r + d := by
  unfold Audit.A5121.optimalLen
  rw [Nat.ceilDiv_eq_add_pred_div]

private lemma codeWeight_comp {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin n) (C : ι → Fin k → F) (x : Fin k → F) :
    Audit.A5121s15.codeWeight (C ∘ e.symm) x = (Audit.A5121.nz (Audit.A5121.enc C x)).card := by
  unfold Audit.A5121s15.codeWeight Audit.A5121.nz
  refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro a _ b _ h; exact e.symm.injective h
  · intro j hj
    refine ⟨e j, ?_, e.symm_apply_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [Audit.A5121s15.encode, Audit.A5121.enc, dotProduct] using hj

private lemma enc_inj_iff_rk {F : Type} [Field F] {k : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι] (C : ι → Fin k → F) :
    (∀ x : Fin k → F, (fun i => ∑ j : Fin k, C i j * x j) = 0 → x = 0) ↔
    Audit.A5121.rk C Finset.univ = k := by
  constructor
  · intro hinj
    have hle := Audit.A5121.rk_le C Finset.univ
    by_contra hne
    obtain ⟨x, hx, hz⟩ := (Audit.A5121.rk_deficient C Finset.univ).mp (lt_of_le_of_ne hle hne)
    apply hx
    apply hinj
    ext i
    exact hz i (Finset.mem_univ i)
  · intro hrk x hx
    by_contra hne
    have hdef : Audit.A5121.rk C Finset.univ < k :=
      (Audit.A5121.rk_deficient C Finset.univ).mpr
        ⟨x, hne, fun i _ => by simpa [Audit.A5121.enc, dotProduct] using congrFun hx i⟩
    exact hdef.ne hrk

private lemma recover_comp_iff {F : Type} [Field F] {n k : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin n) (C : ι → Fin k → F) (j : ι) (s : ℕ) :
    Audit.A5121.recover (C ∘ e.symm) (e j) s ↔ Audit.A5121.recover C j s := by
  constructor
  · rintro ⟨R, hjR, hcard, hmem⟩
    obtain ⟨lam, hlam⟩ := (Audit.A5121.mem_comb (C ∘ e.symm)).mp hmem
    refine ⟨R.image e.symm, ?_, Finset.card_image_le.trans hcard, ?_⟩
    · intro hm
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
      exact hjR (by simpa [← hae] using ha)
    · rw [Audit.A5121.mem_comb]
      refine ⟨fun u => lam (e u), ?_⟩
      rw [Finset.sum_image (fun a _ b _ h => e.symm.injective h)]
      simpa [Function.comp] using hlam
  · rintro ⟨R, hjR, hcard, hmem⟩
    obtain ⟨lam, hlam⟩ := (Audit.A5121.mem_comb C).mp hmem
    refine ⟨R.image e, ?_, Finset.card_image_le.trans hcard, ?_⟩
    · intro hm
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
      exact hjR (e.injective hae ▸ ha)
    · rw [Audit.A5121.mem_comb]
      refine ⟨fun u => lam (e.symm u), ?_⟩
      rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
      simpa [Function.comp] using hlam

private lemma atCost_iff_hasMinLoc {F : Type} [Field F] {n k : ℕ}
    (c : Fin n → Fin k → F) (i : Fin n) (r : ℕ) :
    Audit.A5121.atCost c i r ↔ Audit.A5121s15.HasMinLocality c i r := by
  constructor
  · rintro ⟨⟨R, hiR, hRle, hmem⟩, hmin⟩
    have hRge : r ≤ R.card := hmin R.card ⟨R, hiR, le_rfl, hmem⟩
    have hReq : R.card = r := le_antisymm hRle hRge
    obtain ⟨lam, hlam⟩ := (Audit.A5121.mem_comb c).mp hmem
    refine ⟨⟨R, hiR, hReq, lam, hlam.symm⟩, ?_⟩
    intro R' hiR' hlt ⟨lam', hlam'⟩
    have hrle : r ≤ R'.card :=
      hmin R'.card ⟨R', hiR', le_rfl, (Audit.A5121.mem_comb c).mpr ⟨lam', hlam'.symm⟩⟩
    omega
  · rintro ⟨⟨R, hiR, hReq, lam, hlam⟩, hmin⟩
    refine ⟨⟨R, hiR, hReq.le, (Audit.A5121.mem_comb c).mpr ⟨lam, hlam.symm⟩⟩, ?_⟩
    intro s ⟨R', hiR', hle, hmem'⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨lam', hlam'⟩ := (Audit.A5121.mem_comb c).mp hmem'
    exact hmin R' hiR' (lt_of_le_of_lt hle hlt) ⟨lam', hlam'.symm⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5121.claim_15 ↔ Audit.A5121s15.claim_1 := by
  constructor
  · intro h n k r d hn hk hr hd hdvd hopt F _ _ _ hq
    have hopt' : Audit.A5121.optimalLen n k r d := (optimalLen_iff hr).mpr hopt
    obtain ⟨hcard, C, hcode, hexact, hcost⟩ := h F n k r d hn hk hr hd hq hdvd hopt'
    let e : Audit.A5121.Grid (n / (r + 1)) r ≃ Fin n := Fintype.equivFinOfCardEq hcard
    refine ⟨C ∘ e.symm, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hinjC := (enc_inj_iff_rk C).mpr hcode.2.2.1
      exact hinjC x (funext fun j => by
        simpa [Audit.A5121s15.encode, Function.comp] using congrFun hx (e j))
    · intro x hx
      rw [codeWeight_comp e C x]; exact hcode.2.2.2 x hx
    · obtain ⟨x, hx, hw⟩ := hexact.2
      exact ⟨x, hx, by rw [codeWeight_comp e C x]; exact hw⟩
    · intro i
      refine (atCost_iff_hasMinLoc (C ∘ e.symm) i r).mp ?_
      have hc := hcost (e.symm i)
      refine ⟨?_, ?_⟩
      · simpa using (recover_comp_iff e C (e.symm i) r).mpr hc.1
      · intro s hs
        exact hc.2 s ((recover_comp_iff e C (e.symm i) s).mp (by simpa using hs))
  · intro h K _ _ n k r d hn hk hr hd hq hdvd hopt
    have hcard : Fintype.card (Audit.A5121.Grid (n / (r + 1)) r) = n := card_grid hdvd
    let e : Audit.A5121.Grid (n / (r + 1)) r ≃ Fin n := Fintype.equivFinOfCardEq hcard
    obtain ⟨c, hinj, hdist, hex, hloc⟩ := h n k r d hn hk hr hd hdvd ((optimalLen_iff hr).mp hopt) K hq
    refine ⟨hcard, c ∘ e, ?_, ?_, ?_⟩
    · refine ⟨hk, by omega, ?_, ?_⟩
      · refine (enc_inj_iff_rk (c ∘ e)).mp ?_
        intro x hx
        exact hinj x (funext fun i => by
          simpa [Audit.A5121s15.encode, Function.comp] using congrFun hx (e.symm i))
      · intro x hx
        have hw := hdist x hx
        have heq := codeWeight_comp e (c ∘ e) x
        have hcomp : (c ∘ e) ∘ e.symm = c := funext fun i => by simp [Function.comp]
        rw [hcomp] at heq
        rwa [← heq]
    · refine ⟨?_, ?_⟩
      · intro x hx
        have hw := hdist x hx
        have heq := codeWeight_comp e (c ∘ e) x
        have hcomp : (c ∘ e) ∘ e.symm = c := funext fun i => by simp [Function.comp]
        rw [hcomp] at heq
        rwa [← heq]
      · obtain ⟨x, hx, hw⟩ := hex
        have heq := codeWeight_comp e (c ∘ e) x
        have hcomp : (c ∘ e) ∘ e.symm = c := funext fun i => by simp [Function.comp]
        rw [hcomp] at heq
        exact ⟨x, hx, by rw [← heq]; exact hw⟩
    · intro j
      have hcost := (atCost_iff_hasMinLoc c (e j) r).mpr (hloc (e j))
      have hcomp : (c ∘ e) ∘ e.symm = c := funext fun i => by simp [Function.comp]
      refine ⟨?_, ?_⟩
      · have hr1 := (recover_comp_iff e (c ∘ e) j r)
        rw [hcomp] at hr1
        exact hr1.mp hcost.1
      · intro s hs
        have hr1 := (recover_comp_iff e (c ∘ e) j s)
        rw [hcomp] at hr1
        exact hcost.2 s (hr1.mpr hs)

end Sub.S5121s15
