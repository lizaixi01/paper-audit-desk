import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9626

open Audit.A9084
open scoped BigOperators

private lemma finsupp_prod_deg_le {φ : Fin 3 → Polynomial ℝ}
    (hφ : ∀ i, (φ i).natDegree ≤ 1) (d : Fin 3 →₀ ℕ) :
    (d.prod fun i k => φ i ^ k).natDegree ≤ d.sum (fun _ k => k) := by
  classical
  have hprod : d.prod (fun i k => φ i ^ k) = ∏ i ∈ d.support, φ i ^ (d i) := by
    rw [Finsupp.prod_of_support_subset d (Finset.Subset.refl _) (fun i k => φ i ^ k) (by intro i hi; simp)]
  rw [hprod]
  calc
    (∏ i ∈ d.support, φ i ^ d i).natDegree
        ≤ ∑ i ∈ d.support, (φ i ^ d i).natDegree :=
          Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ d.support, d i := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact (Polynomial.natDegree_pow_le).trans
            (by simpa using Nat.mul_le_mul_left (d i) (hφ i))
    _ = d.sum (fun _ k => k) := by
          simp [Finsupp.sum]

private lemma aeval_line_deg_le {x0 v : Vec 3} (p : Poly3) :
    (MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (x0 i) + Polynomial.C (v i) * Polynomial.X) p).natDegree ≤ p.totalDegree := by
  classical
  let φ : Fin 3 → Polynomial ℝ := fun i => Polynomial.C (x0 i) + Polynomial.C (v i) * Polynomial.X
  have hφ : ∀ i, (φ i).natDegree ≤ 1 := by
    intro i
    have h1 : (Polynomial.C (x0 i) + Polynomial.C (v i) * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      have h2 : (Polynomial.C (v i) * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        simp
      simp only [Polynomial.natDegree_C, max_le_iff]
      exact ⟨by norm_num, h2⟩
    simpa [φ] using h1
  have hq : MvPolynomial.aeval φ p =
      ∑ s ∈ p.support, (Polynomial.C (p.coeff s) * s.prod fun i k => φ i ^ k) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [MvPolynomial.aeval_monomial]
    simp
  rw [hq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (finsupp_prod_deg_le hφ s).trans ?_
  have hle := MvPolynomial.le_totalDegree (p := p) (s := s) hs
  simpa using hle

private lemma aeval_line_eval {x0 v : Vec 3} (p : Poly3) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (x0 i) + Polynomial.C (v i) * Polynomial.X) p)
      = MvPolynomial.eval (fun i => x0 i + t * v i) p := by
  classical
  let φ : Fin 3 → Polynomial ℝ := fun i => Polynomial.C (x0 i) + Polynomial.C (v i) * Polynomial.X
  have h1 : Polynomial.eval t (MvPolynomial.aeval φ p) = (Polynomial.aeval t) (MvPolynomial.aeval φ p) := by
    simp [Polynomial.aeval_def]
  rw [h1, MvPolynomial.comp_aeval_apply]
  have hfun : (fun i : Fin 3 => (Polynomial.aeval t) (φ i)) = (fun i => x0 i + t * v i) := by
    funext i
    simp [φ, Polynomial.aeval_def]
    ring
  rw [hfun, MvPolynomial.aeval_eq_eval]

theorem prove_claim_9 : Audit.A9084.claim_9 := by
  intro p L S k l hL hS hk hlL hdeg hrich
  classical
  unfold Audit.A9084.lineSubsetZero
  let Pset : Finset (Vec 3) :=
    (Audit.A9084.surfacePoints p S).filter (fun y => y ∈ l.val)
  have hPcard : (Pset.card : ℝ) =
      (Audit.A9084.pointsOnLine (Audit.A9084.surfacePoints p S) l : ℝ) := by
    rfl
  have hNgt : p.totalDegree < Pset.card := by
    have h1 : (p.totalDegree : ℝ) < (Pset.card : ℝ) := by
      calc (p.totalDegree : ℝ) < (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) := hdeg
        _ ≤ (Audit.A9084.pointsOnLine (Audit.A9084.surfacePoints p S) l : ℝ) := hrich
        _ = (Pset.card : ℝ) := hPcard.symm
    exact_mod_cast h1
  have hPne : Pset.Nonempty := by
    apply Finset.card_pos.mp
    have h0 := Nat.zero_le p.totalDegree
    omega
  obtain ⟨x0, hx0P⟩ := hPne
  have hx0l : x0 ∈ l.val := (Finset.mem_filter.mp hx0P).2
  let W : Submodule ℝ (Vec 3) := l.val.direction
  have hWfin : Module.finrank ℝ W = 1 := l.2
  have hWne : W ≠ ⊥ := by
    intro hbot
    rw [hbot] at hWfin
    simp at hWfin
  obtain ⟨v, hvW, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hspan_le : ℝ ∙ v ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr hvW
  have hspan_fin : Module.finrank ℝ ↥(ℝ ∙ v) = 1 := finrank_span_singleton hvne
  have hspan_eq : (ℝ ∙ v) = W := by
    apply Submodule.eq_of_le_of_finrank_eq hspan_le
    rw [hspan_fin, hWfin]
  have hparam : ∀ y ∈ l.val, ∃ t : ℝ, y = x0 + t • v := by
    intro y hy
    have hsub : y -ᵥ x0 ∈ W := AffineSubspace.vsub_mem_direction hy hx0l
    have hmem : y -ᵥ x0 ∈ (ℝ ∙ v) := by
      rw [hspan_eq]
      exact hsub
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    refine ⟨t, ?_⟩
    have hvadd : (t • v) +ᵥ x0 = y := by
      rw [ht]
      exact vsub_vadd y x0
    rw [← hvadd]
    simp [add_comm]
  let tOf : (y : Vec 3) → y ∈ l.val → ℝ := fun y hy => Classical.choose (hparam y hy)
  have htOf_spec : ∀ y hy, y = x0 + tOf y hy • v := fun y hy => Classical.choose_spec (hparam y hy)
  let φ : Fin 3 → Polynomial ℝ := fun i => Polynomial.C (x0 i) + Polynomial.C (v i) * Polynomial.X
  let q : Polynomial ℝ := MvPolynomial.aeval φ p
  have hqdeg : q.natDegree ≤ p.totalDegree := aeval_line_deg_le p
  have hqeval : ∀ t : ℝ, Polynomial.eval t q = MvPolynomial.eval (fun i => x0 i + t * v i) p := fun t => aeval_line_eval p t
  let ι := {y : Vec 3 // y ∈ Pset}
  haveI : Fintype ι := Finset.fintypeCoeSort Pset
  let f : ι → ℝ := fun y => tOf y.1 (Finset.mem_filter.mp y.2).2
  have hfinj : Function.Injective f := by
    intro y1 y2 h
    apply Subtype.ext
    have h1 := htOf_spec y1.1 (Finset.mem_filter.mp y1.2).2
    have h2 := htOf_spec y2.1 (Finset.mem_filter.mp y2.2).2
    calc y1.1 = x0 + f y1 • v := h1
      _ = x0 + f y2 • v := by rw [h]
      _ = y2.1 := h2.symm
  have hroot : ∀ y : ι, Polynomial.eval (f y) q = 0 := by
    intro y
    rw [hqeval]
    have hyP := y.2
    have hysurf := (Finset.mem_filter.mp hyP).1
    have hy_eval : MvPolynomial.eval y.1 p = 0 := (Finset.mem_filter.mp hysurf).2
    have heqfun : (fun i : Fin 3 => x0 i + f y * v i) = y.1 := by
      funext i
      have := congr_fun (htOf_spec y.1 (Finset.mem_filter.mp hyP).2) i
      simpa [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    rw [heqfun, hy_eval]
  have hcardlt : q.natDegree < Fintype.card ι := by
    have hc : Fintype.card ι = Pset.card := Fintype.card_coe Pset
    rw [hc]
    exact lt_of_le_of_lt hqdeg hNgt
  have hq0 : q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hfinj hroot hcardlt
  intro x hx
  let t := tOf x hx
  have hxeq : x = x0 + t • v := htOf_spec x hx
  have hfun : (fun i : Fin 3 => x0 i + t * v i) = x := by
    funext i
    have := congr_fun hxeq i
    simpa [t, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
  rw [← hfun, ← hqeval t, hq0]
  simp

end Sub.S9626
