import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9462

open Audit.A9084

theorem auxDegPderiv (p : Poly3) (i : Fin 3) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree_eq]
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  have hcoeff : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    apply hm
    rw [MvPolynomial.coeff_pderiv, h0, zero_mul]
  have hmem : m + Finsupp.single i 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr hcoeff
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) =
      m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index']
    · simp
    · intro a; simp
    · intro a b c; simp
  rw [hsum] at hle
  have hcard : (Finsupp.toMultiset m).card = m.sum (fun _ e => e) := by
    simp [Finsupp.toMultiset]
    exact (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm
  rw [hcard]
  omega

theorem auxEvalRestrict (q : Poly3) (x0 v : Vec 3) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval
      (fun i => Polynomial.C (x0 i) + Polynomial.C (v i) * Polynomial.X) q) =
      MvPolynomial.eval (x0 + t • v) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, ih,
        MvPolynomial.eval_mul, MvPolynomial.eval_X, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring

theorem prove_claim_12 : claim_12 := by
  intro p l hT
  obtain ⟨T, hTcard, hTpts⟩ := hT
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨x0, hx0T⟩ := hTne
  have hx0l : x0 ∈ l.val := (hTpts x0 hx0T).1
  obtain ⟨b⟩ := (finrank_eq_one_iff (Fin 1)).mp l.property
  set v : Vec 3 := (b 0).val with hvdef
  have hv0 : v ≠ 0 := by
    intro h
    apply b.ne_zero 0
    exact Subtype.ext h
  have hspan : ∀ w : Vec 3, w ∈ l.val.direction → ∃ t : ℝ, w = t • v := by
    intro w hw
    refine ⟨b.repr ⟨w, hw⟩ 0, ?_⟩
    have h := b.sum_repr ⟨w, hw⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    have h2 := congrArg Subtype.val h.symm
    simpa [hvdef] using h2
  have hparam : ∀ x : Vec 3, x ∈ l.val → ∃ t : ℝ, x = x0 + t • v := by
    intro x hx
    have hdir : x - x0 ∈ l.val.direction := by
      have h := AffineSubspace.vsub_mem_direction hx hx0l
      simpa using h
    obtain ⟨t, ht⟩ := hspan _ hdir
    exact ⟨t, by rw [← ht]; abel⟩
  have hcoord : ∀ y : T, ∃ t : ℝ, y.val = x0 + t • v :=
    fun y => hparam y.val (hTpts y.val y.property).1
  choose f hf using hcoord
  have hfinj : Function.Injective f := by
    intro y1 y2 h
    apply Subtype.ext
    rw [hf y1, hf y2, h]
  have hrestrict : ∀ q : Poly3, q.totalDegree ≤ p.totalDegree →
      (∀ x ∈ T, MvPolynomial.eval x q = 0) →
      ∀ x : Vec 3, x ∈ l.val → MvPolynomial.eval x q = 0 := by
    intro q hqdeg hqT x hx
    set g : Fin 3 → Polynomial ℝ :=
      fun i => Polynomial.C (x0 i) + Polynomial.C (v i) * Polynomial.X with hgdef
    set F : Polynomial ℝ := MvPolynomial.aeval g q with hFdef
    have heval : ∀ t : ℝ, Polynomial.eval t F =
        MvPolynomial.eval (x0 + t • v) q := by
      intro t
      rw [hFdef, hgdef]
      exact auxEvalRestrict q x0 v t
    have hFdeg : F.natDegree ≤ p.totalDegree := by
      have h := MvPolynomial.aeval_natDegree_le q hqdeg g
        (n := 1) (fun i => by
          rw [hgdef]
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          apply max_le
          · simp
          · refine le_trans Polynomial.natDegree_mul_le ?_
            simp)
      simpa [hFdef] using h
    have hF0 : F = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hfinj
      · intro y
        rw [heval, ← hf y]
        exact hqT y.val y.property
      · rw [Fintype.card_coe]
        omega
    obtain ⟨t, ht⟩ := hparam x hx
    rw [ht, ← heval t, hF0]
    simp
  refine ⟨fun x hx => hrestrict p le_rfl
    (fun y hy => ((hTpts y hy).2).1) x hx, fun x hx => ⟨?_, ?_⟩⟩
  · exact hrestrict p le_rfl (fun y hy => ((hTpts y hy).2).1) x hx
  · have hcomp : ∀ i : Fin 3, gradComponent p i x = 0 := by
      intro i
      unfold gradComponent
      apply hrestrict (MvPolynomial.pderiv i p) (auxDegPderiv p i) _ x hx
      intro y hy
      have hgrad := ((hTpts y hy).2).2
      have hi := congrFun hgrad i
      simp [polyGradient, gradComponent] at hi
      fin_cases i <;> simpa [gradComponent] using hi
    funext i
    fin_cases i <;> simp [polyGradient, hcomp]

end Sub.S9462
