import Mathlib
import Audit.A2678
import Audit.A2678s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s6

open Audit.A2678 Audit.A2678s6

private abbrev U (d : ℕ) := EuclideanSpace ℂ (Fin d)
private noncomputable def V {d} (x : Vec d) : U d := WithLp.toLp 2 x
private noncomputable def op {d} (M : Mat d) := (Matrix.toEuclideanLin M).toContinuousLinearMap

private theorem normV {d} (x : Vec d) : vecNorm x = ‖V x‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

private theorem action {d} (M : Mat d) (x : Vec d) :
    vecNorm (matVecMul M x) = ‖op M (V x)‖ := by
  rw [normV]
  rfl

private theorem sphere {d} (M : Mat d) (r : ℝ) :
    opBound M r ↔ ∀ x : U d, ‖x‖ = 1 → ‖op M x‖ ≤ r := by
  constructor
  · intro h x hx
    have hx' : ∑ i, Complex.normSq (x.ofLp i) = 1 := by
      simp only [Complex.normSq_eq_norm_sq]
      rw [← EuclideanSpace.norm_sq_eq,hx,one_pow]
    have bound := h x.ofLp hx'
    simp only [Complex.normSq_eq_norm_sq] at bound
    rw [EuclideanSpace.norm_eq]
    exact bound
  · intro h x hx
    have hx' : ‖V x‖ = 1 := by
      rw [← normV]
      simp only [vecNorm,vecNormSq,Complex.sq_norm,hx,Real.sqrt_one]
    have bound := h _ hx'
    rw [← action] at bound
    simp only [vecNorm,vecNormSq,Complex.sq_norm] at bound
    exact bound

private theorem limit {d} (M : Mat d) {r : ℝ} (hr : 0 ≤ r) :
    opBound M r ↔ opNorm M ≤ r := by
  rw [sphere]
  constructor
  · intro h
    apply csSup_le
    · exact ⟨_,0,by simp [vecNorm,vecNormSq],rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [normV] at hx
    rw [action]
    generalize V x = z at *
    by_cases hz : z = 0
    · simpa [hz] using hr
    have p := norm_pos_iff.mpr hz
    have h1 : ‖((‖z‖ : ℂ)⁻¹) • z‖ = 1 := norm_smul_inv_norm hz
    have b := h _ h1
    rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p] at b
    exact ((inv_mul_le_iff₀ p).mp b).trans (mul_le_of_le_one_left hr hx)
  · intro h z hz
    have bd : BddAbove {u : ℝ | ∃ x : CVec d, vecNorm x ≤ 1 ∧ u = vecNorm (matVecMul M x)} := by
      refine ⟨‖op M‖,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      rw [action]
      rw [normV] at hx
      exact ((op M).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
    apply le_trans _ h
    apply le_csSup bd
    refine ⟨z.ofLp,?_,?_⟩
    · rw [normV]
      exact hz.le
    · rw [action]
      rfl

private theorem expect {d m} (n : Fin m → ℕ) (p : (i : Fin m) → Fin (n i) → ℝ)
    (w : (i : Fin m) → Fin (n i) → Vec d) :
    (∑ i, ∑ j, (p i j : ℂ) • outerM (w i j)) = 1 ↔
    (∑ i, expectedOuter (p i) (w i)) = idMat d := by
  rw [← Matrix.ext_iff]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerM,
    Matrix.vecMulVec_apply,Pi.star_apply,Matrix.one_apply,funext_iff,Finset.sum_apply,
    idMat,expectedOuter]

private theorem energy {d k} (p : Fin k → ℝ) (w : Fin k → Vec d) :
    (∑ j, p j * ∑ l, Complex.normSq (w j l)) = expectedNormSq p w := by
  simp only [expectedNormSq,vecNormSq,Complex.sq_norm]

private theorem sample {d m} (n : Fin m → ℕ) (w : (i : Fin m) → Fin (n i) → Vec d)
    (s : (i : Fin m) → Fin (n i)) : (∑ i, outerM (w i (s i))) = Matrix.of (sampleSumOuter n w s) := by
  ext i j
  simp [outerM,Matrix.sum_apply,sampleSumOuter]
  rfl

private theorem good {d m} (n : Fin m → ℕ) (p : (i : Fin m) → Fin (n i) → ℝ)
    (w : (i : Fin m) → Fin (n i) → Vec d) {r : ℝ} (hr : 0 ≤ r) (nn : ∀ i j, 0 ≤ p i j) :
    eventProbability n p w r > 0 ↔ ∃ s : (i : Fin m) → Fin (n i),
      0 < jointWeight n p s ∧ opBound (∑ i, outerM (w i (s i))) r := by
  classical
  unfold eventProbability
  have nonneg (s : (i : Fin m) → Fin (n i)) : 0 ≤ jointWeight n p s :=
    Finset.prod_nonneg fun i _ => nn i _
  change 0 < _ ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (by intro i _;split;exact nonneg _;exact le_rfl)]
  constructor
  · rintro ⟨s,_,hs⟩
    split at hs
    · rename_i bound
      refine ⟨s,hs,?_⟩
      rw [sample]
      exact (limit _ hr).mpr bound
    · exact (lt_irrefl _ hs).elim
  · rintro ⟨s,hs,hb⟩
    rw [sample] at hb
    have hok : opNorm (sampleSumOuter n w s) ≤ r := (limit _ hr).mp hb
    exact ⟨s,Finset.mem_univ _,by rw [ite_eq_left hok];exact hs⟩

private theorem restrictSum {k : ℕ} {p : Fin k → ℝ} {j : ℕ}
    (e : Fin j ≃ {a // 0 < p a}) (nn : ∀ a, 0 ≤ p a)
    {M : Type} [AddCommMonoid M] (f : Fin k → M) (zero : ∀ i, p i = 0 → f i = 0) :
    (∑ i, f (e i).val) = ∑ i, f i := by
  rw [e.sum_comp (fun i => f i.val),← Finset.sum_subtype
    (Finset.univ.filter fun a => 0 < p a) (by simp : ∀ x, x ∈ Finset.univ.filter (fun a => 0 < p a) ↔ 0 < p x) f]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i hi hnot
  apply zero
  exact le_antisymm (not_lt.mp fun pos => hnot (Finset.mem_filter.mpr ⟨hi,pos⟩)) (nn i)

theorem solution : Audit.A2678.claim_6 ↔ Audit.A2678s6.claim_1 := by
  classical
  constructor
  · intro H m d ε he n p w prob mean avg
    have nn (i) := (prob i).1
    have rt : 0 ≤ (1 + Real.sqrt ε)^2 := sq_nonneg _
    apply (good n p w rt nn).mpr
    have pos (i) : ∃ j, 0 < p i j := by
      have h : 0 < ∑ j, p i j := (prob i).2.symm ▸ (by norm_num : (0:ℝ) < 1)
      obtain ⟨j,_,hj⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ => nn i j).mp h
      exact ⟨j,hj⟩
    choose s hs using pos
    have probS : 0 < jointWeight n p s := Finset.prod_pos fun i _ => hs i
    by_cases hd : d = 0
    · subst d
      refine ⟨s,probS,?_⟩
      intro x h
      simp at h
    by_cases hm : m = 0
    · subst m
      refine ⟨s,probS,?_⟩
      intro x _
      simpa using rt
    let k (i) := Fintype.card {a // 0 < p i a}
    let e (i) : Fin (k i) ≃ {a // 0 < p i a} := (Fintype.equivFin _).symm
    let u := fun i j => w i (e i j).val
    let q := fun i j => p i (e i j).val
    have full := (expect n p w).mpr mean
    have mass (i) : ∑ j, q i j = 1 :=
      (restrictSum (e i) (nn i) (p i) (fun _ h => h)).trans (prob i).2
    have exp : (∑ i, ∑ j, (q i j : ℂ) • outerM (u i j)) = 1 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) full
      intro i _
      exact restrictSum (e i) (nn i) (fun j => (p i j : ℂ) • outerM (w i j))
        (by intro j h; simp [h])
    have bound (i) : (∑ j, q i j * ∑ l, Complex.normSq (u i j l)) ≤ ε := by
      have orig := avg i
      rw [← energy] at orig
      exact (restrictSum (e i) (nn i) (fun j => p i j * ∑ l, Complex.normSq (w i j l))
        (by intro j h; simp [h])).le.trans orig
    obtain ⟨f,hf⟩ := H d m ε k u q (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hm)
      he (fun i j => (e i j).property) mass exp bound
    exact ⟨fun i => (e i (f i)).val,Finset.prod_pos fun i _ => (e i (f i)).property,hf⟩
  · intro H d m ε n w p hd hm he pos mass mean avg
    have nn (i j) := (pos i j).le
    have prob := H m d ε he n p w (fun i => ⟨nn i,mass i⟩) ((expect n p w).mp mean)
      (fun i => by rw [← energy];exact avg i)
    obtain ⟨s,_,hs⟩ := (good n p w (sq_nonneg _) nn).mp prob
    exact ⟨s,hs⟩

end Sub.S2678s6
