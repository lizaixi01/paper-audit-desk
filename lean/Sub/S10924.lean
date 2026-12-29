import Audit.A2678
import Audit.A2678s34
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10924

open Audit.A2678 Audit.A2678s34 Finset
open scoped Classical ComplexOrder
private noncomputable def poly (d r : ℕ) (a x : ℂ) : ℂ :=
  ∑ k ∈ range (d+1), (r.choose k : ℂ) * (d.descFactorial k : ℂ) * (-a)^k * x^(d-k)

private theorem step (d r : ℕ) (a x : ℂ) :
    HasDerivAt (fun t : ℂ => poly d r a (x + t * a))
      (poly d r a x - poly d (r+1) a x) 0 := by
  let B := fun (s k : ℕ) => (s.choose k : ℂ) * (d.descFactorial k : ℂ) * (-a)^k
  let D := fun k : ℕ => B r k * ((↑(d-k) : ℂ) * x^(d-k-1)*a)
  have single (k : ℕ) : HasDerivAt (fun t : ℂ => B r k * (x + t * a)^(d-k)) (D k) 0 := by
    have h := (((((hasDerivAt_id' (0:ℂ)).mul_const a).const_add x).pow (d-k)).const_mul (B r k))
    simpa [D] using! h
  have total : (∑ k ∈ range (d+1), D k) = poly d r a x - poly d (r+1) a x := by
    unfold poly
    rw [sum_range_succ D, ← sum_sub_distrib, sum_range_succ']
    congr 1
    · apply sum_congr rfl
      intro k hk
      have lt := mem_range.mp hk
      have hpow : d-k-1 = d-(k+1) := by omega
      unfold D B
      rw [hpow, Nat.choose_succ_succ, Nat.descFactorial_succ, Nat.cast_add, Nat.cast_mul,
          pow_succ]
      ring
    · simp [D]
  rw [← total]
  exact HasDerivAt.fun_sum (fun k _ => single k)

private theorem directional (d r : ℕ) (a x : ℂ) :
    mixed (fun _ : Fin r => a • (1 : Mat d)) x = poly d r a x := by
  induction r generalizing x with
  | zero =>
    unfold poly
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [mixed]
    · intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      simp
  | succ r ih =>
    unfold mixed
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map, act]
    simp only [smul_smul, ← add_smul]
    unfold mixed at ih
    have ht := funext (fun t : ℂ => ih (x+t*a))
    rw [ih, ht, (step d r a x).deriv, sub_sub_cancel]

private def marked {d m : ℕ} (f : Fin d → Option (Fin m)) :=
  univ.filter fun j => (f j).isSome = true

private def once {d m : ℕ} (f : Fin d → Option (Fin m)) : Prop :=
  ∀ i : Fin m, ∀ j k : Fin d, f j = some i → f k = some i → j = k

private abbrev Pick (d m : ℕ) := Σ S : Finset (Fin d), ↥S ↪ Fin m

private def assign {d m : ℕ} (p : Pick d m) (j : Fin d) : Option (Fin m) :=
  if h : j ∈ p.1 then some (p.2 ⟨j,h⟩) else none

private theorem mark_assign {d m : ℕ} (p : Pick d m) : marked (assign p) = p.1 := by
  ext j
  by_cases h : j ∈ p.1 <;> simp [marked,assign,h]

private theorem once_assign {d m : ℕ} (p : Pick d m) : once (assign p) := by
  intro i j k hj hk
  by_cases J : j ∈ p.1
  · by_cases K : k ∈ p.1
    · simp only [assign,dite_eq_left J,dite_eq_left K,Option.some.injEq] at hj hk
      exact congrArg Subtype.val (p.2.injective (hj.trans hk.symm))
    · simp [assign,K] at hk
  · simp [assign,J] at hj

private theorem assign_inj {d m : ℕ} : Function.Injective (@assign d m) := by
  rintro ⟨s,u⟩ ⟨t,v⟩ h
  have eq : s = t := by simpa only [mark_assign] using congrArg marked h
  subst t
  suffices e : u = v by rw [e]
  apply Function.Embedding.ext
  intro j
  simpa [assign,j.property] using congrFun h j.val

private theorem assign_surj {d m : ℕ} (f : Fin d → Option (Fin m)) (hf : once f) :
    ∃ p : Pick d m, assign p = f := by
  have h (j : ↥(marked f)) : (f j.val).isSome = true := (mem_filter.mp j.property).2
  let g (j : ↥(marked f)) := (f j.val).get (h j)
  have hg (j : ↥(marked f)) : f j.val = some (g j) := (Option.some_get (h j)).symm
  have hi : Function.Injective g := by
    intro i j hij
    exact Subtype.ext (hf _ _ _ ((hg i).trans (congrArg some hij)) (hg j))
  refine ⟨⟨marked f,⟨g,hi⟩⟩, ?_⟩
  funext j
  by_cases H : j ∈ marked f
  · simp only [assign,dite_eq_left H]
    exact (hg ⟨j,H⟩).symm
  · simp only [assign,dite_eq_right H]
    cases e : f j with
    | none => rfl
    | some i => exact (H (by simp [marked,e])).elim

private theorem count_splits (d m : ℕ) (V : ℕ → ℂ) :
    (∑ f : Fin d → Option (Fin m), if once f then V (marked f).card else 0) =
    ∑ k ∈ range (d+1), (m.choose k:ℂ) * (d.descFactorial k:ℂ) * V k := by
  classical
  rw [← sum_filter]
  have bridge : (∑ p : Pick d m, V p.1.card) =
      ∑ f : Fin d → Option (Fin m) with once f, V (marked f).card := by
    apply sum_bij (fun p _ => assign p)
    · exact fun p _ => mem_filter.mpr ⟨mem_univ _,once_assign p⟩
    · exact fun _ _ _ _ h => assign_inj h
    · intro f hf
      obtain ⟨p,hp⟩ := assign_surj f (mem_filter.mp hf).2
      exact ⟨p,mem_univ p,hp⟩
    · intro p _
      rw [mark_assign]
  rw [← bridge, Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
  apply sum_congr rfl
  intro i hi
  have same : (∑ S ∈ powersetCard i (univ : Finset (Fin d)), (m.descFactorial S.card:ℂ) * V S.card) =
      ∑ _ ∈ powersetCard i (univ : Finset (Fin d)), (m.descFactorial i:ℂ) * V i := by
    refine sum_congr rfl (fun S hS => ?_)
    rw [(mem_powersetCard.mp hS).2]
  rw [same, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

private theorem diag_product {d m : ℕ} (a x : ℂ) (f : Fin d → Option (Fin m)) :
    (∏ j : Fin d, match f j with
      | none => x
      | some _ => a) * (-1 : ℂ) ^ (marked f).card =
    (-a)^(marked f).card * x^(d-(marked f).card) := by
  have conv : (∏ j : Fin d, match f j with
      | none => x
      | some _ => a) = ∏ j : Fin d, if (f j).isSome then a else x := by
    apply prod_congr rfl
    intro j _
    cases f j <;> simp
  have diff : (univ.filter fun j : Fin d => ¬ (f j).isSome = true) = univ \ marked f := by
    ext i
    simp [marked]
  rw [conv, prod_ite, diff, prod_const, prod_const, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, neg_eq_neg_one_mul a, mul_pow]
  unfold marked
  ring

private theorem diagonal (d m : ℕ) (a x : ℂ) :
    mixedCharValue (fun _ : Fin m => a • (1 : Mat d)) x = poly d m a x := by
  classical
  unfold mixedCharValue
  rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · simp only [map_one, ↓reduceIte, one_mul, Equiv.Perm.one_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have H := count_splits d m (fun k => (-a)^k * x^(d-k))
    unfold poly
    simp only [← mul_assoc] at H
    refine Eq.trans ?_ H
    apply sum_congr rfl
    intro f _
    by_cases hf : once f
    · unfold once at hf ⊢
      simp only [ite_eq_left hf]
      exact diag_product a x f
    · unfold once at hf ⊢
      simp only [ite_eq_right hf, zero_mul]
  · intro σ hσ
    have miss : ∃ j : Fin d, j ≠ σ j := by
      by_contra! h
      exact hσ (Equiv.ext fun j => (h j).symm)
    obtain ⟨j,hj⟩ := miss
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro f _
    apply mul_eq_zero_of_left
    split
    · apply prod_eq_zero (mem_univ j)
      cases f j <;> simp [hj]
    · rfl

private theorem matchLag (d m : ℕ) (x : ℂ) :
    laguerreValue d m ((m:ℂ)*x) = lag (d:=d) m x := by
  unfold laguerreValue lag
  apply sum_congr rfl
  intro k _
  rw [neg_eq_neg_one_mul (m:ℂ), mul_pow, mul_pow, mul_pow]
  ring

private theorem scalarData (d m : ℕ) (hm : 0 < m) :
    let A := fun _ : Fin m => (1/(m:ℂ)) • (1 : Mat d)
    (∑ i, A i) = 1 ∧
    (∀ i, (A i).IsHermitian ∧
      ∀ v : Fin d → ℂ, 0 ≤ (∑ j, star (v j) * ((A i).mulVec v) j).re) ∧
    (∀ i, Matrix.trace (A i) = (d : ℂ) / (m : ℂ)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ps : ((1/(m:ℂ)) • (1 : Mat d)).PosSemidef := by
    have pos : 0 ≤ ((1/(m:ℝ)) : ℝ) := by positivity
    have pp := (Matrix.PosSemidef.one (n := Fin d) (R := ℂ)).smul pos
    simpa only [← Complex.coe_smul, Complex.ofReal_div,Complex.ofReal_one, Complex.ofReal_natCast] using pp
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, mul_one_div, div_self hm', one_smul]
  · intro i
    exact ⟨ps.1,fun v => (Complex.nonneg_iff.mp (ps.dotProduct_mulVec_nonneg v)).1⟩
  · intro i
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring

theorem solution : Audit.A2678.claim_34 ↔ Audit.A2678s34.claim_1 := by
  constructor
  · intro h d m A hd hm _ _ _ hA
    obtain ⟨c,hc,hx⟩ := h d m hd hm
    refine ⟨c,hc,?_⟩
    intro x
    rw [funext hA, diagonal, matchLag, ← directional]
    exact hx x
  · intro h d m hd hm
    obtain ⟨hs,hp,ht⟩ := scalarData d m hm
    obtain ⟨c,hc,hx⟩ := h d m (fun _ => (1/(m:ℂ)) • (1 : Mat d)) hd hm hs hp ht (fun _ => rfl)
    refine ⟨c,hc,?_⟩
    intro x
    have h1 := hx x
    rw [diagonal, matchLag, ← directional] at h1
    exact h1

end Sub.S10924
