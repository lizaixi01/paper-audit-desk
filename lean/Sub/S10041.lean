import Audit.A2678
import Audit.A2678s10
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10041

open Polynomial Audit.A2678 Audit.A2678s10

noncomputable def cp (p : Polynomial ℝ) : CR := fun z => p.eval₂ Complex.ofRealHom z

noncomputable def formPoly {n : ℕ} (a : Fin n → ℝ) (k : ℝ) : Polynomial ℝ :=
  C k * (((List.ofFn a : List ℝ) : Multiset ℝ).map fun x => X - C x).prod

theorem form_product {n : ℕ} (a : Fin n → ℝ) (k : ℝ) :
    formPoly a k = C k * ∏ i, (X - C (a i)) := by
  unfold formPoly
  change C k * ((List.ofFn a).map fun x => X - C x).prod = _
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

theorem eval_form {n : ℕ} (a : Fin n → ℝ) (k : ℝ) (z : ℂ) :
    cp (formPoly a k) z = (k:ℂ) * ∏ i, (z - (a i : ℂ)) := by
  rw [cp, form_product, Polynomial.eval₂_mul,Polynomial.eval₂_finsetProd]
  simp

theorem form_roots {n : ℕ} (a : Fin n → ℝ) {k : ℝ} (hk : 0 < k) :
    (formPoly a k).roots = (List.ofFn a : Multiset ℝ) := by
  rw [formPoly, roots_C_mul _ hk.ne', roots_multiset_prod_X_sub_C]

theorem form_sorted {n : ℕ} {a : Fin n → ℝ} (ha : Monotone a) {k : ℝ} (hk : 0 < k) :
    PaperSortedRoots (formPoly a k) = List.ofFn a := by
  unfold PaperSortedRoots
  rw [form_roots a hk]
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact Multiset.pairwise_sort _ _
  · exact List.sortedLE_iff_pairwise.mp (List.sortedLE_ofFn_iff.mpr ha)
  · exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)

theorem form_deg {n : ℕ} (a : Fin n → ℝ) {k : ℝ} (hk : 0 < k) :
    (formPoly a k).natDegree = n := by
  unfold formPoly
  rw [natDegree_C_mul hk.ne', natDegree_multiset_prod_of_monic]
  · simp [Function.comp_def]
  · intro p hp
    obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp hp
    exact monic_X_sub_C _

theorem form_lead {n : ℕ} (a : Fin n → ℝ) {k : ℝ} (hk : 0 < k) :
    0 < (formPoly a k).leadingCoeff := by
  unfold formPoly
  rw [leadingCoeff_mul, leadingCoeff_C, (monic_multisetProd_X_sub_C _).leadingCoeff, mul_one]
  exact hk

theorem form_real {n : ℕ} (a : Fin n → ℝ) {k : ℝ} (hk : 0 < k) :
    PaperRealRooted (formPoly a k) := by
  constructor
  · exact leadingCoeff_ne_zero.mp (form_lead a hk).ne'
  · rw [form_roots a hk,form_deg a hk]
    simp

theorem maxroot_iff (p : Polynomial ℝ) (r : ℝ) :
    maxroot (cp p) r ↔ PaperLargestRoot p r := by
  have ev (x : ℝ) : cp p x = 0 ↔ p.eval x = 0 := by
    change p.eval₂ Complex.ofRealHom (Complex.ofRealHom x) = 0 ↔ _
    rw [Polynomial.eval₂_at_apply]
    exact map_eq_zero_iff _ Complex.ofReal_injective
  by_cases hp : p = 0
  · subst p
    constructor
    · intro h
      have v := h.2 (r+1) ((ev _).mpr (by simp))
      linarith
    · intro h
      simpa using h.1
  · simp only [maxroot, PaperLargestRoot, ev, mem_roots hp, Polynomial.IsRoot.def]

theorem sorted_sequence (p : Polynomial ℝ) (d : ℕ)
    (h : (PaperSortedRoots p).length = d) :
    ∃ a : Fin d → ℝ, PaperSortedRoots p = List.ofFn a ∧ Monotone a := by
  subst d
  refine ⟨(PaperSortedRoots p).get, (List.ofFn_get _).symm, ?_⟩
  exact List.sortedLE_iff_monotone_get.mp (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _))

theorem from_sequence (p : Polynomial ℝ) {d : ℕ} (a : Fin d → ℝ)
    (hr : PaperRealRooted p) (h : PaperSortedRoots p = List.ofFn a)
    (ha : Monotone a) (hc : 0 < p.leadingCoeff) : factored (cp p) a := by
  have he : formPoly a p.leadingCoeff = p := by
    unfold formPoly
    rw [← h, PaperSortedRoots, Multiset.sort_eq]
    exact C_leadingCoeff_mul_prod_multiset_X_sub_C hr.2
  refine ⟨ha, p.leadingCoeff,hc,fun z => ?_⟩
  exact (congrArg (fun q => cp q z) he.symm).trans (eval_form a _ z)

theorem interlace_to_fin (f g : Polynomial ℝ) {n : ℕ} {b : Fin n → ℝ}
    {a : Fin (n+1) → ℝ} (hf : PaperSortedRoots f = List.ofFn a)
    (hg : PaperSortedRoots g = List.ofFn b) (h : PaperInterlaces g f) (j : Fin n) :
    a j.castSucc ≤ b j ∧ b j ≤ a j.succ := by
  have r := h.2.2.2 j.val (b j) (by rw [hg]; simp [j.isLt])
  obtain ⟨u,v,hu,hv,h1,h2⟩ := r
  rw [hf,List.getElem?_eq_getElem (by simp),List.getElem_ofFn,Option.some.injEq] at hu
  rw [hf,List.getElem?_eq_getElem (by simp),List.getElem_ofFn,Option.some.injEq] at hv
  subst u
  subst v
  exact ⟨h1,h2⟩

theorem interlace_of_fin (f g : Polynomial ℝ) {n : ℕ} {b : Fin n → ℝ}
    {a : Fin (n+1) → ℝ} (hf : PaperSortedRoots f = List.ofFn a)
    (hg : PaperSortedRoots g = List.ofFn b) (rf : PaperRealRooted f)
    (rg : PaperRealRooted g) (hb : ∀ j, a (Fin.castSucc j) ≤ b j ∧ b j ≤ a (Fin.succ j)) :
    PaperInterlaces g f := by
  refine ⟨rg,rf,by simp [hf,hg],?_⟩
  intro j x hx
  have hj : j < n := by
    have hl := (List.getElem?_eq_some_iff.mp hx).choose
    simpa [hg] using hl
  rw [hg, List.getElem?_eq_getElem (by simp [hj]),List.getElem_ofFn,Option.some.injEq] at hx
  subst x
  let i := (⟨j,hj⟩ : Fin n)
  refine ⟨a i.castSucc,a i.succ,?_,?_,hb i⟩
  · rw [hf, List.getElem?_eq_getElem (by simp; omega),List.getElem_ofFn]
    rfl
  · rw [hf, List.getElem?_eq_getElem (by simp; omega),List.getElem_ofFn]
    rfl

theorem combine_evals {k : ℕ} (f : Fin k → Polynomial ℝ) :
    (fun z => ∑ i, cp (f i) z) = cp (∑ i, f i) := by
  funext z
  simp only [cp, Polynomial.eval₂_finsetSum]

theorem pickPoly {n : ℕ} {f : CR} {a : Fin n → ℝ} (h : factored f a) :
    ∃ p : Polynomial ℝ, cp p = f ∧ PaperRealRooted p ∧ p.natDegree = n ∧
      0 < p.leadingCoeff ∧ PaperSortedRoots p = List.ofFn a := by
  obtain ⟨ha,k,hk,hf⟩ := h
  exact ⟨formPoly a k, funext (fun z => (eval_form a k z).trans (hf z).symm),
    form_real a hk, form_deg a hk, form_lead a hk, form_sorted ha hk⟩

theorem solution : Audit.A2678.claim_10 ↔ Audit.A2678s10.claim_1 := by
  constructor
  · rintro h k hk f _ hr hc ⟨g,hg⟩
    let n := (PaperSortedRoots g).length
    obtain ⟨b,he,hb⟩ := sorted_sequence g n rfl
    choose a ha hma using fun i => sorted_sequence (f i) (n+1) (hg i).2.2.1
    have rep (i : Fin k) : factored (cp (f i)) (a i) :=
      from_sequence _ _ (hr i) (ha i) (hma i) (hc i)
    obtain ⟨i,x,y,hx,hy,hxy⟩ := h n k (fun i => cp (f i)) hk
      (fun i => ⟨a i,rep i⟩)
      ⟨b,hb, fun i => ⟨a i,rep i,interlace_to_fin _ _ (ha i) he (hg i)⟩⟩
    rw [combine_evals] at hy
    exact ⟨i,x,y,(maxroot_iff _ _).mp hx,(maxroot_iff _ _).mp hy,hxy⟩
  · rintro h n k f hk _ ⟨b,hb,hall⟩
    choose a ha hi using hall
    choose p hp hr hd hlead hs using fun i => pickPoly (ha i)
    have commonPoly : ∃ g, ∀ i, PaperInterlaces g (p i) := by
      refine ⟨formPoly b 1,fun i => ?_⟩
      exact interlace_of_fin _ _ (hs i) (form_sorted hb one_pos) (hr i) (form_real b one_pos) (hi i)
    obtain ⟨i,x,y,hx,hy,hxy⟩ := h k hk p ⟨n+1,hd⟩ hr hlead commonPoly
    have hr1 := (maxroot_iff _ _).mpr hx
    have hr2 := (maxroot_iff _ _).mpr hy
    rw [hp] at hr1
    rw [← combine_evals] at hr2
    simp only [hp] at hr2
    exact ⟨i,x,y,hr1,hr2,hxy⟩

end Sub.S10041
