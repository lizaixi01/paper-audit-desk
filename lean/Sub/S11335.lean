import Mathlib
import Audit.A3591

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11335

open Audit.A3591 Finset Matrix
open scoped Matrix Classical

lemma cartToRD {V : Type} {A : SgM V} (g : sgGraph A) : rdGraph A :=
  ⟨g.1, g.2.1, fun x y e => (g.2.2 x y).resolve_left e⟩

lemma cartCount {V : Type} [Fintype V] (f : V → ℝ) (a : ℝ) :
    (sgValues f).count a = Fintype.card {i // f i = a} := by
  rw [sgValues, Multiset.count_map, Fintype.card_subtype]
  simp only [eq_comm (a := a)]
  rfl

-- Reindex eigenspaces by their full finite fibers. Repeated eigenvalues
-- are allowed and the input enumerations can be in any order.
lemma cartReindex {V : Type} [Fintype V] {f g : V → ℝ} (hf : sgValues f = sgValues g) :
    ∃ e : V ≃ V, f = g ∘ e := by
  have hc (c : ℝ) : Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
    rw [← cartCount, ← cartCount, hf]
  let p := fun c => Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv p, funext (fun i => (Equiv.ofFiberEquiv_map p i).symm)⟩

lemma cartPSDList {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    {f : V → ℝ} (h : A.PosSemidef) (hf : sgSpec A = sgValues f) :
    rdSpec A f ∧ ∀ i, 0 ≤ f i := by
  let g : V → ℝ := RCLike.ofReal ∘ h.isHermitian.eigenvalues
  have hg : sgValues f = sgValues g := hf.symm.trans h.isHermitian.roots_charpoly_eq_eigenvalues
  obtain ⟨e, he⟩ := cartReindex hg
  constructor
  · let U := h.isHermitian.eigenvectorUnitary
    have hd : A = (U : SgM V) * diagonal g * star (U : SgM V) := by
      simpa only [Unitary.conjStarAlgAut_apply] using h.isHermitian.spectral_theorem
    have hs : rdSimilar (diagonal g) A :=
      ⟨U, star (U : SgM V), U.property.2, U.property.1, hd.symm⟩
    let r := Equiv.refl V
    let M := (1 : SgM V)
    refine hs.sym.trans ⟨M.submatrix e r, M.submatrix r e, ?_, ?_, ?_⟩
    · rw [submatrix_mul_equiv, show M * M = 1 by simp [M], submatrix_one_equiv]
    · rw [submatrix_mul_equiv, show M * M = 1 by simp [M], submatrix_one_equiv]
    · change M.submatrix e r * (diagonal g).submatrix r r * M.submatrix r e = diagonal f
      rw [submatrix_mul_equiv, submatrix_mul_equiv, show M = 1 from rfl, one_mul, mul_one,
        submatrix_diagonal_equiv, he]
  · intro i
    rw [he]
    simpa [g] using h.eigenvalues_nonneg (e i)

lemma cartSpecList {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    {f : V → ℝ} (h : rdSpec A f) : sgSpec A = sgValues f := by
  obtain ⟨U, W, _, hw, he⟩ := h
  have hpoly : A.charpoly = (diagonal f).charpoly := by
    rw [← he, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hw, one_mul]
  rw [sgSpec, hpoly, Matrix.charpoly_diagonal]
  have hr := Polynomial.roots_multiset_prod_X_sub_C (sgValues f)
  rw [sgValues, Multiset.map_map] at hr
  exact hr

lemma cartLaplacianNullity {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    {f : V → ℝ} (g : rdGraph A) (h : rdSpec (rdL A) f) :
    Fintype.card {i // f i = 0} = rdB A := by
  obtain ⟨E, ie, l, r, H, hi⟩ := rdFiniteInc g
  let _ := ie
  have hr := hi.rank g
  have hl := (prove_claim_45 V A g).1 E l r H hi
  have hdiag := le_antisymm (rdSimilar.rle h) (rdSimilar.rle (rdSimilar.sym h))
  rw [Matrix.rank_diagonal] at hdiag
  have hc := Fintype.card_subtype_compl (fun i => f i = 0)
  have hle := Fintype.card_subtype_le (fun i => f i = 0)
  change Fintype.card {i // ¬ f i = 0} = (rdL A).rank at hdiag
  rw [hc] at hdiag
  omega

lemma cartFromRD {V : Type} {A : SgM V} (g : rdGraph A) : sgGraph A := by
  refine ⟨g.diag, g.sym, ?_⟩
  intro x y
  by_cases e : A x y = 0
  · exact Or.inl e
  · exact Or.inr (g.sign _ _ e)

-- The matrix written with one moving coordinate is the same as the
-- Cartesian basis construction using unit masks.
lemma cartMatrix {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {P : ∀ i, SgM (X i)}
    (h : ∀ i, rdGraph (P i)) : sgCP P = rdNE P (rdCart I) := by
  rw [rdNE_sum h, rdCart_mat]
  ext u v
  rw [sgCP, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [rdTM, rdTensor, Matrix.of_apply, ← Finset.mul_prod_erase _ _ (mem_univ i)]
  by_cases e : ∀ j, j ≠ i → u j = v j
  · rw [ite_eq_left e, Finset.prod_eq_one ?_, mul_one]
    · simp [rdUnit]
    · intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp [rdUnit, hji, Matrix.one_apply, e j hji]
  · rw [ite_eq_right e]
    push Not at e
    obtain ⟨j, hji, hj⟩ := e
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, mem_univ j⟩) ?_, mul_zero]
    simp [rdUnit, hji, Matrix.one_apply_ne hj]

lemma cartProductFacts {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    {P : ∀ i, SgM (X i)} {f : ∀ i, X i → ℝ}
    (h : ∀ i, sgGraph (P i)) (hf : ∀ i, sgSpec (sgL (P i)) = sgValues (f i)) :
    sgGraph (sgCP P) ∧ sgAvg (sgCP P) = ∑ i, sgAvg (P i) ∧
    rdB (sgCP P) = ∏ i, rdB (P i) ∧
    rdSpec (rdL (sgCP P)) (fun v => ∑ i, f i (v i)) ∧
    ∀ v : ∀ i, X i, 0 ≤ ∑ i, f i (v i) := by
  have g := fun i => cartToRD (h i)
  have hl := fun i => cartPSDList (prove_claim_44 (X i) (P i) (h i)) (hf i)
  rw [cartMatrix g]
  refine ⟨cartFromRD (rdNE_graph g (rdCart_basis I)), rdCart_avg g,
    prove_claim_14 I X P g, ?_, ?_⟩
  · rw [rdCart_L g]
    exact rdCart_spec (fun i => (hl i).1)
  · exact fun v => Finset.sum_nonneg (fun i _ => (hl i).2 (v i))

lemma cartSizeAvg {V : Type} [Fintype V] [Nonempty V] (A : SgM V) :
    sgSize A = Fintype.card V * sgAvg A / 2 := by
  have hp : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [sgSize, sgAvg, mul_div_cancel₀ _ hp]

lemma cartIncSize {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (h : sgInc A H) : sgSize A = Fintype.card E := by
  have he := Matrix.trace_mul_comm H Hᵀ
  rw [prove_claim_43 V E A H h, sgL, sgD, Matrix.trace_sub, Matrix.trace_diagonal] at he
  have hd : A.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, h.1.1]
  have he' : (Hᵀ * H).trace = ∑ _ : E, (2 : ℝ) := by
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [fun i => (sgAbs (h.2.1 i e)).1, h.2.2.1]
  rw [hd, sub_zero, he', Finset.sum_const, nsmul_eq_mul, card_univ] at he
  rw [sgSize, he]
  ring

-- Cancel the common part of the two lists of extra eigenvalues. This
-- records a deduction on the correct side when the edge count is smaller.
lemma cartLineSpectrum {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} {y : V → ℝ} (h : sgInc A H)
    (hy : rdSpec (rdL A) y) :
    sgSpec (sgLine H) + Multiset.replicate (Fintype.card V - Fintype.card E) 2 =
      sgValues (fun v => 2 - y v) + Multiset.replicate (Fintype.card E - Fintype.card V) 2 ∧
    sgEnergy (sgLine H) = (∑ v, |y v - 2|) + 2 * ((Fintype.card E : ℝ) - Fintype.card V) := by
  have hs : sgSpec (sgL A) = sgValues y := cartSpecList hy
  have he : Multiset.replicate (Fintype.card E) 2 + sgValues (fun v => 2 - y v) =
      Multiset.replicate (Fintype.card V) 2 + sgSpec (sgLine H) := by
    have eq := congrArg (Multiset.map (fun x : ℝ => 2 - x)) (sgGram A H h)
    rw [Multiset.map_add, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
      sub_zero, hs, ← sgRef _ (sgHt H) 2, ← sgLineId A H h] at eq
    simpa only [sgValues, Multiset.map_map, Function.comp_def] using eq
  constructor
  · apply add_right_cancel (b := Multiset.replicate (min (Fintype.card V) (Fintype.card E)) 2)
    rw [add_assoc, add_assoc, ← Multiset.replicate_add, ← Multiset.replicate_add,
      show Fintype.card V - Fintype.card E + min (Fintype.card V) (Fintype.card E) =
        Fintype.card V by omega,
      show Fintype.card E - Fintype.card V + min (Fintype.card V) (Fintype.card E) =
        Fintype.card E by omega, add_comm, ← he, add_comm]
  · have hm : (Fintype.card E : ℝ) * 2 + (∑ v, |y v - 2|) =
        (Fintype.card V : ℝ) * 2 + sgEnergy (sgLine H) := by
      have eq := congrArg (fun s : Multiset ℝ => (s.map fun x => |x|).sum) he
      simpa [sgEnergy, sgValues, Function.comp_def, abs_sub_comm (2 : ℝ),
        Multiset.sum_replicate, nsmul_eq_mul] using eq
    linarith

/- Record the ordered vertices of an inductive walk. The edge product
   along this sequence is exactly the sign carried by the walk. -/
lemma cartWalkTrace {V : Type} {A : SgM V} {x y : V} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) :
    ∃ v : ℕ → V, v 0 = x ∧ v n = y ∧
      (∀ i < n, A (v i) (v (i+1)) ≠ 0) ∧ sgProd A n v = t := by
  induction w with
  | stop x => exact ⟨fun _ => x, rfl, rfl, by simp, by simp [sgProd]⟩
  | @step x y z m k t e w ih =>
    obtain ⟨v,hx,hy,he,hp⟩ := ih
    let u : ℕ → V := fun
      | 0 => x
      | i+1 => v i
    refine ⟨u, rfl, hy, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact (show A x (v 0) ≠ 0 by rwa [hx])
      | succ i => exact he i (by omega)
    · rw [sgProd, Finset.prod_range_succ']
      change sgProd A m v * A x (v 0) = A x y * t
      rw [hp, hx, mul_comm]

/- Any contiguous interval of the sequence is a walk. Retaining the
   product up to each endpoint avoids divisions when splicing intervals. -/
lemma cartWalkSegment {V : Type} {A : SgM V} {v : ℕ → V} {n : ℕ}
    (he : ∀ i < n, A (v i) (v (i+1)) ≠ 0)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    ∃ k t, rdWalk A (v i) (v j) (j-i) k t ∧ sgProd A j v = sgProd A i v * t := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨0, 1, by simpa using (rdWalk.stop (A := A) (v i)), by simp⟩
  | succ j hij ih =>
    obtain ⟨k,t,w,ht⟩ := ih (by omega)
    have w' := w.append (rdOne (he j hj))
    rw [show 1+(j-i) = j+1-i by omega] at w'
    refine ⟨_, _, w', ?_⟩
    rw [show sgProd A (j+1) v = sgProd A j v * A (v j) (v (j+1)) by
      rw [sgProd, sgProd, Finset.prod_range_succ], ht, mul_assoc]

/- Simple-cycle balance implies closed-walk balance. A repeated vertex
   splits the walk into shorter closed walks, a two-step reversal has
   positive sign, and a one-step closed walk contradicts the zero diagonal. -/
lemma cartWalkBalanced {V : Type} {A : SgM V} (g : rdGraph A) (b : sgBalanced A) :
    rdBal A := by
  intro x n k t w
  induction n using Nat.strong_induction_on generalizing x k t with
  | ind n ih =>
    obtain ⟨v,hx,hy,he,hp⟩ := cartWalkTrace w
    have endpt : v n = v 0 := hy.trans hx.symm
    rw [← hp]
    by_cases simple : Set.InjOn v (Set.Iio n)
    · by_cases hn : 3 ≤ n
      · exact b n v ⟨hn,endpt,simple,he⟩
      interval_cases n
      · simp [sgProd]
      · have e := he 0 (by decide)
        rw [endpt, g.diag] at e
        contradiction
      · have e := he 0 (by decide)
        simpa [sgProd, Finset.prod_range_succ, endpt, g.sym (v 1) (v 0)] using
          (g.sign _ _ e).sq
    have rep : ∃ i j, i < j ∧ j < n ∧ v i = v j := by
      simp only [Set.InjOn, Set.mem_Iio] at simple
      push Not at simple
      obtain ⟨i,hi,j,hj,eq,ne⟩ := simple
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact ⟨i,j,lt,hj,eq⟩
      · exact ⟨j,i,gt,hi,eq.symm⟩
    obtain ⟨i,j,lt,hj,eq⟩ := rep
    obtain ⟨_,u,p,hu⟩ := cartWalkSegment he (Nat.zero_le i) (by omega)
    obtain ⟨_,a,m,ha⟩ := cartWalkSegment he lt.le hj.le
    obtain ⟨_,c,s,hc⟩ := cartWalkSegment he hj.le le_rfl
    rw [← eq] at m
    rw [← eq, endpt] at s
    have hm : a = 1 := ih _ (by omega) _ _ _ m
    have hs : u*c = 1 := ih _ (by omega) _ _ _ (p.append s)
    rw [hc,ha,hu,hm,show sgProd A 0 v = 1 by simp [sgProd],one_mul,mul_one,hs]

lemma cartWalkSimple {V : Type} {A : SgM V} (b : rdBal A) : sgBalanced A := by
  intro n v hv
  obtain ⟨k,t,w,ht⟩ := cartWalkSegment hv.2.2.2 (Nat.zero_le n) le_rfl
  rw [hv.2.1] at w
  rw [ht, b _ _ _ _ w]
  simp [sgProd]

/- The two reachability predicates define the same subset of vertices. -/
lemma cartWalkComponent {V : Type} (A : SgM V) (x : V) :
    {y | Relation.ReflTransGen (fun i j => A i j ≠ 0) x y} = rdComp A x := by
  ext y
  constructor
  · intro h
    change Relation.ReflTransGen (fun i j => A i j ≠ 0) x y at h
    induction h with
    | refl => exact rdRefl A x
    | tail _ e ih =>
      obtain ⟨_,_,_,p⟩ := ih
      exact ⟨_,_,_,p.append (rdOne e)⟩
  · rintro ⟨n,k,t,w⟩
    change Relation.ReflTransGen (fun i j => A i j ≠ 0) x y
    induction w with
    | stop => exact .refl
    | step e _ ih => exact .head e ih

lemma cartWalkRestrict {V : Type} {A : SgM V} {x y z : V} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) (hx : x ∈ rdComp A z) :
    ∃ hy : y ∈ rdComp A z,
      rdWalk (A.submatrix (Subtype.val : rdComp A z → V) Subtype.val)
        ⟨x,hx⟩ ⟨y,hy⟩ n k t := by
  induction w with
  | stop => exact ⟨hx,rdWalk.stop _⟩
  | @step x y u m k t e w ih =>
    have hy : y ∈ rdComp A z := by
      obtain ⟨_,_,_,p⟩ := hx
      exact ⟨_,_,_,p.append (rdOne e)⟩
    obtain ⟨hu,r⟩ := ih hy
    refine ⟨hu, ?_⟩
    exact rdWalk.step (x := ⟨x,hx⟩) e r

lemma cartWalkAdvance {V : Type} [Fintype V] {A : SgM V} {x y : V} (g : rdGraph A)
    (p : rdLocal A x) (h : y ∈ rdComp A x) : rdLocal A y := by
  classical
  obtain ⟨n,k,t,w⟩ := h
  induction w with
  | stop => exact p
  | step e _ ih => exact ih (p.advance g e)

lemma cartWalkLocal {V : Type} [Fintype V] {A : SgM V} (g : rdGraph A) (x : V) :
    sgBalanced (A.submatrix (Subtype.val : rdComp A x → V) Subtype.val) ↔ rdLocal A x := by
  classical
  constructor
  · intro b n k t w
    have subg : rdGraph (A.submatrix (Subtype.val : rdComp A x → V) Subtype.val) :=
      ⟨fun i => g.diag i.val, fun i j => g.sym i.val j.val, fun i j => g.sign i.val j.val⟩
    obtain ⟨_,r⟩ := cartWalkRestrict w (rdRefl A x)
    exact cartWalkBalanced subg b _ _ _ _ r
  · intro b
    apply cartWalkSimple
    intro y n k t w
    exact cartWalkAdvance g b y.property _ _ _ (w.embed Subtype.val A (fun _ _ _ => rfl))

lemma cartBalancedCount {V : Type} [Fintype V] {A : SgM V} (g : sgGraph A) :
    sgB A = rdB A := by
  have eq : {s : Set V | sgComp A s ∧ sgBalanced (A.submatrix (Subtype.val : s → V) Subtype.val)}
      = rdSets A (rdLocal A) := by
    ext s
    constructor
    · rintro ⟨⟨x,hx⟩,b⟩
      rw [cartWalkComponent] at hx
      subst s
      exact ⟨x,(cartWalkLocal (cartToRD g) x).mp b,rfl⟩
    · rintro ⟨x,p,rfl⟩
      exact ⟨⟨x,(cartWalkComponent A x).symm⟩,(cartWalkLocal (cartToRD g) x).mpr p⟩
  exact congrArg (fun S : Set (Set V) => Nat.card S) eq

-- [REPAIR] Theorem 3.11 uses nonempty factors in a nonempty family, as
-- required by the printed average degrees and by the indexed product.
-- The tuple list has n entries, including b copies of 2. The convention
-- on page 17 deducts n - m of those copies when m < n. The multiset
-- identity expresses this by adding them to the line spectrum instead.
-- The energy correction always uses the signed real difference m - n.
theorem prove_claim_20 : Audit.A3591.claim_20 := by
  intro I _ _ _ X _ _ _ P f h hf G n y
  obtain ⟨hG, havg, hb, hy, hpos⟩ := cartProductFacts h hf
  have hbal : sgB G = ∏ i, sgB (P i) := by
    rw [cartBalancedCount hG, hb]
    exact Finset.prod_congr rfl (fun i _ => (cartBalancedCount (h i)).symm)
  refine ⟨Fintype.card_pi, havg, cartSizeAvg G, hbal, ?_, ?_, ?_⟩
  · have hz : (fun i => 2 - y i = 2) = (fun i => y i = 0) := by
      funext i
      exact propext (by constructor <;> intro he <;> linarith)
    rw [cartCount, ← Nat.card_eq_fintype_card, hz, Nat.card_eq_fintype_card, cartBalancedCount hG]
    exact cartLaplacianNullity (cartToRD hG) hy
  · intro v hv
    have hle : 0 ≤ y v := hpos v
    exact lt_of_le_of_ne (sub_le_self _ hle) hv
  · intro E _ _ H hH m
    refine ⟨?_, cartLineSpectrum hH hy⟩
    have he : (m : ℝ) = n * sgAvg G / 2 := (cartIncSize hH).symm.trans (cartSizeAvg G)
    rw [he]
    ring

end Sub.S11335
