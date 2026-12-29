import Mathlib
import Audit.A3636
import Audit.A3636s34

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s34

open Audit.A3636 Audit.A3636s34 Finset Matrix
variable {V E : Type} [Fintype V] [Fintype E]

-- For an incidence matrix all its entries are 0 or units. The absolute
-- overlap of two distinct rows detects whether there is a common column.
private theorem val_abs {x : ℝ} (h : sgEntry x) :
    |x| = (if x ≠ 0 then 1 else 0) := by
  rcases h with h|(h|h) <;> simp [h]

private theorem val_sq {x : ℝ} (h : sgEntry x) : |x| * |x| = |x| := by
  rcases h with h|(h|h) <;> norm_num [h]

private theorem deg_formula {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) (i : V) :
    sgDeg A i = ∑ e, |H i e| := by
  classical
  have h₁ : ∀ j, (∑ e, |H i e| * |H j e|) =
      |A i j| + if i = j then ∑ e, |H i e| else 0 := by
    intro j
    by_cases he : i = j
    · subst j
      simp only [h.1.1 i,abs_zero,zero_add,if_true]
      exact sum_congr rfl (fun e _ => val_sq (h.2.1 i e))
    · simpa only [if_neg he,add_zero] using (h.2.2.2 i j he).1
  have hs := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ => h₁ j)
  rw [sum_comm, sum_add_distrib] at hs
  simp only [← Finset.mul_sum, h.2.2.1, ← Finset.sum_mul, sum_ite_eq, mem_univ, if_true] at hs
  unfold sgDeg
  linarith


private theorem unit18 {x : ℝ} (h : sgEntry x) : x*x = |x| := by
  rcases h with h|(h|h) <;> norm_num [h]

variable [DecidableEq V] [DecidableEq E]

private theorem gram18 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    H * Hᵀ = sgL A := by
  classical
  ext i j
  rw [Matrix.mul_apply,sgL,Matrix.sub_apply,sgD,diagonal_apply]
  simp only [transpose_apply]
  by_cases e : i = j
  · subst j
    simp only [unit18 (h.2.1 i _),h.1.1,deg_formula h,sub_zero,if_true]
  · rw [if_neg e,zero_sub]
    let t := (h.2.2.2 i j e)
    have he (k : E) : H i k * H j k = |H i k| * |H j k| * (-A i j) := by
      by_cases a : H i k = 0
      · simp [a]
      by_cases b : H j k = 0
      · simp [b]
      rw [t.2 k a b,val_abs (h.2.1 i k),val_abs (h.2.1 j k),if_pos a,if_pos b,one_mul,one_mul]
    simp only [he,← Finset.sum_mul,t.1]
    rcases h.1.2.2 i j with u|(u|u) <;> norm_num [u]

private theorem col18 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) (e : E) :
    (Hᵀ * H) e e = 2 := by
  simp only [Matrix.mul_apply,transpose_apply,unit18 (h.2.1 _ _),h.2.2.1 e]

private theorem line18 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    sgLine H = (2:ℝ) • (1 : Matrix E E ℝ) - Hᵀ * H := by
  ext e f
  by_cases he : e = f
  · subst f
    simp [sgLine,col18 h]
  · simp [sgLine,he,Matrix.mul_apply,one_apply]

private theorem trace18 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    trace (sgL A) = (Fintype.card E : ℝ) * 2 := by
  rw [← gram18 h,trace_mul_comm]
  simp [Matrix.trace,Matrix.diag_apply,col18 h]

private theorem roots18 (M : SgM V) (h : M.IsHermitian) :
    sgSpec ((2:ℝ) • (1 : SgM V) - M) = (sgSpec M).map (fun x => 2-x) := by
  let U : SgM V := h.eigenvectorUnitary
  have u : U * star U = 1 := h.eigenvectorUnitary.property.2
  have v : star U * U = 1 := h.eigenvectorUnitary.property.1
  let D := diagonal (RCLike.ofReal ∘ h.eigenvalues : V → ℝ)
  have hm : M = U * D * star U := h.spectral_theorem
  have hs : (2:ℝ) • (1 : SgM V) - M = U * ((2:ℝ) • (1 : SgM V) - D) * star U := by
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,u,← hm]
  rw [sgSpec,sgSpec,hs,charpoly_mul_comm _ (star U),← Matrix.mul_assoc,v,Matrix.one_mul,
    h.roots_charpoly_eq_eigenvalues,Multiset.map_map,Matrix.smul_one_eq_diagonal]
  unfold D
  rw [diagonal_sub,charpoly_diagonal,Polynomial.roots_prod]
  · simp [Function.comp_def,-map_sub]
  · simp [-map_sub,prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

private theorem card18 (M : SgM V) (h : M.IsHermitian) :
    (sgSpec M).card = Fintype.card V := by
  simp [sgSpec,h.roots_charpoly_eq_eigenvalues]

private theorem lap18 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    (sgL A).IsHermitian := by
  rw [← gram18 h]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self H

private theorem tgram18 (H : Matrix V E ℝ) : (Hᵀ * H).IsHermitian := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self H

private theorem compare18 {W F : Type} [Fintype W] [DecidableEq W] [Fintype F]
    [DecidableEq F] {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H)
    {B : SgM W} {K : Matrix W F ℝ} (k : sgInc B K) (e : V ≃ W)
    (eq : sgL B = Matrix.reindex e e (sgL A)) :
    Fintype.card E = Fintype.card F ∧ sgSpec (sgLine H) = sgSpec (sgLine K) := by
  have tr : trace (sgL A) = trace (sgL B) := by
    rw [eq,Matrix.trace,Matrix.trace,← e.sum_comp]
    simp
  rw [trace18 h,trace18 k] at tr
  have cnt : Fintype.card E = Fintype.card F := by
    exact_mod_cast (mul_right_cancel₀ (by norm_num : (2:ℝ) ≠ 0) tr)
  have ha := charpoly_mul_comm' H Hᵀ
  have hb := charpoly_mul_comm' K Kᵀ
  rw [gram18 h,cnt,Fintype.card_congr e] at ha
  rw [gram18 k,eq,Matrix.charpoly_reindex] at hb
  have hc : (Hᵀ * H).charpoly = (Kᵀ * K).charpoly :=
    mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) (ha.symm.trans hb)
  refine ⟨cnt,?_⟩
  rw [line18 h,line18 k,roots18 _ (tgram18 H),roots18 _ (tgram18 K),sgSpec,sgSpec,hc]

private def comp18 (A : SgM V) (x : V) : Set V :=
  {y | Relation.ReflTransGen (fun i j => A i j ≠ 0) x y}

private theorem refl18 {A : SgM V} {x : V} : x ∈ comp18 A x :=
  Relation.ReflTransGen.refl

private theorem ceq18 {A : SgM V} (g : sgGraph A) {x y : V} (hy : y ∈ comp18 A x) :
    comp18 A y = comp18 A x := by
  let R := fun i j => A i j ≠ 0
  change Relation.ReflTransGen R x y at hy
  have rev : Relation.ReflTransGen R y x := by
    induction hy with
    | refl => exact .refl
    | @tail b c _ e ih =>
      exact Relation.ReflTransGen.head (show A c b ≠ 0 by rw [g.2.1]; exact e) ih
  exact Set.Subset.antisymm (fun _ h => hy.trans h) (fun _ h => rev.trans h)


variable {n : ℕ} {W : Type}
private theorem even34 (A : SgM W) (g : sgGraph A) (h : sgBip A)
    (n : ℕ) (v : ℕ → W) (hc : v n = v 0)
    (step : ∀ i, i < n → A (v i) (v (i+1)) ≠ 0) : Even n := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hn : 3 ≤ n
    case neg =>
      have h1 : n ≠ 1 := by
        rintro rfl
        exact step 0 (by decide) (by simpa only [zero_add,hc] using g.1 (v 0))
      rw [Nat.even_iff];omega
    by_cases inj : Function.Injective (fun i : Fin n => v i.val)
    · exact h n v ⟨hn,hc,fun i hi j hj he => congrArg Fin.val (@inj ⟨i,hi⟩ ⟨j,hj⟩ he),step⟩
    have rep : ∃ i j : ℕ, i < j ∧ j < n ∧ v i = v j := by
      unfold Function.Injective at inj
      push Not at inj
      obtain ⟨x,y,he,hne⟩ := inj
      rcases lt_or_gt_of_ne hne with t|t
      · exact ⟨x.val,y.val,t,y.isLt,he⟩
      · exact ⟨y.val,x.val,t,x.isLt,he.symm⟩
    obtain ⟨i,j,hij,hj,hv⟩ := rep
    let u : ℕ → W := fun k => if k < i then v k else v (j + (k-i))
    have pre : ∀ k, k ≤ i → u k = v k := by
      intro k hk
      rcases hk.eq_or_lt with rfl|t
      · simp [u,hv]
      · simp [u,t]
    have post : ∀ k, u (i+k) = v (j+k) := by
      intro k
      simp [u]
    have middle : Even (j-i) := by
      apply ih (j-i) (by omega) (fun k => v (i+k))
      · simpa [Nat.add_sub_of_le hij.le] using hv.symm
      · intro k hk
        exact step (i+k) (by omega)
    have rest : Even (i+(n-j)) := by
      apply ih (i+(n-j)) (by omega) u
      · rw [post,Nat.add_sub_of_le hj.le,pre 0 (by omega),hc]
      · intro k hk
        by_cases t : k < i
        · rw [pre k t.le,pre (k+1) t]
          exact step k (by omega)
        · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt t)
          rw [post,add_assoc,post]
          exact step (j+m) (by omega)
    rw [Nat.even_iff] at middle rest ⊢
    omega

private theorem color34 (A : SgM W) (g : sgGraph A) :
    sgBip A ↔ ∃ c : W → Bool, ∀ x y, A x y ≠ 0 → c x ≠ c y := by
  constructor
  · intro h
    let G : SimpleGraph W := ⟨fun i j => A i j ≠ 0,⟨fun i j t => by rwa [g.2.1 j i]⟩,
      ⟨fun i t => t (g.1 i)⟩⟩
    have a : G.IsBipartite := by
      apply SimpleGraph.isBipartite_iff_forall_walk_even_length.mpr
      intro v p
      exact even34 A g h _ p.getVert (by simp) (fun _ hi => p.adj_getVert_succ hi)
    obtain ⟨c⟩ := a
    refine ⟨fun x => decide (c x = 0),?_⟩
    intro x y u
    have inj : Function.Injective (fun i : Fin 2 => decide (i = 0)) := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    exact inj.ne (c.valid u)
  · rintro ⟨c,h⟩ n v ⟨_,hc,_,step⟩
    have alt (i : ℕ) (hi : i ≤ n) : c (v i) = c (v 0) ↔ Even i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have diff := h _ _ (step i hi)
        have sw : c (v (i+1)) = c (v 0) ↔ c (v i) ≠ c (v 0) := by
          revert diff
          generalize c (v i) = a, c (v (i+1)) = b, c (v 0) = d
          cases a <;> cases b <;> cases d <;> decide
        rw [sw,ne_eq,ih (by omega),Nat.even_iff,Nat.even_iff]
        omega
    exact (alt n le_rfl).mp (by rw [hc])

private theorem r34 (G : SimpleGraph (Fin n)) (e : Fin n ≃ V) (A : SgM V)
    (ad : ∀ i j, G.Adj i j ↔ A (e i) (e j) ≠ 0) (i j : Fin n) :
    reach n G i j ↔ e j ∈ comp18 A (e i) := by
  let R := fun x y => A x y ≠ 0
  let J := G.Adj
  constructor
  · intro h
    exact Relation.ReflTransGen.lift (p := R) (r := J) e (fun i j => (ad i j).mp) i j h
  · intro h
    have t := Relation.ReflTransGen.lift (p := J) (r := R) e.symm
      (fun a b h => (ad _ _).mpr (by simpa [R] using h)) _ _ h
    change Relation.ReflTransGen J (e.symm (e i)) (e.symm (e j)) at t
    rwa [e.symm_apply_apply,e.symm_apply_apply] at t


private theorem count34 (G : SimpleGraph (Fin n)) (e : Fin n ≃ V) (A : SgM V) (g : sgGraph A)
    (ad : ∀ i j, G.Adj i j ↔ A (e i) (e j) ≠ 0) :
    sgCB A = cb n G := by
  classical
  let K : Set (Set V) := {s | sgComp A s ∧
    sgBip (A.submatrix (Subtype.val : s → V) Subtype.val)}
  let f := fun i => comp18 A (e i)
  have re := r34 G e A ad
  have back (i j : Fin n) : reach n G j i ↔ e j ∈ f i := by
    rw [re]
    constructor
    · intro h
      unfold f
      rw [ceq18 g h]
      exact refl18
    · intro h
      rw [ceq18 g h]
      exact refl18
  have rel (i : Fin n) : compBipartite n G i ↔
      sgBip (A.submatrix (Subtype.val : f i → V) Subtype.val) := by
    let D := {j // reach n G i j}
    let φ : D ≃ ↥(f i) := Equiv.subtypeEquiv e (re i)
    let B : SgM (f i) := A.submatrix Subtype.val Subtype.val
    have bg : sgGraph B := ⟨fun _ => g.1 _,fun _ _ => g.2.1 _ _,fun _ _ => g.2.2 _ _⟩
    have q (u v : D) : G.Adj u.val v.val ↔ B (φ u) (φ v) ≠ 0 := ad _ _
    rw [color34 _ bg]
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨fun x => c (φ.symm x),?_⟩
      intro x y hxy
      exact hc _ _ ((q _ _).mpr (by simpa using hxy))
    · rintro ⟨c,hc⟩
      exact ⟨fun x => c (φ x),fun x y h => hc _ _ ((q _ _).mp h)⟩
  let F : bipartiteComponentReps n G → ↥K :=
    fun i => ⟨f i,⟨e i,rfl⟩,(rel i).mp i.property.2⟩
  have bij : Function.Bijective F := by
    constructor
    · intro i j h
      have t : f i = f j := congrArg Subtype.val h
      apply Subtype.ext
      rcases lt_trichotomy i.val j.val with a|a|a
      · exact (j.property.1 _ a ((back _ _).mpr (by rw [← t];exact refl18))).elim
      · exact a
      · exact (i.property.1 _ a ((back _ _).mpr (by rw [t];exact refl18))).elim
    · rintro ⟨C,⟨x,rfl⟩,hx⟩
      let T := univ.filter fun i => e i ∈ comp18 A x
      have hn : T.Nonempty := ⟨e.symm x,mem_filter.mpr ⟨mem_univ _,by
        simp only [Equiv.apply_symm_apply];exact refl18⟩⟩
      let i := T.min' hn
      have hi : e i ∈ comp18 A x := (mem_filter.mp (T.min'_mem hn)).2
      have he : f i = comp18 A x := ceq18 g hi
      have least (j : Fin n) (hj : j < i) (u : reach n G j i) : False := by
        have q : e j ∈ f i := (back _ _).mp u
        rw [he] at q
        exact (not_lt.mpr (T.min'_le _ (mem_filter.mpr ⟨mem_univ _,q⟩))) hj
      have ok : compBipartite n G i := (rel i).mpr (by rw [he];exact hx)
      exact ⟨⟨i,least,ok⟩,Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective F bij)).symm

private theorem adj34 (G : SimpleGraph (Fin n)) (i j : Fin n) :
    G.Adj i j ↔ adjMat n G i j ≠ 0 := by
  classical
  by_cases h : G.Adj i j <;> simp [adjMat,h]

private theorem pos34 (G : SimpleGraph (Fin n)) : sgPositive (adjMat n G) := by
  classical
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i
    simp [adjMat]
  · intro i j
    by_cases h : G.Adj i j
    · simp [adjMat,h,h.symm]
    · simp [adjMat,h,show ¬G.Adj j i from fun u => h u.symm]
  · intro i j
    by_cases h : G.Adj i j <;> simp [sgEntry,sgSign,adjMat,h]
  · intro i j
    by_cases h : G.Adj i j <;> simp [adjMat,h]

private theorem neg34 (A : SgM V) (g : sgGraph A) : sgGraph (-A) := by
  refine ⟨?_,?_,?_⟩
  · simp [g.1]
  · intro i j
    simp [g.2.1 i j]
  · intro i j
    rcases g.2.2 i j with u|u|u <;> simp [sgEntry,sgSign,u]

private theorem inc34 (G : SimpleGraph (Fin n)) :
    sgInc (-adjMat n G) (incidenceNeg n G) := by
  classical
  let f := (edgeEquiv n G).symm
  let l := fun e => (f e).val.1
  let r := fun e => (f e).val.2
  have ne (e) : l e ≠ r e := (f e).property.1.ne
  have a (e) : G.Adj (l e) (r e) := (f e).property.2
  have mem (i e) : incidenceNeg n G i e = if i = l e ∨ i = r e then (1:ℝ) else 0 := rfl
  refine ⟨neg34 _ (pos34 G).1,?_,?_,?_⟩
  · intro i e
    rw [mem];split <;> simp [sgEntry,sgSign]
  · intro e
    have p (i : Fin n) : |incidenceNeg n G i e| =
        (if i = l e then (1:ℝ) else 0) + (if i = r e then 1 else 0) := by
      have hn := ne e
      rw [mem]
      split_ifs <;> first | norm_num;done | grind
    simp_rw [p]
    rw [Finset.sum_add_distrib]
    norm_num
  · intro i j hij
    let joins := fun e => (l e = i ∧ r e = j) ∨ (l e = j ∧ r e = i)
    have has (e) (h : joins e) : G.Adj i j := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact a e
      · exact (a e).symm
    constructor
    · have term (e) : |incidenceNeg n G i e| * |incidenceNeg n G j e| =
          if joins e then (1:ℝ) else 0 := by
        rw [mem,mem]
        unfold joins
        split_ifs <;> first | norm_num;done | grind
      simp_rw [term]
      by_cases h : G.Adj i j
      · have ex : ∃ e, joins e := by
          rcases lt_or_gt_of_ne hij with t|t
          · refine ⟨f.symm ⟨(i,j),t,h⟩, Or.inl ?_⟩
            simp [l,r]
          · refine ⟨f.symm ⟨(j,i),t,h.symm⟩, Or.inr ?_⟩
            simp [l,r]
        obtain ⟨e,he⟩ := ex
        rw [sum_eq_single_of_mem e (mem_univ e)]
        · simp [he,adjMat,h]
        · intro d _ hd
          apply if_neg
          intro hp
          apply hd
          apply f.injective
          have t : l d < r d := (f d).property.1
          have u : l e < r e := (f e).property.1
          apply Subtype.ext
          apply Prod.ext
          · change l d = l e
            unfold joins at he hp
            grind
          · change r d = r e
            unfold joins at he hp
            grind
      · have no (e) : ¬ joins e := mt (has e) h
        simp [no,adjMat,h]
    · intro e hi hj
      rw [mem] at hi hj
      rw [mem,mem]
      split_ifs with t u
      · have p : joins e := by unfold joins;grind
        simp [adjMat,has _ p]
      all_goals grind

private theorem lap34 (G : SimpleGraph (Fin n)) : signlessLap n G = sgL (-adjMat n G) := by
  have pos := (pos34 G).2
  have d (i : Fin n) : sgDeg (-adjMat n G) i = degree n G i := by
    simp [degree,sgDeg,abs_of_nonneg,pos]
  ext i j
  simp [signlessLap,degreeMat,sgL,sgD,diagonal_apply,d]

private theorem eqL34 (G : SimpleGraph (Fin n)) (e : Fin n ≃ V) (A : SgM V)
    (eq : ∀ i j, adjMat n G i j = A (e i) (e j)) :
    sgL (-A) = Matrix.reindex e e (sgL (-adjMat n G)) := by
  ext x y
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  have deg : sgDeg (-A) (e i) = sgDeg (-adjMat n G) i := by
    rw [sgDeg,← e.sum_comp]
    simp [sgDeg,eq]
  simp [sgL,sgD,diagonal_apply,deg,eq]

private theorem negSpec34 (M : SgM V) (h : M.IsHermitian) :
    sgSpec (-M) = (sgSpec M).map (fun x => -x) := by
  let U : SgM V := h.eigenvectorUnitary
  have v : star U * U = 1 := h.eigenvectorUnitary.property.1
  let D := diagonal (RCLike.ofReal ∘ h.eigenvalues : V → ℝ)
  have hm : M = U * D * star U := h.spectral_theorem
  have hs : -M = U * (-D) * star U := by rw [Matrix.mul_neg,Matrix.neg_mul,← hm]
  rw [sgSpec,sgSpec,hs,charpoly_mul_comm _ (star U),← Matrix.mul_assoc,v,Matrix.one_mul,
    h.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  unfold D
  rw [Matrix.diagonal_neg,charpoly_diagonal,Polynomial.roots_prod]
  · simp [Function.comp_def,-map_neg]
  · simp [-map_neg,prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

private theorem absGram34 (A : SgM V) (g : sgPositive A)
    (H : Matrix V E ℝ) (h : sgInc (-A) H) :
    sgSpec (sgUL H) = (sgSpec (sgLine H)).map (fun x => -x) := by
  let K : Matrix V E ℝ := Matrix.of fun i e => |H i e|
  have k : sgInc (-A) K := by
    refine ⟨h.1,?_,?_,?_⟩
    · intro i e
      rcases h.2.1 i e with u|u|u <;> norm_num [sgEntry,sgSign,K,u]
    · intro e
      simpa [K] using h.2.2.1 e
    · intro i j hij
      refine ⟨by simpa [K] using (h.2.2.2 i j hij).1,?_⟩
      intro e a b
      have p := (h.2.2.2 i j hij).2 e (by simpa [K] using a) (by simpa [K] using b)
      simp only [K,Matrix.of_apply,← abs_mul,p,Matrix.neg_apply,neg_neg,abs_of_nonneg (g.2 i j)]
  have eq : sgUL H = -sgLine K := by
    ext i j
    by_cases e : i = j <;> simp [sgUL,sgLine,K,e]
  have herm : (sgLine K).IsHermitian := by
    rw [line18 k,Matrix.smul_one_eq_diagonal]
    exact (isHermitian_diagonal_iff.mpr fun _ => by rfl).sub (tgram18 _)
  have t := compare18 k h (Equiv.refl _) (by ext;simp)
  rw [eq,negSpec34 _ herm,t.2]

private theorem link34 (G : SimpleGraph (Fin n)) (e : Fin n ≃ V) (A : SgM V)
    (g : sgPositive A) (H : Matrix V E ℝ) (h : sgInc (-A) H)
    (eq : ∀ i j, adjMat n G i j = A (e i) (e j)) :
    cb n G = sgCB A ∧ edgeCount n G = Fintype.card E ∧
    eigSpectrum (signlessLap n G) = sgSpec (sgL (-A)) ∧
    eigSpectrum (lineNegAdj n G) = sgSpec (sgLine H) ∧
    eigSpectrum (linePosAdj n G) = sgSpec (sgUL H) ∧
    matrixEnergy (lineNegAdj n G) = sgEnergy (sgLine H) ∧
    matrixEnergy (linePosAdj n G) = sgEnergy (sgUL H) := by
  have ad (i j) : G.Adj i j ↔ A (e i) (e j) ≠ 0 := by rw [adj34,eq]
  have cnt := count34 G e A g.1 ad
  have lap := eqL34 G e A eq
  obtain ⟨ne,sp⟩ := compare18 (inc34 G) h e lap
  rw [Fintype.card_fin] at ne
  have m : lineNegAdj n G = sgLine (incidenceNeg n G) := (line18 (inc34 G)).symm
  have p : linePosAdj n G = -sgLine (incidenceNeg n G) := by
    rw [← m,lineNegAdj,linePosAdj,neg_sub]
  have a : eigSpectrum (lineNegAdj n G) = sgSpec (sgLine H) := m.symm ▸ sp
  have b : eigSpectrum (linePosAdj n G) = sgSpec (sgUL H) := by
    have hsym : (sgLine (incidenceNeg n G)).IsHermitian := by
      rw [line18 (inc34 G),Matrix.smul_one_eq_diagonal]
      exact (isHermitian_diagonal_iff.mpr fun _ => by rfl).sub (tgram18 _)
    rw [p,absGram34 A g H h,← sp]
    exact negSpec34 _ hsym
  refine ⟨cnt.symm,ne,?_,a,b,?_,?_⟩
  · rw [lap34,lap,sgSpec,Matrix.charpoly_reindex]
    rfl
  · rw [matrixEnergy,a];rfl
  · rw [matrixEnergy,b];rfl

private theorem forward34 (T : Audit.A3636.claim_34) : Audit.A3636s34.claim_1 := by
  intro n G mu hp hr
  obtain ⟨bc,ec,lap,ng,pg,ne,pe⟩ := link34 G (Equiv.refl _) _ (pos34 G) _ (inc34 G) (fun _ _ => rfl)
  let p := univ.val.map mu
  have h : sgLData (-adjMat n G) (sgCB (adjMat n G)) p := by
    refine ⟨?_,?_⟩
    · rw [← bc,← lap]
      exact hr
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      exact hp i
  obtain ⟨r,s,z,t⟩ := T _ _ _ _ (pos34 G) (inc34 G) p h
  unfold sgLineRes at r
  simp only [← bc,Fintype.card_fin,p,Multiset.map_map] at r s
  rw [ng,pg,ne,pe]
  refine ⟨?_,r.2.1,?_,?_,s,t⟩
  · exact fun i => r.2.2.1 _ (Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩)
  · rw [Finset.sum_eq_multiset_sum]
    exact r.2.2.2
  · exact fun i => z _ (Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩)

private theorem enumerate34 (p : Multiset ℝ) (k : ℕ) (sz : p.card = k) :
    ∃ f : Fin k → ℝ, univ.val.map f = p := by
  have len : p.toList.length = k := (Multiset.length_toList p).trans sz
  rw [← len]
  exact ⟨p.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

private theorem getG34 (A : SgM V) (g : sgPositive A) (e : Fin n ≃ V) :
    ∃ G : SimpleGraph (Fin n), ∀ i j, adjMat n G i j = A (e i) (e j) := by
  classical
  let G : SimpleGraph (Fin n) := ⟨fun i j => A (e i) (e j) ≠ 0,
    ⟨fun i j h => by rwa [g.1.2.1 (e j) (e i)]⟩,⟨fun i h => h (g.1.1 _)⟩⟩
  refine ⟨G,?_⟩
  intro i j
  by_cases h : G.Adj i j
  · have hn : A (e i) (e j) ≠ 0 := h
    have hp := g.2 (e i) (e j)
    rcases (g.1.2.2 _ _).resolve_left hn with he|he
    · simp [adjMat,h,he]
    · linarith
  · have eq : A (e i) (e j) = 0 := not_not.mp h
    simp [adjMat,h,eq]

private theorem back34 (T : Audit.A3636s34.claim_1) : Audit.A3636.claim_34 := by
  classical
  intro V E _ _ _ _ A H g h p dat
  let e := (Fintype.equivFin V).symm
  obtain ⟨G,eq⟩ := getG34 A g e
  obtain ⟨bc,ec,lap,ng,pg,ne,pe⟩ := link34 G e A g H h eq
  have sz := card18 _ (lap18 h)
  rw [dat.1,Multiset.card_add,Multiset.card_replicate] at sz
  obtain ⟨mu,hm⟩ := enumerate34 p (Fintype.card V - cb _ G) (by omega)
  have pos (i) : 0 < mu i := dat.2 _ (by rw [← hm];exact Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩)
  have hd : eigSpectrum (signlessLap _ G) =
      univ.val.map mu + Multiset.replicate (cb _ G) (0:ℝ) := by
    rw [hm,lap,bc];exact dat.1
  obtain ⟨u,v,w,x,y,z⟩ := T _ G mu pos hd
  have d : extraMult _ G = Fintype.card E + sgCB A - Fintype.card V := by
    unfold extraMult
    rw [ec,bc]
  rw [ng,d] at v
  rw [ne,Finset.sum_eq_multiset_sum,d] at w
  rw [pg,d] at y
  rw [pe,ne] at z
  have bnd := card18 _ (tgram18 H)
  have count : (sgSpec (sgLine H)).card = Fintype.card E := by
    rw [line18 h,roots18 _ (tgram18 H),Multiset.card_map,bnd]
  rw [v,Multiset.card_add,Multiset.card_replicate,Multiset.card_map] at count
  have szp := congrArg Multiset.card hm
  rw [Multiset.card_map] at szp
  refine ⟨⟨by omega,?_,?_,?_⟩,?_,?_,z⟩
  · rw [← hm,Multiset.map_map]
    exact v
  · intro a ha
    rw [← hm] at ha
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact u i
  · rw [← hm,Multiset.map_map]
    exact w
  · rw [← hm,Multiset.map_map]
    exact y
  · intro a ha
    rw [← hm] at ha
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact x i

theorem solution : Audit.A3636.claim_34 ↔ Audit.A3636s34.claim_1 := by
  exact ⟨forward34,back34⟩

end Sub.S3636s34
