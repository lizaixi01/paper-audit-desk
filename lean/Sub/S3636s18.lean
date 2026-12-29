import Mathlib
import Audit.A3636
import Audit.A3636s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s18

open Audit.A3636 Audit.A3636s18 Finset Matrix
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

variable {W : Type}
private def chain1 (A : Matrix W W ℝ) (v : ℕ → W) (n : ℕ) : Prop :=
  ∀ i, i < n → A (v i) (v (i+1)) ≠ 0

private noncomputable def weight1 (A : Matrix W W ℝ) (v : ℕ → W) (n : ℕ) :=
  ∏ i ∈ range n, A (v i) (v (i+1))

private theorem split1 (A : Matrix W W ℝ) (v : ℕ → W) (i j : ℕ) :
    weight1 A v (i+j) = weight1 A v i * weight1 A (fun k => v (i+k)) j := by
  simp only [weight1,prod_range_add,Nat.add_assoc]

private theorem short1 (A : Matrix W W ℝ) (g : sgGraph A) (v : ℕ → W) (n : ℕ)
    (c : v n = v 0) (h : chain1 A v n) (hn : n < 3) : weight1 A v n = 1 := by
  interval_cases n
  · simp [weight1]
  · exact (h 0 (by decide) (by simpa only [zero_add,c] using g.1 (v 0))).elim
  · have he := h 0 (by decide)
    rw [show (0:ℕ)+1=1 by rfl] at he
    have sy := g.2.1 (v 1) (v 0)
    rcases (g.2.2 _ _).resolve_left he with e|e <;> norm_num [weight1,prod_range_succ,c,sy,e]

private theorem reduce1 (A : Matrix W W ℝ) (g : sgGraph A)
    (sc : ∀ n : ℕ, 3 ≤ n → ∀ v : ℕ → W, v n = v 0 → chain1 A v n →
      Function.Injective (fun i : Fin n => v i.val) → weight1 A v n = 1) :
    ∀ n : ℕ, ∀ v : ℕ → W, v n = v 0 → chain1 A v n → weight1 A v n = 1 := by
  have all : ∀ n : ℕ, ∀ v : ℕ → W, v n = v 0 → chain1 A v n → weight1 A v n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hc h
      by_cases hn : 3 ≤ n
      case neg => exact short1 A g v n hc h (by omega)
      by_cases inj : Function.Injective (fun i : Fin n => v i.val)
      · exact sc n hn v hc h inj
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
      have middle : weight1 A (fun k => v (i+k)) (j-i) = 1 := by
        apply ih (j-i) (by omega)
        · simpa [Nat.add_sub_of_le hij.le] using hv.symm
        · intro k hk
          exact h (i+k) (by omega)
      have rest : weight1 A u (i+(n-j)) = 1 := by
        apply ih (i+(n-j)) (by omega)
        · rw [post,Nat.add_sub_of_le hj.le,pre 0 (by omega),hc]
        · intro k hk
          by_cases t : k < i
          · rw [pre k t.le,pre (k+1) t]
            exact h k (by omega)
          · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt t)
            rw [post,add_assoc,post]
            exact h (j+m) (by omega)
      have first : weight1 A u i = weight1 A v i := by
        apply prod_congr rfl
        intro k hk
        rw [pre k (mem_range.mp hk).le,pre (k+1) (mem_range.mp hk)]
      rw [split1,first,show (fun k => u (i+k)) = (fun k => v (j+k)) from funext post] at rest
      have pref : weight1 A v j = weight1 A v i := by
        have he := split1 A v i (j-i)
        rwa [Nat.add_sub_of_le hij.le,middle,mul_one] at he
      have he := split1 A v j (n-j)
      rwa [Nat.add_sub_of_le hj.le,pref,rest] at he
  exact all

variable {n : ℕ}

private theorem cycle18 (G : SignedGraph n) (e : Fin n ≃ V) (A : SgM V) (g : sgGraph A)
    (ad : ∀ i j, G.adj i j = true ↔ A (e i) (e j) ≠ 0)
    (eq : ∀ i j, (G.sign i j : ℝ) = A (e i) (e j))
    (C : Finset (Fin n)) (s : Set V) (mem : ∀ i, e i ∈ s ↔ i ∈ C) :
    sgBalanced (A.submatrix (Subtype.val : s → V) Subtype.val) ↔ balancedOnSet G C := by
  let B : SgM s := A.submatrix (Subtype.val : s → V) Subtype.val
  have bg : sgGraph B := ⟨fun _ => g.1 _,fun _ _ => g.2.1 _ _,fun _ _ => g.2.2 _ _⟩
  have prod (k : ℕ) (w : Fin (k+1) → Fin n) (v : ℕ → s)
      (h : ∀ i : Fin (k+1), (v i.val).val = e (w i)) :
      (closedWalkProduct G k w : ℝ) = weight1 B v k := by
    rw [closedWalkProduct,Int.cast_prod,weight1,← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    intro i _
    rw [eq,← h i.castSucc,← h i.succ]
    rfl
  constructor
  · intro b k w hw hw0 step
    let idx (i : ℕ) : Fin (k+1) := ⟨min i k,by omega⟩
    let v (i : ℕ) : s := ⟨e (w (idx i)),(mem _).mpr (hw _)⟩
    have h (i : Fin (k+1)) : (v i.val).val = e (w i) := by
      have t : idx i.val = i := Fin.ext (min_eq_left (by omega))
      simp only [v,t]
    have hc : v k = v 0 := by
      apply Subtype.ext
      simpa only [Fin.val_last,Fin.val_zero,hw0] using (h (Fin.last k)).trans
        (show e (w (Fin.last k)) = (v (0 : Fin (k+1)).val).val by rw [h,hw0])
    have ch : chain1 B v k := by
      intro i hi
      let j : Fin k := ⟨i,hi⟩
      have a := (ad _ _).mp (step j)
      rw [← h j.castSucc,← h j.succ] at a
      exact a
    have all := reduce1 B bg (fun t ht u hu a inj => b t u
      ⟨ht,hu,fun i hi j hj z => congrArg Fin.val (@inj ⟨i,hi⟩ ⟨j,hj⟩ z),a⟩)
    exact_mod_cast (prod k w v h).trans (all k v hc ch)
  · rintro h k v ⟨_,hc,_,step⟩
    let w (i : Fin (k+1)) := e.symm (v i.val).val
    have val (i : Fin (k+1)) : (v i.val).val = e (w i) := (e.apply_symm_apply _).symm
    have m (i : Fin (k+1)) : w i ∈ C := (mem _).mp (by rw [← val];exact (v i.val).property)
    have c : w 0 = w (Fin.last k) := by simp [w,hc]
    have a (i : Fin k) : G.adj (w i.castSucc) (w i.succ) = true := by
      rw [ad,← val,← val]
      exact step i.val i.isLt
    have t := prod k w v val
    rw [h k w m c a,Int.cast_one] at t
    exact t.symm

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

private theorem r18 (G : SignedGraph n) (e : Fin n ≃ V) (A : SgM V)
    (ad : ∀ i j, G.adj i j = true ↔ A (e i) (e j) ≠ 0) (i j : Fin n) :
    signedWalk G i j ↔ e j ∈ comp18 A (e i) := by
  let R := fun x y => A x y ≠ 0
  let J := fun i j => G.adj i j = true
  constructor
  · intro h
    exact Relation.ReflTransGen.lift (p := R) (r := J) e (fun i j => (ad i j).mp) i j h
  · intro h
    have t := Relation.ReflTransGen.lift (p := J) (r := R) e.symm
      (fun a b h => (ad _ _).mpr (by simpa [R] using h)) _ _ h
    change Relation.ReflTransGen J (e.symm (e i)) (e.symm (e j)) at t
    rwa [e.symm_apply_apply,e.symm_apply_apply] at t

private theorem count18 (G : SignedGraph n) (e : Fin n ≃ V) (A : SgM V) (g : sgGraph A)
    (ad : ∀ i j, G.adj i j = true ↔ A (e i) (e j) ≠ 0)
    (eq : ∀ i j, (G.sign i j : ℝ) = A (e i) (e j)) :
    sgB A = balancedComponentCount G := by
  classical
  let K : Set (Set V) := {s | sgComp A s ∧
    sgBalanced (A.submatrix (Subtype.val : s → V) Subtype.val)}
  let U := univ.filter fun i => isComponentRep G i ∧ balancedOnSet G (componentVertices G i)
  let f := fun i => comp18 A (e i)
  have reach := r18 G e A ad
  have rel (i j : Fin n) : e j ∈ f i ↔ j ∈ componentVertices G i := by
    simp [f,componentVertices,reach]
  have hb (i : Fin n) := cycle18 G e A g ad eq (componentVertices G i) (f i) (rel i)
  have bij : Set.BijOn f (U : Set (Fin n)) K := by
    constructor
    · intro i hi
      exact ⟨⟨e i,rfl⟩,(hb i).mpr (mem_filter.mp hi).2.2⟩
    constructor
    · intro i hi j hj h
      have t : comp18 A (e i) = comp18 A (e j) := h
      exact le_antisymm
        ((mem_filter.mp hi).2.1 j ((reach _ _).mpr (by rw [t];exact refl18)))
        ((mem_filter.mp hj).2.1 i ((reach _ _).mpr (by rw [← t];exact refl18)))
    · rintro C ⟨⟨x,rfl⟩,hx⟩
      let T := univ.filter fun i => e i ∈ comp18 A x
      have hn : T.Nonempty := ⟨e.symm x,mem_filter.mpr ⟨mem_univ _,by
        simp only [Equiv.apply_symm_apply];exact refl18⟩⟩
      let i := T.min' hn
      have hi : e i ∈ comp18 A x := (mem_filter.mp (T.min'_mem hn)).2
      have he : f i = comp18 A x := ceq18 g hi
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_,(hb i).mp ?_⟩,he⟩
      · intro j hj
        have q : e j ∈ f i := (reach _ _).mp hj
        rw [he] at q
        exact T.min'_le _ (mem_filter.mpr ⟨mem_univ _,q⟩)
      · rw [he]
        exact hx
  have h := Nat.card_congr (bij.equiv f)
  change Nat.card (↥U) = sgB A at h
  rw [← h,Nat.card_eq_fintype_card,Fintype.card_coe]
  unfold balancedComponentCount
  congr 1
  ext i
  simp [U]

private theorem adj18 (G : SignedGraph n) (i j : Fin n) :
    G.adj i j = true ↔ adjMatrix G i j ≠ 0 := by
  constructor
  · intro a
    rcases G.sign_adj i j a with u|u <;> simp [adjMatrix,u]
  · intro a
    cases h : G.adj i j with
    | true => rfl
    | false => exact (a (by simp [adjMatrix,G.sign_nonadj i j h])).elim

private theorem graph18 (G : SignedGraph n) : sgGraph (adjMatrix G) := by
  constructor
  · intro i
    simp [adjMatrix,G.sign_nonadj _ _ (G.loopless i)]
  constructor
  · intro i j
    simp only [adjMatrix,G.sign_symm i j]
  · intro i j
    by_cases u : adjMatrix G i j = 0
    · exact Or.inl u
    rcases G.sign_adj i j ((adj18 _ _ _).mpr u) with h|h <;> simp [sgEntry,sgSign,adjMatrix,h]

private theorem inc18 (G : SignedGraph n) : sgInc (adjMatrix G) (incidenceMatrix G) := by
  classical
  let H := incidenceMatrix G
  let A := adjMatrix G
  have ne (e : SignedEdge G) : e.val.1 ≠ e.val.2 := e.property.1.ne
  have pm (e : SignedEdge G) : A e.val.1 e.val.2 = 1 ∨ A e.val.1 e.val.2 = -1 := by
    rcases G.sign_adj _ _ e.property.2 with u|u <;> simp [A,adjMatrix,u]
  have ent (i : Fin n) (e : SignedEdge G) : H i e =
      if i = e.val.1 then 1 else if i = e.val.2 then -A e.val.1 e.val.2 else 0 := rfl
  have mem (i : Fin n) (e : SignedEdge G) : H i e ≠ 0 ↔ i = e.val.1 ∨ i = e.val.2 := by
    rcases pm e with q|q <;> rw [ent,q] <;> split_ifs <;> norm_num <;> tauto
  have sg (i : Fin n) (e : SignedEdge G) : sgEntry (H i e) := by
    rcases pm e with q|q <;> rw [ent,q] <;> split_ifs <;> norm_num [sgEntry,sgSign]
  refine ⟨graph18 G,sg,?_,?_⟩
  · intro e
    have hh (i : Fin n) : |incidenceMatrix G i e| =
        (if i = e.val.1 then (1:ℝ) else 0) + (if i = e.val.2 then 1 else 0) := by
      change |H i e| = _
      simp only [val_abs (sg i e),mem i e]
      have hn := ne e
      split_ifs <;> first | norm_num;done | grind
    simp_rw [hh]
    rw [Finset.sum_add_distrib]
    norm_num
  · intro i j hij
    let joins (e : SignedEdge G) := (e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i)
    have both (e : SignedEdge G) : H i e ≠ 0 ∧ H j e ≠ 0 ↔ joins e := by
      rw [mem,mem]
      unfold joins
      grind
    constructor
    · have term (e : SignedEdge G) : |incidenceMatrix G i e| * |incidenceMatrix G j e| =
          if joins e then (1:ℝ) else 0 := by
        change |H i e| * |H j e| = _
        simp only [← both e,val_abs (sg i e),val_abs (sg j e)]
        split_ifs <;> simp_all only [zero_mul,mul_zero,one_mul] <;> tauto
      simp_rw [term]
      by_cases h : G.adj i j = true
      · have ex : ∃ e, joins e := by
          rcases lt_or_gt_of_ne hij with t|t
          · exact ⟨⟨(i,j),t,h⟩,Or.inl ⟨rfl,rfl⟩⟩
          · exact ⟨⟨(j,i),t,(G.adj_symm _ _).trans h⟩,Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨e,he⟩ := ex
        rw [sum_eq_single_of_mem e (mem_univ e)]
        · rw [if_pos he,val_abs ((graph18 G).2.2 i j),if_pos ((adj18 _ _ _).mp h)]
        · intro f _ hf
          apply if_neg
          intro h'
          apply hf
          apply Subtype.ext
          apply Prod.ext
          all_goals
            have a := e.property.1
            have b := f.property.1
            unfold joins at he h'
            grind
      · have no (e) : ¬ joins e := by
          rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
          · exact h e.property.2
          · exact h ((G.adj_symm _ _).trans e.property.2)
        simp [no,not_not.mp (mt (adj18 _ _ _).mpr h)]
    · intro e hi hj
      have ht := (both e).mp ⟨hi,hj⟩
      change H i e * H j e = -A i j
      rw [ent,ent]
      rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [(ne e).symm]
      · simp [(ne e).symm,show A e.val.2 e.val.1 = A e.val.1 e.val.2 from (graph18 G).2.1 _ _]

private theorem lapG18 (G : SignedGraph n) : lapMatrix G = sgL (adjMatrix G) := by
  have d (i : Fin n) : (vertexDegree G i : ℝ) = sgDeg (adjMatrix G) i := by
    unfold vertexDegree sgDeg
    push_cast
    apply sum_congr rfl
    intro j _
    by_cases a : G.adj i j = true
    · rcases G.sign_adj i j a with t|t <;> simp [a,adjMatrix,t]
    · simp [a,not_not.mp (mt (adj18 G i j).mpr a)]
  ext i j
  by_cases h : i = j
  · subst j
    simp [lapMatrix,sgL,sgD,d,(graph18 G).1]
  · simp [lapMatrix,sgL,sgD,h,adjMatrix]

private theorem eqL18 (G : SignedGraph n) (e : Fin n ≃ V) (A : SgM V)
    (eq : ∀ i j, (G.sign i j : ℝ) = A (e i) (e j)) :
    sgL A = Matrix.reindex e e (sgL (adjMatrix G)) := by
  ext x y
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  have deg : sgDeg A (e i) = sgDeg (adjMatrix G) i := by
    rw [sgDeg,← e.sum_comp]
    simp [sgDeg,adjMatrix,eq]
  simp [sgL,sgD,diagonal_apply,deg,adjMatrix,eq]

private theorem getG18 (A : SgM V) (g : sgGraph A) (e : Fin n ≃ V) :
    ∃ G : SignedGraph n, ∀ i j, (G.sign i j : ℝ) = A (e i) (e j) := by
  classical
  let t (x : ℝ) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1
  have tt (x : ℝ) (u : sgEntry x) : (t x : ℝ) = x := by
    rcases u with h|h|h <;> norm_num [t,h]
  let s := fun i j => t (A (e i) (e j))
  let adj := fun i j => decide (A (e i) (e j) ≠ 0)
  have a (i j : Fin n) : adj i j = adj j i := by simp [adj,g.2.1 (e i) (e j)]
  have b (i : Fin n) : adj i i = false := by simp [adj,g.1]
  have c (i j : Fin n) : s i j = s j i := congrArg t (g.2.1 _ _)
  have d (i j : Fin n) (h : adj i j = true) : s i j = 1 ∨ s i j = -1 := by
    have hn : A (e i) (e j) ≠ 0 := of_decide_eq_true h
    simp [s,t,hn]
    exact em _
  have z (i j : Fin n) (h : adj i j = false) : s i j = 0 := by
    have he : A (e i) (e j) = 0 := by simpa [adj] using h
    simp [s,t,he]
  exact ⟨⟨adj,a,b,s,c,d,z⟩,fun i j => tt _ (g.2.2 _ _)⟩

private theorem part18 (s : Multiset ℝ) :
    s = nonzeroPart s + Multiset.replicate (zeroMultiplicity s) (0:ℝ) := by
  letI : DecidableEq ℝ := Classical.decEq _
  have h := Multiset.filter_add_not (fun x : ℝ => x = 0) s
  rw [Multiset.filter_eq' s 0,add_comm] at h
  unfold nonzeroPart zeroMultiplicity
  convert h.symm using 1
  congr 2

private theorem remove18 (p : Multiset ℝ) (b : ℕ) (pos : ∀ x ∈ p, 0 < x) :
    nonzeroPart (p + Multiset.replicate b 0) = p ∧
    zeroMultiplicity (p + Multiset.replicate b 0) = b ∧
    ∀ x ∈ p + Multiset.replicate b 0, x ≠ 0 → 0 < x := by
  letI : DecidableEq ℝ := Classical.decEq _
  have nz (x : ℝ) (h : x ∈ p) : x ≠ 0 := (pos x h).ne'
  letI : DecidablePred (fun x : ℝ => x ≠ 0) := fun x => Classical.propDecidable _
  refine ⟨?_,?_,?_⟩
  · unfold nonzeroPart
    rw [Multiset.filter_add,Multiset.filter_eq_self.mpr nz,Multiset.filter_eq_nil.mpr,add_zero]
    intro a ha
    exact not_not.mpr (Multiset.mem_replicate.mp ha).2
  · unfold zeroMultiplicity
    rw [Multiset.count_add,Multiset.count_replicate_self,
      Multiset.count_eq_zero.mpr (fun h => nz 0 h rfl),zero_add]
  · intro x hx h
    exact pos x ((Multiset.mem_add.mp hx).resolve_right (fun q => h (Multiset.mem_replicate.mp q).2))

private theorem link18 (G : SignedGraph n) :
    lineSpectrum G = sgSpec (sgLine (incidenceMatrix G)) := by
  rw [line18 (inc18 G)]
  rfl

private theorem forward18 (H : Audit.A3636.claim_18) : Audit.A3636s18.claim_1 := by
  intro n m G hm b s _ hz hp
  subst m
  have hc : sgB (adjMatrix G) = b := count18 G (Equiv.refl _) _ (graph18 G) (adj18 G) (fun _ _ => rfl)
  have z : sgSpec (sgL (adjMatrix G)) = s := by
    rw [← lapG18]
    rfl
  have ld : sgLData (adjMatrix G) (sgB (adjMatrix G)) (positiveLaplacianSpectrum G) := by
    rw [sgLData,z,hc,← hz]
    refine ⟨part18 s,?_⟩
    intro x hx
    letI : DecidablePred (fun x : ℝ => x ≠ 0) := fun x => Classical.propDecidable _
    obtain ⟨a,c⟩ := (Multiset.mem_filter (p := fun x : ℝ => x ≠ 0)).mp hx
    exact hp x a c
  have r := H _ _ _ _ (inc18 G) _ ld
  unfold sgLineRes at r
  simp only [hc,Fintype.card_fin,sgEnergy,← link18] at r
  exact r.2

private theorem back18 (T : Audit.A3636s18.claim_1) : Audit.A3636.claim_18 := by
  classical
  intro V E _ _ _ _ A H h p hp
  let e := (Fintype.equivFin V).symm
  obtain ⟨G,eq⟩ := getG18 A h.1 e
  have ad (i j) : G.adj i j = true ↔ A (e i) (e j) ≠ 0 := by
    rw [adj18,← eq]; rfl
  have count := count18 G e A h.1 ad eq
  have lap := eqL18 G e A eq
  obtain ⟨edge,line⟩ := compare18 (inc18 G) h e lap
  have co : eigMultiset (lapMatrix G) = sgSpec (sgL A) := by
    rw [lapG18,lap,sgSpec,Matrix.charpoly_reindex]
    rfl
  have sz : (sgSpec (sgL A)).card = Fintype.card V := card18 _ (lap18 h)
  have part := remove18 p (sgB A) hp.2
  have e₀ := hp.1
  have mult : zeroMultiplicity (eigMultiset (lapMatrix G)) = balancedComponentCount G := by
    rw [co,e₀,part.2.1,count]
  have nz : positiveLaplacianSpectrum G = p := by
    rw [positiveLaplacianSpectrum,co,e₀,part.1]
  have pos : ∀ x ∈ eigMultiset (lapMatrix G), x ≠ 0 → 0 < x := by
    rw [co,e₀]
    exact part.2.2
  have t := T _ _ G edge (by rw [co,sz]) mult pos
  have hel : lineEnergy G = sgEnergy (sgLine H) := by
    change (Multiset.map (fun x => |x|) (lineSpectrum G)).sum = _
    rw [link18,line]
    rfl
  rw [← count,hel,link18,line,nz] at t
  refine ⟨?_,t⟩
  have hl : (sgSpec (sgLine H)).card = Fintype.card E := by
    rw [line18 h,roots18 _ (tgram18 H),Multiset.card_map,card18 _ (tgram18 H)]
  rw [t.1,Multiset.card_add,Multiset.card_map,Multiset.card_replicate] at hl
  rw [e₀,Multiset.card_add,Multiset.card_replicate] at sz
  omega

theorem solution : Audit.A3636.claim_18 ↔ Audit.A3636s18.claim_1 := by
  exact ⟨forward18,back18⟩

end Sub.S3636s18
