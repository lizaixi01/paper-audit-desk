import Mathlib
import Audit.A3636
import Audit.A3636s63

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s63

open Audit.A3636 Audit.A3636s63 Finset Matrix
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
    Fintype.card E = Fintype.card F ∧ sgSpec (Hᵀ * H) = sgSpec (Kᵀ * K) := by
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
  exact ⟨cnt,congrArg Polynomial.roots hc⟩

private theorem overlap {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H)
    {i j : V} (hij : i ≠ j) :
    ((univ : Finset E).filter (fun e => H i e ≠ 0 ∧ H j e ≠ 0)).card =
      if A i j ≠ 0 then 1 else 0 := by
  have hu := (h.2.2.2 i j hij).1
  have eq (e : E) : |H i e| * |H j e| = (if H i e ≠ 0 ∧ H j e ≠ 0 then (1:ℝ) else 0) := by
    rw [val_abs (h.2.1 i e),val_abs (h.2.1 j e)]
    split_ifs <;> simp_all only [mul_zero,zero_mul,one_mul] <;> tauto
  simp only [eq,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hu
  rw [val_abs (h.1.2.2 i j)] at hu
  exact_mod_cast hu

variable {n m : ℕ}
private def joins63 (G : SignedGraph n m) (e : Fin m) (i j : Fin n) : Prop :=
  (sgTail G e = i ∧ sgHead G e = j) ∨ (sgTail G e = j ∧ sgHead G e = i)

private theorem uniq63 (G : SignedGraph n m) (i j : Fin n)
    {e f : Fin m} (u : joins63 G e i j) (v : joins63 G f i j) : e = f := by
  apply G.property.2.1
  change joins63 G e (sgTail G f) (sgHead G f)
  unfold joins63 at *
  grind

private theorem edge63 (G : SignedGraph n m) (i j : Fin n) {e : Fin m}
    (u : joins63 G e i j) : adjMatrix G i j = sgSigma G e := by
  have other (f : Fin m) (hf : f ≠ e) : ¬joins63 G f i j :=
    fun t => hf (uniq63 _ _ _ t u)
  unfold joins63 at *
  unfold adjMatrix
  rw [sum_eq_single_of_mem e (mem_univ e) (fun f _ hf => if_neg (other f hf)),if_pos u]

private theorem zero63 (G : SignedGraph n m) (i j : Fin n) (h : ¬graphAdj G i j) :
    adjMatrix G i j = 0 := sum_eq_zero (fun e _ => if_neg fun u => h ⟨e,u⟩)

private theorem adj63 (G : SignedGraph n m) (i j : Fin n) :
    graphAdj G i j ↔ adjMatrix G i j ≠ 0 := by
  refine ⟨?_,fun h => Classical.byContradiction fun k => h (zero63 _ _ _ k)⟩
  rintro ⟨e,he⟩
  rw [edge63 G i j (e := e) he]
  rcases (show sgSign (sgSigma G e) from G.property.2.2 e) with h|h <;> simp [h]

private theorem graph63 (G : SignedGraph n m) : sgGraph (adjMatrix G) := by
  constructor
  · intro i
    apply zero63
    rintro ⟨e,h|h⟩ <;> exact G.property.1 e (h.1.trans h.2.symm)
  constructor
  · intro i j
    by_cases h : graphAdj G i j
    · obtain ⟨e,u⟩ := h
      exact (edge63 G i j (e := e) u).trans (edge63 G j i (e := e) u.symm).symm
    · refine (zero63 G _ _ h).trans (zero63 G _ _ ?_).symm
      rintro ⟨e,u⟩
      exact h ⟨e,u.symm⟩
  · intro i j
    by_cases h : graphAdj G i j
    · obtain ⟨e,u⟩ := h
      rw [edge63 G i j (e := e) u]
      exact Or.inr (G.property.2.2 e)
    · exact Or.inl (zero63 G i j h)

private theorem inc63 (G : SignedGraph n m) : sgInc (adjMatrix G) (incidenceMatrix G) := by
  classical
  let H := incidenceMatrix G
  have ne (e : Fin m) : sgTail G e ≠ sgHead G e := G.property.1 e
  have pm (e : Fin m) : sgSign (sgSigma G e) := G.property.2.2 e
  have ent (i : Fin n) (e : Fin m) : H i e =
      if i = sgTail G e then 1 else if i = sgHead G e then -sgSigma G e else 0 := rfl
  have mem (i : Fin n) (e : Fin m) : H i e ≠ 0 ↔ i = sgTail G e ∨ i = sgHead G e := by
    rcases pm e with q|q <;> rw [ent,q] <;> split_ifs <;> norm_num <;> tauto
  have sg (i : Fin n) (e : Fin m) : sgEntry (H i e) := by
    rcases pm e with q|q <;> rw [ent,q] <;> split_ifs <;> norm_num [sgEntry,sgSign]
  refine ⟨graph63 G,sg,?_,?_⟩
  · intro e
    have hh (i : Fin n) : |incidenceMatrix G i e| =
        (if i = sgTail G e then (1:ℝ) else 0) + (if i = sgHead G e then 1 else 0) := by
      change |H i e| = _
      simp only [val_abs (sg i e),mem i e]
      have hn := ne e
      split_ifs <;> first | norm_num;done | grind
    simp_rw [hh]
    rw [Finset.sum_add_distrib]
    norm_num
  · intro i j hij
    have both (e : Fin m) : H i e ≠ 0 ∧ H j e ≠ 0 ↔ joins63 G e i j := by
      rw [mem,mem]
      unfold joins63
      grind
    constructor
    · have term (e : Fin m) : |incidenceMatrix G i e| * |incidenceMatrix G j e| =
          if joins63 G e i j then (1:ℝ) else 0 := by
        change |H i e| * |H j e| = _
        simp only [← both e,val_abs (sg i e),val_abs (sg j e)]
        split_ifs <;> simp_all only [zero_mul,mul_zero,one_mul] <;> tauto
      simp_rw [term]
      by_cases h : graphAdj G i j
      · obtain ⟨e,he⟩ := h
        have je : joins63 G e i j := he
        rw [sum_eq_single_of_mem e (mem_univ e),if_pos je,edge63 G _ _ je]
        · rcases pm e with u|u <;> simp [u]
        · exact fun f _ hf => if_neg (fun t => hf (uniq63 G i j t je))
      · rw [zero63 _ _ _ h, abs_zero]
        exact sum_eq_zero (fun e _ => if_neg fun x => h ⟨e,x⟩)
    · intro e hi hj
      have je := (both e).mp ⟨hi,hj⟩
      rw [edge63 _ _ _ je]
      change H i e * H j e = _
      rcases je with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ent,(ne e).symm]

private theorem lap63 (G : SignedGraph n m) : sgL (adjMatrix G) = laplacianMatrix G := by
  have deg (i : Fin n) : sgDeg (adjMatrix G) i = vertexDegree G i := by
    rw [deg_formula (inc63 G),vertexDegree]
    apply sum_congr rfl
    intro e _
    have ne : sgTail G e ≠ sgHead G e := G.property.1 e
    rcases (show sgSign (sgSigma G e) from G.property.2.2 e) with q|q <;>
      simp only [incidenceMatrix,q] <;> split_ifs <;> first | norm_num;done | grind
  ext i j
  simp [sgL,sgD,diagonal_apply,laplacianMatrix,degreeMatrix,deg]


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

private theorem chainOf1 {A : Matrix W W ℝ} {x y : W} {n k : ℕ} {t : ℝ} (w : rdWalk A x y n k t) :
    ∃ v, v 0 = x ∧ v n = y ∧ chain1 A v n ∧ weight1 A v n = t := by
  induction w with
  | stop x =>
    exact ⟨fun _ => x,rfl,rfl,by simp [chain1],by simp [weight1]⟩
  | @step x y z m k t e r ih =>
    obtain ⟨v,h0,hm,h,hs⟩ := ih
    let u : ℕ → W := fun i => if i = 0 then x else v (i-1)
    have hu : ∀ i, u (i+1) = v i := by simp [u]
    refine ⟨u,by simp [u],(hu m).trans hm,?_,?_⟩
    · intro i hi
      cases i with
      | zero => simpa [u,h0] using e
      | succ i => rw [hu,hu]; exact h i (by omega)
    · unfold weight1 at *
      rw [prod_range_succ']
      simp only [hu]
      rw [hs,mul_comm]
      simp [u,h0]


private theorem concat14 {A : Matrix W W ℝ} {x y z : W} {n k m l : ℕ} {s t : ℝ}
    (w : rdWalk A x y n k s) (r : rdWalk A y z m l t) :
    ∃ a b, rdWalk A x z a b (s*t) := by
  induction w with
  | stop => rw [one_mul];exact ⟨_,_,r⟩
  | step e _ ih =>
    obtain ⟨_,_,v⟩ := ih r
    rw [mul_assoc]
    exact ⟨_,_,rdWalk.step e v⟩

private theorem reverse14 {A : Matrix W W ℝ} (g : sgGraph A) {x y : W} {n k : ℕ} {s : ℝ}
    (w : rdWalk A x y n k s) : ∃ a b, rdWalk A y x a b s := by
  induction w with
  | stop x => exact ⟨_,_,rdWalk.stop x⟩
  | @step x y z m k t e r ih =>
    obtain ⟨_,_,v⟩ := ih
    have he : A y x ≠ 0 := by rwa [g.2.1]
    have q := concat14 v (rdWalk.step he (rdWalk.stop x))
    rwa [mul_one,g.2.1 y x,mul_comm] at q


private theorem pm4 {A : Matrix W W ℝ} (g : sgGraph A) {x y : W} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) : rdPM t := by
  induction w with
  | stop => exact Or.inl rfl
  | @step x y z m b v e _ ih =>
    rcases (g.2.2 _ _).resolve_left e with h|h <;> rcases ih with u|u <;> simp [rdPM,h,u]


-- On a connected induced subgraph a signing with positive cycles is
-- precisely a choice of vertex potentials, determined up to a global sign.
private theorem potential63 (B : SgM W) (g : sgGraph B) (x : W)
    (h : ∀ i, ∃ m k u, rdWalk B x i m k u) :
    sgBalanced B ↔ ∃ s : W → ℝ, (∀ i, sgSign (s i)) ∧
      ∀ i j, B i j ≠ 0 → B i j = s i * s j := by
  classical
  constructor
  · intro b
    have all := reduce1 B g (fun n hn v hc step inj =>
      b n v ⟨hn,hc,fun i hi j hj he => congrArg Fin.val (@inj ⟨i,hi⟩ ⟨j,hj⟩ he),step⟩)
    choose ns ks s w using h
    have ht (i : W) : sgSign (s i) := pm4 g (w i)
    refine ⟨s,ht,?_⟩
    intro i j hij
    obtain ⟨_,_,r⟩ := reverse14 g (w j)
    obtain ⟨_,_,u⟩ := concat14 (w i) (rdWalk.step hij r)
    obtain ⟨v,h0,hn,step,htot⟩ := chainOf1 u
    rw [all _ v (hn.trans h0.symm) step] at htot
    rcases ht i with p|p <;> rcases ht j with q|q <;> rw [p,q] at htot ⊢ <;> linarith
  · rintro ⟨s,hs,u⟩ n v ⟨_,hc,_,step⟩
    have z (i : ℕ) (hi : i ≤ n) : sgProd B i v = s (v 0) * s (v i) := by
      induction i with
      | zero => rcases hs (v 0) with p|p <;> simp [sgProd,p]
      | succ i ih =>
        change (∏ j ∈ range (i+1), B (v j) (v (j+1))) = _
        rw [prod_range_succ, ← show sgProd B i v = ∏ j ∈ range i, B (v j) (v (j+1)) from rfl,
          ih (by omega),u _ _ (step i hi)]
        rcases hs (v i) with p|p <;> rw [p] <;> ring
    rw [z n le_rfl,hc]
    rcases hs (v 0) with p|p <;> simp [p]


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

private theorem r63 (G : SignedGraph n m) (e : Fin n ≃ V) (A : SgM V)
    (ad : ∀ i j, graphAdj G i j ↔ A (e i) (e j) ≠ 0) (i j : Fin n) :
    Reach G i j ↔ e j ∈ comp18 A (e i) := by
  let R := fun x y => A x y ≠ 0
  let J := fun i j => graphAdj G i j
  constructor
  · intro h
    exact Relation.ReflTransGen.lift (p := R) (r := J) e (fun i j => (ad i j).mp) i j h
  · intro h
    have t := Relation.ReflTransGen.lift (p := J) (r := R) e.symm
      (fun a b h => (ad _ _).mpr (by simpa [R] using h)) _ _ h
    change Relation.ReflTransGen J (e.symm (e i)) (e.symm (e j)) at t
    rwa [e.symm_apply_apply,e.symm_apply_apply] at t


private theorem count63 (G : SignedGraph n m) (e : Fin n ≃ V) (A : SgM V) (g : sgGraph A)
    (eq : ∀ i j, adjMatrix G i j = A (e i) (e j)) : sgB A = b G := by
  classical
  let K : Set (Set V) := {s | sgComp A s ∧
    sgBalanced (A.submatrix (Subtype.val : s → V) Subtype.val)}
  let f := fun i => comp18 A (e i)
  have ad (i j) : graphAdj G i j ↔ A (e i) (e j) ≠ 0 := by rw [adj63,eq]
  have re := r63 G e A ad
  have rel (i : Fin n) : ComponentBalanced G i ↔
      sgBalanced (A.submatrix (Subtype.val : f i → V) Subtype.val) := by
    let D := {j // Reach G i j}
    let φ : D ≃ ↥(f i) := Equiv.subtypeEquiv e (re i)
    let B : SgM (f i) := A.submatrix Subtype.val Subtype.val
    have bg : sgGraph B := ⟨fun _ => g.1 _,fun _ _ => g.2.1 _ _,fun _ _ => g.2.2 _ _⟩
    let x : ↥(f i) := ⟨e i,refl18⟩
    have paths (v : ↥(f i)) : ∃ a k t, rdWalk B x v a k t := by
      rcases v with ⟨v,hv⟩
      change Relation.ReflTransGen (fun i j => A i j ≠ 0) (e i) v at hv
      induction hv with
      | refl => exact ⟨_,_,_,rdWalk.stop _⟩
      | @tail v w hv edge ih =>
        obtain ⟨_,_,_,r⟩ := ih
        have u : B ⟨v,hv⟩ ⟨w,hv.tail edge⟩ ≠ 0 := edge
        obtain ⟨_,_,p⟩ := concat14 r (rdWalk.step u (rdWalk.stop _))
        exact ⟨_,_,_,p⟩
    have q (u v : D) : adjMatrix G u.val v.val = B (φ u) (φ v) := eq _ _
    rw [potential63 B bg x paths]
    constructor
    · rintro ⟨s,hs,he⟩
      refine ⟨fun v => s (φ.symm v).val,fun v => hs _ (φ.symm v).property,?_⟩
      intro v w
      obtain ⟨v,rfl⟩ := φ.surjective v
      obtain ⟨w,rfl⟩ := φ.surjective w
      simp only [← q,Equiv.symm_apply_apply]
      intro u
      obtain ⟨k,hk⟩ := (adj63 _ _ _).mpr u
      rw [edge63 _ _ _ (e := k) hk]
      rcases hk with ⟨a,c⟩|⟨a,c⟩
      · have hi : Reach G i (sgTail G k) := by rw [a];exact v.property
        rw [he k (Or.inl hi),a,c]
      · have hi : Reach G i (sgTail G k) := by rw [a];exact w.property
        rw [he k (Or.inl hi),a,c,mul_comm]
    · rintro ⟨s,hs,he⟩
      let t := fun j => if h : Reach G i j then s (φ ⟨j,h⟩) else 1
      refine ⟨t,fun j hj => by rw [show t j = s (φ ⟨j,hj⟩) by simp [t,hj]];exact hs _,?_⟩
      intro k h
      have u : graphAdj G (sgTail G k) (sgHead G k) := ⟨k,Or.inl ⟨rfl,rfl⟩⟩
      have v : graphAdj G (sgHead G k) (sgTail G k) := ⟨k,Or.inr ⟨rfl,rfl⟩⟩
      have ha : Reach G i (sgTail G k) := h.elim id (fun z => z.tail v)
      have hc : Reach G i (sgHead G k) := ha.tail u
      let l : D := ⟨_,ha⟩
      let r : D := ⟨_,hc⟩
      have z : adjMatrix G l.val r.val = sgSigma G k :=
        edge63 _ _ _ (e := k) (Or.inl ⟨rfl,rfl⟩)
      have a : B (φ l) (φ r) ≠ 0 := by rw [← q];exact (adj63 _ _ _).mp u
      unfold t
      rw [dif_pos ha,dif_pos hc,← z,q]
      exact he _ _ a
  let F : {i : Fin n // IsComponentLeast G i ∧ ComponentBalanced G i} → ↥K :=
    fun i => ⟨f i,⟨e i,rfl⟩,(rel i).mp i.property.2⟩
  have bij : Function.Bijective F := by
    constructor
    · intro i j h
      have t : f i = f j := congrArg Subtype.val h
      apply Subtype.ext
      apply le_antisymm
      · apply i.property.1
        rw [re]
        change e j ∈ f i
        rw [t]; exact refl18
      · apply j.property.1
        rw [re]
        change e i ∈ f j
        rw [← t]; exact refl18
    · rintro ⟨C,⟨x,rfl⟩,hx⟩
      let T := univ.filter fun i => e i ∈ comp18 A x
      have hn : T.Nonempty := ⟨e.symm x,mem_filter.mpr ⟨mem_univ _,by
        simp only [Equiv.apply_symm_apply];exact refl18⟩⟩
      let i := T.min' hn
      have hi : e i ∈ comp18 A x := (mem_filter.mp (T.min'_mem hn)).2
      have he : f i = comp18 A x := ceq18 g hi
      have least (j : Fin n) (u : Reach G i j) : i ≤ j := by
        have t : e j ∈ f i := (re _ _).mp u
        rw [he] at t
        exact T.min'_le _ (mem_filter.mpr ⟨mem_univ _,t⟩)
      have ok : ComponentBalanced G i := (rel i).mpr (by rw [he];exact hx)
      exact ⟨⟨i,least,ok⟩,Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective F bij)).symm

private theorem eqL18 (G : SignedGraph n m) (e : Fin n ≃ V) (A : SgM V)
    (eq : ∀ i j, adjMatrix G i j = A (e i) (e j)) :
    sgL A = Matrix.reindex e e (sgL (adjMatrix G)) := by
  ext x y
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  have deg : sgDeg A (e i) = sgDeg (adjMatrix G) i := by
    rw [sgDeg,← e.sum_comp]
    simp [sgDeg,eq]
  simp [sgL,sgD,diagonal_apply,deg,eq]

-- Recover one unordered pair per column.  Column signs need not agree
-- with the canonical orientation.  compare18 uses the row Gram matrix.
private theorem get63 (A : SgM (Fin n)) (H : Matrix (Fin n) (Fin m) ℝ) (hi : sgInc A H) :
    ∃ G : SignedGraph n m, ∀ i j, adjMatrix G i j = A i j := by
  classical
  have pair (e : Fin m) : ∃ x y : Fin n, x ≠ y ∧
      ∀ i, H i e ≠ 0 ↔ i = x ∨ i = y := by
    have he : (univ.filter fun i => H i e ≠ 0).card = 2 := by
      have hs := hi.2.2.1 e
      simp only [fun i => val_abs (hi.2.1 i e),← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs
      exact_mod_cast hs
    obtain ⟨x,y,hxy,hh⟩ := card_eq_two.mp he
    refine ⟨x,y,hxy,fun i => ?_⟩
    have hz : i ∈ (univ.filter fun i => H i e ≠ 0) ↔ i ∈ ({x,y} : Finset (Fin n)) := by rw [hh]
    simpa only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton] using hz
  choose a b ne ends using pair
  have u : ∀ e f, ((a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f)) → e = f := by
    intro e f hef
    have ha := overlap hi (ne f)
    have he : ((univ : Finset (Fin m)).filter fun t => H (a f) t ≠ 0 ∧ H (b f) t ≠ 0).card ≤ 1 := by
      rw [ha]
      split <;> omega
    apply card_le_one.mp he e _ f _
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [ends,ends]
      grind
    · exact mem_filter.mpr ⟨mem_univ _, (ends f _).mpr (Or.inl rfl),(ends f _).mpr (Or.inr rfl)⟩
  let s := fun e => A (a e) (b e)
  have pm (e : Fin m) : sgSign (s e) := by
    apply (hi.1.2.2 _ _).resolve_left
    have ha := (ends e _).mpr (Or.inl rfl)
    have hb := (ends e _).mpr (Or.inr rfl)
    intro h
    exact mul_ne_zero ha hb (((hi.2.2.2 _ _ (ne e)).2 e ha hb).trans (by simp [h]))
  let G : SignedGraph n m := ⟨(a,b,s),ne,u,pm⟩
  refine ⟨G,?_⟩
  intro i j
  by_cases h : graphAdj G i j
  · obtain ⟨e,h⟩ := h
    rw [edge63 _ _ _ (e := e) h]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · rw [hi.1.2.1]; rfl
  · rw [zero63 _ _ _ h]
    by_cases hij : i = j
    · subst j;exact (hi.1.1 _).symm
    by_contra hc
    have he := overlap hi hij
    rw [if_pos (Ne.symm hc)] at he
    obtain ⟨e,t⟩ := card_pos.mp (by rw [he];decide :
      0 < ((univ : Finset (Fin m)).filter fun k => H i k ≠ 0 ∧ H j k ≠ 0).card)
    obtain ⟨hi',hj'⟩ := (mem_filter.mp t).2
    apply h
    refine ⟨e,?_⟩
    change (a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i)
    rw [ends] at hi' hj'
    grind

private theorem model63 (A : SgM V) (H : Matrix V E ℝ) (hi : sgInc A H) :
    ∃ G : SignedGraph (Fintype.card V) (Fintype.card E),
      ∀ i j, adjMatrix G i j = A ((Fintype.equivFin V).symm i) ((Fintype.equivFin V).symm j) := by
    let f := (Fintype.equivFin V).symm
    let g := (Fintype.equivFin E).symm
    let B : SgM (Fin (Fintype.card V)) := Matrix.of fun i j => A (f i) (f j)
    let K : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card E)) ℝ :=
      Matrix.of fun i j => H (f i) (g j)
    have hb : sgInc B K := by
      refine ⟨⟨fun i => hi.1.1 _,fun i j => hi.1.2.1 _ _,fun i j => hi.1.2.2 _ _⟩,
        fun i e => hi.2.1 _ _,?_,?_⟩
      · intro e
        exact (f.sum_comp (fun v => |H v (g e)|)).trans (hi.2.2.1 (g e))
      · intro i j hij
        obtain ⟨ha,hd⟩ := hi.2.2.2 (f i) (f j) (f.injective.ne hij)
        exact ⟨(g.sum_comp (fun e => |H (f i) e| * |H (f j) e|)).trans ha,fun e => hd (g e)⟩
    exact get63 B K hb


private theorem split63 (s : Multiset ℝ) (k : ℕ)
    (hz : s.filter (fun x => x = 0) = Multiset.replicate k 0)
    (hp : ∀ x ∈ s, x ≠ 0 → 0 < x) :
    s = s.filter (fun x => 0 < x) + Multiset.replicate k 0 := by
  have t := Multiset.filter_add_not (fun x : ℝ => x = 0) s
  have h : s.filter (fun x => ¬x = 0) = s.filter (fun x => 0 < x) :=
    Multiset.filter_congr (fun x hx => ⟨hp x hx,fun p => p.ne'⟩)
  rw [hz,h,add_comm] at t
  exact t.symm

private theorem remove63 (s : Multiset ℝ) (k : ℕ) (p : ∀ x ∈ s, 0 < x) :
    (s + Multiset.replicate k 0).filter (fun x => x = 0) = Multiset.replicate k 0 ∧
    (s + Multiset.replicate k 0).filter (fun x => 0 < x) = s ∧
    ∀ x ∈ s + Multiset.replicate k 0, x ≠ 0 → 0 < x := by
  refine ⟨?_,?_,?_⟩
  · rw [Multiset.filter_add,Multiset.filter_eq_nil.mpr (fun x hx => (p x hx).ne'),
      zero_add,Multiset.filter_eq_self.mpr]
    exact fun x hx => (Multiset.mem_replicate.mp hx).2
  · rw [Multiset.filter_add,Multiset.filter_eq_self.mpr p,Multiset.filter_eq_nil.mpr,add_zero]
    intro x hx
    rw [(Multiset.mem_replicate.mp hx).2]
    exact lt_irrefl _
  · intro x hx h
    exact p x ((Multiset.mem_add.mp hx).resolve_right (fun q => h (Multiset.mem_replicate.mp q).2))

private theorem flip63 (G : SignedGraph n m) :
    spectrum (lineAdjMatrix G) =
      (sgSpec ((incidenceMatrix G)ᵀ * incidenceMatrix G)).map (fun x => 2-x) :=
  roots18 _ (tgram18 (incidenceMatrix G))

private theorem forward63 (H : Audit.A3636.claim_63) : Audit.A3636s63.claim_1 := by
  intro n m G h
  let p := (spectrum (laplacianMatrix G)).filter (fun x => 0 < x)
  have hc : sgB (adjMatrix G) = b G := count63 G (Equiv.refl _) _ (graph63 G) (fun _ _ => rfl)
  have ld : sgLData (adjMatrix G) (sgB (adjMatrix G)) p := by
    rw [sgLData,lap63,hc]
    refine ⟨split63 _ _ h.1 h.2,?_⟩
    intro x hx
    exact (Multiset.mem_filter.mp hx).2
  have t := (H _ _ _ _ (inc63 G) _ ld).2
  rw [hc,Fintype.card_fin,Fintype.card_fin] at t
  have q : spectrum (lineAdjMatrix G) =
      p.map (fun x => 2-x) + Multiset.replicate (m+b G-n) 2 := by
    rw [flip63,t,Multiset.map_add,Multiset.map_replicate,sub_zero]
  refine ⟨q,?_⟩
  rw [energy,q,Multiset.map_add,Multiset.map_map,Multiset.map_replicate,
    Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul]
  have eq : ((fun x : ℝ => |x|) ∘ (fun x : ℝ => 2-x)) = (fun x => |x-2|) :=
    funext fun x => abs_sub_comm _ _
  rw [eq,abs_of_pos (by norm_num : (2:ℝ) > 0),mul_comm]

private theorem back63 (T : Audit.A3636s63.claim_1) : Audit.A3636.claim_63 := by
  classical
  intro V E _ _ _ _ A H hi p hp
  let e := (Fintype.equivFin V).symm
  obtain ⟨G,eq⟩ := model63 A H hi
  have count := count63 G e A hi.1 eq
  have lap := eqL18 G e A eq
  have line := (compare18 (inc63 G) hi e lap).2
  have co : spectrum (laplacianMatrix G) = p + Multiset.replicate (sgB A) 0 := by
    rw [← lap63,← hp.1,lap,sgSpec,Matrix.charpoly_reindex]
    rfl
  obtain ⟨hz,hf,hn⟩ := remove63 p (sgB A) hp.2
  have sc : laplacianSpectrumCondition G := by
    rw [laplacianSpectrumCondition,co,← count]
    exact ⟨hz,hn⟩
  have t := (T _ _ G sc).1
  rw [flip63,line,co,hf,← count] at t
  have v : sgSpec (Hᵀ * H) = p + Multiset.replicate (Fintype.card E + sgB A - Fintype.card V) 0 := by
    apply Multiset.map_injective (f := fun x : ℝ => 2-x) (by intro x y h;dsimp at h;linarith)
    rw [Multiset.map_add,Multiset.map_replicate,sub_zero]
    exact t
  refine ⟨?_,v⟩
  have sz := card18 _ (lap18 hi)
  have hl := card18 _ (tgram18 H)
  rw [v,Multiset.card_add,Multiset.card_replicate] at hl
  rw [hp.1,Multiset.card_add,Multiset.card_replicate] at sz
  omega

theorem solution : Audit.A3636.claim_63 ↔ Audit.A3636s63.claim_1 := by
  exact ⟨forward63,back63⟩

end Sub.S3636s63
