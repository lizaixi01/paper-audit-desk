import Mathlib
import Audit.A7081

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7960

open Audit.A7081

open Matrix Polynomial SimpleGraph
open scoped Classical
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {n m k : ℕ}
abbrev F := RatFunc ℂ
noncomputable def embed := algebraMap ℂ F
noncomputable def t := RatFunc.X (K := ℂ)

noncomputable def resol (H : SimpleGraph V) :=
  Matrix.scalar V t - (adjC H).map embed

theorem char_det (A : Matrix V V ℂ) :
    toRF A.charpoly = (Matrix.scalar V t - A.map embed).det := by
  let f := algebraMap (Polynomial ℂ) F
  have e : f.mapMatrix A.charmatrix = Matrix.scalar V t - A.map embed := by
    ext i j
    by_cases h : i=j <;>
      simp [f,Matrix.scalar_apply,embed,t,h,RatFunc.algebraMap_eq_C]
  rw [← e,← RingHom.map_det]; rfl

theorem t_ne_scalar (a : ℂ) : t - embed a ≠ 0 := by
  have h := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)
  rw [map_sub,RatFunc.algebraMap_C,RatFunc.algebraMap_X] at h
  simpa only [t,embed,RatFunc.algebraMap_eq_C] using h

theorem resol_invertible (H : SimpleGraph V) : IsUnit (resol H).det := by
  rw [resol,← char_det,isUnit_iff_ne_zero]
  exact RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic _).ne_zero

theorem coronal_solve (H : SimpleGraph V) (x : V → F) {z : F}
    (eq : resol H *ᵥ x = fun _ => z) : ∑ i, x i = coronal H * z := by
  have h : x = (resol H)⁻¹ *ᵥ (fun _ => z) := by
    rw [← eq,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (resol_invertible H),one_mulVec]
  rw [h]
  change ∑ i, (_ *ᵥ _) i = (∑ i, ∑ j, (resol H)⁻¹ i j) * z
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]

theorem coronal_ratio (H : SimpleGraph V) (x : V → F) {z : F} (nz : z ≠ 0)
    (eq : resol H *ᵥ x = fun _ => z) : coronal H = (∑ i, x i)/z :=
  (eq_div_iff nz).mpr (coronal_solve H x eq).symm

theorem embed_adj (G : SimpleGraph V) (i j : V) :
    (adjC G).map embed i j = if G.Adj i j then 1 else 0 := by
  by_cases e : G.Adj i j <;> simp [adjC,Matrix.map_apply,SimpleGraph.adjMatrix_apply,e]

theorem adjC_apply (G : SimpleGraph V) (i j : V) :
    adjC G i j = if G.Adj i j then 1 else 0 := by
  by_cases e : G.Adj i j <;> simp [adjC,SimpleGraph.adjMatrix_apply,e]

theorem resol_eq (G : SimpleGraph V) (x : V → F) (i : V) :
    (resol G *ᵥ x) i = t * x i - ∑ j, if G.Adj i j then x j else 0 := by
  rw [resol,sub_mulVec,Pi.sub_apply,Matrix.scalar_apply,Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec,dotProduct,embed_adj,ite_mul,one_mul,zero_mul]

theorem degree_filter (G : SimpleGraph (Fin n)) (i : Fin n) :
    deg G i = (Finset.univ.filter (G.Adj i)).card := by
  simp [deg,Fintype.card_subtype]

theorem regular_trace (G : SimpleGraph (Fin n)) (r : ℕ) (h : IsReg G r) :
    ((adjC G)^2).trace = (n:ℂ)*r := by
  have point (i : Fin n) : ((adjC G)^2) i i = (r : ℂ) := by
    rw [pow_two,Matrix.mul_apply,← h i,degree_filter,← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro j _
    by_cases a : G.Adj i j
    · simp [adjC_apply,a,a.symm]
    simp [adjC_apply,a]
  simp [Matrix.trace,point]

theorem hermitian_moment {A : Matrix V V ℂ} (h : A.IsHermitian) :
    (A^2).trace = (diagonal (RCLike.ofReal ∘ h.eigenvalues : V → ℂ) ^ 2).trace := by
  conv_lhs => rw [h.spectral_theorem,← map_pow,Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle,h.eigenvectorUnitary.property.1,Matrix.one_mul]

theorem regular_value (G : SimpleGraph (Fin n)) (r : ℕ) (reg : IsReg G r) :
    coronal G = (n:F)/(t - (r:F)) := by
  have nz : t - (r:F) ≠ 0 := by simpa using t_ne_scalar (r:ℂ)
  have eq : resol G *ᵥ 1 = fun _ => t - (r:F) := by
    funext i
    rw [resol_eq,← reg i,degree_filter]
    simp only [Pi.one_apply,mul_one,Finset.sum_boole]
  simpa using coronal_ratio G _ nz eq

-- Corollary 7. The second spectral moment determines the regular degree.
theorem prove_claim_4 : Audit.A7081.claim_4 := by
  intro n r s G H gr hs eq
  rw [regular_value G r gr,regular_value H s hs]
  by_cases e : n = 0
  · simp [e]
  have g : (adjC G).IsHermitian := G.isHermitian_adjMatrix ℂ
  have h : (adjC H).IsHermitian := H.isHermitian_adjMatrix ℂ
  have ev := (g.eigenvalues_eq_eigenvalues_iff h).mpr eq
  have t : (n:ℂ)*r = (n:ℂ)*s := by
    rw [← regular_trace G r gr,← regular_trace H s hs,hermitian_moment g,
      hermitian_moment h,ev]
  have same : r = s := by
    exact_mod_cast mul_left_cancel₀ (show (n:ℂ) ≠ 0 by exact_mod_cast e) t
  rw [same]

noncomputable def classProd (q : Fin k → ℕ) : F := ∏ i, ((q i : F) + t)
noncomputable def others (q : Fin k → ℕ) (j : Fin k) : F :=
  ∏ i ∈ Finset.univ.erase j, ((q i : F) + t)
noncomputable def classSum (q : Fin k → ℕ) : F := ∑ j, (q j : F) * others q j

theorem class_sum_nz (q : Fin k → ℕ) (hk : 0 < k) (pos : ∀ i, 0 < q i) :
    classSum q ≠ 0 := by
  let P : Polynomial ℂ := ∑ j, C (q j : ℂ) *
    ∏ i ∈ Finset.univ.erase j, (C (q i : ℂ) + X)
  have p : Polynomial.eval 0 P = k * ∏ i, (q i : ℂ) := by
    have e (j : Fin k) : (q j : ℂ) * ∏ i ∈ Finset.univ.erase j, (q i : ℂ) =
        ∏ i, (q i : ℂ) := Finset.mul_prod_erase _ _ (Finset.mem_univ j)
    unfold P
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul,Polynomial.eval_prod,eval_C,eval_add,eval_X,add_zero,e,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have nz : P ≠ 0 := by
    have u : (k:ℂ) * ∏ i, (q i : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk.ne') (Finset.prod_ne_zero_iff.mpr
        fun i _ => (by exact_mod_cast (pos i).ne'))
    intro z
    rw [z,eval_zero] at p
    exact u p.symm
  have e : algebraMap (Polynomial ℂ) F P = classSum q := by
    simp [P,classSum,others,t]
  exact e ▸ RatFunc.algebraMap_ne_zero nz

theorem class_ratio (q : Fin k → ℕ) (hk : 0 < k) (pos : ∀ i, 0 < q i) :
    coronal (completeMultipartiteGraph (fun i => Fin (q i))) =
      classSum q / (classProd q - classSum q) := by
  let H := completeMultipartiteGraph (fun i => Fin (q i))
  let x := fun v : (Σ i : Fin k, Fin (q i)) => others q v.1
  have total : ∑ v, x v = classSum q := by
    rw [Fintype.sum_sigma]
    simp [x,classSum]
  have eq : resol H *ᵥ x = fun _ => classProd q - classSum q := by
    funext v
    rw [resol_eq,Fintype.sum_sigma]
    have c : (∑ j : Fin k, ∑ i : Fin (q j), if H.Adj v ⟨j,i⟩ then x ⟨j,i⟩ else 0) =
        classSum q - q v.1 * others q v.1 := by
      conv_rhs => rw [classSum,← Finset.sum_erase_add _ _ (Finset.mem_univ v.1),add_sub_cancel_right]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v.1)]
      have z : (∑ i : Fin (q v.1), if H.Adj v ⟨v.1,i⟩ then x ⟨v.1,i⟩ else 0) = 0 := by
        simp [H,completeMultipartiteGraph]
      rw [z,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have ne := Ne.symm (Finset.mem_erase.mp hj).1
      simp [H,completeMultipartiteGraph,ne,x]
    simp only [H,completeMultipartiteGraph,SimpleGraph.comap_adj,SimpleGraph.top_adj] at c ⊢
    rw [c]
    have p : ((q v.1 : F) + t) * others q v.1 = classProd q :=
      Finset.mul_prod_erase _ _ (Finset.mem_univ v.1)
    unfold x
    rw [← p]
    ring
  have e := coronal_solve H x eq
  rw [total] at e
  have nz : classProd q - classSum q ≠ 0 := by
    intro z
    rw [z,mul_zero] at e
    exact class_sum_nz q hk pos e
  exact (eq_div_iff nz).mpr e.symm

-- Mark each choice of a part size by X. Differentiating once counts
-- how many choices in a monomial can serve as the distinguished part.
noncomputable def marked (q : Fin k → ℕ) : Polynomial F :=
  ∏ i : Fin k, (C (q i : F)*X + C t)

theorem expand_marked (q : Fin k → ℕ) :
    marked q = ∑ j ∈ Finset.range (k+1), C ((Cj q j : F)*t^(k-j)) * X^j := by
  rw [marked,Finset.prod_add,Finset.sum_powerset,Finset.card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j _
  rw [Cj,Nat.cast_sum,Finset.sum_mul,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  have h := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,Finset.card_sdiff_of_subset
    (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,h,map_mul,map_pow,
    Nat.cast_prod,map_prod]
  ring

theorem expand_total (q : Fin k → ℕ) :
    classProd q = ∑ i ∈ Finset.range (k+1), (Cj q i : F)*t^(k-i) ∧
    classSum q = ∑ i ∈ Finset.range (k+1), (i:F)*(Cj q i : F)*t^(k-i) := by
  constructor
  · have h := congrArg (Polynomial.eval 1) (expand_marked q)
    simpa [marked,Polynomial.eval_prod,Polynomial.eval_finsetSum,classProd] using h
  have h := congrArg (fun p => Polynomial.eval 1 (Polynomial.derivative p)) (expand_marked q)
  simp only [marked,derivative_prod_finset,derivative_sum,Polynomial.eval_finsetSum,
    derivative_add,derivative_X,derivative_C,add_zero,derivative_C_mul,derivative_X_pow,
    Polynomial.eval_prod,eval_add,eval_mul,eval_X,eval_C,eval_pow,one_pow,mul_one] at h
  unfold classSum others
  simpa only [mul_comm,mul_assoc,mul_left_comm] using h

theorem shift_sums (q : Fin k → ℕ) (hk : 0 < k) :
    classSum q = ∑ j ∈ Finset.Icc 1 k, (j:F)*(Cj q j : F)*t^(k-j) ∧
    classProd q - classSum q =
      t^k - ∑ j ∈ Finset.Icc 2 k, ((j-1:ℕ):F)*(Cj q j : F)*t^(k-j) := by
  obtain ⟨p,s⟩ := expand_total q
  constructor
  · rw [s,← Finset.sum_range_add_sum_Ico _ (show 1 ≤ k+1 by omega),
      show Finset.Ico 1 (k+1) = Finset.Icc 1 k by ext; simp]
    simp
  rw [p,s,← Finset.sum_sub_distrib,← Finset.sum_range_add_sum_Ico _ (show 2 ≤ k+1 by omega),
    show Finset.Ico 2 (k+1) = Finset.Icc 2 k by ext; simp]
  have z : Cj q 0 = 1 := by simp [Cj]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · norm_num [Finset.sum_range_succ,z]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_sub (show 1 ≤ j by have := (Finset.mem_Icc.mp hj).1; omega)]
  push_cast
  ring

-- Proposition 10, both rational-function expressions.
theorem prove_claim_6 : Audit.A7081.claim_6 := by
  intro k q hk pos
  rw [class_ratio q hk pos]
  constructor
  · change _ = ((classProd q / classSum q) - 1)⁻¹
    rw [div_sub_one (class_sum_nz q hk pos),inv_div]
  obtain ⟨p,s⟩ := shift_sums q hk
  rw [s,p]
  rfl

noncomputable def Ppath (n : ℕ) := toRF (charC (pathGraph n))

theorem path_det (n : ℕ) : Ppath n = (resol (pathGraph n)).det := char_det _

theorem path_entry (n : ℕ) (i j : Fin n) :
    resol (pathGraph n) i j =
      (if i=j then t else 0) - (if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0) := by
  rw [resol,Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,embed_adj]
  simp only [SimpleGraph.pathGraph_adj]

theorem path_shift (n : ℕ) :
    (resol (pathGraph (n+1))).submatrix Fin.succ Fin.succ = resol (pathGraph n) := by
  ext i j
  rw [Matrix.submatrix_apply,path_entry,path_entry]
  simp

theorem path_minor (n : ℕ) :
    ((resol (pathGraph (n+2))).submatrix Fin.succ (0 : Fin (n+1)).succ.succAbove).det =
      -Ppath n := by
  let R := resol (pathGraph (n+2))
  let M := R.submatrix Fin.succ (0 : Fin (n+1)).succ.succAbove
  have tt : M.submatrix Fin.succ Fin.succ = resol (pathGraph n) := by
    ext i j
    simp only [M,R,Matrix.submatrix_apply,Fin.succ_succAbove_succ,Fin.succAbove_zero]
    exact congrArg (fun A => A i j) (by
      rw [path_shift (n+1),path_shift n] :
      (((resol (pathGraph (n+2))).submatrix Fin.succ Fin.succ).submatrix
        Fin.succ Fin.succ) = resol (pathGraph n))
  have e (i : Fin n) : M i.succ 0 = 0 := by
    simp [M,R,path_entry]
  have z : M 0 0 = -1 := by simp [M,R,path_entry]
  change M.det = _
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ,Fin.succAbove_zero,tt,z,path_det]
  simp [e]

theorem path_rec (n : ℕ) :
    Ppath (n+2) = t*Ppath (n+1) - Ppath n := by
  have z : resol (pathGraph (n+2)) 0 0 = t := by simp [path_entry]
  have a : resol (pathGraph (n+2)) 0 (0 : Fin (n+1)).succ = -1 := by simp [path_entry]
  have b (i : Fin n) : resol (pathGraph (n+2)) 0 i.succ.succ = 0 := by
    simp [path_entry,Ne.symm (Fin.succ_ne_zero i.succ)]
  rw [path_det,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.succAbove_zero,path_shift,← path_det,path_minor,z,a]
  simp [b,sub_eq_add_neg]

noncomputable def Qpath : ℕ → F
  | 0 => 0
  | n+1 => Ppath n

theorem path_step (j : ℕ) : t*Qpath (j+1) = Qpath j + Qpath (j+2) := by
  cases j with
  | zero =>
    rw [Qpath,Qpath,Qpath,path_det,path_det,Matrix.det_isEmpty,Matrix.det_fin_one]
    simp [path_entry]
  | succ n =>
    rw [Qpath,Qpath,Qpath,path_rec]
    ring

theorem path_neighbors (u : ℕ → F) (first : u 0 = 0) (last : u (n+1) = 0) (i : Fin n) :
    (∑ j : Fin n, if (i.val+1=j.val ∨ j.val+1=i.val) then u (j.val+1) else 0) =
      u i.val + u (i.val+2) := by
  have pair (j : Fin n) : (if (i.val+1=j.val ∨ j.val+1=i.val) then u (j.val+1) else 0) =
      (if j.val+1=i.val then u (j.val+1) else 0) +
      (if j.val = i.val+1 then u (j.val+1) else 0) := by
    by_cases a : i.val+1=j.val
    · have t : j.val+1 ≠ i.val := by omega
      rw [ite_eq_left (Or.inl a),ite_eq_right t,ite_eq_left a.symm,zero_add]
    by_cases b : j.val+1=i.val <;> simp [a,Ne.symm a,b]
  simp_rw [pair]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases a : i.val = 0
    · simp [a,first]
    let p : Fin n := ⟨i.val-1,by omega⟩
    rw [Finset.sum_eq_single p]
    · rw [show p.val+1=i.val by unfold p; simp; omega,ite_eq_left rfl]
    · intro j _ ne
      exact ite_eq_right (show j.val+1 ≠ i.val by
        intro eq; apply ne; apply Fin.ext; change j.val=i.val-1; omega)
    simp
  by_cases b : i.val+1 < n
  · let q : Fin n := ⟨i.val+1,b⟩
    rw [Finset.sum_eq_single q]
    · rw [ite_eq_left (show q.val=i.val+1 from rfl)]
    · intro j _ ne
      exact ite_eq_right (fun e => ne (Fin.ext e))
    simp
  rw [show i.val+2=n+1 by omega,last]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

-- Proposition 11. Solve the path recurrence with zero boundary values
-- at the two fictitious vertices just beyond the endpoints.
theorem prove_claim_7 : Audit.A7081.claim_7 := by
  intro n
  let u := fun j => Ppath n - Qpath j - Qpath (n+1-j)
  have z : u 0 = 0 := by simp [u,Qpath]
  have last : u (n+1) = 0 := by simp [u,Qpath]
  have step (i : Fin n) :
      t * u (i.val+1) - (u i.val + u (i.val+2)) = (t-2)*Ppath n := by
    let j := n-1-i.val
    have a := path_step i.val
    have b := path_step j
    unfold u
    rw [show n+1-(i.val+1) = j+1 by unfold j; omega,
        show n+1-i.val = j+2 by unfold j; omega,
        show n+1-(i.val+2) = j by unfold j; omega]
    linear_combination -a - b
  have eq : resol (pathGraph n) *ᵥ (fun i => u (i.val+1)) =
      fun _ => (t-2)*Ppath n := by
    funext i
    rw [resol_eq]
    simp only [SimpleGraph.pathGraph_adj]
    rw [path_neighbors u z last]
    exact step i
  have sum : ∑ i : Fin n, u (i.val+1) = (n:F) * Ppath n - 2 * ∑ j ∈ Finset.range n, Ppath j := by
    have flip (i : Fin n) : Qpath (n+1-(i.val+1)) = Ppath (Fin.revPerm i).val := by
      rw [Fin.revPerm_apply,Fin.val_rev,show n+1-(i.val+1) = n-(i.val+1)+1 by omega,Qpath]
    have next (i : Fin n) : Qpath (i.val+1) = Ppath i.val := rfl
    simp only [u,next,flip,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [Equiv.sum_comp Fin.revPerm (fun i : Fin n => Ppath i.val),Fin.sum_univ_eq_sum_range]
    ring
  have nz : (t-2)*Ppath n ≠ 0 := mul_ne_zero (by simpa only [map_ofNat] using t_ne_scalar 2)
    (RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic _).ne_zero)
  rw [coronal_ratio _ _ nz eq,sum]
  rfl

noncomputable def bridge (V W : Type) [DecidableEq V] : Matrix V (W × V) F :=
  Matrix.of fun i p => if i=p.2 then -1 else 0

def reorder (V W : Type) : V ⊕ (W × V) ≃ V ⊕ (V × W) :=
  Equiv.sumCongr (Equiv.refl V) (Equiv.prodComm W V)

theorem central_block (G : SimpleGraph V) (H : SimpleGraph W) :
    (Matrix.scalar (V ⊕ (V × W)) t - (coronaAdj G H).map embed).submatrix
      (reorder V W) (reorder V W) =
    Matrix.fromBlocks (resol G) (bridge V W) (bridge V W)ᵀ
      (Matrix.blockDiagonal fun _ : V => resol H) := by
  ext i j
  rcases i with i|⟨p,i⟩ <;> rcases j with j|⟨q,j⟩
  · simp [reorder,coronaAdj,resol,Matrix.scalar_apply,Matrix.diagonal_apply]
  · by_cases e : i=j <;> simp [reorder,coronaAdj,bridge,e,Matrix.scalar_apply]
  · by_cases e : i=j <;> simp [reorder,coronaAdj,bridge,e,Ne.symm,Matrix.scalar_apply,eq_comm]
  by_cases e : i=j <;> by_cases b : p=q <;>
    simp [reorder,coronaAdj,resol,Matrix.scalar_apply,Matrix.blockDiagonal_apply,e,b]

omit [DecidableEq W] in
theorem bridge_contract (D : Matrix W W F) :
    bridge V W * (Matrix.blockDiagonal fun _ : V => D) * (bridge V W)ᵀ =
      Matrix.scalar V (∑ p, ∑ q, D p q) := by
  have b (i : V) (p : W) (j : V) :
      (bridge V W * (Matrix.blockDiagonal fun _ : V => D)) i (p,j) =
        if i=j then -(∑ q, D q p) else 0 := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    by_cases e : i = j <;>
      simp [bridge,Matrix.blockDiagonal_apply,e,Finset.sum_neg_distrib]
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [b]
  simp only [Matrix.transpose_apply,bridge,Matrix.of_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
  by_cases e : i = j
  · subst j
    simp
    exact Finset.sum_comm
  simp [e]

theorem corona_identity (G : SimpleGraph V) (H : SimpleGraph W) :
    toRF (coronaChar G H) = (toRF (charC H)) ^ Fintype.card V *
      Polynomial.aeval (t - coronal H) (charC G) := by
  let D := Matrix.blockDiagonal fun _ : V => resol H
  have inv : D * Matrix.blockDiagonal (fun _ : V => (resol H)⁻¹) = 1 := by
    unfold D
    rw [← Matrix.blockDiagonal_mul,Matrix.mul_nonsing_inv _ (resol_invertible H)]
    exact Matrix.blockDiagonal_one
  have unit : IsUnit D := ⟨⟨_,_,inv,mul_eq_one_comm.mp inv⟩,rfl⟩
  let : Invertible D := unit.invertible
  rw [coronaChar,char_det,← det_submatrix_equiv_self (reorder V W),central_block,
    Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,Matrix.inv_eq_right_inv inv,
    bridge_contract,Matrix.det_blockDiagonal,Finset.prod_const,Finset.card_univ,
    charC,char_det,Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map,
    charC,← Matrix.charpoly_map,Matrix.eval_charpoly]
  have s : Matrix.scalar V (t - coronal H) =
      Matrix.scalar V t - Matrix.scalar V (∑ p, ∑ q, (resol H)⁻¹ p q) :=
    map_sub _ _ _
  rw [s]
  unfold resol embed
  rw [sub_right_comm]

noncomputable def links (V W : Type) : Matrix V W F := Matrix.of fun _ _ => -1

theorem bip_resol (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] :
    resol (completeBipartiteGraph V W) =
    Matrix.fromBlocks (t • (1 : Matrix V V F)) (links V W) (links W V)
      (t • (1 : Matrix W W F)) := by
  ext i j
  rw [resol,Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,embed_adj]
  rcases i with i|i <;> rcases j with j|j <;>
    simp [completeBipartiteGraph,links,Matrix.one_apply]

theorem scale_inv (V : Type) [DecidableEq V] [Fintype V] :
    (t • (1 : Matrix V V F))⁻¹ = t⁻¹ • (1 : Matrix V V F) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,
    mul_inv_cancel₀ (show t ≠ 0 from RatFunc.X_ne_zero),one_smul]

theorem scale_unit (V : Type) [DecidableEq V] [Fintype V] :
    IsUnit (t • (1 : Matrix V V F)).det := by
  rw [Matrix.det_smul,Matrix.det_one,mul_one,isUnit_iff_ne_zero]
  exact pow_ne_zero _ RatFunc.X_ne_zero

theorem card_matrix_det (V : Type) [Fintype V] [DecidableEq V] (z : F) :
    (t • (1 : Matrix V V F) + z • (vecMulVec (1 : V → F) 1)).det =
      t ^ Fintype.card V * (1 + z * t⁻¹ * Fintype.card V) := by
  let U := z • replicateCol Unit (1 : V → F)
  let L := replicateRow Unit (1 : V → F)
  have eq : z • (vecMulVec (1 : V → F) 1) = U * L := by
    ext i j
    simp [U,L,Matrix.mul_apply]
  rw [eq,Matrix.det_add_mul _ _ (scale_unit V),scale_inv,
    Matrix.det_smul,Matrix.det_one,mul_one,Matrix.det_unique (n := Unit)]
  unfold U L
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.replicateRow_mul_replicateCol]
  simp [dotProduct,mul_assoc]

theorem bip_determinant (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    toRF (charC (completeBipartiteGraph (Fin p) (Fin q))) =
      t^(p+q-2) * (t^2 - (p:F)*q) := by
  let : Invertible (t • (1 : Matrix (Fin q) (Fin q) F)) :=
    Matrix.invertibleOfIsUnitDet _ (scale_unit _)
  have link : links (Fin p) (Fin q) * links (Fin q) (Fin p) =
      (q:F) • vecMulVec (1 : Fin p → F) 1 := by
    ext i j
    simp [links,Matrix.mul_apply]
  rw [charC,char_det]
  change (resol (completeBipartiteGraph (Fin p) (Fin q))).det = _
  rw [bip_resol,Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,scale_inv,
    Matrix.det_smul,Matrix.det_one,mul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    link,smul_smul,sub_eq_add_neg,← neg_smul,card_matrix_det,Fintype.card_fin,Fintype.card_fin]
  rw [← mul_assoc,mul_comm (t^q),← pow_add]
  have step : t^(p+q) = t^(p+q-2) * t^2 := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [step]
  have nz : t ≠ 0 := RatFunc.X_ne_zero
  field_simp
  ring

theorem bip_nonzero (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : t^2-(p:F)*q ≠ 0 := by
  have nz : toRF (charC (completeBipartiteGraph (Fin p) (Fin q))) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic _).ne_zero
  rw [bip_determinant p q hp hq] at nz
  exact right_ne_zero_of_mul nz

theorem bip_value (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    coronal (completeBipartiteGraph (Fin p) (Fin q)) =
      (((p+q:ℕ):F)*t + 2*((p*q:ℕ):F)) / (t^2-((p*q:ℕ):F)) := by
  let x : Fin p ⊕ Fin q → F := Sum.elim (fun _ => t+q) (fun _ => t+p)
  have eq : resol (completeBipartiteGraph (Fin p) (Fin q)) *ᵥ x =
      fun _ => t^2 - (p:F)*q := by
    rw [bip_resol,Matrix.fromBlocks_mulVec]
    funext i
    rcases i with i|i <;> simp [x,links,Matrix.smul_mulVec,Matrix.mulVec,dotProduct] <;> ring
  rw [coronal_ratio _ _ (bip_nonzero p q hp hq) eq,Fintype.sum_sum_type]
  simp [x]
  ring

noncomputable def cubic (p q : ℕ) (z : ℂ) : Polynomial ℂ :=
  X^3 - C z * X^2 - C (((p+q+p*q : ℕ):ℂ)) * X + C (((p*q:ℕ):ℂ)*(z-2))

theorem lift_cubic (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (z : ℂ) :
    toRF (cubic p q z) = (t^2-(p:F)*q) *
      ((t - coronal (completeBipartiteGraph (Fin p) (Fin q))) - embed z) := by
  rw [bip_value p q hp hq]
  have ne := bip_nonzero p q hp hq
  simp only [cubic,toRF,map_add,map_sub,map_mul,map_pow,RatFunc.algebraMap_C,
    RatFunc.algebraMap_X,Nat.cast_add,Nat.cast_mul,map_natCast,map_ofNat]
  change t^3 - RatFunc.C z * t^2 - (p+q+(p:F)*q)*t + (p:F)*q*(RatFunc.C z-2) = _
  rw [embed,RatFunc.algebraMap_eq_C]
  field_simp
  ring

theorem cubic_product (G : SimpleGraph (Fin m)) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (d : Fin m → ℂ) (spec : charC G = ∏ i, (X - C (d i))) :
    coronaChar G (completeBipartiteGraph (Fin p) (Fin q)) =
      X^(m*(p+q-2)) * ∏ i, cubic p q (d i) := by
  apply RatFunc.algebraMap_injective ℂ
  let H := completeBipartiteGraph (Fin p) (Fin q)
  have a := corona_identity G H
  rw [spec,Fintype.card_fin,map_prod] at a
  change toRF (coronaChar G H) = _
  rw [a,show toRF (charC H) = _ from bip_determinant p q hp hq,map_mul,map_pow,
    RatFunc.algebraMap_X,map_prod]
  have e (i) : algebraMap (Polynomial ℂ) F (cubic p q (d i)) =
      (t^2-(p:F)*q) * Polynomial.aeval (t-coronal H) (X-C (d i)) := by
    rw [map_sub,Polynomial.aeval_C,Polynomial.aeval_X]
    exact lift_cubic p q hp hq _
  simp_rw [e]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_pow,← pow_mul,Nat.mul_comm (p+q-2),mul_assoc]
  rfl

-- Proposition 8. Polynomial cancellation also covers the balanced case p=q.
theorem prove_claim_5 : Audit.A7081.claim_5 := by
  intro p q hp hq
  refine ⟨bip_value p q hp hq,?_⟩
  intro m G
  have h : (adjC G).IsHermitian := G.isHermitian_adjMatrix ℂ
  let d : Fin m → ℂ := RCLike.ofReal ∘ h.eigenvalues
  have pol := cubic_product G p q hp hq d h.charpoly_eq
  have nz : X^(m*(p+q-2)) * ∏ i, cubic p q (d i) ≠ 0 := by
    rw [← pol]
    exact (Matrix.charpoly_monic _).ne_zero
  unfold specPoly
  rw [pol,Polynomial.roots_mul nz,Polynomial.roots_X_pow,Multiset.nsmul_singleton,
    Polynomial.roots_prod _ _ (right_ne_zero_of_mul nz),charC,h.roots_charpoly_eq_eigenvalues,
    Multiset.bind_map]
  rfl

end Sub.S7960
