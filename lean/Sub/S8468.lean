import Mathlib
import Audit.A2192

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8468

open Audit.A2192

open scoped Classical
open Matrix
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

noncomputable def peak (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian) :=
  sSup (Set.range h.eigenvalues)

noncomputable def energy (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ x

theorem le_peak (h : A.IsHermitian) (i : Fin n) : h.eigenvalues i ≤ peak A h :=
  le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩

theorem peak_idx [NeZero n] (h : A.IsHermitian) : ∃ i, h.eigenvalues i = peak A h := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ h.eigenvalues Finset.univ_nonempty
  refine ⟨i,(IsGreatest.csSup_eq (s := Set.range h.eigenvalues) ?_).symm⟩
  exact ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j (Finset.mem_univ _)⟩

theorem peak_shift (h : A.IsHermitian) :
    (peak A h • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef := by
  let U := h.eigenvectorUnitary.val
  have spec : A = U * diagonal h.eigenvalues * Uᴴ := h.spectral_theorem
  have scaled (r : ℝ) : U * diagonal (fun _ : Fin n => r) * Uᴴ =
      r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have d : diagonal (fun _ : Fin n => r) = r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply,Matrix.one_apply]
    rw [d,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show U * Uᴴ = 1 from h.eigenvectorUnitary.property.2]
  have p : (diagonal (fun _ : Fin n => peak A h) - diagonal h.eigenvalues).PosSemidef := by
    rw [diagonal_sub,posSemidef_diagonal_iff]
    exact fun i => sub_nonneg.mpr (le_peak h i)
  have q := p.mul_mul_conjTranspose_same U
  rwa [mul_sub,sub_mul,scaled,← spec] at q

theorem energy_le (h : A.IsHermitian) (x : Fin n → ℝ) :
    energy A x ≤ peak A h * (x ⬝ᵥ x) := by
  have p := (peak_shift h).dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at p
  exact sub_nonneg.mp p

theorem energy_eq (h : A.IsHermitian) (x : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) :
    peak A h = energy A x ↔ A *ᵥ x = peak A h • x := by
  have p := (peak_shift h).dotProduct_mulVec_zero_iff (x := x)
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    hx,mul_one,sub_eq_zero,sub_eq_zero] at p
  exact p.trans eq_comm

theorem normed_eigen (h : A.IsHermitian) (i : Fin n) :
    let u := (h.eigenvectorBasis i).ofLp
    u ⬝ᵥ u = 1 ∧ energy A u = h.eigenvalues i := by
  let u := (h.eigenvectorBasis i).ofLp
  have b := EuclideanSpace.norm_sq_eq (h.eigenvectorBasis i)
  rw [h.eigenvectorBasis.orthonormal.norm_eq_one] at b
  have norm : u ⬝ᵥ u = 1 := by
    simpa [u,dotProduct,Real.norm_eq_abs,sq_abs,pow_two] using b.symm
  exact ⟨norm,by rw [energy,h.mulVec_eigenvectorBasis i,dotProduct_smul,norm,smul_eq_mul,mul_one]⟩

theorem abs_energy (nn : ∀ i j, 0 ≤ A i j) (x : Fin n → ℝ) :
    |energy A x| ≤ energy A (fun i => |x i|) := by
  simp only [energy,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  simp only [abs_mul,abs_of_nonneg (nn i j),le_refl]

theorem abs_is_unit {x : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) :
    (fun i => |x i|) ⬝ᵥ (fun i => |x i|) = 1 := by
  simpa only [dotProduct,← pow_two,sq_abs] using hx

theorem perron_unit [NeZero n] (h : A.IsHermitian) (nn : ∀ i j, 0 ≤ A i j) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ A *ᵥ x = peak A h • x := by
  obtain ⟨i,e⟩ := peak_idx h
  let u := (h.eigenvectorBasis i).ofLp
  let x := fun j => |u j|
  have xn : x ⬝ᵥ x = 1 := abs_is_unit (normed_eigen h i).1
  have lower : peak A h ≤ energy A x := by
    have m : energy A u = peak A h := (normed_eigen h i).2.trans e
    exact m.ge.trans ((le_abs_self _).trans (abs_energy nn u))
  have upper := energy_le h x
  rw [xn,mul_one] at upper
  exact ⟨x,xn,fun _ => abs_nonneg _,(energy_eq h x xn).mp (lower.antisymm upper)⟩

theorem radius_eq_peak [NeZero n] (h : A.IsHermitian) (nn : ∀ i j, 0 ≤ A i j) :
    spectralRadius A = peak A h := by
  let S := {r : ℝ | ∃ μ : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧ r = ‖μ‖}
  have roots (μ : ℂ) : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ↔
      ∃ i, μ = (h.eigenvalues i : ℂ) := by
    rw [Polynomial.IsRoot,h.charpoly_eq,Polynomial.map_prod,Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have member (i : Fin n) : |h.eigenvalues i| ∈ S := by
    exact ⟨_,(roots _).mpr ⟨i,rfl⟩,by rw [Complex.norm_real,Real.norm_eq_abs]⟩
  have upper : peak A h ∈ upperBounds S := by
    rintro _ ⟨μ,m,rfl⟩
    obtain ⟨i,rfl⟩ := (roots μ).mp m
    rw [Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨p,t⟩ := normed_eigen h i
    rw [← t]
    exact (abs_energy nn _).trans (by
      simpa only [abs_is_unit p,mul_one] using energy_le h
        (fun j => |(h.eigenvectorBasis i).ofLp j|))
  obtain ⟨i,e⟩ := peak_idx h
  change sSup S = _
  refine (csSup_le ⟨_,member i⟩ upper).antisymm ?_
  rw [← e]
  exact (le_abs_self _).trans (le_csSup ⟨_,upper⟩ (member i))

variable {G : SimpleGraph (Fin n)} {α β γ : ℝ} {x : Fin n → ℝ}

noncomputable def radiusAt (G : SimpleGraph (Fin n)) (α : ℝ) :=
  spectralRadius (matAα G α)

theorem mat_sym (G : SimpleGraph (Fin n)) (α : ℝ) : (matAα G α).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact (SimpleGraph.isSymm_degMatrix ℝ G).smul α |>.add
    ((SimpleGraph.isSymm_adjMatrix (α := ℝ) G).smul (1-α))

theorem mat_pos (G : SimpleGraph (Fin n)) (ha : 0 ≤ α) (hb : α ≤ 1)
    (i j : Fin n) : 0 ≤ matAα G α i j := by
  simp only [matAα,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine add_nonneg (mul_nonneg ha ?_) (mul_nonneg (sub_nonneg.mpr hb) ?_)
  · simp [matDeg,Matrix.diagonal_apply]; split <;> positivity
  simp [matAdj,SimpleGraph.adjMatrix_apply]; split <;> norm_num

theorem row_formula (G : SimpleGraph (Fin n)) (α : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (matAα G α *ᵥ x) i = α * (G.degree i : ℝ) * x i +
      (1-α) * ∑ j ∈ G.neighborFinset i, x j := by
  rw [matAα,add_mulVec,smul_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    matDeg,mulVec_diagonal,matAdj,G.adjMatrix_mulVec_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem strict_pos {r : ℝ} (hb : α < 1) (con : G.Connected) (ne : x ≠ 0)
    (nn : ∀ i, 0 ≤ x i) (eq : matAα G α *ᵥ x = r • x) : ∀ i, 0 < x i := by
  have step {i j : Fin n} (a : G.Adj i j) (hj : 0 < x j) : 0 < x i := by
    by_contra! hn
    have z := (nn i).antisymm hn
    have p : 0 < ∑ k ∈ G.neighborFinset i, x k :=
      Finset.sum_pos' (fun k _ => nn k) ⟨j,(G.mem_neighborFinset i j).mpr a,hj⟩
    have f := congrFun eq i
    rw [row_formula,Pi.smul_apply,smul_eq_mul,← z,mul_zero,mul_zero,zero_add] at f
    exact (mul_pos (sub_pos.mpr hb) p).ne' f
  have spread {i j : Fin n} (w : G.Walk i j) : 0 < x j → 0 < x i := by
    induction w with
    | nil => exact id
    | cons a _ ih => exact fun t => step a (ih t)
  intro i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  obtain ⟨w⟩ := con.preconnected i j
  exact spread w ((nn j).lt_of_ne (Ne.symm hj))

theorem unit_ne (hx : x ⬝ᵥ x = 1) : x ≠ 0 := by
  intro z; simp [z] at hx

theorem perron [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ matAα G α *ᵥ x = radiusAt G α • x := by
  rw [radiusAt,radius_eq_peak (mat_sym G α) (mat_pos G hα.1 hα.2)]
  exact perron_unit _ (mat_pos G hα.1 hα.2)

theorem value_le [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (un : x ⬝ᵥ x = 1) : energy (matAα G α) x ≤ radiusAt G α := by
  rw [radiusAt,radius_eq_peak (mat_sym G α) (mat_pos G hα.1 hα.2)]
  simpa only [un,mul_one] using energy_le (mat_sym G α) x

theorem value_eq [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (un : x ⬝ᵥ x = 1) :
    radiusAt G α = energy (matAα G α) x ↔ matAα G α *ᵥ x = radiusAt G α • x := by
  rw [radiusAt,radius_eq_peak (mat_sym G α) (mat_pos G hα.1 hα.2)]
  exact energy_eq _ _ un

theorem radius_regular [NeZero n] (reg : G.IsRegularOfDegree G.maxDegree)
    (hα : α ∈ Set.Icc (0:ℝ) 1) : radiusAt G α = G.maxDegree := by
  obtain ⟨x,un,nn,eq⟩ := perron G hα
  have pos : 0 < x ⬝ᵥ 1 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (unit_ne un)
    simpa [dotProduct] using Finset.sum_pos' (s := Finset.univ) (fun i _ => nn i)
      ⟨i,Finset.mem_univ _,(nn i).lt_of_ne (Ne.symm hi)⟩
  have c : matAα G α *ᵥ 1 = (G.maxDegree : ℝ) • (1 : Fin n → ℝ) := by
    funext i
    rw [row_formula]
    simp [reg.degree_eq]
    ring
  have a := congrArg (fun w => x ⬝ᵥ w) c
  change x ⬝ᵥ (matAα G α *ᵥ 1) = x ⬝ᵥ _ at a
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,(mat_sym G α).isSymm.eq,
    eq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at a
  exact mul_right_cancel₀ pos.ne' a

open SimpleGraph
variable {n₀ : ℕ} {T : SimpleGraph (Fin n₀)} {root v w : Fin n₀}

def Below (T : SimpleGraph (Fin n₀)) (root v w : Fin n₀) : Prop :=
  T.Adj v w ∧ T.dist root w = T.dist root v + 1

noncomputable def children (T : SimpleGraph (Fin n₀)) (root v : Fin n₀) : Finset (Fin n₀) :=
  (T.neighborFinset v).filter (fun w => T.dist root w = T.dist root v + 1)

theorem child_mem : w ∈ children T root v ↔ Below T root v w := by
  simp [children,Below]

theorem split_edge (tree : T.IsTree) (e : T.Adj v w) :
    Below T root v w ∨ Below T root w v := by
  rcases tree.dist_eq_dist_add_one_of_adj root e with h|h
  · exact Or.inr ⟨e.symm,h⟩
  exact Or.inl ⟨e,h⟩

theorem parent_unique (tree : T.IsTree) {a b : Fin n₀}
    (ha : Below T root a v) (hb : Below T root b v) : a = b := by
  obtain ⟨p,hp⟩ := tree.connected.exists_walk_length_eq_dist a root
  obtain ⟨q,hq⟩ := tree.connected.exists_walk_length_eq_dist b root
  have e : (Walk.cons ha.1.symm p).length = T.dist v root := by
    rw [Walk.length_cons,hp,dist_comm (u := a),dist_comm (u := v),ha.2]
  have f : (Walk.cons hb.1.symm q).length = T.dist v root := by
    rw [Walk.length_cons,hq,dist_comm (u := b),dist_comm (u := v),hb.2]
  have s := (tree.existsUnique_path v root).unique
    (Walk.isPath_of_length_eq_dist _ e) (Walk.isPath_of_length_eq_dist _ f)
  have t := congrArg (fun r => r.getVert 1) s
  simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using t

theorem has_parent (tree : T.IsTree) (nz : 0 < T.dist root v) :
    ∃ a, Below T root a v := by
  obtain ⟨p,hp⟩ := tree.connected.exists_walk_length_eq_dist v root
  rw [dist_comm] at hp
  have e := Walk.adj_snd (p := p) (by
    intro no
    have := (Walk.length_eq_zero_iff.mpr no)
    omega)
  have le := SimpleGraph.dist_le p.tail
  rw [Walk.length_tail,hp,dist_comm] at le
  exact ⟨p.snd,e.symm,by
    have := tree.dist_eq_dist_add_one_of_adj root e
    omega⟩

theorem neighbor_split (tree : T.IsTree) (pa : Below T root w v) :
    T.neighborFinset v = insert w (children T root v) := by
  ext i
  rw [mem_neighborFinset,Finset.mem_insert,child_mem]
  constructor
  · intro e
    rcases split_edge (root := root) tree e with h|h
    · exact Or.inr h
    exact Or.inl (parent_unique tree h pa)
  rintro (rfl|h)
  · exact pa.1.symm
  exact h.1

theorem no_return (pa : Below T root w v) : w ∉ children T root v := by
  intro h
  have := (child_mem.mp h).2
  have := pa.2
  omega

theorem children_degree (tree : T.IsTree) (p : 0 < T.dist root v) :
    (children T root v).card + 1 = T.degree v := by
  obtain ⟨w,pa⟩ := has_parent tree p
  rw [← T.card_neighborFinset_eq_degree,neighbor_split tree pa,
    Finset.card_insert_of_notMem (no_return pa)]

theorem children_root (tree : T.IsTree) (root : Fin n₀) :
    children T root root = T.neighborFinset root := by
  ext i
  rw [child_mem,mem_neighborFinset]
  refine ⟨And.left,fun e => ?_⟩
  rcases split_edge (root := root) tree e with h|h
  · exact h
  have f := h.2
  rw [dist_self] at f
  omega

theorem radial_sum (tree : T.IsTree) (f : ℕ → ℝ) (root v : Fin n₀) :
    (∑ w ∈ T.neighborFinset v, f (T.dist root w)) =
      (if T.dist root v = 0 then 0 else f (T.dist root v - 1)) +
        (children T root v).card * f (T.dist root v + 1) := by
  have s : (∑ w ∈ children T root v, f (T.dist root w)) =
      (children T root v).card * f (T.dist root v + 1) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun i m => by rw [(child_mem.mp m).2]
  rcases Nat.eq_zero_or_pos (T.dist root v) with e|p
  · have eq := tree.connected.dist_eq_zero_iff.mp e
    subst v
    rw [← children_root tree,dist_self,ite_eq_left rfl,zero_add]
    simpa using s
  obtain ⟨w,pa⟩ := has_parent tree p
  rw [neighbor_split tree pa,Finset.sum_insert (no_return pa),s,ite_eq_right p.ne',
      pa.2,Nat.add_sub_cancel]

-- Radial waves. The extra sine term corrects the degree at the root and leaves.
noncomputable def wave (R θ c : ℝ) (i : ℕ) : ℝ :=
  (Real.sin (((i:ℝ)+1)*θ) + c/R * Real.sin ((i:ℝ)*θ)) / R^i

theorem wave_zero (R θ c : ℝ) : wave R θ c 0 = Real.sin θ := by simp [wave]

theorem wave_top (R θ c : ℝ) (p : 0 < R) :
    R^2 * wave R θ c 1 = (2*R*Real.cos θ+c) * wave R θ c 0 := by
  rw [wave_zero,wave]
  norm_num
  rw [Real.sin_two_mul]
  field_simp

theorem three_sines (a θ : ℝ) :
    Real.sin (a+θ) + Real.sin (a-θ) = 2*Real.cos θ * Real.sin a := by
  rw [Real.sin_add,Real.sin_sub]
  ring

theorem wave_rec (R θ c : ℝ) (p : 0 < R) (i : ℕ) :
    wave R θ c i + R^2 * wave R θ c (i+2) =
      2*R*Real.cos θ * wave R θ c (i+1) := by
  have f (a : ℝ) : Real.sin ((a+2)*θ) + Real.sin (a*θ) =
      2*Real.cos θ * Real.sin ((a+1)*θ) := by
    have e := three_sines ((a+1)*θ) θ
    rw [show (a+1)*θ+θ = (a+2)*θ by ring,show (a+1)*θ-θ=a*θ by ring] at e
    exact e
  unfold wave
  push_cast
  rw [show (i:ℝ)+2+1 = i+1+2 by ring,show (i:ℝ)+1+1 = i+2 by ring,pow_add,pow_succ]
  field_simp
  have t := f ((i:ℝ)+1)
  rw [show (i:ℝ)+1+1 = i+2 by ring] at t
  rw [mul_comm θ ((i:ℝ)+2),mul_comm θ ((i:ℝ)+1+2)]
  linear_combination R*R^i*(R*t + c*f i)

theorem wave_bottom {k : ℕ} (hk : 2 ≤ k) (R : ℝ) (p : 0 < R) :
    wave R (Real.pi / k) 1 k = -wave R (Real.pi / k) 1 (k-1) := by
  let θ := Real.pi / k
  have h : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have e : (k:ℝ)*θ = Real.pi := by unfold θ; field_simp
  change wave R θ 1 k = -wave R θ 1 (k-1)
  unfold wave
  rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,sub_add_cancel,
    show ((k:ℝ)+1)*θ = θ+Real.pi by linarith,
    show ((k:ℝ)-1)*θ = Real.pi-θ by linarith,e,Real.sin_pi,Real.sin_pi_sub,Real.sin_add_pi]
  have scale : R^k = R^(k-1) * R := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [scale]
  field_simp
  ring

theorem wave_positive {k i : ℕ} (hi : i < k) (R : ℝ) (p : 0 < R) :
    0 < wave R (Real.pi / ((k:ℝ)+1)) 0 i := by
  unfold wave
  rw [zero_div,zero_mul,add_zero]
  apply div_pos _ (pow_pos p _)
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have h : (i:ℝ) < k := by exact_mod_cast hi
  nlinarith [mul_pos (sub_pos.mpr h) Real.pi_pos]

theorem wave_vanish (k : ℕ) (R : ℝ) :
    wave R (Real.pi / ((k:ℝ)+1)) 0 k = 0 := by
  unfold wave
  rw [mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]
  simp

variable {d k : ℕ}

theorem bethe_adj (tree : IsBetheTree T root d k) (R θ c : ℝ)
    (pr : 0 < R) (sq : R^2 = d) (leaf : wave R θ c k = -c * wave R θ c (k-1))
    (i : Fin n₀) :
    (∑ j ∈ T.neighborFinset i, wave R θ c (T.dist root j)) =
      (2*R*Real.cos θ + c * ((d:ℝ)+1-T.degree i)) * wave R θ c (T.dist root i) := by
  obtain ⟨hk,_,tr,limit,_,dr,inner,last⟩ := tree
  rw [radial_sum tr]
  by_cases z : T.dist root i = 0
  · have e := tr.connected.dist_eq_zero_iff.mp z
    subst i
    rw [children_root tr,T.card_neighborFinset_eq_degree,dr,dist_self,ite_eq_left rfl,
      zero_add,zero_add,← sq]
    rw [wave_top R θ c pr]
    ring
  have l : 0 < T.dist root i := Nat.pos_of_ne_zero z
  have num := children_degree tr l
  set j := T.dist root i with ej
  rw [ite_eq_right z]
  have recu := wave_rec R θ c pr (j-1)
  rw [show j-1+1 = j by omega,show j-1+2 = j+1 by omega,sq] at recu
  have p := limit i
  by_cases m : j = k-1
  · have e := last i m
    have t : (children T root i).card = 0 := by omega
    rw [t,e]
    rw [show j+1 = k by omega,leaf,← m] at recu
    push_cast
    linarith only [recu]
  have e := inner i l (by omega)
  have t : (children T root i).card = d := by omega
  rw [e,t]
  push_cast
  linarith only [recu]

theorem bethe_degree (tree : IsBetheTree T root d k) (i : Fin n₀) :
    (T.degree i : ℝ) ≤ (d:ℝ) + 1 := by
  obtain ⟨hk,_,tr,limit,_,dr,inner,last⟩ := tree
  norm_cast
  have upper := limit i
  by_cases z : T.dist root i = 0
  · rw [← tr.connected.dist_eq_zero_iff.mp z,dr]
    omega
  by_cases e : T.dist root i = k-1
  · rw [last i e]; omega
  rw [inner i (by omega) (by omega)]

theorem cos_difference (k : ℕ) (hk : 2 ≤ k) :
    0 < Real.cos (Real.pi / ((k:ℝ)+1)) - Real.cos (Real.pi / k) ∧
    Real.cos (Real.pi / ((k:ℝ)+1)) - Real.cos (Real.pi / k) < 10 / (k:ℝ)^3 := by
  let a := Real.pi / ((k:ℝ)+1)
  let b := Real.pi / k
  have pk : 1 < (k:ℝ) := by exact_mod_cast hk
  have k0 : 0 < (k:ℝ) := by linarith
  have pa : 0 < a := by unfold a; positivity
  have ab : a < b := div_lt_div_of_pos_left Real.pi_pos k0 (by linarith)
  have bp : b < Real.pi := (div_lt_self Real.pi_pos pk)
  constructor
  · exact sub_pos.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi pa.le bp.le ab)
  change Real.cos a - Real.cos b < _
  have h : 0 ≤ Real.sin ((b-a)/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith)
  have d1 : Real.sin ((a+b)/2) ≤ b :=
    (Real.sin_le (by linarith)).trans (by linarith)
  have d2 : Real.sin ((b-a)/2) ≤ (b-a)/2 := Real.sin_le (by linarith)
  calc
    _ = 2 * Real.sin ((a+b)/2) * Real.sin ((b-a)/2) := by
      rw [Real.cos_sub_cos,show (a-b)/2 = -((b-a)/2) by ring,Real.sin_neg]
      ring
    _ ≤ 2 * b * ((b-a)/2) := mul_le_mul
      (mul_le_mul_of_nonneg_left d1 (by norm_num)) d2 h (by linarith)
    _ = Real.pi^2 / ((k:ℝ)^2 * (k+1)) := by
      unfold a b
      field_simp
      ring
    _ < 10 / (k:ℝ)^3 := by
      have pi : Real.pi^2 < 10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
      exact (div_lt_div_of_pos_right pi (by positivity)).trans_le
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by nlinarith [sq_nonneg (k:ℝ)]))

theorem left_wave {x : Fin n → ℝ} {r : ℝ} (eq : matAα G α *ᵥ x = r • x) (y : Fin n → ℝ) :
    x ⬝ᵥ matAα G α *ᵥ y = r * (x ⬝ᵥ y) := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,(mat_sym G α).isSymm.eq,eq,
    smul_dotProduct,smul_eq_mul]

theorem wave_upper [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (u : Fin n → ℝ) (p : ∀ i, 0 < u i) (m s : ℝ) (deg : ∀ i, (G.degree i : ℝ) ≤ m)
    (adj : ∀ i, ∑ j ∈ G.neighborFinset i, u j = s * u i) :
    radiusAt G α ≤ α*m + (1-α)*s ∧ (α = 0 → radiusAt G α = s) := by
  obtain ⟨x,un,nn,e⟩ := perron G hα
  obtain ⟨i,h⟩ := Function.ne_iff.mp (unit_ne un)
  have pos : 0 < x ⬝ᵥ u := Finset.sum_pos' (fun j _ => mul_nonneg (nn j) (p j).le)
    ⟨i,Finset.mem_univ _,mul_pos ((nn i).lt_of_ne (Ne.symm h)) (p i)⟩
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [← left_wave e u,dotProduct,dotProduct,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [row_formula,adj,mul_left_comm (α*m + _)]
    apply mul_le_mul_of_nonneg_left _ (nn j)
    rw [add_mul,← mul_assoc (1-α)]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (deg j) hα.1) (p j).le) _
  intro z
  apply mul_right_cancel₀ pos.ne'
  rw [← left_wave e u,dotProduct,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [row_formula,adj,z]
  ring

theorem wave_lower [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (u : Fin n → ℝ) (ne : u ≠ 0) (s : ℝ)
    (adj : ∀ i, ∑ j ∈ G.neighborFinset i, u j = (s - G.degree i) * u i) :
    s ≤ radiusAt G α + radiusAt G (1-α) := by
  have pos : 0 < u ⬝ᵥ u := by
    have nn := dotProduct_star_self_nonneg u
    rw [star_trivial] at nn
    exact nn.lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp ne))
  have eq : matAα G α *ᵥ u + matAα G (1-α) *ᵥ u = s • u := by
    funext i
    rw [Pi.add_apply,row_formula,row_formula,adj,Pi.smul_apply,smul_eq_mul]
    ring
  have le (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
      energy (matAα G b) u ≤ radiusAt G b * (u ⬝ᵥ u) := by
    rw [radiusAt,radius_eq_peak (mat_sym G b) (mat_pos G hb.1 hb.2)]
    exact energy_le _ _
  apply le_of_mul_le_mul_right _ pos
  rw [add_mul]
  have hβ : 1-α ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hα.2,sub_le_self _ hα.1⟩
  have e := add_le_add (le α hα) (le _ hβ)
  rw [energy,energy,← dotProduct_add,eq,dotProduct_smul,smul_eq_mul] at e
  exact e

-- Proposition 18. Use the positive adjacency wave for the upper estimate
-- and the degree-corrected wave for the complementary-parameter estimate.
theorem prove_claim_16 : Audit.A2192.claim_16 := by
  intro n d k T root a hn tree ha hb
  let : NeZero n := ⟨by omega⟩
  let R := Real.sqrt (d:ℝ)
  let u := Real.pi / ((k:ℝ)+1)
  let v := Real.pi / (k:ℝ)
  have hk : 2 ≤ k := tree.1
  have pd : 0 < (d:ℝ) := by exact_mod_cast tree.2.1
  have pk : 1 < (k:ℝ) := by exact_mod_cast hk
  have pos : 0 < R := Real.sqrt_pos_of_pos pd
  have sq : R^2 = d := Real.sq_sqrt pd.le
  have upper (b : ℝ) (h : b ∈ Set.Icc (0:ℝ) 1) :
      radiusAt T b ≤ b*((d:ℝ)+1)+(1-b)*(2*R*Real.cos u) ∧
      (b = 0 → radiusAt T b = 2*R*Real.cos u) := by
    apply wave_upper T h (fun i => wave R u 0 (T.dist root i))
      (fun i => wave_positive (tree.2.2.2.1 i) _ pos) _ _ (bethe_degree tree)
    intro i
    have last : wave R u 0 k = -(0:ℝ)*wave R u 0 (k-1) := by
      rw [neg_zero,zero_mul]; exact wave_vanish _ _
    simpa only [zero_mul,add_zero] using bethe_adj tree R u 0 pos sq last i
  have h : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,hb⟩
  have low : (d:ℝ)+1+2*R*Real.cos v ≤ radiusAt T a + radiusAt T (1-a) := by
    apply wave_lower T h (fun i => wave R v 1 (T.dist root i))
    · intro z
      have zero := congrFun z root
      change wave R v 1 (T.dist root root) = 0 at zero
      rw [dist_self,wave_zero] at zero
      exact (Real.sin_pos_of_pos_of_lt_pi (by unfold v; positivity)
        (show v < Real.pi from div_lt_self Real.pi_pos pk)).ne' zero
    intro i
    have last : wave R v 1 k = -(1:ℝ)*wave R v 1 (k-1) := by
      rw [neg_one_mul]
      exact wave_bottom hk R pos
    rw [bethe_adj tree R v 1 pos sq last i]
    ring
  change radiusAt T a ≤ a*((d:ℝ)+1)+2*(1-a)*R*Real.cos u ∧
      a*((d:ℝ)+1)+2*(1-a)*R*Real.cos v-20*a*R/(k:ℝ)^3 < radiusAt T a
  obtain ⟨first,zero⟩ := upper a h
  have gap : 0 < Real.cos u - Real.cos v ∧ Real.cos u - Real.cos v < 10/(k:ℝ)^3 :=
    cos_difference k hk
  refine ⟨by linarith only [first],?_⟩
  rw [show 20*a*R/(k:ℝ)^3 = 2*(a*R)*(10/(k:ℝ)^3) by ring]
  rcases ha.eq_or_lt with e|pa
  · rw [zero e.symm,← e]
    linarith only [mul_pos pos gap.1]
  have cap := (upper (1-a) ⟨sub_nonneg.mpr hb,sub_le_self _ ha⟩).1
  have strict := mul_lt_mul_of_pos_left gap.2 (mul_pos pa pos)
  linarith only [strict,cap,low]

variable {k₀ : ℕ} {D : Fin k₀ → ℕ}

noncomputable def tier (T : SimpleGraph (Fin n₀)) (root : Fin n₀) (k : ℕ) (v : Fin n₀) :=
  k - 1 - T.dist root v

noncomputable def layer (T : SimpleGraph (Fin n₀)) (root : Fin n₀) (k j : ℕ) :=
  Finset.univ.filter (fun v : Fin n₀ => tier T root k v = j)

theorem layer_mem {j : ℕ} : v ∈ layer T root k₀ j ↔ tier T root k₀ v = j :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem tier_lt (tree : IsGenBetheTree T root k₀ D) (v : Fin n₀) :
    tier T root k₀ v < k₀ := by
  have := tree.1
  unfold tier
  omega

theorem layer_count (tree : IsGenBetheTree T root k₀ D) {j : ℕ} (hj : j < k₀) :
    (layer T root k₀ j).card = levelCount T root k₀ j := by
  unfold levelCount
  congr 1
  ext v
  have h := tree.2.2.1 v
  rw [layer_mem,Finset.mem_filter,and_iff_right (Finset.mem_univ _),tier]
  omega

theorem top_count (tree : IsGenBetheTree T root k₀ D) :
    levelCount T root k₀ (k₀-1) = 1 := by
  unfold levelCount
  have e : Finset.univ.filter (fun v : Fin n₀ => T.dist root v = k₀-1-(k₀-1)) = {root} := by
    ext v
    simp [tree.2.1.connected.dist_eq_zero_iff,eq_comm]
  rw [e,Finset.card_singleton]

theorem layer_exists (tree : IsGenBetheTree T root k₀ D) {j : ℕ} (hj : j < k₀) :
    ∃ i, tier T root k₀ i = j := by
  induction j with
  | zero =>
    obtain ⟨i,hi⟩ := tree.2.2.2.1
    exact ⟨i,by simp [tier,hi]⟩
  | succ j ih =>
    obtain ⟨i,hi⟩ := ih (by omega)
    unfold tier at hi
    have h := tree.2.2.1 i
    obtain ⟨v,p⟩ := has_parent tree.2.1 (show 0 < T.dist root i by omega)
    have t := p.2
    exact ⟨v,by unfold tier; omega⟩

theorem level_pos (tree : IsGenBetheTree T root k₀ D) {j : ℕ} (hj : j < k₀) :
    0 < levelCount T root k₀ j := by
  obtain ⟨i,t⟩ := layer_exists tree hj
  rw [← layer_count tree hj]
  exact Finset.card_pos.mpr ⟨i,by simp [layer,t]⟩

theorem degree_tier (tree : IsGenBetheTree T root k₀ D) {j : ℕ}
    (h : tier T root k₀ v = j) (hj : j < k₀) : T.degree v = D ⟨j,hj⟩ := by
  subst j
  exact tree.2.2.2.2 v hj

theorem child_count (tree : IsGenBetheTree T root k₀ D) (i : Fin n₀) :
    (children T root i).card = T.degree i - (if tier T root k₀ i = k₀-1 then 0 else 1) := by
  by_cases e : T.dist root i = 0
  · have z := tree.2.1.connected.dist_eq_zero_iff.mp e
    subst i
    simp [tier,children_root tree.2.1]
  have t : tier T root k₀ i ≠ k₀-1 := by
    have := tree.1
    unfold tier
    omega
  have f := children_degree tree.2.1 (Nat.pos_of_ne_zero e)
  rw [ite_eq_right t]
  omega

theorem layer_children (tree : IsGenBetheTree T root k₀ D) {j : ℕ}
    (hv : tier T root k₀ v = j+1) :
    levelCount T root k₀ j = levelCount T root k₀ (j+1) * (children T root v).card := by
  have hj : j+1 < k₀ := hv ▸ tier_lt tree v
  have part : layer T root k₀ j = (layer T root k₀ (j+1)).biUnion (children T root) := by
    ext i
    have h := tree.2.2.1 i
    simp only [layer_mem,Finset.mem_biUnion,child_mem,tier]
    constructor
    · intro m
      obtain ⟨u,pa⟩ := has_parent tree.2.1 (show 0 < T.dist root i by omega)
      have e := pa.2
      exact ⟨u,by omega,pa⟩
    rintro ⟨u,hu,p⟩
    have e := p.2
    omega
  have dis : (↑(layer T root k₀ (j+1)) : Set _).PairwiseDisjoint (children T root) := by
    intro a _ b _ ne
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      ne (parent_unique tree.2.1 (child_mem.mp ha) (child_mem.mp hb))
  rw [← layer_count tree (show j < k₀ by omega),← layer_count tree hj,part,
    Finset.card_biUnion dis,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro w hw
  have h := (Finset.mem_filter.mp hw).2
  rw [child_count tree w,child_count tree v,degree_tier tree h hj,degree_tier tree hv hj,h,hv]

theorem counts_mono (tree : IsGenBetheTree T root k₀ D) {j : ℕ} (hj : j+1 < k₀) :
    levelCount T root k₀ (j+1) ≤ levelCount T root k₀ j := by
  obtain ⟨i,e⟩ := layer_exists tree hj
  have p := level_pos tree (show j < k₀ by omega)
  rw [layer_children tree e] at p ⊢
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => by simp [z] at p)

noncomputable def layerRatio (T : SimpleGraph (Fin n₀)) (root : Fin n₀) (k j : ℕ) : ℝ :=
  (levelCount T root k j : ℝ) / levelCount T root k (j+1)

theorem ratio_eq (tree : IsGenBetheTree T root k₀ D) {j : ℕ} (hv : tier T root k₀ v = j+1) :
    layerRatio T root k₀ j = (children T root v).card := by
  have hj : j+1 < k₀ := hv ▸ tier_lt tree v
  have pos : (levelCount T root k₀ (j+1) : ℝ) ≠ 0 := by exact_mod_cast (level_pos tree hj).ne'
  rw [layerRatio,layer_children tree hv,Nat.cast_mul]
  field_simp

open Matrix Polynomial

theorem recur_degree {P Q : Polynomial ℝ} {i : ℕ} (a b : ℝ)
    (p : P.natDegree = i) (q : Q.natDegree = i+1) :
    ((X - C a)*Q - C b * P).natDegree = i+2 := by
  have nz : Q ≠ 0 := by intro z; simp [z] at q
  have high : ((X-C a)*Q).natDegree = i+2 := by
    rw [Polynomial.natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C,q]
    omega
  have low := natDegree_C_mul_le b P
  rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]
  exact high

theorem poly_degree (α : ℝ) (D : Fin k₀ → ℕ) (m : ℕ → ℝ) (i : ℕ) :
    (polyP k₀ D m α i).natDegree = i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [polyP]
  | one => rw [polyP,natDegree_X_sub_C]
  | more i p q =>
    rw [polyP]
    exact recur_degree _ _ p q

theorem poly_ne_zero (α : ℝ) (D : Fin k₀ → ℕ) (m : ℕ → ℝ) (i : ℕ) :
    polyP k₀ D m α i ≠ 0 := by
  cases i with
  | zero => simp [polyP]
  | succ i =>
    intro z
    have h := poly_degree α D m (i+1)
    rw [z,natDegree_zero] at h
    omega

theorem height_det (M : Matrix (Fin n₀) (Fin n₀) (Polynomial ℝ)) (h : Fin n₀ → ℕ)
    (zero : ∀ i j, h j ≤ h i → i ≠ j → M i j = 0) :
    M.det = ∏ i, M i i := by
  rw [Matrix.det_apply,Finset.sum_eq_single (1 : Equiv.Perm (Fin n₀))]
  · simp
  · intro σ _ ne
    have e : ∏ i, M (σ i) i = 0 := by
      by_contra nz
      have low (i : Fin n₀) (diff : σ i ≠ i) : h (σ i) < h i := by
        by_contra! le
        exact nz (Finset.prod_eq_zero (Finset.mem_univ i) (zero _ _ le diff))
      have lt : ∑ i, h (σ i) < ∑ i, h i := by
        apply Finset.sum_lt_sum
        · intro i _
          by_cases eq : σ i = i
          · exact le_of_eq (congrArg h eq)
          exact (low i eq).le
        obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
          by_contra! same; exact ne (Equiv.ext same)
        exact ⟨i,Finset.mem_univ _,low i hi⟩
      exact lt.ne (Equiv.sum_comp σ h)
    rw [e,smul_zero]
  simp

-- Each row combines the original row and the already eliminated rows of its children.
noncomputable def eliminate (T : SimpleGraph (Fin n₀)) (root : Fin n₀)
    (P : ℕ → Polynomial ℝ) (b : Polynomial ℝ) : ℕ → Fin n₀ → Fin n₀ → Polynomial ℝ
  | 0, i => Pi.single i 1
  | j+1, i => Pi.single i (P (j+1)) + b • ∑ w ∈ children T root i, eliminate T root P b j w

theorem elimination_triangular (P : ℕ → Polynomial ℝ) (one : P 0 = 1) (b : Polynomial ℝ)
    (j : ℕ) (i v : Fin n₀) (shallow : T.dist root v ≤ T.dist root i) :
    eliminate T root P b j i v = if v=i then P j else 0 := by
  induction j generalizing i with
  | zero => simp [eliminate,Pi.single_apply,one]
  | succ j ih =>
    have s : ∑ w ∈ children T root i, eliminate T root P b j w v = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      have e := (child_mem.mp hw).2
      have ne : v ≠ w := by intro f; subst w; omega
      rw [ih w (by omega),ite_eq_right ne]
    rw [eliminate,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,s,smul_zero,add_zero,Pi.single_apply]

theorem lower_tier (tree : IsGenBetheTree T root k₀ D) (e : Below T root v w) :
    tier T root k₀ v = tier T root k₀ w + 1 := by
  have hv := tree.2.2.1 v
  have hw := tree.2.2.1 w
  have d := e.2
  unfold tier
  omega

theorem child_response (tree : T.IsTree) (v u : Fin n₀) (a b : Polynomial ℝ) :
    (∑ w ∈ children T root v,
      ((if u=w then a else 0) - (if Below T root u w then b else 0))) =
      (if Below T root v u then a else 0) -
      (if u=v then (children T root v).card * b else 0) := by
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq]
  simp only [child_mem]
  congr 1
  by_cases e : u = v
  · subst u
    rw [ite_eq_left rfl,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (child_mem.mp hi)
  rw [ite_eq_right e]
  exact Finset.sum_eq_zero fun i hi =>
    ite_eq_right (fun h => e (parent_unique tree h (child_mem.mp hi)))

theorem elimination_row (tree : IsGenBetheTree T root k₀ D)
    (P : ℕ → Polynomial ℝ) (b : Polynomial ℝ)
    (M : Matrix (Fin n₀) (Fin n₀) (Polynomial ℝ)) (h₀ : P 0 = 1)
    (h₁ : ∀ v, tier T root k₀ v = 0 → P 1 = M v v)
    (off : ∀ v u, v ≠ u → M v u = if T.Adj v u then -b else 0)
    (recp : ∀ j v, tier T root k₀ v = j+1 →
      P (j+2) = M v v * P (j+1) - b^2 * (children T root v).card * P j)
    (j : ℕ) (v u : Fin n₀) (hv : tier T root k₀ v = j) :
    (eliminate T root P b j v ᵥ* M) u =
      (if u=v then P (j+1) else 0) - (if Below T root u v then b * P j else 0) := by
  have norev {v} (e : Below T root v u) : ¬ Below T root u v := by
    intro h
    have := e.2
    have := h.2
    omega
  induction j generalizing v with
  | zero =>
    rw [eliminate,single_one_vecMul,Matrix.row_apply,h₀,mul_one]
    by_cases e : u = v
    · subst u
      simp [Below,h₁ v hv]
    rw [off v u (Ne.symm e)]
    simp only [ite_eq_right e]
    by_cases a : T.Adj v u
    · have pa : Below T root u v := by
        rcases split_edge (root := root) tree.2.1 a with h|h
        · have := lower_tier tree h; omega
        exact h
      simp [a,pa]
    simp [a,Below,mt SimpleGraph.Adj.symm a]
  | succ j ih =>
    have s : (∑ w ∈ children T root v, (eliminate T root P b j w ᵥ* M) u) =
        (if Below T root v u then P (j+1) else 0) -
          (if u=v then (children T root v).card * (b * P j) else 0) := by
      refine Eq.trans ?_ (child_response tree.2.1 v u (P (j+1)) (b * P j))
      apply Finset.sum_congr rfl
      intro w hw
      have t := lower_tier tree (child_mem.mp hw)
      exact ih w (by omega)
    rw [eliminate,Matrix.add_vecMul,Matrix.single_vecMul,Matrix.smul_vecMul,
      Matrix.sum_vecMul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Finset.sum_apply,
      Matrix.row_apply,s,smul_eq_mul,smul_eq_mul]
    by_cases e : u = v
    · subst u
      rw [recp j v hv]
      simp [Below]
      ring
    rw [off v u (Ne.symm e)]
    simp only [ite_eq_right e]
    by_cases a : T.Adj v u
    · rcases split_edge (root := root) tree.2.1 a with h|h
      · simp [h,a,norev h]; ring
      have no : ¬ Below T root v u := fun p => norev p h
      simp [h,a,no]
      ring
    simp [a,Below,mt SimpleGraph.Adj.symm a]

theorem tier_product (tree : IsGenBetheTree T root k₀ D) (f : ℕ → Polynomial ℝ) :
    ∏ i, f (tier T root k₀ i) =
      ∏ j ∈ Finset.range k₀, (f j) ^ levelCount T root k₀ j := by
  have bound : ∀ i ∈ Finset.univ, tier T root k₀ i ∈ Finset.range k₀ :=
    fun i _ => Finset.mem_range.mpr (tier_lt tree i)
  rw [← Finset.prod_fiberwise_of_maps_to bound]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← layer_count tree (Finset.mem_range.mp hj),← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => congrArg f (Finset.mem_filter.mp hi).2

theorem cancel_levels (P : ℕ → Polynomial ℝ) (c : ℕ → ℕ) (k : ℕ)
    (pos : 0 < k) (one : P 0 = 1) (top : c (k-1) = 1)
    (mono : ∀ i, i+1 < k → c (i+1) ≤ c i) :
    (∏ j ∈ Finset.range k, P (j+1) ^ c j) =
      (∏ j ∈ Finset.range k, P j ^ c j) *
      (P k * ∏ j ∈ Finset.range (k-1), P (j+1) ^ (c j - c (j+1))) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel] at top ⊢
    rw [Finset.prod_range_succ,top,pow_one,Finset.prod_range_succ',one,one_pow,mul_one]
    have e : (∏ j ∈ Finset.range k, P (j+1) ^ c j) =
        (∏ j ∈ Finset.range k, P (j+1) ^ c (j+1)) *
        ∏ j ∈ Finset.range k, P (j+1) ^ (c j-c (j+1)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [← pow_add,Nat.add_sub_of_le (mono i (Nat.succ_lt_succ (Finset.mem_range.mp hi)))]
    rw [e]
    ring

theorem polynomial_determinant (tree : IsGenBetheTree T root k₀ D)
    (P : ℕ → Polynomial ℝ) (b : Polynomial ℝ)
    (M : Matrix (Fin n₀) (Fin n₀) (Polynomial ℝ)) (h₀ : P 0 = 1)
    (nz : ∀ j, P j ≠ 0)
    (h : ∀ v u, (eliminate T root P b (tier T root k₀ v) v ᵥ* M) u =
      (if u=v then P (tier T root k₀ v+1) else 0) -
        (if Below T root u v then b * P (tier T root k₀ v) else 0)) :
    M.det = P k₀ * ∏ j ∈ Finset.range (k₀ - 1),
      P (j+1) ^ (levelCount T root k₀ j - levelCount T root k₀ (j+1)) := by
  let L : Matrix (Fin n₀) (Fin n₀) (Polynomial ℝ) :=
    Matrix.of (fun v => eliminate T root P b (tier T root k₀ v) v)
  have e (v u) (sh : T.dist root u ≤ T.dist root v) :
      L v u = if u=v then P (tier T root k₀ v) else 0 :=
    elimination_triangular P h₀ b _ _ _ sh
  have lh : L.det = ∏ v, P (tier T root k₀ v) := by
    rw [height_det L (T.dist root) (by
      intro i j le ne
      rw [e _ _ le,ite_eq_right ne.symm])]
    exact Finset.prod_congr rfl fun i _ => by rw [e i i le_rfl,ite_eq_left rfl]
  have act (i j) : (L*M) i j =
      (if j=i then P (tier T root k₀ i+1) else 0) -
        (if Below T root j i then b * P (tier T root k₀ i) else 0) := h i j
  have rh : (L*M).det = ∏ v, P (tier T root k₀ v+1) := by
    rw [← det_transpose,height_det _ (T.dist root) (by
      intro i j le ne
      have no : ¬ Below T root i j := fun t => by have := t.2; omega
      rw [transpose_apply,act,ite_eq_right ne,ite_eq_right no,sub_zero])]
    exact Finset.prod_congr rfl fun i _ => by rw [transpose_apply,act]; simp [Below]
  have nonzero : L.det ≠ 0 := by
    rw [lh]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => nz _
  apply mul_left_cancel₀ nonzero
  rw [← Matrix.det_mul,rh,lh,tier_product tree P,tier_product tree (fun i => P (i+1))]
  exact cancel_levels P _ _ (by have := tree.1; omega) h₀ (top_count tree)
    (fun _ hi => counts_mono tree hi)

theorem gen_degree_one (tree : IsGenBetheTree T root k₀ D) (v : Fin n₀)
    (hv : tier T root k₀ v = 0) : T.degree v = 1 := by
  have e : children T root v = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro w hw
    have := lower_tier tree (child_mem.mp hw)
    omega
  have p : 0 < T.dist root v := by
    have := tree.1
    unfold tier at hv
    omega
  rw [← children_degree tree.2.1 p,e,Finset.card_empty]

theorem diag_gen (T : SimpleGraph (Fin n₀)) (a : ℝ) (i : Fin n₀) :
    (matAα T a).charmatrix i i = X - C (a * T.degree i) := by
  rw [charmatrix_apply_eq]
  simp [matAα,matDeg,matAdj,SimpleGraph.adjMatrix_apply]

theorem off_gen (T : SimpleGraph (Fin n₀)) (a : ℝ) (i j : Fin n₀) (ne : i ≠ j) :
    (matAα T a).charmatrix i j = if T.Adj i j then -C (1-a) else 0 := by
  rw [charmatrix_apply_ne _ _ _ ne]
  by_cases p : T.Adj i j <;>
    simp [matAα,matDeg,matAdj,SimpleGraph.adjMatrix_apply,ne,p]

theorem poly_step (tree : IsGenBetheTree T root k₀ D) (a : ℝ) (j : ℕ) (v : Fin n₀)
    (hv : tier T root k₀ v = j+1) :
    let P := polyP k₀ D (layerRatio T root k₀) a
    P (j+2) = (matAα T a).charmatrix v v * P (j+1) -
      (C (1-a))^2 * (children T root v).card * P j := by
  have hj : j+1 < k₀ := hv ▸ tier_lt tree v
  dsimp only
  rw [polyP,diag_gen,degree_tier tree hv hj,ratio_eq tree hv]
  simp only [hj,↓reduceDIte,map_mul,map_pow,map_natCast]

-- Theorem 5. Eliminate rows from the leaves toward the root with polynomial
-- multipliers. This avoids evaluating at a possible zero of an earlier factor.
theorem prove_claim_4 : Audit.A2192.claim_4 := by
  intro n k T r D a tree _ _
  let P := polyP k D (layerRatio T r k) a
  let M := (matAα T a).charmatrix
  have one : P 0 = 1 := by unfold P; rw [polyP]
  have leaf (v) (e : tier T r k v = 0) : P 1 = M v v := by
    unfold P M
    rw [diag_gen,gen_degree_one tree _ e,Nat.cast_one,mul_one,polyP]
  apply polynomial_determinant tree P (C (1-a)) M one (poly_ne_zero _ _ _)
  intro i j
  exact elimination_row tree P (C (1-a)) M one leaf (off_gen T a)
    (poly_step tree a) _ _ _ rfl

end Sub.S8468
