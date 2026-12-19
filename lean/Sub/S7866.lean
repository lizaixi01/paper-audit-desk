import Mathlib
import Audit.A2192

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7866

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

theorem radius_one [NeZero n] (G : SimpleGraph (Fin n)) :
    radiusAt G 1 = G.maxDegree := by
  have b : (1 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have m : matAα G 1 = matDeg G := by simp [matAα]
  apply le_antisymm
  · obtain ⟨x,un,_,eq⟩ := perron G b
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (unit_ne un)
    have p := congrFun eq i
    rw [m,matDeg,mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at p
    rw [← mul_right_cancel₀ (show x i ≠ 0 from hi) p]
    exact_mod_cast G.degree_le_maxDegree i
  obtain ⟨i,hi⟩ := G.exists_maximal_degree_vertex
  let x : Fin n → ℝ := Pi.single i 1
  have u : x ⬝ᵥ x = 1 := by simp [x]
  have bnd := value_le G b u
  rw [m,energy,matDeg,hi] at *
  simpa [x,Matrix.mulVec_diagonal] using bnd

theorem radius_half [NeZero n] (G : SimpleGraph (Fin n)) :
    spectralRadius (matQ G) = 2 * radiusAt G (1/2) := by
  have b : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have m : matQ G = (2:ℝ) • matAα G (1/2) := by
    unfold matQ matAα
    module
  have h : (matQ G).IsHermitian := by
    rw [m,isHermitian_iff_isSymm]
    exact (mat_sym G _).isSymm.smul _
  have nn (i j) : 0 ≤ matQ G i j := by
    rw [m,Matrix.smul_apply,smul_eq_mul]
    exact mul_nonneg (by norm_num) (mat_pos G b.1 b.2 _ _)
  have val (x) : energy (matQ G) x = 2 * energy (matAα G (1/2)) x := by
    rw [m,energy,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]; rfl
  rw [radius_eq_peak h nn]
  apply le_antisymm
  · obtain ⟨x,u,_,e⟩ := perron_unit h nn
    rw [(energy_eq h _ u).mpr e,val]
    exact mul_le_mul_of_nonneg_left (value_le G b u) (by norm_num)
  obtain ⟨x,u,_,e⟩ := perron G b
  rw [(value_eq G b u).mpr e,← val]
  simpa only [u,mul_one] using energy_le h x

theorem radius_zero (G : SimpleGraph (Fin n)) :
    radiusAt G 0 = spectralRadius (matAdj G) := by
  simp [radiusAt,matAα]

theorem full_degree [NeZero n] {i : Fin n} (h : G.IsUniversal i) :
    radiusAt G 1 = ((n-1 : ℕ) : ℝ) := by
  rw [radius_one]
  have a := G.degree_le_maxDegree i
  rw [(G.degree_eq_card_sub_one i).mpr h,Fintype.card_fin] at a
  obtain ⟨j,e⟩ := G.exists_maximal_degree_vertex
  have b := G.degree_lt_card_verts j
  rw [Fintype.card_fin] at b
  exact_mod_cast (show G.maxDegree = n-1 by omega)

-- Theorem 3 includes α=1. K₃ and P₃ both have maximum degree two,
-- yet their adjacency relations are not isomorphic.
theorem refute_claim_3 : ¬ Audit.A2192.claim_3 := by
  intro h
  have g : (⊤ : SimpleGraph (Fin 3)).IsUniversal 0 := fun _ he => he
  have p : (SimpleGraph.pathGraph 3).IsUniversal 1 := by
    intro j ne
    fin_cases j <;> simp [SimpleGraph.pathGraph_adj] at *
  have eq := (full_degree g).trans (full_degree p).symm
  obtain ⟨e⟩ := (h 3 ⊤ 1 (by decide) SimpleGraph.connected_top zero_le_one le_rfl).2.mp eq
  have ne : e.symm 0 ≠ e.symm 2 := e.symm.injective.ne (by decide)
  have bad := e.map_adj_iff.mpr ((SimpleGraph.top_adj _ _).mpr ne)
  simp [SimpleGraph.pathGraph_adj] at bad

theorem mix_energy (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (β γ a b : ℝ)
    (mix : a+b = 1) :
    energy (matAα G (a*β+b*γ)) x =
      a * energy (matAα G β) x + b * energy (matAα G γ) x := by
  have e : matAα G (a*β+b*γ) = a • matAα G β + b • matAα G γ := by
    have c : 1 - (a*β+b*γ) = a*(1-β)+b*(1-γ) := by linarith
    rw [matAα,c,matAα,matAα]
    module
  simp only [e,energy,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem joint_regular [NeZero n] (pos : ∀ i, 0 < x i) (diff : β ≠ γ)
    (e₁ : matAα G β *ᵥ x = radiusAt G β • x)
    (e₂ : matAα G γ *ᵥ x = radiusAt G γ • x) : G.IsRegularOfDegree G.maxDegree := by
  have rel (i : Fin n) : (β-γ) * (G.degree i : ℝ) =
      (1-γ) * radiusAt G β - (1-β) * radiusAt G γ := by
    have a := congrFun e₁ i
    have b := congrFun e₂ i
    rw [row_formula,Pi.smul_apply,smul_eq_mul] at a b
    apply mul_right_cancel₀ (pos i).ne'
    linear_combination (1-γ)*a - (1-β)*b
  obtain ⟨u,hu⟩ := G.exists_maximal_degree_vertex
  intro i
  rw [hu]
  exact_mod_cast mul_left_cancel₀ (sub_ne_zero.mpr diff) ((rel i).trans (rel u).symm)

theorem mix_bound [NeZero n] (G : SimpleGraph (Fin n))
    (p : β ∈ Set.Icc (0:ℝ) 1) (q : γ ∈ Set.Icc (0:ℝ) 1) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (mix : a+b = 1) :
    radiusAt G (a*β+b*γ) ≤ a * radiusAt G β + b * radiusAt G γ ∧
    (G.Connected → β ≠ γ → 0 < a → 0 < b →
      radiusAt G (a*β+b*γ) = a * radiusAt G β + b * radiusAt G γ →
      G.IsRegularOfDegree G.maxDegree) := by
  have u := mul_nonneg ha (sub_nonneg.mpr p.2)
  have v := mul_nonneg hb (sub_nonneg.mpr q.2)
  have t : a*β+b*γ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg ha p.1) (mul_nonneg hb q.1),by linarith⟩
  obtain ⟨x,un,nn,eig⟩ := perron G t
  have form := (value_eq G t un).mpr eig
  rw [mix_energy G x β γ a b mix] at form
  have low := value_le G p un
  have high := value_le G q un
  have l := mul_le_mul_of_nonneg_left low ha
  have r := mul_le_mul_of_nonneg_left high hb
  refine ⟨form.le.trans (add_le_add l r),?_⟩
  intro con ne pa pb eq
  have lt : a*β+b*γ < 1 := by
    rcases p.2.eq_or_lt with e|h
    · have g := q.2.lt_of_ne (by rw [← e]; exact ne.symm)
      have := mul_pos pb (sub_pos.mpr g)
      linarith only [this,u,mix]
    have := mul_pos pa (sub_pos.mpr h)
    linarith only [this,v,mix]
  have pos := strict_pos lt con (unit_ne un) nn eig
  apply joint_regular pos ne
  · apply (value_eq G p un).mp
    apply mul_left_cancel₀ pa.ne'
    linarith only [form,eq,l,r]
  apply (value_eq G q un).mp
  apply mul_left_cancel₀ pb.ne'
  linarith only [form,eq,l,r]

-- Proposition 13. Interpolate on each side of the signless Laplacian.
theorem prove_claim_11 : Audit.A2192.claim_11 := by
  intro n G hn
  let : NeZero n := ⟨by omega⟩
  have half : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  constructor
  · intro a ha hb
    have m := mix_bound G half (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
      (2*a) (1-2*a) (by linarith) (by linarith) (by ring)
    rw [show 2*a*(1/2) + (1-2*a)*0 = a by ring] at m
    rw [radius_half G,← radius_zero G]
    change radiusAt G a ≤ _ ∧ (G.Connected → ¬ G.IsRegularOfDegree G.maxDegree →
      (radiusAt G a = _ ↔ _))
    refine ⟨by linarith only [m.1],?_⟩
    intro con irr
    constructor
    · intro e
      by_contra! bad
      exact irr (m.2 con (by norm_num) (by linarith [ha.lt_of_ne (Ne.symm bad.1)]) (by linarith [hb.lt_of_ne bad.2])
        (by linarith only [e]))
    rintro (rfl|rfl) <;> ring
  intro a ha hb
  have m := mix_bound G half (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
    (2*(1-a)) (2*a-1) (by linarith) (by linarith) (by ring)
  rw [show 2*(1-a)*(1/2)+(2*a-1)*1 = a by ring,radius_one] at m
  rw [radius_half G]
  change radiusAt G a ≤ _ ∧ (G.Connected → ¬ G.IsRegularOfDegree G.maxDegree →
    (radiusAt G a = _ ↔ _))
  refine ⟨by linarith only [m.1],?_⟩
  intro con irr
  constructor
  · intro e
    by_contra! bad
    exact irr (m.2 con (by norm_num) (by linarith [hb.lt_of_ne bad.2]) (by linarith [ha.lt_of_ne (Ne.symm bad.1)])
      (by linarith only [e]))
  rintro (rfl|rfl)
  · ring
  rw [radius_one]
  ring

-- Lemma 14. Use complementary parameters in the midpoint inequality.
theorem prove_claim_12 : Audit.A2192.claim_12 := by
  intro n G a hn ha hb
  let : NeZero n := ⟨by omega⟩
  have p : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,hb⟩
  have q : 1-a ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have m := mix_bound G p q (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1/2)*a+(1/2)*(1-a) = 1/2 by ring] at m
  rw [radius_half]
  change 2 * radiusAt G (1/2) ≤ radiusAt G a + radiusAt G (1-a) ∧
    (G.IsRegularOfDegree _ → radiusAt G a + radiusAt G (1-a) = _) ∧
    (G.Connected → a ≠ 1/2 → radiusAt G a + radiusAt G (1-a) = _ → _)
  refine ⟨by linarith only [m.1],?_,?_⟩
  · intro reg
    rw [radius_regular reg p,radius_regular reg q,radius_regular reg
      (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num,by norm_num⟩)]
    ring
  intro con ne eq
  exact m.2 con (by intro e; exact ne (by linarith)) (by norm_num) (by norm_num) (by linarith only [eq])

-- Proposition 15. Apply the upper bounds to the complementary parameter.
theorem prove_claim_13 : Audit.A2192.claim_13 := by
  intro n G hn
  let : NeZero n := ⟨by omega⟩
  have bound := prove_claim_11 n G hn
  constructor
  · intro a ha hb
    have low := prove_claim_12 n G a hn ha (by linarith)
    have high := (bound.2 (1-a) (by linarith) (by linarith)).1
    refine ⟨by linarith only [low.1,high],?_⟩
    intro con irr
    constructor
    · intro eq
      by_contra ne
      exact irr (low.2.2 con ne (by linarith only [eq,high,low.1]))
    intro eq
    subst a
    rw [radius_half G]
    unfold radiusAt
    ring
  intro a ha hb
  have low := prove_claim_12 n G a hn (by linarith) hb
  have high := (bound.1 (1-a) (by linarith) (by linarith)).1
  refine ⟨by linarith only [low.1,high],?_⟩
  intro con irr
  constructor
  · intro eq
    by_contra ne
    exact irr (low.2.2 con ne (by linarith only [eq,high,low.1]))
  intro eq
  subst a
  rw [radius_half G]
  unfold radiusAt
  ring

open SimpleGraph

theorem transports {r : ℝ} (e : G ≃g G) (eq : matAα G α *ᵥ x = r • x) :
    matAα G α *ᵥ (x ∘ e) = r • (x ∘ e) := by
  have mat (i j : Fin n) : matAα G α (e i) (e j) = matAα G α i j := by
    simp only [matAα,matDeg,matAdj,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply,e.map_adj_iff,e.degree_eq,e.injective.eq_iff]
  funext i
  have t := congrFun eq (e i)
  rw [mulVec,dotProduct,← Equiv.sum_comp e.toEquiv] at t
  change (∑ j, matAα G α (e i) (e j) * x (e j)) = r • x (e i) at t
  simp only [mat] at t
  exact t

theorem invariant_under_reversal [NeZero n] {r : ℝ} (hb : α < 1) (con : G.Connected)
    (e : G ≃g G) (inv : ∀ i, e (e i) = i) (p : ∀ i, 0 < x i)
    (eq : matAα G α *ᵥ x = r • x) (i : Fin n) : x (e i) = x i := by
  let y := x ∘ e
  obtain ⟨m,_,least⟩ := Finset.exists_min_image Finset.univ (fun i => x i / y i)
    Finset.univ_nonempty
  let c := x m / y m
  have py (j) : 0 < y j := p (e j)
  have pc : 0 < c := div_pos (p _) (py _)
  let z := x - c • y
  have nn (j) : 0 ≤ z j := sub_nonneg.mpr ((le_div_iff₀ (py j)).mp (least j (Finset.mem_univ _)))
  have ev : matAα G α *ᵥ z = r • z := by
    unfold z y
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,eq,transports e eq,smul_sub,smul_comm c r]
  have zm : z m = 0 := by
    change x m - x m / y m * y m = 0
    rw [div_mul_cancel₀ _ (py m).ne',sub_self]
  have van : z = 0 := by
    by_contra h
    exact (strict_pos hb con h nn ev m).ne' zm
  have scale (j) : x j = c * x (e j) := congrFun (sub_eq_zero.mp van) j
  have s := scale i
  have t := scale (e i)
  rw [inv] at t
  have a : c * c = 1 := by
    apply mul_right_cancel₀ (p i).ne'
    calc
      _ = c * (c * x i) := mul_assoc _ _ _
      _ = x i := by rw [← t,← s]
      _ = 1 * x i := (one_mul _).symm
  have co : c = 1 := by nlinarith
  simpa [co] using t

theorem path_rev_eq [NeZero n] {r : ℝ} (hb : α < 1)
    (p : ∀ i, 0 < x i) (eq : matAα (pathGraph n) α *ᵥ x = r • x) (i : Fin n) :
    x i.rev = x i := by
  let e : pathGraph n ≃g pathGraph n := ⟨Fin.revPerm,by
    intro a b
    change (pathGraph n).Adj a.rev b.rev ↔ (pathGraph n).Adj a b
    simp only [pathGraph_adj,Fin.val_rev]
    omega⟩
  exact invariant_under_reversal hb (connected_pathGraph.mpr (NeZero.ne _))
    e Fin.rev_rev p eq i

theorem eigen_strict_upper {r m : ℝ} (p : ∀ i, 0 < x i)
    (eq : matAα G α *ᵥ x = r • x) (high : ∀ i, (G.degree i : ℝ) ≤ m)
    (one : ∃ i, (G.degree i : ℝ) < m) : r < m := by
  have row : matAα G α *ᵥ 1 = fun i => (G.degree i : ℝ) := by
    ext i; rw [row_formula]; simp; ring
  have t := congrArg (fun w => x ⬝ᵥ w) row
  change x ⬝ᵥ (matAα G α *ᵥ 1) = x ⬝ᵥ _ at t
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,(mat_sym G α).isSymm.eq,eq,
    smul_dotProduct,smul_eq_mul] at t
  have nonneg : 0 ≤ x ⬝ᵥ 1 := Finset.sum_nonneg fun i _ => by simpa using (p i).le
  have lt : r * (x ⬝ᵥ 1) < m * (x ⬝ᵥ 1) := by
    rw [t,dotProduct,dotProduct,Finset.mul_sum]
    simp only [Pi.one_apply,mul_one]
    apply Finset.sum_lt_sum
    · intro i _; rw [mul_comm m]; exact mul_le_mul_of_nonneg_left (high i) (p i).le
    obtain ⟨i,l⟩ := one
    exact ⟨i,Finset.mem_univ _,by rw [mul_comm m]; exact mul_lt_mul_of_pos_left l (p i)⟩
  exact lt_of_mul_lt_mul_right lt nonneg

theorem path_strict [NeZero n] {r : ℝ} (p : ∀ i, 0 < x i)
    (eq : matAα (pathGraph n) α *ᵥ x = r • x) : r < 2 := by
  apply eigen_strict_upper p eq
  · intro i
    norm_cast
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_contra! bad
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp bad
    simp only [SimpleGraph.mem_neighborFinset,pathGraph_adj] at ha hb hc
    omega
  refine ⟨0,?_⟩
  norm_cast
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_contra! bad
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp bad
  simp only [SimpleGraph.mem_neighborFinset,pathGraph_adj,Fin.val_zero] at hi hj
  omega

theorem path_concave {r : ℝ} (p : ∀ i, 0 < x i) (lt : r < 2) (hb : α < 1)
    (eq : matAα (pathGraph n) α *ᵥ x = r • x) (i : ℕ) (hi : i+2 < n) :
    x ⟨i+2,hi⟩ - x ⟨i+1,by omega⟩ < x ⟨i+1,by omega⟩ - x ⟨i,by omega⟩ := by
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨i+1,by omega⟩
  let c : Fin n := ⟨i+2,hi⟩
  have ne : a ≠ c := by simp [a,c]
  have neigh (M : SimpleGraph (Fin n)) (e : M = pathGraph n) :
      M.neighborFinset b = {a,c} := by
    subst M
    ext j
    simp only [SimpleGraph.mem_neighborFinset,pathGraph_adj,Finset.mem_insert,
      Finset.mem_singleton,Fin.ext_iff,a,b,c]
    omega
  have f := congrFun eq b
  rw [row_formula,← SimpleGraph.card_neighborFinset_eq_degree,neigh _ rfl,Finset.card_pair ne,
    Finset.sum_pair ne,Pi.smul_apply,smul_eq_mul] at f
  push_cast at f
  change x c - x b < x b - x a
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hb.le)
  linarith only [f,mul_lt_mul_of_pos_right lt (p b)]

theorem slope_drop (x : Fin n → ℝ)
    (conc : ∀ (i : ℕ) (h : i+2 < n),
      x ⟨i+2,h⟩ - x ⟨i+1,by omega⟩ < x ⟨i+1,by omega⟩ - x ⟨i,by omega⟩)
    (i j : ℕ) (ij : i < j) (hj : j+1 < n) :
    x ⟨j+1,hj⟩ - x ⟨j,by omega⟩ < x ⟨i+1,by omega⟩ - x ⟨i,by omega⟩ := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst j; exact conc i hj
    exact (conc j hj).trans (ih (by omega) (by omega))

-- Proposition 12. The reflected vector coincides with the original one.
-- Consecutive differences are strictly decreasing across all interior vertices.
theorem prove_claim_10 : Audit.A2192.claim_10 := by
  intro n a x hn _ hb nn eig
  let : NeZero n := ⟨by omega⟩
  obtain ⟨un,eq⟩ := eig
  have unit : x ⬝ᵥ x = 1 := by simpa [dotProduct,pow_two] using un
  have p := strict_pos hb (connected_pathGraph.mpr (by omega)) (unit_ne unit) nn eq
  have sym := path_rev_eq hb p eq
  constructor
  · intro i hi hi' hnext
    let j := n-(i+2)
    have ij : i < j := by unfold j; omega
    have hj : j+1 < n := by unfold j; omega
    have less := slope_drop x (path_concave p (path_strict p eq) hb eq) i j ij hj
    have e₁ : (⟨i,hi'⟩ : Fin n).rev = ⟨j+1,hj⟩ := by
      ext; rw [Fin.val_rev]; dsimp [j]; omega
    have e₂ : (⟨i+1,hnext⟩ : Fin n).rev = ⟨j,by omega⟩ := by
      ext; rw [Fin.val_rev]
    rw [← e₁,← e₂,sym,sym] at less
    linarith
  intro even h₁ h₂
  have e : (⟨n/2,h₂⟩ : Fin n).rev = ⟨n/2-1,h₁⟩ := by
    obtain ⟨k,t⟩ := even
    ext; rw [Fin.val_rev]; simp only; omega
  rw [← e,sym]

end Sub.S7866
