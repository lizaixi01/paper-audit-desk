import Mathlib
import Audit.A1671

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11562

open Audit.A1671

open scoped Classical
open Matrix
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

noncomputable def s7866_peak (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian) :=
  sSup (Set.range h.eigenvalues)

noncomputable def s7866_energy (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ x

theorem s7866_le_peak (h : A.IsHermitian) (i : Fin n) : h.eigenvalues i ≤ s7866_peak A h :=
  le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩

theorem s7866_peak_idx [NeZero n] (h : A.IsHermitian) : ∃ i, h.eigenvalues i = s7866_peak A h := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ h.eigenvalues Finset.univ_nonempty
  refine ⟨i,(IsGreatest.csSup_eq (s := Set.range h.eigenvalues) ?_).symm⟩
  exact ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j (Finset.mem_univ _)⟩

theorem s7866_peak_shift (h : A.IsHermitian) :
    (s7866_peak A h • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef := by
  let U := h.eigenvectorUnitary.val
  have spec : A = U * diagonal h.eigenvalues * Uᴴ := h.spectral_theorem
  have scaled (r : ℝ) : U * diagonal (fun _ : Fin n => r) * Uᴴ =
      r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have d : diagonal (fun _ : Fin n => r) = r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply,Matrix.one_apply]
    rw [d,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show U * Uᴴ = 1 from h.eigenvectorUnitary.property.2]
  have p : (diagonal (fun _ : Fin n => s7866_peak A h) - diagonal h.eigenvalues).PosSemidef := by
    rw [diagonal_sub,posSemidef_diagonal_iff]
    exact fun i => sub_nonneg.mpr (s7866_le_peak h i)
  have q := p.mul_mul_conjTranspose_same U
  rwa [mul_sub,sub_mul,scaled,← spec] at q

theorem s7866_energy_le (h : A.IsHermitian) (x : Fin n → ℝ) :
    s7866_energy A x ≤ s7866_peak A h * (x ⬝ᵥ x) := by
  have p := (s7866_peak_shift h).dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at p
  exact sub_nonneg.mp p

theorem s7866_energy_eq (h : A.IsHermitian) (x : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) :
    s7866_peak A h = s7866_energy A x ↔ A *ᵥ x = s7866_peak A h • x := by
  have p := (s7866_peak_shift h).dotProduct_mulVec_zero_iff (x := x)
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    hx,mul_one,sub_eq_zero,sub_eq_zero] at p
  exact p.trans eq_comm

theorem s7866_normed_eigen (h : A.IsHermitian) (i : Fin n) :
    let u := (h.eigenvectorBasis i).ofLp
    u ⬝ᵥ u = 1 ∧ s7866_energy A u = h.eigenvalues i := by
  let u := (h.eigenvectorBasis i).ofLp
  have b := EuclideanSpace.norm_sq_eq (h.eigenvectorBasis i)
  rw [h.eigenvectorBasis.orthonormal.norm_eq_one] at b
  have norm : u ⬝ᵥ u = 1 := by
    simpa [u,dotProduct,Real.norm_eq_abs,sq_abs,pow_two] using b.symm
  exact ⟨norm,by rw [s7866_energy,h.mulVec_eigenvectorBasis i,dotProduct_smul,norm,smul_eq_mul,mul_one]⟩

theorem s7866_abs_energy (nn : ∀ i j, 0 ≤ A i j) (x : Fin n → ℝ) :
    |s7866_energy A x| ≤ s7866_energy A (fun i => |x i|) := by
  simp only [s7866_energy,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  simp only [abs_mul,abs_of_nonneg (nn i j),le_refl]

theorem s7866_abs_is_unit {x : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) :
    (fun i => |x i|) ⬝ᵥ (fun i => |x i|) = 1 := by
  simpa only [dotProduct,← pow_two,sq_abs] using hx

theorem s7866_perron_unit [NeZero n] (h : A.IsHermitian) (nn : ∀ i j, 0 ≤ A i j) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ A *ᵥ x = s7866_peak A h • x := by
  obtain ⟨i,e⟩ := s7866_peak_idx h
  let u := (h.eigenvectorBasis i).ofLp
  let x := fun j => |u j|
  have xn : x ⬝ᵥ x = 1 := s7866_abs_is_unit (s7866_normed_eigen h i).1
  have lower : s7866_peak A h ≤ s7866_energy A x := by
    have m : s7866_energy A u = s7866_peak A h := (s7866_normed_eigen h i).2.trans e
    exact m.ge.trans ((le_abs_self _).trans (s7866_abs_energy nn u))
  have upper := s7866_energy_le h x
  rw [xn,mul_one] at upper
  exact ⟨x,xn,fun _ => abs_nonneg _,(s7866_energy_eq h x xn).mp (lower.antisymm upper)⟩

theorem s7866_radius_eq_peak [NeZero n] (h : A.IsHermitian) (nn : ∀ i j, 0 ≤ A i j) :
    spectralRadius A = s7866_peak A h := by
  let S := {r : ℝ | ∃ μ : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧ r = ‖μ‖}
  have roots (μ : ℂ) : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ↔
      ∃ i, μ = (h.eigenvalues i : ℂ) := by
    rw [Polynomial.IsRoot,h.charpoly_eq,Polynomial.map_prod,Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have member (i : Fin n) : |h.eigenvalues i| ∈ S := by
    exact ⟨_,(roots _).mpr ⟨i,rfl⟩,by rw [Complex.norm_real,Real.norm_eq_abs]⟩
  have upper : s7866_peak A h ∈ upperBounds S := by
    rintro _ ⟨μ,m,rfl⟩
    obtain ⟨i,rfl⟩ := (roots μ).mp m
    rw [Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨p,t⟩ := s7866_normed_eigen h i
    rw [← t]
    exact (s7866_abs_energy nn _).trans (by
      simpa only [s7866_abs_is_unit p,mul_one] using s7866_energy_le h
        (fun j => |(h.eigenvectorBasis i).ofLp j|))
  obtain ⟨i,e⟩ := s7866_peak_idx h
  change sSup S = _
  refine (csSup_le ⟨_,member i⟩ upper).antisymm ?_
  rw [← e]
  exact (le_abs_self _).trans (le_csSup ⟨_,upper⟩ (member i))

variable {G : SimpleGraph (Fin n)} {α β γ : ℝ} {x : Fin n → ℝ}

noncomputable def s7866_radiusAt (G : SimpleGraph (Fin n)) (α : ℝ) :=
  spectralRadius (matAα G α)

theorem s7866_mat_sym (G : SimpleGraph (Fin n)) (α : ℝ) : (matAα G α).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact (SimpleGraph.isSymm_degMatrix ℝ G).smul α |>.add
    ((SimpleGraph.isSymm_adjMatrix (α := ℝ) G).smul (1-α))

theorem s7866_mat_pos (G : SimpleGraph (Fin n)) (ha : 0 ≤ α) (hb : α ≤ 1)
    (i j : Fin n) : 0 ≤ matAα G α i j := by
  simp only [matAα,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine add_nonneg (mul_nonneg ha ?_) (mul_nonneg (sub_nonneg.mpr hb) ?_)
  · simp [matDeg,Matrix.diagonal_apply]; split <;> positivity
  simp [matAdj,SimpleGraph.adjMatrix_apply]; split <;> norm_num

theorem s7866_row_formula (G : SimpleGraph (Fin n)) (α : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (matAα G α *ᵥ x) i = α * (G.degree i : ℝ) * x i +
      (1-α) * ∑ j ∈ G.neighborFinset i, x j := by
  rw [matAα,add_mulVec,smul_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    matDeg,mulVec_diagonal,matAdj,G.adjMatrix_mulVec_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem s7866_strict_pos {r : ℝ} (hb : α < 1) (con : G.Connected) (ne : x ≠ 0)
    (nn : ∀ i, 0 ≤ x i) (eq : matAα G α *ᵥ x = r • x) : ∀ i, 0 < x i := by
  have step {i j : Fin n} (a : G.Adj i j) (hj : 0 < x j) : 0 < x i := by
    by_contra! hn
    have z := (nn i).antisymm hn
    have p : 0 < ∑ k ∈ G.neighborFinset i, x k :=
      Finset.sum_pos' (fun k _ => nn k) ⟨j,(G.mem_neighborFinset i j).mpr a,hj⟩
    have f := congrFun eq i
    rw [s7866_row_formula,Pi.smul_apply,smul_eq_mul,← z,mul_zero,mul_zero,zero_add] at f
    exact (mul_pos (sub_pos.mpr hb) p).ne' f
  have spread {i j : Fin n} (w : G.Walk i j) : 0 < x j → 0 < x i := by
    induction w with
    | nil => exact id
    | cons a _ ih => exact fun t => step a (ih t)
  intro i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  obtain ⟨w⟩ := con.preconnected i j
  exact spread w ((nn j).lt_of_ne (Ne.symm hj))

theorem s7866_unit_ne (hx : x ⬝ᵥ x = 1) : x ≠ 0 := by
  intro z; simp [z] at hx

theorem s7866_perron [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ matAα G α *ᵥ x = s7866_radiusAt G α • x := by
  rw [s7866_radiusAt,s7866_radius_eq_peak (s7866_mat_sym G α) (s7866_mat_pos G hα.1 hα.2)]
  exact s7866_perron_unit _ (s7866_mat_pos G hα.1 hα.2)

theorem s7866_value_le [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (un : x ⬝ᵥ x = 1) : s7866_energy (matAα G α) x ≤ s7866_radiusAt G α := by
  rw [s7866_radiusAt,s7866_radius_eq_peak (s7866_mat_sym G α) (s7866_mat_pos G hα.1 hα.2)]
  simpa only [un,mul_one] using s7866_energy_le (s7866_mat_sym G α) x

theorem s7866_value_eq [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (un : x ⬝ᵥ x = 1) :
    s7866_radiusAt G α = s7866_energy (matAα G α) x ↔ matAα G α *ᵥ x = s7866_radiusAt G α • x := by
  rw [s7866_radiusAt,s7866_radius_eq_peak (s7866_mat_sym G α) (s7866_mat_pos G hα.1 hα.2)]
  exact s7866_energy_eq _ _ un

theorem s7866_radius_regular [NeZero n] (reg : G.IsRegularOfDegree G.maxDegree)
    (hα : α ∈ Set.Icc (0:ℝ) 1) : s7866_radiusAt G α = G.maxDegree := by
  obtain ⟨x,un,nn,eq⟩ := s7866_perron G hα
  have pos : 0 < x ⬝ᵥ 1 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (s7866_unit_ne un)
    simpa [dotProduct] using Finset.sum_pos' (s := Finset.univ) (fun i _ => nn i)
      ⟨i,Finset.mem_univ _,(nn i).lt_of_ne (Ne.symm hi)⟩
  have c : matAα G α *ᵥ 1 = (G.maxDegree : ℝ) • (1 : Fin n → ℝ) := by
    funext i
    rw [s7866_row_formula]
    simp [reg.degree_eq]
    ring
  have a := congrArg (fun w => x ⬝ᵥ w) c
  change x ⬝ᵥ (matAα G α *ᵥ 1) = x ⬝ᵥ _ at a
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,(s7866_mat_sym G α).isSymm.eq,
    eq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at a
  exact mul_right_cancel₀ pos.ne' a

theorem s7866_radius_one [NeZero n] (G : SimpleGraph (Fin n)) :
    s7866_radiusAt G 1 = G.maxDegree := by
  have b : (1 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have m : matAα G 1 = matDeg G := by simp [matAα]
  apply le_antisymm
  · obtain ⟨x,un,_,eq⟩ := s7866_perron G b
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (s7866_unit_ne un)
    have p := congrFun eq i
    rw [m,matDeg,mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at p
    rw [← mul_right_cancel₀ (show x i ≠ 0 from hi) p]
    exact_mod_cast G.degree_le_maxDegree i
  obtain ⟨i,hi⟩ := G.exists_maximal_degree_vertex
  let x : Fin n → ℝ := Pi.single i 1
  have u : x ⬝ᵥ x = 1 := by simp [x]
  have bnd := s7866_value_le G b u
  rw [m,s7866_energy,matDeg,hi] at *
  simpa [x,Matrix.mulVec_diagonal] using bnd

theorem s7866_radius_half [NeZero n] (G : SimpleGraph (Fin n)) :
    spectralRadius (matQ G) = 2 * s7866_radiusAt G (1/2) := by
  have b : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have m : matQ G = (2:ℝ) • matAα G (1/2) := by
    unfold matQ matAα
    module
  have h : (matQ G).IsHermitian := by
    rw [m,isHermitian_iff_isSymm]
    exact (s7866_mat_sym G _).isSymm.smul _
  have nn (i j) : 0 ≤ matQ G i j := by
    rw [m,Matrix.smul_apply,smul_eq_mul]
    exact mul_nonneg (by norm_num) (s7866_mat_pos G b.1 b.2 _ _)
  have val (x) : s7866_energy (matQ G) x = 2 * s7866_energy (matAα G (1/2)) x := by
    rw [m,s7866_energy,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]; rfl
  rw [s7866_radius_eq_peak h nn]
  apply le_antisymm
  · obtain ⟨x,u,_,e⟩ := s7866_perron_unit h nn
    rw [(s7866_energy_eq h _ u).mpr e,val]
    exact mul_le_mul_of_nonneg_left (s7866_value_le G b u) (by norm_num)
  obtain ⟨x,u,_,e⟩ := s7866_perron G b
  rw [(s7866_value_eq G b u).mpr e,← val]
  simpa only [u,mul_one] using s7866_energy_le h x

theorem s7866_radius_zero (G : SimpleGraph (Fin n)) :
    s7866_radiusAt G 0 = spectralRadius (matAdj G) := by
  simp [s7866_radiusAt,matAα]

theorem s7866_mix_energy (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (β γ a b : ℝ)
    (mix : a+b = 1) :
    s7866_energy (matAα G (a*β+b*γ)) x =
      a * s7866_energy (matAα G β) x + b * s7866_energy (matAα G γ) x := by
  have e : matAα G (a*β+b*γ) = a • matAα G β + b • matAα G γ := by
    have c : 1 - (a*β+b*γ) = a*(1-β)+b*(1-γ) := by linarith
    rw [matAα,c,matAα,matAα]
    module
  simp only [e,s7866_energy,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem s7866_joint_regular [NeZero n] (pos : ∀ i, 0 < x i) (diff : β ≠ γ)
    (e₁ : matAα G β *ᵥ x = s7866_radiusAt G β • x)
    (e₂ : matAα G γ *ᵥ x = s7866_radiusAt G γ • x) : G.IsRegularOfDegree G.maxDegree := by
  have rel (i : Fin n) : (β-γ) * (G.degree i : ℝ) =
      (1-γ) * s7866_radiusAt G β - (1-β) * s7866_radiusAt G γ := by
    have a := congrFun e₁ i
    have b := congrFun e₂ i
    rw [s7866_row_formula,Pi.smul_apply,smul_eq_mul] at a b
    apply mul_right_cancel₀ (pos i).ne'
    linear_combination (1-γ)*a - (1-β)*b
  obtain ⟨u,hu⟩ := G.exists_maximal_degree_vertex
  intro i
  rw [hu]
  exact_mod_cast mul_left_cancel₀ (sub_ne_zero.mpr diff) ((rel i).trans (rel u).symm)

theorem s7866_mix_bound [NeZero n] (G : SimpleGraph (Fin n))
    (p : β ∈ Set.Icc (0:ℝ) 1) (q : γ ∈ Set.Icc (0:ℝ) 1) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (mix : a+b = 1) :
    s7866_radiusAt G (a*β+b*γ) ≤ a * s7866_radiusAt G β + b * s7866_radiusAt G γ ∧
    (G.Connected → β ≠ γ → 0 < a → 0 < b →
      s7866_radiusAt G (a*β+b*γ) = a * s7866_radiusAt G β + b * s7866_radiusAt G γ →
      G.IsRegularOfDegree G.maxDegree) := by
  have u := mul_nonneg ha (sub_nonneg.mpr p.2)
  have v := mul_nonneg hb (sub_nonneg.mpr q.2)
  have t : a*β+b*γ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg ha p.1) (mul_nonneg hb q.1),by linarith⟩
  obtain ⟨x,un,nn,eig⟩ := s7866_perron G t
  have form := (s7866_value_eq G t un).mpr eig
  rw [s7866_mix_energy G x β γ a b mix] at form
  have low := s7866_value_le G p un
  have high := s7866_value_le G q un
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
  have pos := s7866_strict_pos lt con (s7866_unit_ne un) nn eig
  apply s7866_joint_regular pos ne
  · apply (s7866_value_eq G p un).mp
    apply mul_left_cancel₀ pa.ne'
    linarith only [form,eq,l,r]
  apply (s7866_value_eq G q un).mp
  apply mul_left_cancel₀ pb.ne'
  linarith only [form,eq,l,r]

-- Proposition 13. Interpolate on each side of the signless Laplacian.
-- 两段上界都包含 α = 1/2。只有等号的刻画要求图连通且非正则，端点 α = 0 和 α = 1 分别在两段内处理。
theorem prove_claim_11 : Audit.A1671.claim_11 := by
  intro n G hn
  let : NeZero n := ⟨by omega⟩
  have half : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  constructor
  · intro a ha hb
    have m := s7866_mix_bound G half (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
      (2*a) (1-2*a) (by linarith) (by linarith) (by ring)
    rw [show 2*a*(1/2) + (1-2*a)*0 = a by ring] at m
    rw [s7866_radius_half G,← s7866_radius_zero G]
    change s7866_radiusAt G a ≤ _ ∧ (G.Connected → ¬ G.IsRegularOfDegree G.maxDegree →
      (s7866_radiusAt G a = _ ↔ _))
    refine ⟨by linarith only [m.1],?_⟩
    intro con irr
    constructor
    · intro e
      by_contra! bad
      exact irr (m.2 con (by norm_num) (by linarith [ha.lt_of_ne (Ne.symm bad.1)]) (by linarith [hb.lt_of_ne bad.2])
        (by linarith only [e]))
    rintro (rfl|rfl) <;> ring
  intro a ha hb
  have m := s7866_mix_bound G half (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
    (2*(1-a)) (2*a-1) (by linarith) (by linarith) (by ring)
  rw [show 2*(1-a)*(1/2)+(2*a-1)*1 = a by ring,s7866_radius_one] at m
  rw [s7866_radius_half G]
  change s7866_radiusAt G a ≤ _ ∧ (G.Connected → ¬ G.IsRegularOfDegree G.maxDegree →
    (s7866_radiusAt G a = _ ↔ _))
  refine ⟨by linarith only [m.1],?_⟩
  intro con irr
  constructor
  · intro e
    by_contra! bad
    exact irr (m.2 con (by norm_num) (by linarith [hb.lt_of_ne bad.2]) (by linarith [ha.lt_of_ne (Ne.symm bad.1)])
      (by linarith only [e]))
  rintro (rfl|rfl)
  · ring
  rw [s7866_radius_one]
  ring

-- Lemma 14. Use complementary parameters in the midpoint inequality.
-- 正则图给出等号。反推正则性时需要图连通且 α ≠ 1/2，以排除两个互补参数重合的情形。
theorem prove_claim_12 : Audit.A1671.claim_12 := by
  intro n G a hn ha hb
  let : NeZero n := ⟨by omega⟩
  have p : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,hb⟩
  have q : 1-a ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have m := s7866_mix_bound G p q (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1/2)*a+(1/2)*(1-a) = 1/2 by ring] at m
  rw [s7866_radius_half]
  change 2 * s7866_radiusAt G (1/2) ≤ s7866_radiusAt G a + s7866_radiusAt G (1-a) ∧
    (G.IsRegularOfDegree _ → s7866_radiusAt G a + s7866_radiusAt G (1-a) = _) ∧
    (G.Connected → a ≠ 1/2 → s7866_radiusAt G a + s7866_radiusAt G (1-a) = _ → _)
  refine ⟨by linarith only [m.1],?_,?_⟩
  · intro reg
    rw [s7866_radius_regular reg p,s7866_radius_regular reg q,s7866_radius_regular reg
      (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num,by norm_num⟩)]
    ring
  intro con ne eq
  exact m.2 con (by intro e; exact ne (by linarith)) (by norm_num) (by norm_num) (by linarith only [eq])

-- Proposition 15. Apply the upper bounds to the complementary parameter.
-- 两段都用互补参数的上界。连通且非正则时，等号只在公共端点 α = 1/2 成立。
theorem prove_claim_13 : Audit.A1671.claim_13 := by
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
    rw [s7866_radius_half G]
    unfold s7866_radiusAt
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
  rw [s7866_radius_half G]
  unfold s7866_radiusAt
  ring

open SimpleGraph

theorem s7866_transports {r : ℝ} (e : G ≃g G) (eq : matAα G α *ᵥ x = r • x) :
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

theorem s7866_invariant_under_reversal [NeZero n] {r : ℝ} (hb : α < 1) (con : G.Connected)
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
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,eq,s7866_transports e eq,smul_sub,smul_comm c r]
  have zm : z m = 0 := by
    change x m - x m / y m * y m = 0
    rw [div_mul_cancel₀ _ (py m).ne',sub_self]
  have van : z = 0 := by
    by_contra h
    exact (s7866_strict_pos hb con h nn ev m).ne' zm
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

theorem s7866_path_rev_eq [NeZero n] {r : ℝ} (hb : α < 1)
    (p : ∀ i, 0 < x i) (eq : matAα (pathGraph n) α *ᵥ x = r • x) (i : Fin n) :
    x i.rev = x i := by
  let e : pathGraph n ≃g pathGraph n := ⟨Fin.revPerm,by
    intro a b
    change (pathGraph n).Adj a.rev b.rev ↔ (pathGraph n).Adj a b
    simp only [pathGraph_adj,Fin.val_rev]
    omega⟩
  exact s7866_invariant_under_reversal hb (connected_pathGraph.mpr (NeZero.ne _))
    e Fin.rev_rev p eq i

theorem s7866_eigen_strict_upper {r m : ℝ} (p : ∀ i, 0 < x i)
    (eq : matAα G α *ᵥ x = r • x) (high : ∀ i, (G.degree i : ℝ) ≤ m)
    (one : ∃ i, (G.degree i : ℝ) < m) : r < m := by
  have row : matAα G α *ᵥ 1 = fun i => (G.degree i : ℝ) := by
    ext i; rw [s7866_row_formula]; simp; ring
  have t := congrArg (fun w => x ⬝ᵥ w) row
  change x ⬝ᵥ (matAα G α *ᵥ 1) = x ⬝ᵥ _ at t
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,(s7866_mat_sym G α).isSymm.eq,eq,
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

theorem s7866_path_strict [NeZero n] {r : ℝ} (p : ∀ i, 0 < x i)
    (eq : matAα (pathGraph n) α *ᵥ x = r • x) : r < 2 := by
  apply s7866_eigen_strict_upper p eq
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

theorem s7866_path_concave {r : ℝ} (p : ∀ i, 0 < x i) (lt : r < 2) (hb : α < 1)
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
  rw [s7866_row_formula,← SimpleGraph.card_neighborFinset_eq_degree,neigh _ rfl,Finset.card_pair ne,
    Finset.sum_pair ne,Pi.smul_apply,smul_eq_mul] at f
  push_cast at f
  change x c - x b < x b - x a
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hb.le)
  linarith only [f,mul_lt_mul_of_pos_right lt (p b)]

theorem s7866_slope_drop (x : Fin n → ℝ)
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
-- 条件要求 n ≥ 1 且 α < 1。n = 1 时没有相邻项需要比较，偶数阶中心两项由反射对称性处理。
theorem prove_claim_10 : Audit.A1671.claim_10 := by
  intro n a x hn _ hb nn eig
  let : NeZero n := ⟨by omega⟩
  obtain ⟨un,eq⟩ := eig
  have unit : x ⬝ᵥ x = 1 := by simpa [dotProduct,pow_two] using un
  have p := s7866_strict_pos hb (connected_pathGraph.mpr (by omega)) (s7866_unit_ne unit) nn eq
  have sym := s7866_path_rev_eq hb p eq
  constructor
  · intro i hi hi' hnext
    let j := n-(i+2)
    have ij : i < j := by unfold j; omega
    have hj : j+1 < n := by unfold j; omega
    have less := s7866_slope_drop x (s7866_path_concave p (s7866_path_strict p eq) hb eq) i j ij hj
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

open Audit.A1671

open scoped Classical
open Matrix

noncomputable def s8468_peak (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian) :=
  sSup (Set.range h.eigenvalues)

noncomputable def s8468_energy (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ x

theorem s8468_le_peak (h : A.IsHermitian) (i : Fin n) : h.eigenvalues i ≤ s8468_peak A h :=
  le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩

theorem s8468_peak_idx [NeZero n] (h : A.IsHermitian) : ∃ i, h.eigenvalues i = s8468_peak A h := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ h.eigenvalues Finset.univ_nonempty
  refine ⟨i,(IsGreatest.csSup_eq (s := Set.range h.eigenvalues) ?_).symm⟩
  exact ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j (Finset.mem_univ _)⟩

theorem s8468_peak_shift (h : A.IsHermitian) :
    (s8468_peak A h • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef := by
  let U := h.eigenvectorUnitary.val
  have spec : A = U * diagonal h.eigenvalues * Uᴴ := h.spectral_theorem
  have scaled (r : ℝ) : U * diagonal (fun _ : Fin n => r) * Uᴴ =
      r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have d : diagonal (fun _ : Fin n => r) = r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply,Matrix.one_apply]
    rw [d,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show U * Uᴴ = 1 from h.eigenvectorUnitary.property.2]
  have p : (diagonal (fun _ : Fin n => s8468_peak A h) - diagonal h.eigenvalues).PosSemidef := by
    rw [diagonal_sub,posSemidef_diagonal_iff]
    exact fun i => sub_nonneg.mpr (s8468_le_peak h i)
  have q := p.mul_mul_conjTranspose_same U
  rwa [mul_sub,sub_mul,scaled,← spec] at q

theorem s8468_energy_le (h : A.IsHermitian) (x : Fin n → ℝ) :
    s8468_energy A x ≤ s8468_peak A h * (x ⬝ᵥ x) := by
  have p := (s8468_peak_shift h).dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at p
  exact sub_nonneg.mp p

theorem s8468_energy_eq (h : A.IsHermitian) (x : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) :
    s8468_peak A h = s8468_energy A x ↔ A *ᵥ x = s8468_peak A h • x := by
  have p := (s8468_peak_shift h).dotProduct_mulVec_zero_iff (x := x)
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    hx,mul_one,sub_eq_zero,sub_eq_zero] at p
  exact p.trans eq_comm

theorem s8468_normed_eigen (h : A.IsHermitian) (i : Fin n) :
    let u := (h.eigenvectorBasis i).ofLp
    u ⬝ᵥ u = 1 ∧ s8468_energy A u = h.eigenvalues i := by
  let u := (h.eigenvectorBasis i).ofLp
  have b := EuclideanSpace.norm_sq_eq (h.eigenvectorBasis i)
  rw [h.eigenvectorBasis.orthonormal.norm_eq_one] at b
  have norm : u ⬝ᵥ u = 1 := by
    simpa [u,dotProduct,Real.norm_eq_abs,sq_abs,pow_two] using b.symm
  exact ⟨norm,by rw [s8468_energy,h.mulVec_eigenvectorBasis i,dotProduct_smul,norm,smul_eq_mul,mul_one]⟩

theorem s8468_abs_energy (nn : ∀ i j, 0 ≤ A i j) (x : Fin n → ℝ) :
    |s8468_energy A x| ≤ s8468_energy A (fun i => |x i|) := by
  simp only [s8468_energy,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  simp only [abs_mul,abs_of_nonneg (nn i j),le_refl]

theorem s8468_abs_is_unit {x : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) :
    (fun i => |x i|) ⬝ᵥ (fun i => |x i|) = 1 := by
  simpa only [dotProduct,← pow_two,sq_abs] using hx

theorem s8468_perron_unit [NeZero n] (h : A.IsHermitian) (nn : ∀ i j, 0 ≤ A i j) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ A *ᵥ x = s8468_peak A h • x := by
  obtain ⟨i,e⟩ := s8468_peak_idx h
  let u := (h.eigenvectorBasis i).ofLp
  let x := fun j => |u j|
  have xn : x ⬝ᵥ x = 1 := s8468_abs_is_unit (s8468_normed_eigen h i).1
  have lower : s8468_peak A h ≤ s8468_energy A x := by
    have m : s8468_energy A u = s8468_peak A h := (s8468_normed_eigen h i).2.trans e
    exact m.ge.trans ((le_abs_self _).trans (s8468_abs_energy nn u))
  have upper := s8468_energy_le h x
  rw [xn,mul_one] at upper
  exact ⟨x,xn,fun _ => abs_nonneg _,(s8468_energy_eq h x xn).mp (lower.antisymm upper)⟩

theorem s8468_radius_eq_peak [NeZero n] (h : A.IsHermitian) (nn : ∀ i j, 0 ≤ A i j) :
    spectralRadius A = s8468_peak A h := by
  let S := {r : ℝ | ∃ μ : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧ r = ‖μ‖}
  have roots (μ : ℂ) : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ↔
      ∃ i, μ = (h.eigenvalues i : ℂ) := by
    rw [Polynomial.IsRoot,h.charpoly_eq,Polynomial.map_prod,Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have member (i : Fin n) : |h.eigenvalues i| ∈ S := by
    exact ⟨_,(roots _).mpr ⟨i,rfl⟩,by rw [Complex.norm_real,Real.norm_eq_abs]⟩
  have upper : s8468_peak A h ∈ upperBounds S := by
    rintro _ ⟨μ,m,rfl⟩
    obtain ⟨i,rfl⟩ := (roots μ).mp m
    rw [Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨p,t⟩ := s8468_normed_eigen h i
    rw [← t]
    exact (s8468_abs_energy nn _).trans (by
      simpa only [s8468_abs_is_unit p,mul_one] using s8468_energy_le h
        (fun j => |(h.eigenvectorBasis i).ofLp j|))
  obtain ⟨i,e⟩ := s8468_peak_idx h
  change sSup S = _
  refine (csSup_le ⟨_,member i⟩ upper).antisymm ?_
  rw [← e]
  exact (le_abs_self _).trans (le_csSup ⟨_,upper⟩ (member i))

noncomputable def s8468_radiusAt (G : SimpleGraph (Fin n)) (α : ℝ) :=
  spectralRadius (matAα G α)

theorem s8468_mat_sym (G : SimpleGraph (Fin n)) (α : ℝ) : (matAα G α).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact (SimpleGraph.isSymm_degMatrix ℝ G).smul α |>.add
    ((SimpleGraph.isSymm_adjMatrix (α := ℝ) G).smul (1-α))

theorem s8468_mat_pos (G : SimpleGraph (Fin n)) (ha : 0 ≤ α) (hb : α ≤ 1)
    (i j : Fin n) : 0 ≤ matAα G α i j := by
  simp only [matAα,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine add_nonneg (mul_nonneg ha ?_) (mul_nonneg (sub_nonneg.mpr hb) ?_)
  · simp [matDeg,Matrix.diagonal_apply]; split <;> positivity
  simp [matAdj,SimpleGraph.adjMatrix_apply]; split <;> norm_num

theorem s8468_row_formula (G : SimpleGraph (Fin n)) (α : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (matAα G α *ᵥ x) i = α * (G.degree i : ℝ) * x i +
      (1-α) * ∑ j ∈ G.neighborFinset i, x j := by
  rw [matAα,add_mulVec,smul_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    matDeg,mulVec_diagonal,matAdj,G.adjMatrix_mulVec_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem s8468_strict_pos {r : ℝ} (hb : α < 1) (con : G.Connected) (ne : x ≠ 0)
    (nn : ∀ i, 0 ≤ x i) (eq : matAα G α *ᵥ x = r • x) : ∀ i, 0 < x i := by
  have step {i j : Fin n} (a : G.Adj i j) (hj : 0 < x j) : 0 < x i := by
    by_contra! hn
    have z := (nn i).antisymm hn
    have p : 0 < ∑ k ∈ G.neighborFinset i, x k :=
      Finset.sum_pos' (fun k _ => nn k) ⟨j,(G.mem_neighborFinset i j).mpr a,hj⟩
    have f := congrFun eq i
    rw [s8468_row_formula,Pi.smul_apply,smul_eq_mul,← z,mul_zero,mul_zero,zero_add] at f
    exact (mul_pos (sub_pos.mpr hb) p).ne' f
  have spread {i j : Fin n} (w : G.Walk i j) : 0 < x j → 0 < x i := by
    induction w with
    | nil => exact id
    | cons a _ ih => exact fun t => step a (ih t)
  intro i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  obtain ⟨w⟩ := con.preconnected i j
  exact spread w ((nn j).lt_of_ne (Ne.symm hj))

theorem s8468_unit_ne (hx : x ⬝ᵥ x = 1) : x ≠ 0 := by
  intro z; simp [z] at hx

theorem s8468_perron [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ matAα G α *ᵥ x = s8468_radiusAt G α • x := by
  rw [s8468_radiusAt,s8468_radius_eq_peak (s8468_mat_sym G α) (s8468_mat_pos G hα.1 hα.2)]
  exact s8468_perron_unit _ (s8468_mat_pos G hα.1 hα.2)

theorem s8468_value_le [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (un : x ⬝ᵥ x = 1) : s8468_energy (matAα G α) x ≤ s8468_radiusAt G α := by
  rw [s8468_radiusAt,s8468_radius_eq_peak (s8468_mat_sym G α) (s8468_mat_pos G hα.1 hα.2)]
  simpa only [un,mul_one] using s8468_energy_le (s8468_mat_sym G α) x

theorem s8468_value_eq [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (un : x ⬝ᵥ x = 1) :
    s8468_radiusAt G α = s8468_energy (matAα G α) x ↔ matAα G α *ᵥ x = s8468_radiusAt G α • x := by
  rw [s8468_radiusAt,s8468_radius_eq_peak (s8468_mat_sym G α) (s8468_mat_pos G hα.1 hα.2)]
  exact s8468_energy_eq _ _ un

theorem s8468_radius_regular [NeZero n] (reg : G.IsRegularOfDegree G.maxDegree)
    (hα : α ∈ Set.Icc (0:ℝ) 1) : s8468_radiusAt G α = G.maxDegree := by
  obtain ⟨x,un,nn,eq⟩ := s8468_perron G hα
  have pos : 0 < x ⬝ᵥ 1 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (s8468_unit_ne un)
    simpa [dotProduct] using Finset.sum_pos' (s := Finset.univ) (fun i _ => nn i)
      ⟨i,Finset.mem_univ _,(nn i).lt_of_ne (Ne.symm hi)⟩
  have c : matAα G α *ᵥ 1 = (G.maxDegree : ℝ) • (1 : Fin n → ℝ) := by
    funext i
    rw [s8468_row_formula]
    simp [reg.degree_eq]
    ring
  have a := congrArg (fun w => x ⬝ᵥ w) c
  change x ⬝ᵥ (matAα G α *ᵥ 1) = x ⬝ᵥ _ at a
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,(s8468_mat_sym G α).isSymm.eq,
    eq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at a
  exact mul_right_cancel₀ pos.ne' a

open SimpleGraph
variable {n₀ : ℕ} {T : SimpleGraph (Fin n₀)} {root v w : Fin n₀}

def s8468_Below (T : SimpleGraph (Fin n₀)) (root v w : Fin n₀) : Prop :=
  T.Adj v w ∧ T.dist root w = T.dist root v + 1

noncomputable def s8468_children (T : SimpleGraph (Fin n₀)) (root v : Fin n₀) : Finset (Fin n₀) :=
  (T.neighborFinset v).filter (fun w => T.dist root w = T.dist root v + 1)

theorem s8468_child_mem : w ∈ s8468_children T root v ↔ s8468_Below T root v w := by
  simp [s8468_children,s8468_Below]

theorem s8468_split_edge (tree : T.IsTree) (e : T.Adj v w) :
    s8468_Below T root v w ∨ s8468_Below T root w v := by
  rcases tree.dist_eq_dist_add_one_of_adj root e with h|h
  · exact Or.inr ⟨e.symm,h⟩
  exact Or.inl ⟨e,h⟩

theorem s8468_parent_unique (tree : T.IsTree) {a b : Fin n₀}
    (ha : s8468_Below T root a v) (hb : s8468_Below T root b v) : a = b := by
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

theorem s8468_has_parent (tree : T.IsTree) (nz : 0 < T.dist root v) :
    ∃ a, s8468_Below T root a v := by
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

theorem s8468_neighbor_split (tree : T.IsTree) (pa : s8468_Below T root w v) :
    T.neighborFinset v = insert w (s8468_children T root v) := by
  ext i
  rw [mem_neighborFinset,Finset.mem_insert,s8468_child_mem]
  constructor
  · intro e
    rcases s8468_split_edge (root := root) tree e with h|h
    · exact Or.inr h
    exact Or.inl (s8468_parent_unique tree h pa)
  rintro (rfl|h)
  · exact pa.1.symm
  exact h.1

theorem s8468_no_return (pa : s8468_Below T root w v) : w ∉ s8468_children T root v := by
  intro h
  have := (s8468_child_mem.mp h).2
  have := pa.2
  omega

theorem s8468_children_degree (tree : T.IsTree) (p : 0 < T.dist root v) :
    (s8468_children T root v).card + 1 = T.degree v := by
  obtain ⟨w,pa⟩ := s8468_has_parent tree p
  rw [← T.card_neighborFinset_eq_degree,s8468_neighbor_split tree pa,
    Finset.card_insert_of_notMem (s8468_no_return pa)]

theorem s8468_children_root (tree : T.IsTree) (root : Fin n₀) :
    s8468_children T root root = T.neighborFinset root := by
  ext i
  rw [s8468_child_mem,mem_neighborFinset]
  refine ⟨And.left,fun e => ?_⟩
  rcases s8468_split_edge (root := root) tree e with h|h
  · exact h
  have f := h.2
  rw [dist_self] at f
  omega

theorem s8468_radial_sum (tree : T.IsTree) (f : ℕ → ℝ) (root v : Fin n₀) :
    (∑ w ∈ T.neighborFinset v, f (T.dist root w)) =
      (if T.dist root v = 0 then 0 else f (T.dist root v - 1)) +
        (s8468_children T root v).card * f (T.dist root v + 1) := by
  have s : (∑ w ∈ s8468_children T root v, f (T.dist root w)) =
      (s8468_children T root v).card * f (T.dist root v + 1) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun i m => by rw [(s8468_child_mem.mp m).2]
  rcases Nat.eq_zero_or_pos (T.dist root v) with e|p
  · have eq := tree.connected.dist_eq_zero_iff.mp e
    subst v
    rw [← s8468_children_root tree,dist_self,ite_eq_left rfl,zero_add]
    simpa using s
  obtain ⟨w,pa⟩ := s8468_has_parent tree p
  rw [s8468_neighbor_split tree pa,Finset.sum_insert (s8468_no_return pa),s,ite_eq_right p.ne',
      pa.2,Nat.add_sub_cancel]

-- Radial waves. The extra sine term corrects the degree at the root and leaves.
noncomputable def s8468_wave (R θ c : ℝ) (i : ℕ) : ℝ :=
  (Real.sin (((i:ℝ)+1)*θ) + c/R * Real.sin ((i:ℝ)*θ)) / R^i

theorem s8468_wave_zero (R θ c : ℝ) : s8468_wave R θ c 0 = Real.sin θ := by simp [s8468_wave]

theorem s8468_wave_top (R θ c : ℝ) (p : 0 < R) :
    R^2 * s8468_wave R θ c 1 = (2*R*Real.cos θ+c) * s8468_wave R θ c 0 := by
  rw [s8468_wave_zero,s8468_wave]
  norm_num
  rw [Real.sin_two_mul]
  field_simp

theorem s8468_three_sines (a θ : ℝ) :
    Real.sin (a+θ) + Real.sin (a-θ) = 2*Real.cos θ * Real.sin a := by
  rw [Real.sin_add,Real.sin_sub]
  ring

theorem s8468_wave_rec (R θ c : ℝ) (p : 0 < R) (i : ℕ) :
    s8468_wave R θ c i + R^2 * s8468_wave R θ c (i+2) =
      2*R*Real.cos θ * s8468_wave R θ c (i+1) := by
  have f (a : ℝ) : Real.sin ((a+2)*θ) + Real.sin (a*θ) =
      2*Real.cos θ * Real.sin ((a+1)*θ) := by
    have e := s8468_three_sines ((a+1)*θ) θ
    rw [show (a+1)*θ+θ = (a+2)*θ by ring,show (a+1)*θ-θ=a*θ by ring] at e
    exact e
  unfold s8468_wave
  push_cast
  rw [show (i:ℝ)+2+1 = i+1+2 by ring,show (i:ℝ)+1+1 = i+2 by ring,pow_add,pow_succ]
  field_simp
  have t := f ((i:ℝ)+1)
  rw [show (i:ℝ)+1+1 = i+2 by ring] at t
  rw [mul_comm θ ((i:ℝ)+2),mul_comm θ ((i:ℝ)+1+2)]
  linear_combination R*R^i*(R*t + c*f i)

theorem s8468_wave_bottom {k : ℕ} (hk : 2 ≤ k) (R : ℝ) (p : 0 < R) :
    s8468_wave R (Real.pi / k) 1 k = -s8468_wave R (Real.pi / k) 1 (k-1) := by
  let θ := Real.pi / k
  have h : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have e : (k:ℝ)*θ = Real.pi := by unfold θ; field_simp
  change s8468_wave R θ 1 k = -s8468_wave R θ 1 (k-1)
  unfold s8468_wave
  rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,sub_add_cancel,
    show ((k:ℝ)+1)*θ = θ+Real.pi by linarith,
    show ((k:ℝ)-1)*θ = Real.pi-θ by linarith,e,Real.sin_pi,Real.sin_pi_sub,Real.sin_add_pi]
  have scale : R^k = R^(k-1) * R := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [scale]
  field_simp
  ring

theorem s8468_wave_positive {k i : ℕ} (hi : i < k) (R : ℝ) (p : 0 < R) :
    0 < s8468_wave R (Real.pi / ((k:ℝ)+1)) 0 i := by
  unfold s8468_wave
  rw [zero_div,zero_mul,add_zero]
  apply div_pos _ (pow_pos p _)
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have h : (i:ℝ) < k := by exact_mod_cast hi
  nlinarith [mul_pos (sub_pos.mpr h) Real.pi_pos]

theorem s8468_wave_vanish (k : ℕ) (R : ℝ) :
    s8468_wave R (Real.pi / ((k:ℝ)+1)) 0 k = 0 := by
  unfold s8468_wave
  rw [mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]
  simp

variable {d k : ℕ}

theorem s8468_bethe_adj (tree : IsBetheTree T root d k) (R θ c : ℝ)
    (pr : 0 < R) (sq : R^2 = d) (leaf : s8468_wave R θ c k = -c * s8468_wave R θ c (k-1))
    (i : Fin n₀) :
    (∑ j ∈ T.neighborFinset i, s8468_wave R θ c (T.dist root j)) =
      (2*R*Real.cos θ + c * ((d:ℝ)+1-T.degree i)) * s8468_wave R θ c (T.dist root i) := by
  obtain ⟨hk,_,tr,limit,_,dr,inner,last⟩ := tree
  rw [s8468_radial_sum tr]
  by_cases z : T.dist root i = 0
  · have e := tr.connected.dist_eq_zero_iff.mp z
    subst i
    rw [s8468_children_root tr,T.card_neighborFinset_eq_degree,dr,dist_self,ite_eq_left rfl,
      zero_add,zero_add,← sq]
    rw [s8468_wave_top R θ c pr]
    ring
  have l : 0 < T.dist root i := Nat.pos_of_ne_zero z
  have num := s8468_children_degree tr l
  set j := T.dist root i with ej
  rw [ite_eq_right z]
  have recu := s8468_wave_rec R θ c pr (j-1)
  rw [show j-1+1 = j by omega,show j-1+2 = j+1 by omega,sq] at recu
  have p := limit i
  by_cases m : j = k-1
  · have e := last i m
    have t : (s8468_children T root i).card = 0 := by omega
    rw [t,e]
    rw [show j+1 = k by omega,leaf,← m] at recu
    push_cast
    linarith only [recu]
  have e := inner i l (by omega)
  have t : (s8468_children T root i).card = d := by omega
  rw [e,t]
  push_cast
  linarith only [recu]

theorem s8468_bethe_degree (tree : IsBetheTree T root d k) (i : Fin n₀) :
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

theorem s8468_cos_difference (k : ℕ) (hk : 2 ≤ k) :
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

theorem s8468_left_wave {x : Fin n → ℝ} {r : ℝ} (eq : matAα G α *ᵥ x = r • x) (y : Fin n → ℝ) :
    x ⬝ᵥ matAα G α *ᵥ y = r * (x ⬝ᵥ y) := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,(s8468_mat_sym G α).isSymm.eq,eq,
    smul_dotProduct,smul_eq_mul]

theorem s8468_wave_upper [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (u : Fin n → ℝ) (p : ∀ i, 0 < u i) (m s : ℝ) (deg : ∀ i, (G.degree i : ℝ) ≤ m)
    (adj : ∀ i, ∑ j ∈ G.neighborFinset i, u j = s * u i) :
    s8468_radiusAt G α ≤ α*m + (1-α)*s ∧ (α = 0 → s8468_radiusAt G α = s) := by
  obtain ⟨x,un,nn,e⟩ := s8468_perron G hα
  obtain ⟨i,h⟩ := Function.ne_iff.mp (s8468_unit_ne un)
  have pos : 0 < x ⬝ᵥ u := Finset.sum_pos' (fun j _ => mul_nonneg (nn j) (p j).le)
    ⟨i,Finset.mem_univ _,mul_pos ((nn i).lt_of_ne (Ne.symm h)) (p i)⟩
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [← s8468_left_wave e u,dotProduct,dotProduct,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [s8468_row_formula,adj,mul_left_comm (α*m + _)]
    apply mul_le_mul_of_nonneg_left _ (nn j)
    rw [add_mul,← mul_assoc (1-α)]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (deg j) hα.1) (p j).le) _
  intro z
  apply mul_right_cancel₀ pos.ne'
  rw [← s8468_left_wave e u,dotProduct,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [s8468_row_formula,adj,z]
  ring

theorem s8468_wave_lower [NeZero n] (G : SimpleGraph (Fin n)) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (u : Fin n → ℝ) (ne : u ≠ 0) (s : ℝ)
    (adj : ∀ i, ∑ j ∈ G.neighborFinset i, u j = (s - G.degree i) * u i) :
    s ≤ s8468_radiusAt G α + s8468_radiusAt G (1-α) := by
  have pos : 0 < u ⬝ᵥ u := by
    have nn := dotProduct_star_self_nonneg u
    rw [star_trivial] at nn
    exact nn.lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp ne))
  have eq : matAα G α *ᵥ u + matAα G (1-α) *ᵥ u = s • u := by
    funext i
    rw [Pi.add_apply,s8468_row_formula,s8468_row_formula,adj,Pi.smul_apply,smul_eq_mul]
    ring
  have le (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
      s8468_energy (matAα G b) u ≤ s8468_radiusAt G b * (u ⬝ᵥ u) := by
    rw [s8468_radiusAt,s8468_radius_eq_peak (s8468_mat_sym G b) (s8468_mat_pos G hb.1 hb.2)]
    exact s8468_energy_le _ _
  apply le_of_mul_le_mul_right _ pos
  rw [add_mul]
  have hβ : 1-α ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hα.2,sub_le_self _ hα.1⟩
  have e := add_le_add (le α hα) (le _ hβ)
  rw [s8468_energy,s8468_energy,← dotProduct_add,eq,dotProduct_smul,smul_eq_mul] at e
  exact e

-- Proposition 18. Use the positive adjacency s8468_wave for the upper estimate
-- and the degree-corrected s8468_wave for the complementary-parameter estimate.
-- 树的定义保证 k ≥ 2 和 d ≥ 1，因而角度的分母和 d 的平方根均为正。参数区间包含 α = 0 和 α = 1。
theorem prove_claim_16 : Audit.A1671.claim_16 := by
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
      s8468_radiusAt T b ≤ b*((d:ℝ)+1)+(1-b)*(2*R*Real.cos u) ∧
      (b = 0 → s8468_radiusAt T b = 2*R*Real.cos u) := by
    apply s8468_wave_upper T h (fun i => s8468_wave R u 0 (T.dist root i))
      (fun i => s8468_wave_positive (tree.2.2.2.1 i) _ pos) _ _ (s8468_bethe_degree tree)
    intro i
    have last : s8468_wave R u 0 k = -(0:ℝ)*s8468_wave R u 0 (k-1) := by
      rw [neg_zero,zero_mul]; exact s8468_wave_vanish _ _
    simpa only [zero_mul,add_zero] using s8468_bethe_adj tree R u 0 pos sq last i
  have h : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,hb⟩
  have low : (d:ℝ)+1+2*R*Real.cos v ≤ s8468_radiusAt T a + s8468_radiusAt T (1-a) := by
    apply s8468_wave_lower T h (fun i => s8468_wave R v 1 (T.dist root i))
    · intro z
      have zero := congrFun z root
      change s8468_wave R v 1 (T.dist root root) = 0 at zero
      rw [dist_self,s8468_wave_zero] at zero
      exact (Real.sin_pos_of_pos_of_lt_pi (by unfold v; positivity)
        (show v < Real.pi from div_lt_self Real.pi_pos pk)).ne' zero
    intro i
    have last : s8468_wave R v 1 k = -(1:ℝ)*s8468_wave R v 1 (k-1) := by
      rw [neg_one_mul]
      exact s8468_wave_bottom hk R pos
    rw [s8468_bethe_adj tree R v 1 pos sq last i]
    ring
  change s8468_radiusAt T a ≤ a*((d:ℝ)+1)+2*(1-a)*R*Real.cos u ∧
      a*((d:ℝ)+1)+2*(1-a)*R*Real.cos v-20*a*R/(k:ℝ)^3 < s8468_radiusAt T a
  obtain ⟨first,zero⟩ := upper a h
  have gap : 0 < Real.cos u - Real.cos v ∧ Real.cos u - Real.cos v < 10/(k:ℝ)^3 :=
    s8468_cos_difference k hk
  refine ⟨by linarith only [first],?_⟩
  rw [show 20*a*R/(k:ℝ)^3 = 2*(a*R)*(10/(k:ℝ)^3) by ring]
  rcases ha.eq_or_lt with e|pa
  · rw [zero e.symm,← e]
    linarith only [mul_pos pos gap.1]
  have cap := (upper (1-a) ⟨sub_nonneg.mpr hb,sub_le_self _ ha⟩).1
  have strict := mul_lt_mul_of_pos_left gap.2 (mul_pos pa pos)
  linarith only [strict,cap,low]

variable {k₀ : ℕ} {D : Fin k₀ → ℕ}

noncomputable def s8468_tier (T : SimpleGraph (Fin n₀)) (root : Fin n₀) (k : ℕ) (v : Fin n₀) :=
  k - 1 - T.dist root v

noncomputable def s8468_layer (T : SimpleGraph (Fin n₀)) (root : Fin n₀) (k j : ℕ) :=
  Finset.univ.filter (fun v : Fin n₀ => s8468_tier T root k v = j)

theorem s8468_layer_mem {j : ℕ} : v ∈ s8468_layer T root k₀ j ↔ s8468_tier T root k₀ v = j :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem s8468_tier_lt (tree : IsGenBetheTree T root k₀ D) (v : Fin n₀) :
    s8468_tier T root k₀ v < k₀ := by
  have := tree.1
  unfold s8468_tier
  omega

theorem s8468_layer_count (tree : IsGenBetheTree T root k₀ D) {j : ℕ} (hj : j < k₀) :
    (s8468_layer T root k₀ j).card = levelCount T root k₀ j := by
  unfold levelCount
  congr 1
  ext v
  have h := tree.2.2.1 v
  rw [s8468_layer_mem,Finset.mem_filter,and_iff_right (Finset.mem_univ _),s8468_tier]
  omega

theorem s8468_top_count (tree : IsGenBetheTree T root k₀ D) :
    levelCount T root k₀ (k₀-1) = 1 := by
  unfold levelCount
  have e : Finset.univ.filter (fun v : Fin n₀ => T.dist root v = k₀-1-(k₀-1)) = {root} := by
    ext v
    simp [tree.2.1.connected.dist_eq_zero_iff,eq_comm]
  rw [e,Finset.card_singleton]

theorem s8468_layer_exists (tree : IsGenBetheTree T root k₀ D) {j : ℕ} (hj : j < k₀) :
    ∃ i, s8468_tier T root k₀ i = j := by
  induction j with
  | zero =>
    obtain ⟨i,hi⟩ := tree.2.2.2.1
    exact ⟨i,by simp [s8468_tier,hi]⟩
  | succ j ih =>
    obtain ⟨i,hi⟩ := ih (by omega)
    unfold s8468_tier at hi
    have h := tree.2.2.1 i
    obtain ⟨v,p⟩ := s8468_has_parent tree.2.1 (show 0 < T.dist root i by omega)
    have t := p.2
    exact ⟨v,by unfold s8468_tier; omega⟩

theorem s8468_level_pos (tree : IsGenBetheTree T root k₀ D) {j : ℕ} (hj : j < k₀) :
    0 < levelCount T root k₀ j := by
  obtain ⟨i,t⟩ := s8468_layer_exists tree hj
  rw [← s8468_layer_count tree hj]
  exact Finset.card_pos.mpr ⟨i,by simp [s8468_layer,t]⟩

theorem s8468_degree_tier (tree : IsGenBetheTree T root k₀ D) {j : ℕ}
    (h : s8468_tier T root k₀ v = j) (hj : j < k₀) : T.degree v = D ⟨j,hj⟩ := by
  subst j
  exact tree.2.2.2.2 v hj

theorem s8468_child_count (tree : IsGenBetheTree T root k₀ D) (i : Fin n₀) :
    (s8468_children T root i).card = T.degree i - (if s8468_tier T root k₀ i = k₀-1 then 0 else 1) := by
  by_cases e : T.dist root i = 0
  · have z := tree.2.1.connected.dist_eq_zero_iff.mp e
    subst i
    simp [s8468_tier,s8468_children_root tree.2.1]
  have t : s8468_tier T root k₀ i ≠ k₀-1 := by
    have := tree.1
    unfold s8468_tier
    omega
  have f := s8468_children_degree tree.2.1 (Nat.pos_of_ne_zero e)
  rw [ite_eq_right t]
  omega

theorem s8468_layer_children (tree : IsGenBetheTree T root k₀ D) {j : ℕ}
    (hv : s8468_tier T root k₀ v = j+1) :
    levelCount T root k₀ j = levelCount T root k₀ (j+1) * (s8468_children T root v).card := by
  have hj : j+1 < k₀ := hv ▸ s8468_tier_lt tree v
  have part : s8468_layer T root k₀ j = (s8468_layer T root k₀ (j+1)).biUnion (s8468_children T root) := by
    ext i
    have h := tree.2.2.1 i
    simp only [s8468_layer_mem,Finset.mem_biUnion,s8468_child_mem,s8468_tier]
    constructor
    · intro m
      obtain ⟨u,pa⟩ := s8468_has_parent tree.2.1 (show 0 < T.dist root i by omega)
      have e := pa.2
      exact ⟨u,by omega,pa⟩
    rintro ⟨u,hu,p⟩
    have e := p.2
    omega
  have dis : (↑(s8468_layer T root k₀ (j+1)) : Set _).PairwiseDisjoint (s8468_children T root) := by
    intro a _ b _ ne
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      ne (s8468_parent_unique tree.2.1 (s8468_child_mem.mp ha) (s8468_child_mem.mp hb))
  rw [← s8468_layer_count tree (show j < k₀ by omega),← s8468_layer_count tree hj,part,
    Finset.card_biUnion dis,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro w hw
  have h := (Finset.mem_filter.mp hw).2
  rw [s8468_child_count tree w,s8468_child_count tree v,s8468_degree_tier tree h hj,s8468_degree_tier tree hv hj,h,hv]

theorem s8468_counts_mono (tree : IsGenBetheTree T root k₀ D) {j : ℕ} (hj : j+1 < k₀) :
    levelCount T root k₀ (j+1) ≤ levelCount T root k₀ j := by
  obtain ⟨i,e⟩ := s8468_layer_exists tree hj
  have p := s8468_level_pos tree (show j < k₀ by omega)
  rw [s8468_layer_children tree e] at p ⊢
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => by simp [z] at p)

noncomputable def s8468_layerRatio (T : SimpleGraph (Fin n₀)) (root : Fin n₀) (k j : ℕ) : ℝ :=
  (levelCount T root k j : ℝ) / levelCount T root k (j+1)

theorem s8468_ratio_eq (tree : IsGenBetheTree T root k₀ D) {j : ℕ} (hv : s8468_tier T root k₀ v = j+1) :
    s8468_layerRatio T root k₀ j = (s8468_children T root v).card := by
  have hj : j+1 < k₀ := hv ▸ s8468_tier_lt tree v
  have pos : (levelCount T root k₀ (j+1) : ℝ) ≠ 0 := by exact_mod_cast (s8468_level_pos tree hj).ne'
  rw [s8468_layerRatio,s8468_layer_children tree hv,Nat.cast_mul]
  field_simp

open Matrix Polynomial

theorem s8468_recur_degree {P Q : Polynomial ℝ} {i : ℕ} (a b : ℝ)
    (p : P.natDegree = i) (q : Q.natDegree = i+1) :
    ((X - C a)*Q - C b * P).natDegree = i+2 := by
  have nz : Q ≠ 0 := by intro z; simp [z] at q
  have high : ((X-C a)*Q).natDegree = i+2 := by
    rw [Polynomial.natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C,q]
    omega
  have low := natDegree_C_mul_le b P
  rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]
  exact high

theorem s8468_poly_degree (α : ℝ) (D : Fin k₀ → ℕ) (m : ℕ → ℝ) (i : ℕ) :
    (polyP k₀ D m α i).natDegree = i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [polyP]
  | one => rw [polyP,natDegree_X_sub_C]
  | more i p q =>
    rw [polyP]
    exact s8468_recur_degree _ _ p q

theorem s8468_poly_ne_zero (α : ℝ) (D : Fin k₀ → ℕ) (m : ℕ → ℝ) (i : ℕ) :
    polyP k₀ D m α i ≠ 0 := by
  cases i with
  | zero => simp [polyP]
  | succ i =>
    intro z
    have h := s8468_poly_degree α D m (i+1)
    rw [z,natDegree_zero] at h
    omega

theorem s8468_height_det (M : Matrix (Fin n₀) (Fin n₀) (Polynomial ℝ)) (h : Fin n₀ → ℕ)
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

-- Each row combines the original row and the already eliminated rows of its s8468_children.
noncomputable def s8468_eliminate (T : SimpleGraph (Fin n₀)) (root : Fin n₀)
    (P : ℕ → Polynomial ℝ) (b : Polynomial ℝ) : ℕ → Fin n₀ → Fin n₀ → Polynomial ℝ
  | 0, i => Pi.single i 1
  | j+1, i => Pi.single i (P (j+1)) + b • ∑ w ∈ s8468_children T root i, s8468_eliminate T root P b j w

theorem s8468_elimination_triangular (P : ℕ → Polynomial ℝ) (one : P 0 = 1) (b : Polynomial ℝ)
    (j : ℕ) (i v : Fin n₀) (shallow : T.dist root v ≤ T.dist root i) :
    s8468_eliminate T root P b j i v = if v=i then P j else 0 := by
  induction j generalizing i with
  | zero => simp [s8468_eliminate,Pi.single_apply,one]
  | succ j ih =>
    have s : ∑ w ∈ s8468_children T root i, s8468_eliminate T root P b j w v = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      have e := (s8468_child_mem.mp hw).2
      have ne : v ≠ w := by intro f; subst w; omega
      rw [ih w (by omega),ite_eq_right ne]
    rw [s8468_eliminate,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,s,smul_zero,add_zero,Pi.single_apply]

theorem s8468_lower_tier (tree : IsGenBetheTree T root k₀ D) (e : s8468_Below T root v w) :
    s8468_tier T root k₀ v = s8468_tier T root k₀ w + 1 := by
  have hv := tree.2.2.1 v
  have hw := tree.2.2.1 w
  have d := e.2
  unfold s8468_tier
  omega

theorem s8468_child_response (tree : T.IsTree) (v u : Fin n₀) (a b : Polynomial ℝ) :
    (∑ w ∈ s8468_children T root v,
      ((if u=w then a else 0) - (if s8468_Below T root u w then b else 0))) =
      (if s8468_Below T root v u then a else 0) -
      (if u=v then (s8468_children T root v).card * b else 0) := by
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq]
  simp only [s8468_child_mem]
  congr 1
  by_cases e : u = v
  · subst u
    rw [ite_eq_left rfl,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (s8468_child_mem.mp hi)
  rw [ite_eq_right e]
  exact Finset.sum_eq_zero fun i hi =>
    ite_eq_right (fun h => e (s8468_parent_unique tree h (s8468_child_mem.mp hi)))

theorem s8468_elimination_row (tree : IsGenBetheTree T root k₀ D)
    (P : ℕ → Polynomial ℝ) (b : Polynomial ℝ)
    (M : Matrix (Fin n₀) (Fin n₀) (Polynomial ℝ)) (h₀ : P 0 = 1)
    (h₁ : ∀ v, s8468_tier T root k₀ v = 0 → P 1 = M v v)
    (off : ∀ v u, v ≠ u → M v u = if T.Adj v u then -b else 0)
    (recp : ∀ j v, s8468_tier T root k₀ v = j+1 →
      P (j+2) = M v v * P (j+1) - b^2 * (s8468_children T root v).card * P j)
    (j : ℕ) (v u : Fin n₀) (hv : s8468_tier T root k₀ v = j) :
    (s8468_eliminate T root P b j v ᵥ* M) u =
      (if u=v then P (j+1) else 0) - (if s8468_Below T root u v then b * P j else 0) := by
  have norev {v} (e : s8468_Below T root v u) : ¬ s8468_Below T root u v := by
    intro h
    have := e.2
    have := h.2
    omega
  induction j generalizing v with
  | zero =>
    rw [s8468_eliminate,single_one_vecMul,Matrix.row_apply,h₀,mul_one]
    by_cases e : u = v
    · subst u
      simp [s8468_Below,h₁ v hv]
    rw [off v u (Ne.symm e)]
    simp only [ite_eq_right e]
    by_cases a : T.Adj v u
    · have pa : s8468_Below T root u v := by
        rcases s8468_split_edge (root := root) tree.2.1 a with h|h
        · have := s8468_lower_tier tree h; omega
        exact h
      simp [a,pa]
    simp [a,s8468_Below,mt SimpleGraph.Adj.symm a]
  | succ j ih =>
    have s : (∑ w ∈ s8468_children T root v, (s8468_eliminate T root P b j w ᵥ* M) u) =
        (if s8468_Below T root v u then P (j+1) else 0) -
          (if u=v then (s8468_children T root v).card * (b * P j) else 0) := by
      refine Eq.trans ?_ (s8468_child_response tree.2.1 v u (P (j+1)) (b * P j))
      apply Finset.sum_congr rfl
      intro w hw
      have t := s8468_lower_tier tree (s8468_child_mem.mp hw)
      exact ih w (by omega)
    rw [s8468_eliminate,Matrix.add_vecMul,Matrix.single_vecMul,Matrix.smul_vecMul,
      Matrix.sum_vecMul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Finset.sum_apply,
      Matrix.row_apply,s,smul_eq_mul,smul_eq_mul]
    by_cases e : u = v
    · subst u
      rw [recp j v hv]
      simp [s8468_Below]
      ring
    rw [off v u (Ne.symm e)]
    simp only [ite_eq_right e]
    by_cases a : T.Adj v u
    · rcases s8468_split_edge (root := root) tree.2.1 a with h|h
      · simp [h,a,norev h]; ring
      have no : ¬ s8468_Below T root v u := fun p => norev p h
      simp [h,a,no]
      ring
    simp [a,s8468_Below,mt SimpleGraph.Adj.symm a]

theorem s8468_tier_product (tree : IsGenBetheTree T root k₀ D) (f : ℕ → Polynomial ℝ) :
    ∏ i, f (s8468_tier T root k₀ i) =
      ∏ j ∈ Finset.range k₀, (f j) ^ levelCount T root k₀ j := by
  have bound : ∀ i ∈ Finset.univ, s8468_tier T root k₀ i ∈ Finset.range k₀ :=
    fun i _ => Finset.mem_range.mpr (s8468_tier_lt tree i)
  rw [← Finset.prod_fiberwise_of_maps_to bound]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← s8468_layer_count tree (Finset.mem_range.mp hj),← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => congrArg f (Finset.mem_filter.mp hi).2

theorem s8468_cancel_levels (P : ℕ → Polynomial ℝ) (c : ℕ → ℕ) (k : ℕ)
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

theorem s8468_polynomial_determinant (tree : IsGenBetheTree T root k₀ D)
    (P : ℕ → Polynomial ℝ) (b : Polynomial ℝ)
    (M : Matrix (Fin n₀) (Fin n₀) (Polynomial ℝ)) (h₀ : P 0 = 1)
    (nz : ∀ j, P j ≠ 0)
    (h : ∀ v u, (s8468_eliminate T root P b (s8468_tier T root k₀ v) v ᵥ* M) u =
      (if u=v then P (s8468_tier T root k₀ v+1) else 0) -
        (if s8468_Below T root u v then b * P (s8468_tier T root k₀ v) else 0)) :
    M.det = P k₀ * ∏ j ∈ Finset.range (k₀ - 1),
      P (j+1) ^ (levelCount T root k₀ j - levelCount T root k₀ (j+1)) := by
  let L : Matrix (Fin n₀) (Fin n₀) (Polynomial ℝ) :=
    Matrix.of (fun v => s8468_eliminate T root P b (s8468_tier T root k₀ v) v)
  have e (v u) (sh : T.dist root u ≤ T.dist root v) :
      L v u = if u=v then P (s8468_tier T root k₀ v) else 0 :=
    s8468_elimination_triangular P h₀ b _ _ _ sh
  have lh : L.det = ∏ v, P (s8468_tier T root k₀ v) := by
    rw [s8468_height_det L (T.dist root) (by
      intro i j le ne
      rw [e _ _ le,ite_eq_right ne.symm])]
    exact Finset.prod_congr rfl fun i _ => by rw [e i i le_rfl,ite_eq_left rfl]
  have act (i j) : (L*M) i j =
      (if j=i then P (s8468_tier T root k₀ i+1) else 0) -
        (if s8468_Below T root j i then b * P (s8468_tier T root k₀ i) else 0) := h i j
  have rh : (L*M).det = ∏ v, P (s8468_tier T root k₀ v+1) := by
    rw [← det_transpose,s8468_height_det _ (T.dist root) (by
      intro i j le ne
      have no : ¬ s8468_Below T root i j := fun t => by have := t.2; omega
      rw [transpose_apply,act,ite_eq_right ne,ite_eq_right no,sub_zero])]
    exact Finset.prod_congr rfl fun i _ => by rw [transpose_apply,act]; simp [s8468_Below]
  have nonzero : L.det ≠ 0 := by
    rw [lh]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => nz _
  apply mul_left_cancel₀ nonzero
  rw [← Matrix.det_mul,rh,lh,s8468_tier_product tree P,s8468_tier_product tree (fun i => P (i+1))]
  exact s8468_cancel_levels P _ _ (by have := tree.1; omega) h₀ (s8468_top_count tree)
    (fun _ hi => s8468_counts_mono tree hi)

theorem s8468_gen_degree_one (tree : IsGenBetheTree T root k₀ D) (v : Fin n₀)
    (hv : s8468_tier T root k₀ v = 0) : T.degree v = 1 := by
  have e : s8468_children T root v = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro w hw
    have := s8468_lower_tier tree (s8468_child_mem.mp hw)
    omega
  have p : 0 < T.dist root v := by
    have := tree.1
    unfold s8468_tier at hv
    omega
  rw [← s8468_children_degree tree.2.1 p,e,Finset.card_empty]

theorem s8468_diag_gen (T : SimpleGraph (Fin n₀)) (a : ℝ) (i : Fin n₀) :
    (matAα T a).charmatrix i i = X - C (a * T.degree i) := by
  rw [charmatrix_apply_eq]
  simp [matAα,matDeg,matAdj,SimpleGraph.adjMatrix_apply]

theorem s8468_off_gen (T : SimpleGraph (Fin n₀)) (a : ℝ) (i j : Fin n₀) (ne : i ≠ j) :
    (matAα T a).charmatrix i j = if T.Adj i j then -C (1-a) else 0 := by
  rw [charmatrix_apply_ne _ _ _ ne]
  by_cases p : T.Adj i j <;>
    simp [matAα,matDeg,matAdj,SimpleGraph.adjMatrix_apply,ne,p]

theorem s8468_poly_step (tree : IsGenBetheTree T root k₀ D) (a : ℝ) (j : ℕ) (v : Fin n₀)
    (hv : s8468_tier T root k₀ v = j+1) :
    let P := polyP k₀ D (s8468_layerRatio T root k₀) a
    P (j+2) = (matAα T a).charmatrix v v * P (j+1) -
      (C (1-a))^2 * (s8468_children T root v).card * P j := by
  have hj : j+1 < k₀ := hv ▸ s8468_tier_lt tree v
  dsimp only
  rw [polyP,s8468_diag_gen,s8468_degree_tier tree hv hj,s8468_ratio_eq tree hv]
  simp only [hj,↓reduceDIte,map_mul,map_pow,map_natCast]

-- Theorem 5. Eliminate rows from the leaves toward the root with polynomial
-- multipliers. This avoids evaluating at a possible zero of an earlier factor.
-- 广义树的条件已给出 k ≥ 2。只对相邻的有效层计算比值，分母由层非空保证为正。多项式消元也适用于 α = 1。
theorem prove_claim_4 : Audit.A1671.claim_4 := by
  intro n k T r D a tree _ _
  let P := polyP k D (s8468_layerRatio T r k) a
  let M := (matAα T a).charmatrix
  have one : P 0 = 1 := by unfold P; rw [polyP]
  have leaf (v) (e : s8468_tier T r k v = 0) : P 1 = M v v := by
    unfold P M
    rw [s8468_diag_gen,s8468_gen_degree_one tree _ e,Nat.cast_one,mul_one,polyP]
  apply s8468_polynomial_determinant tree P (C (1-a)) M one (s8468_poly_ne_zero _ _ _)
  intro i j
  exact s8468_elimination_row tree P (C (1-a)) M one leaf (s8468_off_gen T a)
    (s8468_poly_step tree a) _ _ _ rfl

open Audit.A1671 Classical

private lemma s2501_path_length_eq_dist {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (u v : V)
    (q : T.Path u v) : (q : T.Walk u v).length = T.dist u v := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hsub : p.bypass.length ≤ p.length := by
    have hs := p.support_bypass_sublist_support.length_le
    rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at hs
    omega
  have hq : q = p.toPath := (hT.isAcyclic.subsingleton_path u v).elim q p.toPath
  have hle : T.dist u v ≤ (q : T.Walk u v).length := T.dist_le q.1
  rw [hq] at hle ⊢
  change T.dist u v ≤ p.bypass.length at hle
  change p.bypass.length = T.dist u v
  omega

private lemma s2501_tree_adj_dist_cases {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (root u w : V) (p : T.Path root u) (hadj : T.Adj u w) :
    (w ∈ (p : T.Walk root u).support ∧ T.dist root w + 1 = T.dist root u ∧
      (∀ w', T.Adj u w' → T.dist root w' < T.dist root u → w' = w)) ∨
    (w ∉ (p : T.Walk root u).support ∧ T.dist root w = T.dist root u + 1) := by
  by_cases hw : w ∈ (p : T.Walk root u).support
  · left
    have hrev_supp : w ∈ (p : T.Walk root u).reverse.support := by simpa using hw
    have hw_snd : w = (p : T.Walk root u).reverse.snd :=
      hT.isAcyclic.eq_snd_of_adj_start p.2.reverse hadj hrev_supp
    have hplen : (p : T.Walk root u).length = T.dist root u := s2501_path_length_eq_dist T hT root u p
    have hne : u ≠ root := by
      intro hu
      have hnil : (p : T.Walk root u) = hu ▸ SimpleGraph.Walk.nil := by
        cases hu
        exact congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim p SimpleGraph.Path.nil)
      subst hu
      rw [hnil] at hw
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      exact hadj.ne hw.symm
    cases hrev : (p : T.Walk root u).reverse with
    | nil => exact absurd rfl hne
    | @cons _ b _ hadjb q' =>
      have hqsnd : (p : T.Walk root u).reverse.snd = b := by simp [hrev]
      have hwb : w = b := hw_snd.trans hqsnd
      subst hwb
      have hq'path : q'.IsPath := by
        have hp_rev : (p : T.Walk root u).reverse.IsPath := p.2.reverse
        rw [hrev] at hp_rev
        exact hp_rev.of_cons
      have hq'len : q'.length = T.dist root w := by
        simpa using s2501_path_length_eq_dist T hT root w ⟨q'.reverse, hq'path.reverse⟩
      have hrev_len : (p : T.Walk root u).reverse.length = T.dist root u := by simpa using hplen
      rw [hrev, SimpleGraph.Walk.length_cons] at hrev_len
      refine ⟨hw, by omega, ?_⟩
      intro w' hadj' hw'lt
      by_cases hw'supp : w' ∈ (p : T.Walk root u).support
      · have hw'snd : w' = (p : T.Walk root u).reverse.snd :=
          hT.isAcyclic.eq_snd_of_adj_start p.2.reverse hadj' (by simpa using hw'supp)
        exact hw'snd.trans hw_snd.symm
      · have hcat : T.dist root w' = T.dist root u + 1 := by
          have := s2501_path_length_eq_dist T hT root w' ⟨(p : T.Walk root u).concat hadj', p.2.concat hw'supp hadj'⟩
          simpa [hplen] using this.symm
        omega
  · right
    have hplen : (p : T.Walk root u).length = T.dist root u := s2501_path_length_eq_dist T hT root u p
    have hcat : T.dist root w = T.dist root u + 1 := by
      have := s2501_path_length_eq_dist T hT root w ⟨(p : T.Walk root u).concat hadj, p.2.concat hw hadj⟩
      simpa [hplen] using this.symm
    exact ⟨hw, hcat⟩

private lemma s2501_tree_parent_unique {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (root u : V) (hpos : 0 < T.dist root u) :
    ∃! w : V, T.Adj u w ∧ T.dist root w + 1 = T.dist root u := by
  obtain ⟨p0, hp0⟩ := hT.connected.exists_walk_length_eq_dist root u
  let p : T.Path root u := p0.toPath
  have hplen : (p : T.Walk root u).length = T.dist root u := s2501_path_length_eq_dist T hT root u p
  have hne : u ≠ root := by
    rintro rfl
    simp at hpos
  cases hrev : (p : T.Walk root u).reverse with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadjw q' =>
    have hq'path : q'.IsPath := by
      have hp_rev : (p : T.Walk root u).reverse.IsPath := p.2.reverse
      rw [hrev] at hp_rev
      exact hp_rev.of_cons
    have hq'len : q'.length = T.dist root w := by
      simpa using s2501_path_length_eq_dist T hT root w ⟨q'.reverse, hq'path.reverse⟩
    have hrev_len : (p : T.Walk root u).reverse.length = T.dist root u := by simpa using hplen
    rw [hrev, SimpleGraph.Walk.length_cons] at hrev_len
    have hwdist : T.dist root w + 1 = T.dist root u := by omega
    refine ⟨w, ⟨hadjw, hwdist⟩, ?_⟩
    rintro w' ⟨hadj', hw'dist⟩
    rcases s2501_tree_adj_dist_cases T hT root u w p hadjw with ⟨_, _, huniq⟩ | ⟨_, hgt⟩
    · exact huniq w' hadj' (by omega)
    · omega

private lemma s2501_tree_exists_dist_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (root v0 : V) {t : ℕ} (ht : t ≤ T.dist root v0) :
    ∃ v : V, T.dist root v = t := by
  obtain ⟨p0, _⟩ := hT.connected.exists_walk_length_eq_dist root v0
  let p : T.Path root v0 := p0.toPath
  have hplen : (p : T.Walk root v0).length = T.dist root v0 := s2501_path_length_eq_dist T hT root v0 p
  refine ⟨(p : T.Walk root v0).getVert t, ?_⟩
  have hlen : ((p : T.Walk root v0).take t).length = t := by
    rw [SimpleGraph.Walk.take_length, hplen, min_eq_left ht]
  have htakePath : ((p : T.Walk root v0).take t).IsPath := p.2.take t
  have hdist := s2501_path_length_eq_dist T hT root ((p : T.Walk root v0).getVert t)
    ⟨(p : T.Walk root v0).take t, htakePath⟩
  simpa [hlen] using hdist.symm

private lemma s2501_levelCount_pos {n k : ℕ} {T : SimpleGraph (Fin n)} {root : Fin n} {d : Fin k → ℕ}
    (hG : IsGenBetheTree T root k d) (j : ℕ) (hj : j < k) :
    0 < levelCount T root k j := by
  rcases hG with ⟨hk, hT, _, ⟨v0, hv0⟩, _⟩
  have ht : k - 1 - j ≤ T.dist root v0 := by omega
  obtain ⟨v, hv⟩ := s2501_tree_exists_dist_le T hT root v0 ht
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

private lemma s2501_d_zero_eq_one {n k : ℕ} {T : SimpleGraph (Fin n)} {root : Fin n} {d : Fin k → ℕ}
    (hG : IsGenBetheTree T root k d) :
    d ⟨0, by rcases hG with ⟨hk, _⟩; omega⟩ = 1 := by
  rcases hG with ⟨hk, hT, hdist_lt, ⟨v0, hv0⟩, hdeg⟩
  have hpos : 0 < T.dist root v0 := by omega
  obtain ⟨w, ⟨hadjw, hwdist⟩, huniq⟩ := s2501_tree_parent_unique T hT root v0 hpos
  obtain ⟨p0, _⟩ := hT.connected.exists_walk_length_eq_dist root v0
  let p : T.Path root v0 := p0.toPath
  have hns : T.neighborFinset v0 = {w} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hx
      rcases s2501_tree_adj_dist_cases T hT root v0 x p hx with ⟨_, hlt, _⟩ | ⟨_, hgt⟩
      · exact huniq x ⟨hx, by omega⟩
      · have := hdist_lt x
        omega
    · rintro rfl
      exact hadjw
  have hdeg_eq : T.degree v0 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hns, Finset.card_singleton]
  have hk0 : k - 1 - T.dist root v0 < k := by omega
  have hd0 := hdeg v0 hk0
  have hidx : (⟨k - 1 - T.dist root v0, hk0⟩ : Fin k) = ⟨0, by omega⟩ := by
    ext; simp [hv0]
  rw [hidx] at hd0
  omega

private lemma s2501_levelCount_succ_eq {n k : ℕ} {T : SimpleGraph (Fin n)} {root : Fin n} {d : Fin k → ℕ}
    (hG : IsGenBetheTree T root k d) (j : ℕ) (hj : j + 1 < k) :
    levelCount T root k j = levelCount T root k (j + 1) *
      (if j + 1 = k - 1 then d ⟨j + 1, hj⟩ else d ⟨j + 1, hj⟩ - 1) ∧
    (j + 1 ≠ k - 1 → 1 ≤ d ⟨j + 1, hj⟩) := by
  rcases hG with ⟨hk, hT, hdist_lt, ⟨v0, hv0⟩, hdeg⟩
  let t_child := k - 1 - j
  let t_par := k - 1 - (j + 1)
  have ht_rel : t_par + 1 = t_child := by omega
  have ht_child_pos : 0 < t_child := by omega
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun q => T.dist root q.1 = t_par ∧ T.dist root q.2 = t_child ∧ T.Adj q.1 q.2)
  let L_child : Finset (Fin n) := Finset.univ.filter (fun v => T.dist root v = t_child)
  let L_par : Finset (Fin n) := Finset.univ.filter (fun u => T.dist root u = t_par)
  -- Count E by second coordinate
  have hE_child : E.card = L_child.card := by
    have hmap : E = L_child.biUnion (fun v =>
        Finset.univ.filter (fun q : Fin n × Fin n => q.2 = v ∧ T.dist root q.1 = t_par ∧ T.Adj q.1 v)) := by
      ext q
      simp only [E, L_child, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨q.2, h2, rfl, h1, h3⟩
      · rintro ⟨v, hv, rfl, h1, h3⟩
        exact ⟨h1, hv, h3⟩
    rw [hmap]
    rw [Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun q hqx hqy => by
      simp only [Finset.mem_filter] at hqx hqy
      exact hxy (hqx.2.1.symm.trans hqy.2.1))]
    trans ∑ v ∈ L_child, 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hvdist : T.dist root v = t_child := (Finset.mem_filter.mp hv).2
      obtain ⟨u, ⟨hadj, hudist⟩, huniq⟩ := s2501_tree_parent_unique T hT root v (by omega)
      rw [Finset.card_eq_one]
      refine ⟨(u, v), ?_⟩
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hq2, hq1, hqadj⟩
        refine Prod.ext ?_ hq2
        have hq1' : T.dist root q.1 = t_par := hq1
        exact huniq q.1 ⟨hqadj.symm, by dsimp [t_par] at hq1'; omega⟩
      · rintro rfl
        refine ⟨rfl, ?_, hadj.symm⟩
        dsimp [t_par]
        omega
    · simp
  -- Count E by first coordinate
  have hd_ge_one : j + 1 ≠ k - 1 → 1 ≤ d ⟨j + 1, hj⟩ := by
    intro hne
    have hpos_par : 0 < levelCount T root k (j + 1) := s2501_levelCount_pos ⟨hk, hT, hdist_lt, ⟨v0, hv0⟩, hdeg⟩ (j + 1) hj
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos_par
    have hudist : T.dist root u = t_par := (Finset.mem_filter.mp hu).2
    have hupos : 0 < T.dist root u := by omega
    obtain ⟨w, ⟨hadjw, _⟩, _⟩ := s2501_tree_parent_unique T hT root u hupos
    have hdeg_pos : 0 < T.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (SimpleGraph.mem_neighborFinset T u w).mpr hadjw⟩
    have hk_u : k - 1 - T.dist root u < k := by omega
    have hdu := hdeg u hk_u
    have hidx : (⟨k - 1 - T.dist root u, hk_u⟩ : Fin k) = ⟨j + 1, hj⟩ := by
      ext; simp [hudist]; omega
    rw [hidx] at hdu
    omega
  have hE_par : E.card = L_par.card * (if j + 1 = k - 1 then d ⟨j + 1, hj⟩ else d ⟨j + 1, hj⟩ - 1) := by
    have hmap : E = L_par.biUnion (fun u =>
        Finset.univ.filter (fun q : Fin n × Fin n => q.1 = u ∧ T.dist root q.2 = t_child ∧ T.Adj u q.2)) := by
      ext q
      simp only [E, L_par, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨q.1, h1, rfl, h2, h3⟩
      · rintro ⟨u, hu, rfl, h2, h3⟩
        exact ⟨hu, h2, h3⟩
    rw [hmap]
    rw [Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun q hqx hqy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqx hqy
      exact hxy (hqx.1.symm.trans hqy.1))]
    trans ∑ u ∈ L_par, (if j + 1 = k - 1 then d ⟨j + 1, hj⟩ else d ⟨j + 1, hj⟩ - 1)
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hudist : T.dist root u = t_par := (Finset.mem_filter.mp hu).2
      have hk_u : k - 1 - T.dist root u < k := by omega
      have hdu := hdeg u hk_u
      have hidx : (⟨k - 1 - T.dist root u, hk_u⟩ : Fin k) = ⟨j + 1, hj⟩ := by
        ext; simp [hudist]; omega
      rw [hidx] at hdu
      obtain ⟨p0, _⟩ := hT.connected.exists_walk_length_eq_dist root u
      let p : T.Path root u := p0.toPath
      have hfib : (Finset.univ.filter (fun q : Fin n × Fin n => q.1 = u ∧ T.dist root q.2 = t_child ∧ T.Adj u q.2)).card =
          ((T.neighborFinset u).filter (fun v => T.dist root v = t_child)).card := by
        refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset] at hq ⊢
          exact ⟨hq.2.2, hq.2.1⟩
        · intro q1 hq1 q2 hq2 hqeq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
          exact Prod.ext (hq1.1.trans hq2.1.symm) hqeq
        · intro v hv
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
          exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hv.2, hv.1⟩, rfl⟩
      rw [hfib]
      split_ifs with htop
      · have hdist_u0 : T.dist root u = 0 := by dsimp [t_par] at hudist; omega
        have hsub : (T.neighborFinset u).filter (fun v => T.dist root v = t_child) = T.neighborFinset u := by
          ext v
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
          intro hadjv
          rcases s2501_tree_adj_dist_cases T hT root u v p hadjv with ⟨_, hlt, _⟩ | ⟨_, hgt⟩
          · omega
          · dsimp [t_child]; omega
        rw [hsub, SimpleGraph.card_neighborFinset_eq_degree, hdu]
      · have hupos : 0 < T.dist root u := by omega
        obtain ⟨w, ⟨hadjw, hwdist⟩, huniq⟩ := s2501_tree_parent_unique T hT root u hupos
        have hsplit : T.neighborFinset u = insert w ((T.neighborFinset u).filter (fun v => T.dist root v = t_child)) := by
          ext v
          simp only [Finset.mem_insert, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hadjv
            rcases s2501_tree_adj_dist_cases T hT root u v p hadjv with ⟨_, hlt, _⟩ | ⟨_, hgt⟩
            · left; exact huniq v ⟨hadjv, by omega⟩
            · right; exact ⟨hadjv, by omega⟩
          · rintro (rfl | ⟨hadjv, _⟩)
            · exact hadjw
            · exact hadjv
        have hw_not_mem : w ∉ (T.neighborFinset u).filter (fun v => T.dist root v = t_child) := by
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, not_and]
          intro _
          omega
        have hcard := congrArg Finset.card hsplit
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hw_not_mem, hdu] at hcard
        omega
    · simp [Finset.sum_const, smul_eq_mul]
  refine ⟨?_, hd_ge_one⟩
  have h1 : levelCount T root k j = L_child.card := rfl
  have h2 : levelCount T root k (j + 1) = L_par.card := rfl
  rw [h1, h2, ← hE_child, hE_par]

private lemma s2501_m_eq {n k : ℕ} {T : SimpleGraph (Fin n)} {root : Fin n} {d : Fin k → ℕ}
    (hG : IsGenBetheTree T root k d) (j : ℕ) (hj : j + 1 < k) :
    ((levelCount T root k j : ℝ) / (levelCount T root k (j + 1) : ℝ)) =
      if j + 1 = k - 1 then (d ⟨j + 1, hj⟩ : ℝ) else (d ⟨j + 1, hj⟩ : ℝ) - 1 := by
  obtain ⟨hcnt, hge⟩ := s2501_levelCount_succ_eq hG j hj
  have hpos : (0 : ℝ) < (levelCount T root k (j + 1) : ℝ) := by
    exact_mod_cast s2501_levelCount_pos hG (j + 1) hj
  have hne : (levelCount T root k (j + 1) : ℝ) ≠ 0 := ne_of_gt hpos
  rw [hcnt]
  push_cast
  rw [mul_div_cancel_left₀ _ hne]
  split_ifs with htop
  · rfl
  · have h1 : 1 ≤ d ⟨j + 1, hj⟩ := hge htop
    rw [Nat.cast_sub h1, Nat.cast_one]

private lemma s2501_tridiagT_submatrix {k : ℕ} {d : Fin k → ℕ} {α : ℝ} (j : ℕ) :
    (tridiagT k d α (j + 1)).submatrix Fin.castSucc Fin.castSucc = tridiagT k d α j := by
  ext r c
  simp [tridiagT, Matrix.submatrix_apply]

private lemma s2501_charmatrix_submatrix_castSucc {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (M.charmatrix).submatrix Fin.castSucc Fin.castSucc = (M.submatrix Fin.castSucc Fin.castSucc).charmatrix := by
  ext r c
  by_cases h : r = c
  · subst h
    simp [Matrix.charmatrix_apply_eq, Matrix.submatrix_apply]
  · have h' : r.castSucc ≠ c.castSucc := fun hq => h (Fin.castSucc_inj.mp hq)
    simp [h, h', Matrix.submatrix_apply]

private lemma s2501_tridiagT_charpoly_rec {k : ℕ} {d : Fin k → ℕ} {α : ℝ} (j : ℕ) (hj : j + 1 < k) :
    (tridiagT k d α (j + 2)).charpoly =
      (Polynomial.X - Polynomial.C (α * (d ⟨j + 1, hj⟩ : ℝ))) *
        (tridiagT k d α (j + 1)).charpoly -
      Polynomial.C (((if j + 1 = k - 1
          then (1 - α) * Real.sqrt (d ⟨j + 1, hj⟩ : ℝ)
          else (1 - α) * Real.sqrt ((d ⟨j + 1, hj⟩ : ℝ) - 1)) ^ 2)) *
        (tridiagT k d α j).charpoly := by
  let M := tridiagT k d α (j + 2)
  let A := M.charmatrix
  let t : ℝ := if j + 1 = k - 1
    then (1 - α) * Real.sqrt (d ⟨j + 1, hj⟩ : ℝ)
    else (1 - α) * Real.sqrt ((d ⟨j + 1, hj⟩ : ℝ) - 1)
  have hchar : (tridiagT k d α (j + 2)).charpoly = A.det := rfl
  rw [hchar, Matrix.det_succ_row A (Fin.last (j + 1))]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  -- Zero out columns 0..j-1
  have hzero_col : ∀ c : Fin j, A (Fin.last (j + 1)) c.castSucc.castSucc = 0 := by
    intro c
    have hcval : c.castSucc.castSucc.val + 1 < (Fin.last (j + 1)).val := by simp [Fin.val_last]
    have hM0 : M (Fin.last (j + 1)) c.castSucc.castSucc = 0 := by
      simp only [M, tridiagT, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show A (Fin.last (j + 1)) c.castSucc.castSucc =
        - Polynomial.C (M (Fin.last (j + 1)) c.castSucc.castSucc) from
      Matrix.charmatrix_apply_ne M _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    rw [hM0, map_zero, neg_zero]
  have hsum0 : (∑ c : Fin j, (-1 : Polynomial ℝ) ^ ((Fin.last (j + 1) : ℕ) + (c.castSucc.castSucc : ℕ)) *
      A (Fin.last (j + 1)) c.castSucc.castSucc *
      (A.submatrix (Fin.last (j + 1)).succAbove c.castSucc.castSucc.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hzero_col c]
    simp
  rw [hsum0, zero_add]
  -- Evaluate last column term c = Fin.last (j + 1)
  have hdiag : A (Fin.last (j + 1)) (Fin.last (j + 1)) =
      Polynomial.X - Polynomial.C (α * (d ⟨j + 1, hj⟩ : ℝ)) := by
    have hMdiag : M (Fin.last (j + 1)) (Fin.last (j + 1)) = α * (d ⟨j + 1, hj⟩ : ℝ) := by
      simp [M, tridiagT, hj]
    rw [show A (Fin.last (j + 1)) (Fin.last (j + 1)) =
        Polynomial.X - Polynomial.C (M (Fin.last (j + 1)) (Fin.last (j + 1))) from
      Matrix.charmatrix_apply_eq M _, hMdiag]
  have hdet_main : (A.submatrix (Fin.last (j + 1)).succAbove (Fin.last (j + 1)).succAbove).det =
      (tridiagT k d α (j + 1)).charpoly := by
    rw [Fin.succAbove_last]
    change (A.submatrix Fin.castSucc Fin.castSucc).det = _
    rw [s2501_charmatrix_submatrix_castSucc, s2501_tridiagT_submatrix]
    rfl
  have hsign1 : (-1 : Polynomial ℝ) ^ ((Fin.last (j + 1) : ℕ) + (Fin.last (j + 1) : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul]
    norm_num
  -- Evaluate subdiagonal column term c = (Fin.last j).castSucc
  have hsub1 : A (Fin.last (j + 1)) (Fin.last j).castSucc = - Polynomial.C t := by
    have hMsub : M (Fin.last (j + 1)) (Fin.last j).castSucc = t := by
      simp only [M, tridiagT, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [↓reduceIte, dif_pos hj]
      rfl
    rw [show A (Fin.last (j + 1)) (Fin.last j).castSucc =
        - Polynomial.C (M (Fin.last (j + 1)) (Fin.last j).castSucc) from
      Matrix.charmatrix_apply_ne M _ _ (by intro h; have := congrArg Fin.val h; simp at this), hMsub]
  -- Expand minor along column Fin.last j
  let B : Matrix (Fin (j + 1)) (Fin (j + 1)) (Polynomial ℝ) :=
    A.submatrix (Fin.last (j + 1)).succAbove ((Fin.last j).castSucc).succAbove
  have hBdet : B.det = (-1 : Polynomial ℝ) ^ ((Fin.last j : ℕ) + (Fin.last j : ℕ)) *
      (- Polynomial.C t) * (tridiagT k d α j).charpoly := by
    rw [Matrix.det_succ_column B (Fin.last j), Fin.sum_univ_castSucc]
    have hzero_row : ∀ r : Fin j, B r.castSucc (Fin.last j) = 0 := by
      intro r
      have hrval : r.castSucc.val + 1 < (Fin.last (j + 1)).val := by simp [Fin.val_last]
      have hsucc : ((Fin.last j).castSucc).succAbove (Fin.last j) = Fin.last (j + 1) := by
        rw [Fin.succAbove_castSucc_self]; rfl
      simp only [B, Matrix.submatrix_apply, Fin.succAbove_last, hsucc]
      have hMr : M r.castSucc.castSucc (Fin.last (j + 1)) = 0 := by
        simp only [M, tridiagT, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [show A r.castSucc.castSucc (Fin.last (j + 1)) =
          - Polynomial.C (M r.castSucc.castSucc (Fin.last (j + 1))) from
        Matrix.charmatrix_apply_ne M _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      rw [hMr, map_zero, neg_zero]
    have hsumr : (∑ r : Fin j, (-1 : Polynomial ℝ) ^ ((r.castSucc : ℕ) + (Fin.last j : ℕ)) *
        B r.castSucc (Fin.last j) * (B.submatrix r.castSucc.succAbove (Fin.last j).succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hzero_row r]
      simp
    rw [hsumr, zero_add]
    have hBdiag : B (Fin.last j) (Fin.last j) = - Polynomial.C t := by
      have hsucc : ((Fin.last j).castSucc).succAbove (Fin.last j) = Fin.last (j + 1) := by
        rw [Fin.succAbove_castSucc_self]; rfl
      simp only [B, Matrix.submatrix_apply, Fin.succAbove_last, hsucc]
      have hMt : M (Fin.last j).castSucc (Fin.last (j + 1)) = t := by
        simp only [M, tridiagT, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
        rw [if_neg (by omega)]
        simp only [↓reduceIte, dif_pos hj]
        rfl
      rw [show A (Fin.last j).castSucc (Fin.last (j + 1)) =
          - Polynomial.C (M (Fin.last j).castSucc (Fin.last (j + 1))) from
        Matrix.charmatrix_apply_ne M _ _ (by intro h; have := congrArg Fin.val h; simp at this), hMt]
    have hBminor : (B.submatrix (Fin.last j).succAbove (Fin.last j).succAbove).det =
        (tridiagT k d α j).charpoly := by
      have hBsub : B.submatrix (Fin.last j).succAbove (Fin.last j).succAbove =
          (tridiagT k d α j).charmatrix := by
        ext r c
        have hc1 : ((Fin.last j).castSucc).succAbove c.castSucc = c.castSucc.castSucc :=
          Fin.succAbove_castSucc_of_lt _ _ c.isLt
        simp only [B, Matrix.submatrix_apply, Fin.succAbove_last, hc1]
        by_cases hrc : r = c
        · subst hrc
          simp only [A, Matrix.charmatrix_apply_eq, M, tridiagT, Matrix.of_apply, Fin.val_castSucc]
        · have hrc' : r.castSucc.castSucc ≠ c.castSucc.castSucc :=
            fun hq => hrc (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp hq))
          simp only [A, Matrix.charmatrix_apply_ne _ _ _ hrc', Matrix.charmatrix_apply_ne _ _ _ hrc,
            M, tridiagT, Matrix.of_apply, Fin.val_castSucc]
      rw [hBsub]
      rfl
    rw [hBdiag, hBminor]
  rw [hdiag, hdet_main, hsign1, one_mul, hsub1, hBdet]
  have hsign2 : (-1 : Polynomial ℝ) ^ ((Fin.last (j + 1) : ℕ) + ((Fin.last j).castSucc : ℕ)) *
      (- Polynomial.C t) * ((-1 : Polynomial ℝ) ^ ((Fin.last j : ℕ) + (Fin.last j : ℕ)) * (- Polynomial.C t)) =
      - Polynomial.C (t ^ 2) := by
    rw [Fin.val_last, Fin.val_castSucc, Fin.val_last]
    have hp1 : (-1 : Polynomial ℝ) ^ ((j + 1) + j) = -1 := by
      rw [show (j + 1) + j = 2 * j + 1 by omega, pow_add, pow_mul]
      norm_num
    have hp2 : (-1 : Polynomial ℝ) ^ (j + j) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hp1, hp2]
    rw [Polynomial.C_pow]
    ring
  calc
    (-1 : Polynomial ℝ) ^ ((Fin.last (j + 1) : ℕ) + ((Fin.last j).castSucc : ℕ)) *
        (- Polynomial.C t) *
        ((-1 : Polynomial ℝ) ^ ((Fin.last j : ℕ) + (Fin.last j : ℕ)) *
          (- Polynomial.C t) * (tridiagT k d α j).charpoly) +
      (Polynomial.X - Polynomial.C (α * (d ⟨j + 1, hj⟩ : ℝ))) * (tridiagT k d α (j + 1)).charpoly
    _ = (Polynomial.X - Polynomial.C (α * (d ⟨j + 1, hj⟩ : ℝ))) * (tridiagT k d α (j + 1)).charpoly +
        ((-1 : Polynomial ℝ) ^ ((Fin.last (j + 1) : ℕ) + ((Fin.last j).castSucc : ℕ)) *
          (- Polynomial.C t) * ((-1 : Polynomial ℝ) ^ ((Fin.last j : ℕ) + (Fin.last j : ℕ)) *
          (- Polynomial.C t))) * (tridiagT k d α j).charpoly := by ring
    _ = (Polynomial.X - Polynomial.C (α * (d ⟨j + 1, hj⟩ : ℝ))) * (tridiagT k d α (j + 1)).charpoly -
        Polynomial.C (t ^ 2) * (tridiagT k d α j).charpoly := by rw [hsign2]; ring

-- 条件给出 k ≥ 2 和 0 ≤ α < 1。递推分别处理零阶与一阶，最高层与其余层的平方根项分开计算。
theorem prove_claim_5 : Audit.A1671.claim_5 := by
  intro n k T root d α hG hα0 _ m j
  have hk2 : 2 ≤ k := hG.1
  have hmain : ∀ idx : ℕ, idx ≤ k → (tridiagT k d α idx).charpoly = polyP k d m α idx := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hle
      rcases idx with _ | _ | j'
      · simp [polyP, Matrix.charpoly, Matrix.det_fin_zero]
      · have h0 : tridiagT k d α 1 = Matrix.of (fun _ _ : Fin 1 => α) := by
          ext r c
          have hd0 : d ⟨0, by omega⟩ = 1 := s2501_d_zero_eq_one hG
          have hr : r = 0 := Subsingleton.elim r 0
          have hc : c = 0 := Subsingleton.elim c 0
          subst hr hc
          simp [tridiagT, show (0 : ℕ) < k by omega, hd0]
        rw [h0]
        simp only [Matrix.charpoly, polyP]
        rw [Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
        simp
      · have hj'k : j' + 1 < k := by omega
        rw [s2501_tridiagT_charpoly_rec j' hj'k]
        rw [ih (j' + 1) (by omega) (by omega), ih j' (by omega) (by omega)]
        simp only [polyP, dif_pos hj'k]
        congr 2
        congr 1
        dsimp only [m]
        rw [s2501_m_eq hG j' hj'k]
        obtain ⟨_, hge⟩ := s2501_levelCount_succ_eq hG j' hj'k
        split_ifs with htop
        · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        · have h1 : (0 : ℝ) ≤ (d ⟨j' + 1, hj'k⟩ : ℝ) - 1 := by
            have := hge htop
            have : (1 : ℝ) ≤ (d ⟨j' + 1, hj'k⟩ : ℝ) := by exact_mod_cast this
            linarith
          rw [mul_pow, Real.sq_sqrt h1]
  exact hmain (j.val + 1) (Nat.succ_le_of_lt j.isLt)

end Sub.S11562
