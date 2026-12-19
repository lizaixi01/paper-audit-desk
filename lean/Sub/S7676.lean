import Mathlib
import Audit.A4336

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7676

open Audit.A4336

open Matrix
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

theorem eigenbasis_perm (A : Matrix V V ℂ) (h : A.IsHermitian)
    (idx : V ≃ Fin (Fintype.card V)) :
    ∃ U : Matrix.unitaryGroup V ℂ, A = (U : Matrix V V ℂ) *
      diagonal (fun i => ((h.eigenvalues₀ (idx i)) : ℂ)) * star (U : Matrix V V ℂ) := by
  let std : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let p := idx.trans std
  let W : Matrix V V ℂ := h.eigenvectorUnitary
  let U := W.submatrix (Equiv.refl V) p
  have unit : U ∈ Matrix.unitaryGroup V ℂ := Matrix.submatrix_equiv_mem_unitary.mpr
    h.eigenvectorUnitary.property
  let d : V → ℂ := RCLike.ofReal ∘ h.eigenvalues
  have eq : (fun i => ((h.eigenvalues₀ (idx i)) : ℂ)) = d ∘ p := by
    funext i
    change (h.eigenvalues₀ (idx i) : ℂ) = (h.eigenvalues₀ (std.symm (std (idx i))) : ℂ)
    rw [Equiv.symm_apply_apply]
  refine ⟨⟨U,unit⟩,?_⟩
  change A = U * diagonal _ * star U
  unfold U
  rw [eq,← Matrix.submatrix_diagonal_equiv,Matrix.submatrix_mul_equiv,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have hspec := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] at hspec
  exact hspec

theorem prove_claim_1 : Audit.A4336.claim_1 := by
  intro V fin de E
  have h := hermAdj_hermitian E
  refine ⟨h,eigenbasis_perm _ h _,?_,h.splits_charpoly⟩
  intro z mem
  rw [h.roots_charpoly_eq_eigenvalues] at mem
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp mem
  exact Complex.ofReal_im _

theorem allowed_step {E : V → V → Prop} {u v : V} (h : hermAdj E u v ≠ 0) :
    underAdj E u v := by
  by_cases q : u = v
  · subst v; simp [hermAdj] at h
  refine ⟨q,?_⟩
  by_contra! r
  exact h (by simp [hermAdj,r.1,r.2])

theorem matrix_weight (E : V → V → Prop) (k : ℕ) (u v : V) :
    (hermAdj E ^ k) u v =
      ∑ w : Fin (k+1) → V, if w 0 = u ∧ w (Fin.last k) = v then walkWeight E w else 0 := by
  induction k generalizing u v with
  | zero =>
    let e : (Fin 1 → V) ≃ V := Equiv.funUnique _ _
    rw [← Equiv.sum_comp e.symm]
    simp [e,Equiv.funUnique,walkWeight,Matrix.one_apply,ite_and]
  | succ k ih =>
    let e := Fin.consEquiv (n:=k+1) (fun _ => V)
    rw [pow_succ',Matrix.mul_apply,← Equiv.sum_comp e,Fintype.sum_prod_type]
    have step (s : V) (t : Fin (k+1) → V) :
        walkWeight E (e (s,t)) = hermAdj E s (t 0) * walkWeight E t := by
      unfold walkWeight
      rw [Fin.prod_univ_succ]
      simp [e,Fin.consEquiv]
    have beginAt (s : V) (t : Fin (k+1) → V) : e (s,t) 0 = s := by
      simp [e,Fin.consEquiv]
    have endAt (s : V) (t : Fin (k+1) → V) : e (s,t) (Fin.last (k+1)) = t (Fin.last k) := by
      change e (s,t) (Fin.last k).succ = _
      simp [e,Fin.consEquiv]
    simp_rw [step,beginAt,endAt,ih,Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun (s : V) (t : Fin (k+1) → V) =>
        if s = u ∧ t (Fin.last k) = v then hermAdj E s (t 0) * walkWeight E t else 0)]
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : w (Fin.last k) = v
    · simp [he]
    simp [he]

theorem prove_claim_4 : Audit.A4336.claim_4 := by
  intro V fin de E u v k _
  rw [matrix_weight]
  apply Finset.sum_congr rfl
  intro w _
  by_cases z : walkWeight E w = 0
  · simp [z]
  have steps (i : Fin k) : underAdj E (w i.castSucc) (w i.succ) :=
    allowed_step (fun h => z (Finset.prod_eq_zero (Finset.mem_univ i) h))
  simp [Walk,steps]

theorem edge_product (E : V → V → Prop) (u v : V) :
    hermAdj E u v * hermAdj E v u = if underAdj E u v then 1 else 0 := by
  by_cases e : u = v
  · subst v; simp [hermAdj,underAdj]
  by_cases a : E u v <;> by_cases b : E v u <;>
    simp [hermAdj,underAdj,e,Ne.symm e,a,b,Complex.I_mul_I]

theorem degree_square (E : V → V → Prop) (u : V) :
    (hermAdj E ^ 2) u u = (underDegree E u : ℂ) := by
  rw [pow_two,Matrix.mul_apply,underDegree,Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun v _ => edge_product E u v

theorem diag_square (A : Matrix V V ℂ) (h : A.IsHermitian) :
    A ^ 2 = (h.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => ((h.eigenvalues i:ℂ) ^ 2))) * star h.eigenvectorUnitary.val := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, pow_two,
    Matrix.diagonal_mul_diagonal]
  simp [pow_two]

theorem ev_mem (A : Matrix V V ℂ) (h : A.IsHermitian) (i : V) :
    (h.eigenvalues i:ℂ) ∈ A.charpoly.roots := by
  rw [h.roots_charpoly_eq_eigenvalues]
  exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩

theorem row_mass (U : Matrix.unitaryGroup V ℂ) (u : V) :
    ∑ i, Complex.normSq (U.val u i) = 1 := by
  have eq := congrArg (fun M : Matrix V V ℂ => M u u)
    (show U.val * star U.val = 1 from U.property.2)
  simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.mul_conj] at eq
  exact_mod_cast eq

theorem diagonal_moment (A : Matrix V V ℂ) (h : A.IsHermitian) (u : V) :
    ((A ^ 2) u u).re =
      ∑ i, (h.eigenvalues i)^2 * Complex.normSq (h.eigenvectorUnitary.val u i) := by
  rw [diag_square A h,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    mul_comm _ (_ ^ 2),mul_assoc,Complex.star_def,Complex.mul_conj]
  norm_cast

theorem small_deg (E : V → V → Prop)
    (h : ∀ z : ℂ, z ∈ (hermAdj E).charpoly.roots →
      z.re < Real.sqrt 2 ∧ -Real.sqrt 2 < z.re) (u : V) : underDegree E u ≤ 1 := by
  let H := hermAdj E
  let hh := hermAdj_hermitian E
  have sq (i : V) : hh.eigenvalues i ^2 < 2 := by
    have v := h _ (ev_mem H hh i)
    simpa only [Complex.ofReal_re,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)] using
      sq_lt_sq' v.2 v.1
  let f := fun i => Complex.normSq (hh.eigenvectorUnitary.val u i)
  have mass : ∑ i, f i = 1 := row_mass _ _
  have ex : ∃ i, 0 < f i := by
    by_contra! bad
    have l := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => bad i)
    linarith
  obtain ⟨i,hi⟩ := ex
  have le (j : V) (_ : j ∈ Finset.univ) : hh.eigenvalues j ^2 * f j ≤ 2*f j :=
    mul_le_mul_of_nonneg_right (sq j).le (Complex.normSq_nonneg _)
  have l := Finset.sum_lt_sum le ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (sq i) hi⟩
  rw [← Finset.mul_sum,mass,mul_one] at l
  have m := diagonal_moment (hermAdj E) hh u
  rw [degree_square,Complex.natCast_re] at m
  have d : (underDegree E u : ℝ) < 2 := lt_of_eq_of_lt m l
  exact Nat.le_of_lt_succ (by exact_mod_cast d)

theorem single_degree (E : V → V → Prop) :
    (∀ u, ∀ v w, ¬ (underAdj E u v ∧ underAdj E u w ∧ v ≠ w)) ↔
    ∀ u, underDegree E u ≤ 1 := by
  constructor
  · intro h u
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra e
    exact h u x y ⟨(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2,e⟩
  intro h u v w
  rintro ⟨a,b,ne⟩
  exact ne (Finset.card_le_one.mp (h u) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
    w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩))

theorem single_square (E : V → V → Prop) (d : ∀ u, underDegree E u ≤ 1) :
    hermAdj E ^ 2 = Matrix.diagonal (fun i => (underDegree E i : ℂ)) := by
  ext i j
  by_cases e : i = j
  · subst j; rw [degree_square,Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ e,pow_two,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases l : hermAdj E i k = 0
  · rw [l,zero_mul]
  by_cases r : hermAdj E k j = 0
  · rw [r,mul_zero]
  obtain ⟨ne,w⟩ := allowed_step l
  exact False.elim ((single_degree E).mpr d k i j ⟨⟨ne.symm,w.symm⟩,allowed_step r,e⟩)

theorem eigen_square_degree (E : V → V → Prop) (d : ∀ u, underDegree E u ≤ 1)
    (i : V) : ∃ v, (hermAdj_hermitian E).eigenvalues i ^ 2 = (underDegree E v : ℝ) := by
  let h := hermAdj_hermitian E
  let U := h.eigenvectorUnitary.val
  have wu : star U * U = 1 := h.eigenvectorUnitary.property.1
  have ex : ∃ v, U v i ≠ 0 := by
    by_contra! bad
    have e := congrArg (fun M : Matrix V V ℂ => M i i) wu
    simp [Matrix.mul_apply,bad] at e
  obtain ⟨v,hv⟩ := ex
  refine ⟨v,?_⟩
  have mat : Matrix.diagonal (fun i => (underDegree E i:ℂ)) * U =
      U * Matrix.diagonal (fun i => ((h.eigenvalues i:ℂ)^2)) := by
    rw [← single_square E d,diag_square _ h]
    change _ * star U * U = _
    rw [Matrix.mul_assoc,wu,mul_one]
  have e := congrArg (fun M : Matrix V V ℂ => M v i) mat
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at e
  rw [mul_comm (U v i)] at e
  exact_mod_cast mul_right_cancel₀ hv e.symm

theorem prove_claim_8 : Audit.A4336.claim_8 := by
  intro V fin de E
  let h := hermAdj_hermitian E
  have one (d : ∀ u, underDegree E u ≤ 1) (z) (hz : z ∈ (hermAdj E).charpoly.roots) :
      -1 ≤ z.re ∧ z.re ≤ 1 := by
    rw [h.roots_charpoly_eq_eigenvalues] at hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨v,hv⟩ := eigen_square_degree E d i
    have l : (underDegree E v:ℝ) ≤ 1 := by exact_mod_cast d v
    change -1 ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ 1
    change h.eigenvalues i ^2 = _ at hv
    constructor <;> nlinarith
  have sm (p : ∀ z : ℂ, z ∈ (hermAdj E).charpoly.roots → -1 ≤ z.re ∧ z.re ≤ 1)
      (z : ℂ) (hz : z ∈ (hermAdj E).charpoly.roots) :
      z.re < Real.sqrt 2 ∧ -Real.sqrt 2 < z.re := by
    have t : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
    have := p z hz
    constructor <;> linarith
  rw [single_degree]
  exact ⟨⟨fun g => one (small_deg E g),sm⟩,fun p => small_deg E (sm p),one⟩

theorem prove_claim_25 : Audit.A4336.claim_25 := by
  intro V fin de E
  let h := hermAdj_hermitian E
  constructor
  · intro root
    have eig (i) : (h.eigenvalues i:ℂ)^2 = 1 := by
      rcases root _ (ev_mem _ h i) with eq|eq <;> rw [eq] <;> norm_num
    have unit : hermAdj E ^ 2 = 1 := by
      rw [diag_square _ h]
      simp only [eig,Matrix.diagonal_one,mul_one]
      exact h.eigenvectorUnitary.property.2
    intro u
    have d := degree_square E u
    rw [unit,Matrix.one_apply_eq] at d
    have e : underDegree E u = 1 := by exact_mod_cast d.symm
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp e
    refine ⟨v, (Finset.mem_filter.mp (hv.symm ▸ Finset.mem_singleton_self _)).2,?_⟩
    intro w adj
    have t : w ∈ Finset.univ.filter (underAdj E u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩
    simpa [hv] using t
  intro uniq
  have deg (u) : underDegree E u = 1 := by
    obtain ⟨v,a,b⟩ := uniq u
    apply Finset.card_eq_one.mpr
    refine ⟨v,?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => b _ h.2,by rintro rfl;exact ⟨Finset.mem_univ _,a⟩⟩
  intro z mem
  rw [h.roots_charpoly_eq_eigenvalues] at mem
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp mem
  obtain ⟨v,hv⟩ := eigen_square_degree E (fun u => (deg u).le) i
  rw [deg,Nat.cast_one] at hv
  change (h.eigenvalues i : ℂ) = 1 ∨ (h.eigenvalues i : ℂ) = -1
  have eq : (h.eigenvalues i : ℂ) ^ 2 = 1 := by exact_mod_cast hv
  exact sq_eq_one_iff.mp eq

end Sub.S7676
