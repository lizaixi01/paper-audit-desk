import Mathlib
import Audit.A10324
import Audit.A10324s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10324s2

open Audit.A10324 Audit.A10324s2 Filter
open scoped Classical

private theorem act2 {n : ℕ} (G : Graph n) (v : Vec n) (i : Fin n) :
    Matrix.mulVec (Audit.A10324s2.adjMatrix G) v i = act G v i := by
  simp [act,links,Matrix.mulVec,dotProduct,Audit.A10324s2.adjMatrix,
    Finset.sum_filter,ite_mul]

private theorem avg2 {n : ℕ} (G : Graph n) : average G = avgDegree G := by
  have d : ∀ i, deg G i = (G.degree i:ℝ) := by
    intro i
    have e : links G i = G.neighborFinset i := by
      ext j
      simp [links]
    rw [deg,e,SimpleGraph.card_neighborFinset_eq_degree]
  unfold average avgDegree total
  simp_rw [d]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  rfl

private theorem herm2 {n : ℕ} (G : Graph n) :
    (Audit.A10324s2.adjMatrix G).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [Audit.A10324s2.adjMatrix,SimpleGraph.adj_comm (G:=G) (u:=j) (v:=i)]

private theorem rquot2 {n : ℕ} (G : Graph n) (x : EuclideanSpace ℝ (Fin n)) :
    RCLike.re (inner ℝ ((Audit.A10324s2.adjMatrix G).toEuclideanLin x) x) / ‖x‖ ^ 2 =
      rq G x.ofLp := by
  change RCLike.re (inner ℝ (WithLp.toLp 2 (Matrix.mulVec (Audit.A10324s2.adjMatrix G) x.ofLp)) x) / ‖x‖ ^ 2 =
    rq G x.ofLp
  simp [PiLp.inner_apply,RCLike.inner_apply,act2,rq,formA,mass,EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs,mul_comm]

private theorem peak2 {n : ℕ} [Nonempty (Fin n)] (G : Graph n) :
    ∃ r : ℝ, (∃ v : Vec n, v ≠ 0 ∧
      Matrix.mulVec (Audit.A10324s2.adjMatrix G) v = r • v) ∧
      ∀ v : Vec n, v ≠ 0 → rq G v ≤ r := by
  let T := (Audit.A10324s2.adjMatrix G).toEuclideanLin
  let E := EuclideanSpace ℝ (Fin n)
  let u : { x : E // x ≠ 0 } → ℝ := fun x =>
    RCLike.re (inner ℝ (T x.val) x.val) / ‖x.val‖ ^ 2
  have hs : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (herm2 G)
  have h : Module.End.HasEigenvalue T (⨆ x, u x) := hs.hasEigenvalue_iSup_of_finiteDimensional
  have hb : BddAbove (Set.range u) := by
    refine ⟨‖T.toContinuousLinearMap‖,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (le_abs_self _).trans (T.toContinuousLinearMap.rayleighQuotient_le_norm x.val)
  obtain ⟨x,hx⟩ := h.exists_hasEigenvector
  refine ⟨⨆ t, u t,⟨x.ofLp,?_,?_⟩,?_⟩
  · exact fun e => hx.2 (WithLp.ofLp_injective 2 e)
  · exact congrArg WithLp.ofLp hx.apply_eq_smul
  · intro v hv
    let x : E := WithLp.toLp 2 v
    have h0 : x ≠ 0 := fun e => hv (congrArg WithLp.ofLp e)
    exact (rquot2 G x).symm.le.trans (le_ciSup hb ⟨x,h0⟩)

private theorem eig2 {n : ℕ} (G : Graph n) (v : Vec n) (hv : v ≠ 0)
    (r : ℝ) (he : Matrix.mulVec (Audit.A10324s2.adjMatrix G) v = r • v) : rq G v = r := by
  have form : formA G v = r * mass v := by
    unfold formA mass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← act2,he,Pi.smul_apply,smul_eq_mul]
    ring
  have pos : 0 < mass v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  rw [rq,form,mul_div_cancel_right₀ _ pos.ne']

private theorem normalize2 {n : ℕ} [Nonempty (Fin n)] (G : Graph n)
    (v : Vec n) (hv : v ≠ 0) :
    ∃ w ∈ unitBox n, rq G v ≤ rq G w := by
  let u : Vec n := fun i => |v i|
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have pos : 0 < u i := (abs_pos.mpr hj).trans_le (hi j (Finset.mem_univ _))
  let w : Vec n := (u i)⁻¹ • u
  have hw : w ∈ unitBox n := by
    constructor
    · intro k
      change 0 ≤ (u i)⁻¹ * u k ∧ (u i)⁻¹ * u k ≤ 1
      rw [← div_eq_inv_mul]
      exact ⟨div_nonneg (abs_nonneg _) pos.le,(div_le_one pos).mpr (hi _ (Finset.mem_univ _))⟩
    · exact ⟨i,inv_mul_cancel₀ pos.ne'⟩
  refine ⟨w,hw,?_⟩
  have better : formA G v ≤ formA G u := by
    unfold formA act
    apply Finset.sum_le_sum
    intro k _
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => by simpa only [abs_mul] using le_abs_self (v k * v l)
  have scale : rq G w = rq G u := by
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    let T := (Audit.A10324s2.adjMatrix G).toEuclideanLin.toContinuousLinearMap
    refine (rquot2 G ((u i)⁻¹ • x)).symm.trans ?_
    exact (T.rayleigh_smul x (inv_ne_zero pos.ne')).trans (rquot2 G x)
  have same : mass u = mass v := by simp [mass,u]
  rw [scale,rq,rq,same]
  exact div_le_div_of_nonneg_right better (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem rad2 {n : ℕ} [Nonempty (Fin n)] (G : Graph n) :
    radius G = Audit.A10324s2.spectralRadius G := by
  obtain ⟨r,⟨v,hv,he⟩,bound⟩ := peak2 G
  have box : ∀ t ∈ rq G '' unitBox n, t ≤ r := by
    rintro _ ⟨w,hw,rfl⟩
    apply bound
    obtain ⟨i,h⟩ := hw.2
    exact fun hz => by simp [hz] at h
  have er : rq G v = r := eig2 G v hv _ he
  obtain ⟨w,hw,le⟩ := normalize2 G v hv
  have hn : (rq G '' unitBox n).Nonempty := ⟨_,w,hw,rfl⟩
  have radius : Audit.A10324.radius G = r := by
    exact le_antisymm (csSup_le hn box)
      (er.symm.le.trans (le.trans (le_csSup ⟨r,box⟩ ⟨w,hw,rfl⟩)))
  rw [radius,Audit.A10324s2.spectralRadius]
  symm
  have max : ∀ t ∈ {a : ℝ | ∃ z : Vec n, z ≠ 0 ∧
      Matrix.mulVec (Audit.A10324s2.adjMatrix G) z = a • z}, t ≤ r := by
    rintro t ⟨z,hz,e⟩
    exact (eig2 G z hz t e).symm.le.trans (bound z hz)
  exact le_antisymm (csSup_le ⟨r,v,hv,he⟩ max) (le_csSup ⟨r,max⟩ ⟨v,hv,he⟩)

private noncomputable def stat2 {n : ℕ} (G : Graph n) (v : Vec n) (x : Fin n) :=
  (∑ y ∈ links G x, (deg G y-radius G*v y)) / deg G x

private theorem change2 {n : ℕ} [Nonempty (Fin n)] (G : Graph n) (v : Vec n) (x : Fin n) :
    (1 / ((G.neighborFinset x).card : ℝ)) *
      (∑ y ∈ G.neighborFinset x, ((G.degree y : ℝ) - Audit.A10324s2.spectralRadius G * v y)) =
      stat2 G v x := by
  have e (i : Fin n) : links G i = G.neighborFinset i := by
    ext j
    simp [links]
  simp only [stat2,deg,e,SimpleGraph.card_neighborFinset_eq_degree,rad2,div_eq_inv_mul,mul_one]

private theorem condition2 {n : ℕ} [Nonempty (Fin n)] (G : Graph n) :
    irregular G ↔ G.Connected ∧
      ∀ H : Graph n, H.Connected →
        Audit.A10324s2.spectralRadius H - avgDegree H ≤
        Audit.A10324s2.spectralRadius G - avgDegree G := by
  simp only [irregular,score,rad2,avg2]

private theorem small2 {n : ℕ} (G : Graph n) (v : Vec n) (x : Fin n) (hv : Principal G v x) :
    stat2 G v x ∈ Set.Icc (0:ℝ) n := by
  have bound (i : Fin n) : deg G i - radius G * v i ∈ Set.Icc (0:ℝ) n := by
    rw [← hv.eqn i,act]
    have s : (∑ j ∈ links G i, v j) ≤ deg G i := by
      refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun j _ => hv.le j)).trans ?_
      simp [deg]
    have d : deg G i ≤ n := by
      have c : (links G i).card ≤ n := by simpa using Finset.card_le_univ (links G i)
      unfold deg
      exact_mod_cast c
    exact ⟨sub_nonneg.mpr s,
      (sub_le_self _ (Finset.sum_nonneg (fun j _ => (hv.pos j).le))).trans d⟩
  have dg : 0 ≤ deg G x := Nat.cast_nonneg _
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j _ => (bound j).1) dg
  · by_cases he : deg G x = 0
    · simp [stat2,he]
    apply (div_le_iff₀ (lt_of_le_of_ne dg (Ne.symm he))).mpr
    refine (Finset.sum_le_sum (g:=fun _ => (n:ℝ)) (fun i _ => (bound i).2)).trans ?_
    simp [deg,mul_comm]

private def all2 (b : ℝ) : Prop :=
  ∀ (n : ℕ) (G : Graph n), irregular G → ∀ v x, Principal G v x →
    stat2 G v x ∈ Set.Icc 0 (b * Real.sqrt n)

private theorem exact2 : Audit.A10324s2.claim_1 ↔ ∃ b : ℝ, all2 b := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,?_⟩
    intro n G hg v x hv
    have : Nonempty (Fin n) := ⟨x⟩
    obtain ⟨c,u⟩ := (condition2 G).mp hg
    have e : Matrix.mulVec (Audit.A10324s2.adjMatrix G) v = Audit.A10324s2.spectralRadius G • v := by
      funext i
      rw [act2,hv.eqn,rad2,Pi.smul_apply,smul_eq_mul]
    rw [← change2]
    exact h n G c u v x e hv.pos hv.le hv.peak
  · rintro ⟨b,h⟩
    refine ⟨b,?_⟩
    intro n G c u v x e pos le peak
    have : Nonempty (Fin n) := ⟨x⟩
    have eqn : ∀ i, act G v i = radius G * v i := by
      intro i
      rw [← act2,e,rad2,Pi.smul_apply,smul_eq_mul]
    rw [change2]
    exact h n G ((condition2 G).mpr ⟨c,u⟩) v x ⟨pos,le,peak,eqn⟩

theorem solution : Audit.A10324.claim_2 ↔ Audit.A10324s2.claim_1 := by
  rw [exact2]
  constructor
  · rintro ⟨C,hC,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    refine ⟨max C (N:ℝ),?_⟩
    intro n G hg v x hv
    by_cases hn : N ≤ n
    · have r := hN n hn G hg v x hv
      exact ⟨r.1,r.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
    · have r := small2 G v x hv
      have hn1 : 1 ≤ (n:ℝ) := by
        have l : 1 ≤ n := (Nat.zero_le x.val).trans_lt x.isLt
        exact_mod_cast l
      have d : (n:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hn)
      refine ⟨r.1,r.2.trans (d.trans ?_)⟩
      calc
        (N:ℝ) ≤ N * Real.sqrt (n:ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr hn1)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  · rintro ⟨b,h⟩
    refine ⟨max b 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
    exact Filter.Eventually.of_forall (fun n G hg v x hv =>
      ⟨(h n G hg v x hv).1,(h n G hg v x hv).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩)

end Sub.S10324s2
