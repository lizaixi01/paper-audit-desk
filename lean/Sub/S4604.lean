import Mathlib
import Audit.A4301
import Audit.A4301s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4604

lemma degOf_eq_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    Audit.A4301s1.degOf G v = G.degree v := by
  classical
  simp only [Audit.A4301s1.degOf, SimpleGraph.degree, SimpleGraph.neighborFinset]
  congr 1
  ext u
  simp only [Set.mem_toFinset]
  simp [SimpleGraph.neighborSet]

lemma edgeFinsetOf_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Audit.A4301s1.edgeFinsetOf G = @SimpleGraph.edgeFinset V G (Fintype.ofFinite _) := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  ext e
  constructor
  · intro he
    obtain ⟨u, v, rfl, hadj⟩ : ∃ u v, e = s(u, v) ∧ G.Adj u v := (Finset.mem_filter.mp he).2
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr hadj)
  · intro he
    obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
    have hadj : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, rfl, hadj⟩

lemma edgeMinDeg_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V) :
    Audit.A4301s1.edgeMinDeg G e = (Audit.A4301.mPolyEdgeDegrees G e).1 := by
  classical
  obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
  have h1 : Audit.A4301s1.edgeMinDeg G s(a, b) =
      min (Audit.A4301s1.degOf G a) (Audit.A4301s1.degOf G b) := rfl
  rw [h1, degOf_eq_degree, degOf_eq_degree]
  unfold Audit.A4301.mPolyEdgeDegrees
  have heq : s((Quot.out s(a, b)).1, (Quot.out s(a, b)).2) = s(a, b) := Quot.out_eq _
  dsimp only
  rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy]
  · rw [hx, hy]
    exact min_comm _ _

lemma edgeMaxDeg_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V) :
    Audit.A4301s1.edgeMaxDeg G e = (Audit.A4301.mPolyEdgeDegrees G e).2 := by
  classical
  obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
  have h1 : Audit.A4301s1.edgeMaxDeg G s(a, b) =
      max (Audit.A4301s1.degOf G a) (Audit.A4301s1.degOf G b) := rfl
  rw [h1, degOf_eq_degree, degOf_eq_degree]
  unfold Audit.A4301.mPolyEdgeDegrees
  have heq : s((Quot.out s(a, b)).1, (Quot.out s(a, b)).2) = s(a, b) := Quot.out_eq _
  dsimp only
  rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy]
  · rw [hx, hy]
    exact max_comm _ _

lemma sum_edgeFinsetOf_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : ℕ → ℕ → ℝ) :
    (∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
      F (Audit.A4301s1.edgeMinDeg G e) (Audit.A4301s1.edgeMaxDeg G e)) =
    ∑ e ∈ @SimpleGraph.edgeFinset V G (Fintype.ofFinite _),
      F (Audit.A4301.mPolyEdgeDegrees G e).1 (Audit.A4301.mPolyEdgeDegrees G e).2 := by
  rw [edgeFinsetOf_eq]
  apply Finset.sum_congr rfl
  intro e _
  rw [edgeMinDeg_eq, edgeMaxDeg_eq]

lemma eval_monomial_edgeExp {ι : Type*} [DecidableEq ι] [Fintype ι] (G : SimpleGraph ι) (e : Sym2 ι)
    (x y : ℝ) :
    MvPolynomial.eval (fun i => if i = 0 then x else y)
        (MvPolynomial.monomial (Audit.A4301s1.edgeExp G e) 1) =
      x ^ (Audit.A4301s1.edgeMinDeg G e) * y ^ (Audit.A4301s1.edgeMaxDeg G e) := by
  classical
  have hsplit : MvPolynomial.monomial (Audit.A4301s1.edgeExp G e) (1 : ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 (Audit.A4301s1.edgeMinDeg G e)) 1 *
        MvPolynomial.monomial (Finsupp.single 1 (Audit.A4301s1.edgeMaxDeg G e)) 1 := by
    rw [MvPolynomial.monomial_mul_monomial]
    simp [Audit.A4301s1.edgeExp]
  simp only [hsplit, map_mul, MvPolynomial.eval_monomial, one_mul]
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  simp

lemma eval_mPoly {ι : Type*} [DecidableEq ι] [Fintype ι] (G : SimpleGraph ι) (x y : ℝ) :
    MvPolynomial.eval (fun i => if i = 0 then x else y) (Audit.A4301s1.mPoly G) =
      ∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
        x ^ (Audit.A4301s1.edgeMinDeg G e) * y ^ (Audit.A4301s1.edgeMaxDeg G e) := by
  classical
  unfold Audit.A4301s1.mPoly
  rw [MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact eval_monomial_edgeExp G e x y

lemma mPolyFun_eq_eval_mPoly {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x y : ℝ) :
    Audit.A4301.mPolyFun G x y =
      MvPolynomial.eval (fun i => if i = 0 then x else y) (Audit.A4301s1.mPoly G) := by
  classical
  have hfin : @SimpleGraph.edgeFinset V G (Fintype.ofFinite _) = G.edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  unfold Audit.A4301.mPolyFun
  rw [eval_mPoly, sum_edgeFinsetOf_eq G (fun a b => x ^ a * y ^ b), hfin]

lemma mPolyDx_const_monomial (c : ℝ) (a b : ℕ) (x y : ℝ) :
    Audit.A4301.mPolyDx (fun x y => c * (x ^ a * y ^ b)) x y = (a : ℝ) * (c * (x ^ a * y ^ b)) := by
  unfold Audit.A4301.mPolyDx
  have h1 : deriv (fun x : ℝ => c * (x ^ a * y ^ b)) x =
      (c * y ^ b) * ((a : ℝ) * x ^ (a - 1)) := by
    have heq : (fun x : ℝ => c * (x ^ a * y ^ b)) = (fun x => (c * y ^ b) * x ^ a) := by
      funext t
      ring
    rw [heq, deriv_const_mul_field, (hasDerivAt_pow a x).deriv]
  rw [h1]
  cases a with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one]
    rw [pow_succ]
    push_cast
    ring

lemma mPolyDy_const_monomial (c : ℝ) (a b : ℕ) (x y : ℝ) :
    Audit.A4301.mPolyDy (fun x y => c * (x ^ a * y ^ b)) x y = (b : ℝ) * (c * (x ^ a * y ^ b)) := by
  unfold Audit.A4301.mPolyDy
  have h1 : deriv (fun y : ℝ => c * (x ^ a * y ^ b)) y =
      (c * x ^ a) * ((b : ℝ) * y ^ (b - 1)) := by
    have heq : (fun y : ℝ => c * (x ^ a * y ^ b)) = (fun y => (c * x ^ a) * y ^ b) := by
      funext t
      ring
    rw [heq, deriv_const_mul_field, (hasDerivAt_pow b y).deriv]
  rw [h1]
  cases b with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one]
    rw [pow_succ]
    push_cast
    ring

lemma mPolyDx_iterate_const_monomial (r a b : ℕ) (c x y : ℝ) :
    (Audit.A4301.mPolyDx^[r] (fun x y => c * (x ^ a * y ^ b))) x y =
      ((a : ℝ) ^ r) * (c * (x ^ a * y ^ b)) := by
  induction r generalizing c x y with
  | zero => simp
  | succ r ihr =>
    rw [Function.iterate_succ_apply']
    have hfun : Audit.A4301.mPolyDx^[r] (fun x y => c * (x ^ a * y ^ b)) =
        fun x y => ((a : ℝ) ^ r * c) * (x ^ a * y ^ b) := by
      funext x y
      exact (ihr c _ _).trans (by ring)
    simp_rw [hfun, mPolyDx_const_monomial, pow_succ]
    ring

lemma mPolyDy_iterate_const_monomial (r a b : ℕ) (c x y : ℝ) :
    (Audit.A4301.mPolyDy^[r] (fun x y => c * (x ^ a * y ^ b))) x y =
      ((b : ℝ) ^ r) * (c * (x ^ a * y ^ b)) := by
  induction r generalizing c x y with
  | zero => simp
  | succ r ihr =>
    rw [Function.iterate_succ_apply']
    have hfun : Audit.A4301.mPolyDy^[r] (fun x y => c * (x ^ a * y ^ b)) =
        fun x y => ((b : ℝ) ^ r * c) * (x ^ a * y ^ b) := by
      funext x y
      exact (ihr c _ _).trans (by ring)
    simp_rw [hfun, mPolyDy_const_monomial, pow_succ]
    ring

lemma mPolyDy_iterate_mPolyFun {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : ℕ) (x y : ℝ) :
    (Audit.A4301.mPolyDy^[s] (Audit.A4301.mPolyFun G)) x y =
      ∑ e ∈ @SimpleGraph.edgeFinset V G (Fintype.ofFinite _),
        (((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ) ^ s) *
          (x ^ (Audit.A4301.mPolyEdgeDegrees G e).1 * y ^ (Audit.A4301.mPolyEdgeDegrees G e).2) := by
  classical
  induction s generalizing x y with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    unfold Audit.A4301.mPolyFun
    congr 1
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  | succ s ihs =>
    rw [Function.iterate_succ_apply']
    show y * deriv (fun y => (Audit.A4301.mPolyDy^[s] (Audit.A4301.mPolyFun G)) x y) y = _
    have hfun : (fun y => (Audit.A4301.mPolyDy^[s] (Audit.A4301.mPolyFun G)) x y) =
        ∑ e ∈ @SimpleGraph.edgeFinset V G (Fintype.ofFinite _),
          fun y => (((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ) ^ s) *
            (x ^ (Audit.A4301.mPolyEdgeDegrees G e).1 * y ^ (Audit.A4301.mPolyEdgeDegrees G e).2) := by
      funext y
      rw [Finset.sum_apply]
      exact ihs x y
    rw [hfun, deriv_sum (fun e _ => by fun_prop), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have h := mPolyDy_const_monomial (((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ) ^ s)
      (Audit.A4301.mPolyEdgeDegrees G e).1 (Audit.A4301.mPolyEdgeDegrees G e).2 x y
    exact h.trans (by rw [pow_succ]; ring)

lemma mPolyDxDy_iterate_mPolyFun {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r s : ℕ) (x y : ℝ) :
    (Audit.A4301.mPolyDx^[r] (Audit.A4301.mPolyDy^[s] (Audit.A4301.mPolyFun G))) x y =
      ∑ e ∈ @SimpleGraph.edgeFinset V G (Fintype.ofFinite _),
        (((Audit.A4301.mPolyEdgeDegrees G e).1 : ℝ) ^ r *
          ((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ) ^ s) *
          (x ^ (Audit.A4301.mPolyEdgeDegrees G e).1 * y ^ (Audit.A4301.mPolyEdgeDegrees G e).2) := by
  classical
  induction r generalizing x y with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact mPolyDy_iterate_mPolyFun G s x y
  | succ r ihr =>
    rw [Function.iterate_succ_apply']
    show x * deriv (fun x => (Audit.A4301.mPolyDx^[r]
      (Audit.A4301.mPolyDy^[s] (Audit.A4301.mPolyFun G))) x y) x = _
    have hfun : (fun x => (Audit.A4301.mPolyDx^[r]
        (Audit.A4301.mPolyDy^[s] (Audit.A4301.mPolyFun G))) x y) =
        ∑ e ∈ @SimpleGraph.edgeFinset V G (Fintype.ofFinite _),
          fun x => ((((Audit.A4301.mPolyEdgeDegrees G e).1 : ℝ) ^ r *
            ((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ) ^ s) *
            (x ^ (Audit.A4301.mPolyEdgeDegrees G e).1 * y ^ (Audit.A4301.mPolyEdgeDegrees G e).2)) := by
      funext x
      rw [Finset.sum_apply]
      exact ihr x y
    rw [hfun, deriv_sum (fun e _ => by fun_prop), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have h := mPolyDx_const_monomial
      (((Audit.A4301.mPolyEdgeDegrees G e).1 : ℝ) ^ r *
        ((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ) ^ s)
      (Audit.A4301.mPolyEdgeDegrees G e).1 (Audit.A4301.mPolyEdgeDegrees G e).2 x y
    exact h.trans (by rw [pow_succ]; ring)

lemma mPolyDxDy_iterate_mPolyFun_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r s : ℕ) :
    (Audit.A4301.mPolyDx^[r] (Audit.A4301.mPolyDy^[s] (Audit.A4301.mPolyFun G))) 1 1 =
      ∑ e ∈ @SimpleGraph.edgeFinset V G (Fintype.ofFinite _),
        ((Audit.A4301.mPolyEdgeDegrees G e).1 : ℝ) ^ r *
          ((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ) ^ s := by
  rw [mPolyDxDy_iterate_mPolyFun]
  simp

lemma DxOp_monomial (s : Fin 2 →₀ ℕ) (c : ℝ) :
    Audit.A4301s1.DxOp (MvPolynomial.monomial s c) =
      MvPolynomial.monomial s (((s 0 : ℕ) : ℝ) * c) := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [Audit.A4301s1.DxOp]
  · simp [Audit.A4301s1.DxOp, MvPolynomial.support_monomial, hc]

lemma DyOp_monomial (s : Fin 2 →₀ ℕ) (c : ℝ) :
    Audit.A4301s1.DyOp (MvPolynomial.monomial s c) =
      MvPolynomial.monomial s (((s 1 : ℕ) : ℝ) * c) := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [Audit.A4301s1.DyOp]
  · simp [Audit.A4301s1.DyOp, MvPolynomial.support_monomial, hc]

lemma DxOp_add (p q : MvPolynomial (Fin 2) ℝ) :
    Audit.A4301s1.DxOp (p + q) = Audit.A4301s1.DxOp p + Audit.A4301s1.DxOp q := by
  classical
  have hcoeff : ∀ s : Fin 2 →₀ ℕ, AddMonoidAlgebra.coeff (p + q) s =
      AddMonoidAlgebra.coeff p s + AddMonoidAlgebra.coeff q s := fun s => Finsupp.add_apply _ _ _
  have hsupp : (p + q).support ⊆ p.support ∪ q.support := Finsupp.support_add
  unfold Audit.A4301s1.DxOp
  calc (∑ s ∈ (p + q).support,
        MvPolynomial.monomial s (((s 0 : ℕ) : ℝ) * AddMonoidAlgebra.coeff (p + q) s))
      = ∑ s ∈ p.support ∪ q.support,
          MvPolynomial.monomial s (((s 0 : ℕ) : ℝ) * AddMonoidAlgebra.coeff (p + q) s) :=
        (Finset.sum_subset hsupp (fun s _ hs => by
          have h0 : AddMonoidAlgebra.coeff (p + q) s = 0 := Finsupp.notMem_support_iff.mp hs
          rw [hcoeff s] at h0
          simp [hcoeff s, h0]))
    _ = ∑ s ∈ p.support ∪ q.support,
          (MvPolynomial.monomial s (((s 0 : ℕ) : ℝ) * AddMonoidAlgebra.coeff p s) +
            MvPolynomial.monomial s (((s 0 : ℕ) : ℝ) * AddMonoidAlgebra.coeff q s)) :=
        Finset.sum_congr rfl (fun s _ => by rw [hcoeff s, mul_add, map_add])
    _ = (∑ s ∈ p.support ∪ q.support,
          MvPolynomial.monomial s (((s 0 : ℕ) : ℝ) * AddMonoidAlgebra.coeff p s)) +
        (∑ s ∈ p.support ∪ q.support,
          MvPolynomial.monomial s (((s 0 : ℕ) : ℝ) * AddMonoidAlgebra.coeff q s)) :=
        Finset.sum_add_distrib
    _ = (∑ s ∈ p.support, MvPolynomial.monomial s (((s 0 : ℕ) : ℝ) * AddMonoidAlgebra.coeff p s)) +
        (∑ s ∈ q.support, MvPolynomial.monomial s (((s 0 : ℕ) : ℝ) * AddMonoidAlgebra.coeff q s)) := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left (fun s _ hs => by
            have h0 : AddMonoidAlgebra.coeff p s = 0 := Finsupp.notMem_support_iff.mp hs
            simp [h0])).symm
        · exact (Finset.sum_subset Finset.subset_union_right (fun s _ hs => by
            have h0 : AddMonoidAlgebra.coeff q s = 0 := Finsupp.notMem_support_iff.mp hs
            simp [h0])).symm

lemma DyOp_add (p q : MvPolynomial (Fin 2) ℝ) :
    Audit.A4301s1.DyOp (p + q) = Audit.A4301s1.DyOp p + Audit.A4301s1.DyOp q := by
  classical
  have hcoeff : ∀ s : Fin 2 →₀ ℕ, AddMonoidAlgebra.coeff (p + q) s =
      AddMonoidAlgebra.coeff p s + AddMonoidAlgebra.coeff q s := fun s => Finsupp.add_apply _ _ _
  have hsupp : (p + q).support ⊆ p.support ∪ q.support := Finsupp.support_add
  unfold Audit.A4301s1.DyOp
  calc (∑ s ∈ (p + q).support,
        MvPolynomial.monomial s (((s 1 : ℕ) : ℝ) * AddMonoidAlgebra.coeff (p + q) s))
      = ∑ s ∈ p.support ∪ q.support,
          MvPolynomial.monomial s (((s 1 : ℕ) : ℝ) * AddMonoidAlgebra.coeff (p + q) s) :=
        (Finset.sum_subset hsupp (fun s _ hs => by
          have h0 : AddMonoidAlgebra.coeff (p + q) s = 0 := Finsupp.notMem_support_iff.mp hs
          rw [hcoeff s] at h0
          simp [hcoeff s, h0]))
    _ = ∑ s ∈ p.support ∪ q.support,
          (MvPolynomial.monomial s (((s 1 : ℕ) : ℝ) * AddMonoidAlgebra.coeff p s) +
            MvPolynomial.monomial s (((s 1 : ℕ) : ℝ) * AddMonoidAlgebra.coeff q s)) :=
        Finset.sum_congr rfl (fun s _ => by rw [hcoeff s, mul_add, map_add])
    _ = (∑ s ∈ p.support ∪ q.support,
          MvPolynomial.monomial s (((s 1 : ℕ) : ℝ) * AddMonoidAlgebra.coeff p s)) +
        (∑ s ∈ p.support ∪ q.support,
          MvPolynomial.monomial s (((s 1 : ℕ) : ℝ) * AddMonoidAlgebra.coeff q s)) :=
        Finset.sum_add_distrib
    _ = (∑ s ∈ p.support, MvPolynomial.monomial s (((s 1 : ℕ) : ℝ) * AddMonoidAlgebra.coeff p s)) +
        (∑ s ∈ q.support, MvPolynomial.monomial s (((s 1 : ℕ) : ℝ) * AddMonoidAlgebra.coeff q s)) := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left (fun s _ hs => by
            have h0 : AddMonoidAlgebra.coeff p s = 0 := Finsupp.notMem_support_iff.mp hs
            simp [h0])).symm
        · exact (Finset.sum_subset Finset.subset_union_right (fun s _ hs => by
            have h0 : AddMonoidAlgebra.coeff q s = 0 := Finsupp.notMem_support_iff.mp hs
            simp [h0])).symm

lemma DxOp_sum {ι : Type*} (S : Finset ι) (F : ι → MvPolynomial (Fin 2) ℝ) :
    Audit.A4301s1.DxOp (∑ e ∈ S, F e) = ∑ e ∈ S, Audit.A4301s1.DxOp (F e) := by
  classical
  induction S using Finset.induction with
  | empty => simp [Audit.A4301s1.DxOp]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DxOp_add, ih]

lemma DyOp_sum {ι : Type*} (S : Finset ι) (F : ι → MvPolynomial (Fin 2) ℝ) :
    Audit.A4301s1.DyOp (∑ e ∈ S, F e) = ∑ e ∈ S, Audit.A4301s1.DyOp (F e) := by
  classical
  induction S using Finset.induction with
  | empty => simp [Audit.A4301s1.DyOp]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DyOp_add, ih]

lemma DxOp_iterate_sum {ι : Type*} (r : ℕ) (S : Finset ι) (F : ι → MvPolynomial (Fin 2) ℝ) :
    Audit.A4301s1.DxOp^[r] (∑ e ∈ S, F e) = ∑ e ∈ S, Audit.A4301s1.DxOp^[r] (F e) := by
  induction r generalizing S F with
  | zero => simp
  | succ r ihr =>
    rw [Function.iterate_succ_apply', ihr, DxOp_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Function.iterate_succ_apply']

lemma DyOp_iterate_sum {ι : Type*} (r : ℕ) (S : Finset ι) (F : ι → MvPolynomial (Fin 2) ℝ) :
    Audit.A4301s1.DyOp^[r] (∑ e ∈ S, F e) = ∑ e ∈ S, Audit.A4301s1.DyOp^[r] (F e) := by
  induction r generalizing S F with
  | zero => simp
  | succ r ihr =>
    rw [Function.iterate_succ_apply', ihr, DyOp_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Function.iterate_succ_apply']

lemma DxOp_iterate_monomial (r : ℕ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    Audit.A4301s1.DxOp^[r] (MvPolynomial.monomial s c) =
      MvPolynomial.monomial s (((s 0 : ℕ) : ℝ) ^ r * c) := by
  induction r generalizing c with
  | zero => simp
  | succ r ihr =>
    rw [Function.iterate_succ_apply', ihr, DxOp_monomial, pow_succ]
    congr 1
    ring

lemma DyOp_iterate_monomial (r : ℕ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    Audit.A4301s1.DyOp^[r] (MvPolynomial.monomial s c) =
      MvPolynomial.monomial s (((s 1 : ℕ) : ℝ) ^ r * c) := by
  induction r generalizing c with
  | zero => simp
  | succ r ihr =>
    rw [Function.iterate_succ_apply', ihr, DyOp_monomial, pow_succ]
    congr 1
    ring

lemma eval_eq_sum_coeff (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval (fun i => if i = 0 then x else y) f =
      ∑ s ∈ f.support, AddMonoidAlgebra.coeff f s * (x ^ (s 0) * y ^ (s 1)) := by
  classical
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  calc (∏ i ∈ s.support, (if i = 0 then x else y) ^ (s i))
      = ∏ i : Fin 2, (if i = 0 then x else y) ^ (s i) :=
        Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])
    _ = x ^ (s 0) * y ^ (s 1) := by simp [Fin.prod_univ_two]

lemma eval_applyFD_mPoly {ι : Type*} [DecidableEq ι] [Fintype ι] (G : SimpleGraph ι)
    (f : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval (fun _ => (1 : ℝ)) (Audit.A4301s1.applyFD f (Audit.A4301s1.mPoly G)) =
      ∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
        MvPolynomial.eval (fun i => if i = 0 then (Audit.A4301s1.edgeMinDeg G e : ℝ)
          else (Audit.A4301s1.edgeMaxDeg G e : ℝ)) f := by
  classical
  calc MvPolynomial.eval (fun _ => (1 : ℝ)) (Audit.A4301s1.applyFD f (Audit.A4301s1.mPoly G))
      = ∑ s ∈ f.support, AddMonoidAlgebra.coeff f s *
          (∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
            ((Audit.A4301s1.edgeMinDeg G e : ℝ) ^ (s 0) *
              (Audit.A4301s1.edgeMaxDeg G e : ℝ) ^ (s 1))) := by
        unfold Audit.A4301s1.applyFD Audit.A4301s1.mPoly
        rw [MvPolynomial.eval_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [map_mul, DyOp_iterate_sum, DxOp_iterate_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        have heval : MvPolynomial.eval (fun _ => (1 : ℝ))
            (Audit.A4301s1.DxOp^[s 0] (Audit.A4301s1.DyOp^[s 1]
              (MvPolynomial.monomial (Audit.A4301s1.edgeExp G e) 1))) =
            ((Audit.A4301s1.edgeMinDeg G e : ℝ) ^ (s 0) *
              (Audit.A4301s1.edgeMaxDeg G e : ℝ) ^ (s 1)) := by
          rw [DyOp_iterate_monomial, DxOp_iterate_monomial]
          simp [MvPolynomial.eval_monomial, Audit.A4301s1.edgeExp]
        rw [heval]
        simp [MvPolynomial.eval_C]
    _ = ∑ s ∈ f.support, ∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
          AddMonoidAlgebra.coeff f s *
            ((Audit.A4301s1.edgeMinDeg G e : ℝ) ^ (s 0) *
              (Audit.A4301s1.edgeMaxDeg G e : ℝ) ^ (s 1)) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
    _ = ∑ e ∈ Audit.A4301s1.edgeFinsetOf G, ∑ s ∈ f.support,
          AddMonoidAlgebra.coeff f s *
            ((Audit.A4301s1.edgeMinDeg G e : ℝ) ^ (s 0) *
              (Audit.A4301s1.edgeMaxDeg G e : ℝ) ^ (s 1)) := Finset.sum_comm
    _ = ∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
          MvPolynomial.eval (fun i => if i = 0 then (Audit.A4301s1.edgeMinDeg G e : ℝ)
            else (Audit.A4301s1.edgeMaxDeg G e : ℝ)) f := by
        apply Finset.sum_congr rfl
        intro e _
        rw [eval_eq_sum_coeff]

lemma finsupp_single_add_eq (s : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) = s := by
  ext i
  fin_cases i <;> simp [Finsupp.add_apply, Finsupp.single_apply]

lemma eval_monomial_single_add (a b : ℕ) (c x y : ℝ) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y)
        (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) c) =
      c * (x ^ a * y ^ b) := by
  classical
  have hsplit : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) c =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a) 1 *
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) b) c := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
  simp only [hsplit, map_mul, MvPolynomial.eval_monomial, one_mul]
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  simp
  ring

lemma exists_finsupp_of_mpoly (f : MvPolynomial (Fin 2) ℝ) :
    ∃ a : Finsupp (ℕ × ℕ) ℝ,
      (∀ x y : ℝ, Audit.A4301.evalNatFinsupp a x y =
        MvPolynomial.eval (fun i => if i = 0 then x else y) f) ∧
      (∀ (F : ℝ → ℝ → ℝ) (x y : ℝ), Audit.A4301.applyNatOps a F x y =
        ∑ s ∈ f.support, AddMonoidAlgebra.coeff f s *
          (Audit.A4301.mPolyDx^[s 0] (Audit.A4301.mPolyDy^[s 1] F)) x y) := by
  classical
  have hfin : (Function.support (fun p : ℕ × ℕ =>
      AddMonoidAlgebra.coeff f (Finsupp.single 0 p.1 + Finsupp.single 1 p.2))).Finite := by
    apply Set.Finite.subset (Finset.finite_toSet (f.support.image (fun s => (s 0, s 1))))
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    simp only [Finset.mem_coe, Finset.mem_image]
    exact ⟨Finsupp.single 0 p.1 + Finsupp.single 1 p.2, Finsupp.mem_support_iff.mpr hp,
      by simp [Prod.ext_iff]⟩
  have hsupp : (Finsupp.ofSupportFinite (fun p : ℕ × ℕ =>
        AddMonoidAlgebra.coeff f (Finsupp.single 0 p.1 + Finsupp.single 1 p.2)) hfin).support =
      f.support.image (fun s => (s 0, s 1)) := by
    ext p
    simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hp
      exact ⟨Finsupp.single 0 p.1 + Finsupp.single 1 p.2, Finsupp.mem_support_iff.mpr hp,
        by simp [Prod.ext_iff]⟩
    · rintro ⟨s, hs, rfl⟩
      have h1 : Finsupp.ofSupportFinite (fun p : ℕ × ℕ =>
          AddMonoidAlgebra.coeff f (Finsupp.single 0 p.1 + Finsupp.single 1 p.2)) hfin (s 0, s 1) =
          AddMonoidAlgebra.coeff f s := by
        show AddMonoidAlgebra.coeff f (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) =
          AddMonoidAlgebra.coeff f s
        rw [finsupp_single_add_eq]
      rw [h1]
      exact Finsupp.mem_support_iff.mp hs
  refine ⟨Finsupp.ofSupportFinite _ hfin, ?_, ?_⟩
  · intro x y
    unfold Audit.A4301.evalNatFinsupp
    rw [hsupp, Finset.sum_image (fun s _ t _ hEq => by
      have h1 : s 0 = t 0 := congrArg Prod.fst hEq
      have h2 : s 1 = t 1 := congrArg Prod.snd hEq
      ext i
      fin_cases i
      · exact h1
      · exact h2), eval_eq_sum_coeff]
    apply Finset.sum_congr rfl
    intro s _
    have h1 : Finsupp.ofSupportFinite (fun p : ℕ × ℕ =>
        AddMonoidAlgebra.coeff f (Finsupp.single 0 p.1 + Finsupp.single 1 p.2)) hfin (s 0, s 1) =
        AddMonoidAlgebra.coeff f s := by
      show AddMonoidAlgebra.coeff f (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) =
        AddMonoidAlgebra.coeff f s
      rw [finsupp_single_add_eq]
    rw [h1]
    dsimp only
    ring
  · intro F x y
    unfold Audit.A4301.applyNatOps
    rw [hsupp, Finset.sum_image (fun s _ t _ hEq => by
      have h1 : s 0 = t 0 := congrArg Prod.fst hEq
      have h2 : s 1 = t 1 := congrArg Prod.snd hEq
      ext i
      fin_cases i
      · exact h1
      · exact h2)]
    apply Finset.sum_congr rfl
    intro s _
    have h1 : Finsupp.ofSupportFinite (fun p : ℕ × ℕ =>
        AddMonoidAlgebra.coeff f (Finsupp.single 0 p.1 + Finsupp.single 1 p.2)) hfin (s 0, s 1) =
        AddMonoidAlgebra.coeff f s := by
      show AddMonoidAlgebra.coeff f (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) =
        AddMonoidAlgebra.coeff f s
      rw [finsupp_single_add_eq]
    rw [h1]

lemma exists_mpoly_of_finsupp (a : Finsupp (ℕ × ℕ) ℝ) :
    ∃ f : MvPolynomial (Fin 2) ℝ,
      (∀ x y : ℝ, Audit.A4301.evalNatFinsupp a x y =
        MvPolynomial.eval (fun i => if i = 0 then x else y) f) ∧
      (∀ s : Fin 2 →₀ ℕ, AddMonoidAlgebra.coeff f s = a (s 0, s 1)) := by
  classical
  refine ⟨∑ p ∈ a.support, MvPolynomial.monomial
    (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) (a p), ?_, ?_⟩
  · intro x y
    unfold Audit.A4301.evalNatFinsupp
    rw [MvPolynomial.eval_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact (by ring : a p * x ^ p.1 * y ^ p.2 = (a p) * (x ^ p.1 * y ^ p.2)).trans
      (eval_monomial_single_add p.1 p.2 (a p) x y).symm
  · intro s
    show AddMonoidAlgebra.coeff (∑ p ∈ a.support, MvPolynomial.monomial
      (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) (a p)) s = a (s 0, s 1)
    have hsum : AddMonoidAlgebra.coeff (∑ p ∈ a.support, MvPolynomial.monomial
        (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) (a p)) s =
        ∑ p ∈ a.support, AddMonoidAlgebra.coeff (MvPolynomial.monomial
          (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) (a p)) s :=
      MvPolynomial.coeff_sum _ _ _
    rw [hsum]
    by_cases hp : (s 0, s 1) ∈ a.support
    · rw [Finset.sum_eq_single (s 0, s 1)]
      · simp [MvPolynomial.coeff_monomial, finsupp_single_add_eq]
      · intro p hp_mem hne
        simp only [MvPolynomial.coeff_monomial]
        rw [if_neg]
        intro hEq
        apply hne
        have h1 : p.1 = s 0 := by
          have hh := congrFun (congrArg (fun t : Fin 2 →₀ ℕ => (t : Fin 2 → ℕ)) hEq) 0
          simpa using hh
        have h2 : p.2 = s 1 := by
          have hh := congrFun (congrArg (fun t : Fin 2 →₀ ℕ => (t : Fin 2 → ℕ)) hEq) 1
          simpa using hh
        exact Prod.ext h1 h2
      · intro hcon
        exact absurd hp hcon
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hp).symm
      · intro p hp_mem
        simp only [MvPolynomial.coeff_monomial]
        rw [if_neg]
        intro hEq
        apply hp
        have h1 : p.1 = s 0 := by
          have hh := congrFun (congrArg (fun t : Fin 2 →₀ ℕ => (t : Fin 2 → ℕ)) hEq) 0
          simpa using hh
        have h2 : p.2 = s 1 := by
          have hh := congrFun (congrArg (fun t : Fin 2 →₀ ℕ => (t : Fin 2 → ℕ)) hEq) 1
          simpa using hh
        have hpp : p = (s 0, s 1) := Prod.ext h1 h2
        rw [hpp] at hp_mem
        exact hp_mem

lemma degOf_map_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e0 : V ≃ W) (G : SimpleGraph V) (a : V) :
    Audit.A4301s1.degOf (G.map e0) (e0 a) = Audit.A4301s1.degOf G a := by
  classical
  unfold Audit.A4301s1.degOf
  apply Finset.card_bij' (fun x _ => e0.symm x) (fun y _ => e0 y)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨a', b', hadj, haa, hbx⟩ := (SimpleGraph.map_adj e0.toEmbedding G (e0 a) x).mp hx
    have haa' : a' = a := e0.injective haa
    subst haa'
    rw [← hbx]
    simp
    exact hadj
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (SimpleGraph.map_adj e0.toEmbedding G (e0 a) (e0 y)).mpr ⟨a, y, hy, rfl, rfl⟩
  · intro x _
    simp
  · intro y _
    simp

lemma sum_edgeFinsetOf_map_equiv {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e0 : V ≃ W) (G : SimpleGraph V) (F : ℕ → ℕ → ℝ) :
    (∑ e ∈ Audit.A4301s1.edgeFinsetOf (G.map e0),
      F (Audit.A4301s1.edgeMinDeg (G.map e0) e) (Audit.A4301s1.edgeMaxDeg (G.map e0) e)) =
    ∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
      F (Audit.A4301s1.edgeMinDeg G e) (Audit.A4301s1.edgeMaxDeg G e) := by
  classical
  apply Finset.sum_bij (fun e _ => Sym2.map e0.symm e)
  · intro e he
    obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep e
    obtain ⟨a, rfl⟩ := e0.surjective x
    obtain ⟨b, rfl⟩ := e0.surjective y
    have hadj : G.Adj a b := by
      obtain ⟨u, v, hu, hv⟩ := (Finset.mem_filter.mp he).2
      rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1
        subst h2
        obtain ⟨a', b', hadj', haa, hbb⟩ := (SimpleGraph.map_adj e0.toEmbedding G (e0 a) (e0 b)).mp hv
        have e1 : a' = a := e0.injective haa
        have e2 : b' = b := e0.injective hbb
        subst e1
        subst e2
        exact hadj'
      · subst h1
        subst h2
        obtain ⟨a', b', hadj', haa, hbb⟩ := (SimpleGraph.map_adj e0.toEmbedding G (e0 b) (e0 a)).mp hv
        have e1 : a' = b := e0.injective haa
        have e2 : b' = a := e0.injective hbb
        subst e1
        subst e2
        exact hadj'.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, ?_, hadj⟩
    simp [Sym2.map_mk]
  · intro e he f hf hEq
    obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep e
    obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep f
    simp only [Sym2.map_mk] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : x = u := e0.symm.injective h1
      have e2 : y = v := e0.symm.injective h2
      subst e1
      subst e2
      rfl
    · have e1 : x = v := e0.symm.injective h1
      have e2 : y = u := e0.symm.injective h2
      subst e1
      subst e2
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  · intro e he
    obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
    have hadj : G.Adj a b := by
      obtain ⟨u, v, hu, hv⟩ := (Finset.mem_filter.mp he).2
      rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1
        subst h2
        exact hv
      · subst h1
        subst h2
        exact hv.symm
    refine ⟨Sym2.map e0 s(a, b), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e0 a, e0 b, by simp [Sym2.map_mk], ?_⟩
      exact (SimpleGraph.map_adj e0.toEmbedding G (e0 a) (e0 b)).mpr ⟨a, b, hadj, rfl, rfl⟩
    · simp [Sym2.map_mk]
  · intro e he
    obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep e
    obtain ⟨a, rfl⟩ := e0.surjective x
    obtain ⟨b, rfl⟩ := e0.surjective y
    show F (min (Audit.A4301s1.degOf (G.map e0) (e0 a)) (Audit.A4301s1.degOf (G.map e0) (e0 b)))
        (max (Audit.A4301s1.degOf (G.map e0) (e0 a)) (Audit.A4301s1.degOf (G.map e0) (e0 b))) =
      F (Audit.A4301s1.edgeMinDeg G (Sym2.map e0.symm s(e0 a, e0 b)))
        (Audit.A4301s1.edgeMaxDeg G (Sym2.map e0.symm s(e0 a, e0 b)))
    simp only [Sym2.map_mk, Equiv.symm_apply_apply]
    rw [degOf_map_equiv, degOf_map_equiv]
    rfl

lemma degreeIndexFun_map_equiv {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e0 : V ≃ W) (G : SimpleGraph V) (φ : ℝ → ℝ → ℝ) :
    Audit.A4301.degreeIndexFun (G.map e0) φ = Audit.A4301.degreeIndexFun G φ := by
  classical
  calc Audit.A4301.degreeIndexFun (G.map e0) φ
      = ∑ e ∈ @SimpleGraph.edgeFinset W (G.map e0) (Fintype.ofFinite _),
          φ (Audit.A4301.mPolyEdgeDegrees (G.map e0) e).1
            (Audit.A4301.mPolyEdgeDegrees (G.map e0) e).2 := by
        unfold Audit.A4301.degreeIndexFun
        congr 1
        ext e
        simp [SimpleGraph.mem_edgeFinset]
    _ = ∑ e ∈ Audit.A4301s1.edgeFinsetOf (G.map e0),
          φ (Audit.A4301s1.edgeMinDeg (G.map e0) e) (Audit.A4301s1.edgeMaxDeg (G.map e0) e) :=
        (sum_edgeFinsetOf_eq (G.map e0) (fun a b => φ (a : ℝ) (b : ℝ))).symm
    _ = ∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
          φ (Audit.A4301s1.edgeMinDeg G e) (Audit.A4301s1.edgeMaxDeg G e) :=
        sum_edgeFinsetOf_map_equiv e0 G (fun a b => φ (a : ℝ) (b : ℝ))
    _ = ∑ e ∈ @SimpleGraph.edgeFinset V G (Fintype.ofFinite _),
          φ (Audit.A4301.mPolyEdgeDegrees G e).1 (Audit.A4301.mPolyEdgeDegrees G e).2 :=
        sum_edgeFinsetOf_eq G (fun a b => φ (a : ℝ) (b : ℝ))
    _ = Audit.A4301.degreeIndexFun G φ := by
        unfold Audit.A4301.degreeIndexFun
        congr 1
        ext e
        simp [SimpleGraph.mem_edgeFinset]

theorem solution : Audit.A4301.claim_1 ↔ Audit.A4301s1.claim_1 := by
  classical
  constructor
  · intro hOrig N G f
    obtain ⟨a, haEval, haOps⟩ := exists_finsupp_of_mpoly f
    have h := hOrig (Fin N) G a
    calc (∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
          MvPolynomial.eval (fun i => if i = 0 then (Audit.A4301s1.edgeMinDeg G e : ℝ)
            else (Audit.A4301s1.edgeMaxDeg G e : ℝ)) f)
        = ∑ e ∈ @SimpleGraph.edgeFinset (Fin N) G (Fintype.ofFinite _),
            MvPolynomial.eval (fun i => if i = 0 then ((Audit.A4301.mPolyEdgeDegrees G e).1 : ℝ)
              else ((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ)) f :=
          sum_edgeFinsetOf_eq G (fun u v => MvPolynomial.eval (fun i => if i = 0 then (u : ℝ) else (v : ℝ)) f)
      _ = ∑ e ∈ G.edgeFinset,
            MvPolynomial.eval (fun i => if i = 0 then ((Audit.A4301.mPolyEdgeDegrees G e).1 : ℝ)
              else ((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ)) f := by
          congr 1
          ext e
          simp [SimpleGraph.mem_edgeFinset]
      _ = Audit.A4301.degreeIndexFun G (Audit.A4301.evalNatFinsupp a) := by
          unfold Audit.A4301.degreeIndexFun
          apply Finset.sum_congr rfl
          intro e _
          exact (haEval _ _).symm
      _ = Audit.A4301.applyNatOps a (Audit.A4301.mPolyFun G) 1 1 := h
      _ = MvPolynomial.eval (fun _ => (1 : ℝ))
            (Audit.A4301s1.applyFD f (Audit.A4301s1.mPoly G)) := by
          rw [haOps, eval_applyFD_mPoly]
          calc ∑ s ∈ f.support, AddMonoidAlgebra.coeff f s *
                (Audit.A4301.mPolyDx^[s 0] (Audit.A4301.mPolyDy^[s 1] (Audit.A4301.mPolyFun G))) 1 1
              = ∑ s ∈ f.support, AddMonoidAlgebra.coeff f s *
                  (∑ e ∈ @SimpleGraph.edgeFinset (Fin N) G (Fintype.ofFinite _),
                    ((Audit.A4301.mPolyEdgeDegrees G e).1 : ℝ) ^ (s 0) *
                      ((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ) ^ (s 1)) := by
                apply Finset.sum_congr rfl
                intro s _
                rw [mPolyDxDy_iterate_mPolyFun_one]
            _ = ∑ s ∈ f.support, ∑ e ∈ @SimpleGraph.edgeFinset (Fin N) G (Fintype.ofFinite _),
                  AddMonoidAlgebra.coeff f s *
                    (((Audit.A4301.mPolyEdgeDegrees G e).1 : ℝ) ^ (s 0) *
                      ((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ) ^ (s 1)) := by
                apply Finset.sum_congr rfl
                intro s _
                rw [Finset.mul_sum]
            _ = ∑ e ∈ @SimpleGraph.edgeFinset (Fin N) G (Fintype.ofFinite _),
                  ∑ s ∈ f.support, AddMonoidAlgebra.coeff f s *
                    (((Audit.A4301.mPolyEdgeDegrees G e).1 : ℝ) ^ (s 0) *
                      ((Audit.A4301.mPolyEdgeDegrees G e).2 : ℝ) ^ (s 1)) := Finset.sum_comm
            _ = ∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
                  MvPolynomial.eval (fun i => if i = 0 then (Audit.A4301s1.edgeMinDeg G e : ℝ)
                    else (Audit.A4301s1.edgeMaxDeg G e : ℝ)) f := by
                exact (Finset.sum_congr rfl (fun e _ => (eval_eq_sum_coeff f _ _).symm)).trans
                  (sum_edgeFinsetOf_eq G (fun u v => MvPolynomial.eval (fun i => if i = 0 then (u : ℝ) else (v : ℝ)) f)).symm
  · intro hOurs V _ _ G a
    obtain ⟨f, hfEval, hfCoeff⟩ := exists_mpoly_of_finsupp a
    have h := hOurs (Fintype.card V) (G.map (Fintype.equivFin V)) f
    calc Audit.A4301.degreeIndexFun G (Audit.A4301.evalNatFinsupp a)
        = Audit.A4301.degreeIndexFun (G.map (Fintype.equivFin V))
            (Audit.A4301.evalNatFinsupp a) :=
          (degreeIndexFun_map_equiv (Fintype.equivFin V) G _).symm
      _ = ∑ e ∈ Audit.A4301s1.edgeFinsetOf (G.map (Fintype.equivFin V)),
            MvPolynomial.eval (fun i => if i = 0 then
              (Audit.A4301s1.edgeMinDeg (G.map (Fintype.equivFin V)) e : ℝ)
              else (Audit.A4301s1.edgeMaxDeg (G.map (Fintype.equivFin V)) e : ℝ)) f := by
          calc Audit.A4301.degreeIndexFun (G.map (Fintype.equivFin V))
                (Audit.A4301.evalNatFinsupp a)
              = ∑ e ∈ @SimpleGraph.edgeFinset (Fin (Fintype.card V)) (G.map (Fintype.equivFin V))
                  (Fintype.ofFinite _),
                  Audit.A4301.evalNatFinsupp a
                    ((Audit.A4301.mPolyEdgeDegrees (G.map (Fintype.equivFin V)) e).1 : ℝ)
                    ((Audit.A4301.mPolyEdgeDegrees (G.map (Fintype.equivFin V)) e).2 : ℝ) := by
                unfold Audit.A4301.degreeIndexFun
                congr 1
                ext e
                simp [SimpleGraph.mem_edgeFinset]
            _ = ∑ e ∈ Audit.A4301s1.edgeFinsetOf (G.map (Fintype.equivFin V)),
                  Audit.A4301.evalNatFinsupp a
                    (Audit.A4301s1.edgeMinDeg (G.map (Fintype.equivFin V)) e : ℝ)
                    (Audit.A4301s1.edgeMaxDeg (G.map (Fintype.equivFin V)) e : ℝ) :=
                (sum_edgeFinsetOf_eq (G.map (Fintype.equivFin V))
                  (fun u v => Audit.A4301.evalNatFinsupp a (u : ℝ) (v : ℝ))).symm
            _ = ∑ e ∈ Audit.A4301s1.edgeFinsetOf (G.map (Fintype.equivFin V)),
                  MvPolynomial.eval (fun i => if i = 0 then
                    (Audit.A4301s1.edgeMinDeg (G.map (Fintype.equivFin V)) e : ℝ)
                    else (Audit.A4301s1.edgeMaxDeg (G.map (Fintype.equivFin V)) e : ℝ)) f := by
                apply Finset.sum_congr rfl
                intro e _
                exact hfEval _ _
      _ = MvPolynomial.eval (fun _ => (1 : ℝ))
            (Audit.A4301s1.applyFD f (Audit.A4301s1.mPoly (G.map (Fintype.equivFin V)))) :=
          h
      _ = MvPolynomial.eval (fun _ => (1 : ℝ))
            (Audit.A4301s1.applyFD f (Audit.A4301s1.mPoly G)) := by
          calc MvPolynomial.eval (fun _ => (1 : ℝ))
                (Audit.A4301s1.applyFD f (Audit.A4301s1.mPoly (G.map (Fintype.equivFin V))))
              = ∑ e ∈ Audit.A4301s1.edgeFinsetOf (G.map (Fintype.equivFin V)),
                  MvPolynomial.eval (fun i => if i = 0 then
                    (Audit.A4301s1.edgeMinDeg (G.map (Fintype.equivFin V)) e : ℝ)
                    else (Audit.A4301s1.edgeMaxDeg (G.map (Fintype.equivFin V)) e : ℝ)) f :=
                eval_applyFD_mPoly _ _
            _ = ∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
                  MvPolynomial.eval (fun i => if i = 0 then (Audit.A4301s1.edgeMinDeg G e : ℝ)
                    else (Audit.A4301s1.edgeMaxDeg G e : ℝ)) f :=
                sum_edgeFinsetOf_map_equiv (Fintype.equivFin V) G
                  (fun u v => MvPolynomial.eval (fun i => if i = 0 then (u : ℝ) else (v : ℝ)) f)
            _ = MvPolynomial.eval (fun _ => (1 : ℝ))
                  (Audit.A4301s1.applyFD f (Audit.A4301s1.mPoly G)) :=
                (eval_applyFD_mPoly _ _).symm
      _ = Audit.A4301.applyNatOps a (Audit.A4301.mPolyFun G) 1 1 := by
          rw [eval_applyFD_mPoly]
          calc ∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
                MvPolynomial.eval (fun i => if i = 0 then (Audit.A4301s1.edgeMinDeg G e : ℝ)
                  else (Audit.A4301s1.edgeMaxDeg G e : ℝ)) f
              = ∑ e ∈ Audit.A4301s1.edgeFinsetOf G, ∑ s ∈ f.support,
                  AddMonoidAlgebra.coeff f s *
                    (((Audit.A4301s1.edgeMinDeg G e : ℝ)) ^ (s 0) *
                      ((Audit.A4301s1.edgeMaxDeg G e : ℝ)) ^ (s 1)) := by
                apply Finset.sum_congr rfl
                intro e _
                rw [eval_eq_sum_coeff]
            _ = ∑ s ∈ f.support, ∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
                  AddMonoidAlgebra.coeff f s *
                    (((Audit.A4301s1.edgeMinDeg G e : ℝ)) ^ (s 0) *
                      ((Audit.A4301s1.edgeMaxDeg G e : ℝ)) ^ (s 1)) := Finset.sum_comm
            _ = ∑ s ∈ f.support, AddMonoidAlgebra.coeff f s *
                  (∑ e ∈ Audit.A4301s1.edgeFinsetOf G,
                    (((Audit.A4301s1.edgeMinDeg G e : ℝ)) ^ (s 0) *
                      ((Audit.A4301s1.edgeMaxDeg G e : ℝ)) ^ (s 1))) := by
                apply Finset.sum_congr rfl
                intro s _
                rw [Finset.mul_sum]
            _ = ∑ s ∈ f.support, AddMonoidAlgebra.coeff f s *
                  (Audit.A4301.mPolyDx^[s 0] (Audit.A4301.mPolyDy^[s 1] (Audit.A4301.mPolyFun G))) 1 1 := by
                apply Finset.sum_congr rfl
                intro s _
                exact congrArg (fun t => AddMonoidAlgebra.coeff f s * t)
                  ((sum_edgeFinsetOf_eq G (fun u v => ((u : ℝ)) ^ (s 0) * ((v : ℝ)) ^ (s 1))).trans
                    (mPolyDxDy_iterate_mPolyFun_one G (s 0) (s 1)).symm)
            _ = ∑ p ∈ a.support, a p *
                  (Audit.A4301.mPolyDx^[p.1] (Audit.A4301.mPolyDy^[p.2] (Audit.A4301.mPolyFun G))) 1 1 := by
                have hsupp : f.support = a.support.image
                    (fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2) := by
                  ext s
                  simp only [Finset.mem_image, Finsupp.mem_support_iff]
                  constructor
                  · intro hs
                    refine ⟨(s 0, s 1), ?_, ?_⟩
                    · rw [← hfCoeff s]
                      exact Finsupp.mem_support_iff.mp hs
                    · exact finsupp_single_add_eq s
                  · rintro ⟨p, hp, rfl⟩
                    have hcc := hfCoeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2)
                    apply Finsupp.mem_support_iff.mpr
                    show AddMonoidAlgebra.coeff f (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) ≠ 0
                    rw [hcc]
                    simp
                    exact hp
                rw [hsupp, Finset.sum_image (fun p _ q _ hEq => by
                  have h1 : p.1 = q.1 := by
                    have hh := congrFun (congrArg (fun t : Fin 2 →₀ ℕ => (t : Fin 2 → ℕ)) hEq) 0
                    simpa using hh
                  have h2 : p.2 = q.2 := by
                    have hh := congrFun (congrArg (fun t : Fin 2 →₀ ℕ => (t : Fin 2 → ℕ)) hEq) 1
                    simpa using hh
                  exact Prod.ext h1 h2)]
                apply Finset.sum_congr rfl
                intro p _
                rw [hfCoeff]
                simp
            _ = Audit.A4301.applyNatOps a (Audit.A4301.mPolyFun G) 1 1 := rfl

end Sub.S4604
