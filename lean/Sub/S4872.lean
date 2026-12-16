import Audit.A4427
import Audit.A4427s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4872

open Finset
open scoped Classical
open Audit.A4427 Audit.A4427s1

/- The unrestricted theorem allows signed input. We reduce it to a packing
   problem using complementary coordinates and exact penalties. -/

variable {V I : Type} [AddCommGroup V] [Module ℝ V]

theorem priced_on_subspace (g : V →ₗ[ℝ] ℝ) (f : I → V →ₗ[ℝ] ℝ) (s : Finset I)
    (h : ∀ x, (∀ i ∈ s, f i x ≤ 0) → 0 ≤ g x → g x = 0 ∧ ∀ i ∈ s, f i x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, g x ≤ K * ∑ i ∈ s, max (f i x) 0 := by
  let F : V →ₗ[ℝ] ℝ × (↥s → ℝ) := g.prod (LinearMap.pi fun i => f i.val)
  let S := (Metric.sphere (0 : ℝ × (↥s → ℝ)) 1 ∩ (LinearMap.range F : Set _)) ∩
    {z | 0 ≤ z.1}
  let w : ℝ × (↥s → ℝ) → ℝ := fun z => ∑ i, max (z.2 i) 0
  have cmp : IsCompact S :=
    ((isCompact_sphere _ _).inter_right (LinearMap.range F).isClosed_of_finiteDimensional).inter_right
      (isClosed_le continuous_const continuous_fst)
  have pos : ∀ z ∈ S, 0 < w z := by
    rintro _ ⟨⟨a,x,rfl⟩,b⟩
    refine sum_pos' (fun i _ => le_max_right _ _) ?_
    by_contra! ne
    obtain ⟨j,l⟩ := h x (fun i hi => le_trans (le_max_left _ _) (ne ⟨i,hi⟩ (mem_univ _))) b
    have Z : F x = 0 := Prod.ext j (funext fun i => l i.val i.property)
    simp [Z] at a
  have cw : Continuous w := by unfold w; fun_prop
  obtain ⟨K,hK⟩ := cmp.exists_bound_of_continuousOn
    (continuous_fst.continuousOn.div cw.continuousOn (fun z hz => (pos z hz).ne'))
  refine ⟨max K 0,le_max_right _ _,fun x => ?_⟩
  have E : w (F x) = ∑ i ∈ s, max (f i x) 0 :=
    (sum_subtype s (p:=fun i => i ∈ s) (fun _ => Iff.rfl) (fun i => max (f i x) 0)).symm
  rw [← E]
  by_cases r : g x ≤ 0
  · exact le_trans r (mul_nonneg (le_max_right _ _) (sum_nonneg (fun _ _ => le_max_right _ _)))
  have nz : F x ≠ 0 := fun e => r (le_of_eq (congrArg Prod.fst e))
  let t := ‖F x‖⁻¹
  have t0 : 0 < t := inv_pos.mpr (norm_pos_iff.mpr nz)
  have ok : t • F x ∈ S := by
    refine ⟨⟨?_,t • x,map_smul F t x⟩,mul_nonneg t0.le (le_of_not_ge r)⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg t0.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)
  have P := (div_le_iff₀ (pos _ ok)).mp
    ((le_abs_self _).trans ((hK _ ok).trans (le_max_left _ (0:ℝ))))
  have y : w (t • F x) = t * w (F x) := by
    simp only [w,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_max_of_nonneg _ _ t0.le,mul_zero]
  rw [y,← mul_assoc,mul_comm _ t,mul_assoc] at P
  exact le_of_mul_le_mul_left P t0

theorem price_bound (g : V →ₗ[ℝ] ℝ) (f : I → V →ₗ[ℝ] ℝ) (s : Finset I)
    (h : ∀ x, (∀ i ∈ s, f i x ≤ 0) → g x ≤ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, g x ≤ K * ∑ i ∈ s, max (f i x) 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases p : ∃ w, (∀ i ∈ s, f i w ≤ 0) ∧ g w = 0 ∧ ∃ i ∈ s, f i w < 0
    · obtain ⟨w,e,j,i,hi,l⟩ := p
      have k : ∀ x, (∀ t ∈ s.erase i, f t x ≤ 0) → g x ≤ 0 := by
        intro x c
        let a := max (f i x) 0 / (-f i w)
        have na : 0 ≤ a := div_nonneg (le_max_right _ _) (neg_nonneg.mpr l.le)
        have n : ∀ t ∈ s, f t (x + a • w) ≤ 0 := by
          intro t ht
          rw [map_add,map_smul,smul_eq_mul]
          by_cases q : t = i
          · subst t
            have E : a * -f i w = max (f i x) 0 := div_mul_cancel₀ _ (neg_ne_zero.mpr l.ne)
            linarith [le_max_left (f i x) 0]
          exact add_nonpos (c t (mem_erase.mpr ⟨q,ht⟩)) (mul_nonpos_of_nonneg_of_nonpos na (e t ht))
        simpa [j] using h _ n
      obtain ⟨K,nk,E⟩ := ih _ (erase_ssubset hi) k
      exact ⟨K,nk,fun x => (E x).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset i s) (fun _ _ _ => le_max_right _ _)) nk)⟩
    refine priced_on_subspace g f s ?_
    intro x l z
    have r := (h x l).antisymm z
    exact ⟨r,fun i hi => (l i hi).antisymm (le_of_not_gt fun a => p ⟨x,l,r,i,hi,a⟩)⟩

variable {m n : ℕ} {a : Fin m → Fin n → ℝ} {b : Fin m → ℝ}
  {x v y : Fin n → ℝ} {p : Fin m → ℝ}

noncomputable def residual (v : Fin n → ℝ) (b : ℝ) : (ℝ × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  { toFun := fun z => PrimalObjective n v z.2 - b*z.1
    map_add' := by intros; simp [PrimalObjective,mul_add,sum_add_distrib]; ring
    map_smul' := by
      intro t z
      simp only [PrimalObjective,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
        RingHom.id_apply,mul_sub,mul_sum]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · ring }

noncomputable def inequalities (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    (Fin m ⊕ (Fin n ⊕ Fin n) ⊕ Unit) → (ℝ × (Fin n → ℝ)) →ₗ[ℝ] ℝ
  | .inl i => residual (a i) (b i)
  | .inr (.inl (.inl j)) => -(LinearMap.proj j ∘ₗ LinearMap.snd ℝ ℝ (Fin n → ℝ))
  | .inr (.inl (.inr j)) => (LinearMap.proj j ∘ₗ LinearMap.snd ℝ ℝ (Fin n → ℝ)) - LinearMap.fst _ _ _
  | .inr (.inr _) => -LinearMap.fst _ _ _

theorem unit_cube_bound (o : IsPrimalOpt m n v a b x) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ z : Fin n → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) →
    PrimalObjective n v z - PrimalObjective n v x ≤ K *
      ∑ i, max (PrimalObjective n (a i) z - b i) 0 := by
  have H : ∀ z, (∀ i ∈ univ, inequalities a b i z ≤ 0) →
      residual v (PrimalObjective n v x) z ≤ 0 := by
    rintro ⟨t,z⟩ h
    have t0 : 0 ≤ t := neg_nonpos.mp (h (.inr (.inr ())) (mem_univ _))
    have j0 (j : Fin n) : 0 ≤ z j := neg_nonpos.mp (h (.inr (.inl (.inl j))) (mem_univ _))
    have j1 (j : Fin n) : z j ≤ t := sub_nonpos.mp (h (.inr (.inl (.inr j))) (mem_univ _))
    change PrimalObjective n v z - PrimalObjective n v x * t ≤ 0
    rcases t0.eq_or_lt with rfl|t0
    · have r : z = fun _ => 0 := funext fun j => (j1 j).antisymm (j0 j)
      simp [PrimalObjective,r]
    let w : Fin n → ℝ := fun j => z j / t
    have e (u : Fin n → ℝ) : PrimalObjective n u w = PrimalObjective n u z / t := by
      simp [PrimalObjective,w,mul_div_assoc,Finset.sum_div]
    have J : PrimalFeasible m n a b w := by
      refine ⟨fun i => ?_,fun j => ⟨div_nonneg (j0 j) t0.le,(div_le_one t0).mpr (j1 j)⟩⟩
      change PrimalObjective n (a i) w ≤ b i
      rw [e]
      exact (div_le_iff₀ t0).mpr (sub_nonpos.mp (h (.inl i) (mem_univ _)))
    have u := o.2 w J
    rw [e] at u
    exact sub_nonpos.mpr ((div_le_iff₀ t0).mp u)
  obtain ⟨K,k,u⟩ := price_bound _ _ _ H
  refine ⟨K,k,fun z h => ?_⟩
  have R := u (1,z)
  rw [Fintype.sum_sum_type] at R
  have Y (i : (Fin n ⊕ Fin n) ⊕ Unit) :
      max (inequalities a b (.inr i) (1,z)) 0 = 0 := by
    apply max_eq_right
    rcases i with (j|j)|_
    · exact neg_nonpos.mpr (h j).1
    · exact sub_nonpos.mpr (h j).2
    · exact neg_nonpos.mpr zero_le_one
  simp only [Y,sum_const_zero,add_zero] at R
  simpa only [inequalities,residual,LinearMap.coe_mk,
    AddHom.coe_mk,mul_one] using R

theorem price_same (a : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (j : Fin n) :
    cost a p j = PriceValue m n a p j := by
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem feasible_same : fits a b univ x ↔ PrimalFeasible m n a b x := by
  simp [fits,gain,PrimalFeasible,and_comm]

theorem optimum_same : primal a b v univ x ↔ IsPrimalOpt m n v a b x := by
  simp only [primal,feasible_same,gain,IsPrimalOpt,PrimalObjective]

theorem dual_same : dualOK a v univ p y ↔ DualFeasible m n v a p y := by
  simp only [dualOK,DualFeasible,mem_univ,forall_const,forall_and,price_same,PriceValue]

theorem best_same : bestPrice a b v univ p ↔ IsDualOptPrice m n v a b p := by
  simp only [bestPrice,dual_same,IsDualOptPrice,IsDualOpt,dualCost,DualObjective]

theorem threshold_same : buy a v p = ThresholdAlloc m n v a p := by
  funext j
  simp [buy,ThresholdAlloc,price_same]

theorem direct (h : Audit.A4427.claim_1) : Audit.A4427s1.claim_1 := by
  intro m n _ _ a b v _ x p o d
  obtain ⟨y,q⟩ := best_same.mp d
  rw [threshold_same]
  simpa only [generalPosition,price_same,SameInputAtMostTies] using
    h m n v a b x p y (optimum_same.mp o) q

theorem regular_lb (h : Audit.A4427s1.claim_1) (m0 : 0 < m) (n0 : 0 < n)
    (hv : ∀ t, 0 ≤ v t) (ha : ∀ i t, 0 ≤ a i t) (o : IsPrimalOpt m n v a b x)
    (d : IsDualOpt m n v a b p y) (t : Fin n) (u : PriceValue m n a p t < v t) : 1 ≤ x t := by
  obtain ⟨R,r⟩ := (Set.finite_range (fun ij : Fin m × Fin n => a ij.1 ij.2)).bddAbove
  let D := max R 1
  have hd : 0 < D := one_pos.trans_le (le_max_right _ _)
  let A := fun i j => a i j / D
  let B := fun i => b i / D
  let P := fun i => D * p i
  have I0 : Input A v := by
    refine ⟨hv,fun i j => ⟨div_nonneg (ha i j) hd.le,(div_le_one hd).mpr ?_⟩⟩
    exact (r (show a i j ∈ Set.range (fun ij : Fin m × Fin n => a ij.1 ij.2) from
      ⟨(i,j),rfl⟩)).trans (le_max_left _ _)
  have F (w : Fin n → ℝ) : PrimalFeasible m n A B w ↔ PrimalFeasible m n a b w := by
    simp only [PrimalFeasible,A,B,div_mul_eq_mul_div,← Finset.sum_div,div_le_div_iff_of_pos_right hd]
  have O : IsPrimalOpt m n v A B x := by simpa only [IsPrimalOpt,F] using o
  have P0 (j : Fin n) : PriceValue m n A P j = PriceValue m n a p j := by
    refine sum_congr rfl fun i _ => ?_
    simp only [A,P]
    field_simp
  have D0 : IsDualOpt m n v A B P y := by
    refine ⟨⟨fun i => mul_nonneg hd.le (d.1.1 i),d.1.2.1,fun j => ?_⟩,?_⟩
    · change v j ≤ PriceValue m n A P j + y j
      rw [P0]
      exact d.1.2.2 j
    intro q z qd
    have E : DualFeasible m n v a (fun i => q i / D) z := by
      refine ⟨fun i => div_nonneg (qd.1 i) hd.le,qd.2.1,fun j => ?_⟩
      simpa only [A,div_mul_eq_mul_div,mul_div_assoc] using qd.2.2 j
    have L := d.2 _ _ E
    unfold DualObjective at *
    have eq (i : Fin m) : B i * P i = b i * p i := by unfold B P; field_simp
    simpa only [eq,B,div_mul_eq_mul_div,mul_div_assoc] using L
  have U := (h m n m0 n0 A B v I0 x P (optimum_same.mpr O) (best_same.mpr ⟨y,D0⟩)).1 t
  simpa [threshold_same,ThresholdAlloc,P0,u] using U

noncomputable def negA (a : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) : ℝ := max (-a i j) 0

theorem negA0 (i : Fin m) (j : Fin n) : 0 ≤ negA a i j := le_max_right _ _

noncomputable def pairRows (a : Fin m → Fin n → ℝ) : Fin (m+n) → Fin (n+n) → ℝ :=
  Fin.append (fun i => Fin.append (fun j => a i j + negA a i j) (negA a i))
    (fun j => Fin.append (fun k => if j = k then 1 else 0) (fun k => if j = k then 1 else 0))

noncomputable def pairCap (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : Fin (m+n) → ℝ :=
  Fin.append (fun i => b i + ∑ j, negA a i j) (fun _ => 1)

noncomputable def pairVal (v : Fin n → ℝ) (M : ℝ) : Fin (n+n) → ℝ :=
  Fin.append (fun j => M + v j) (fun _ => M)

theorem rowPositive (i : Fin (m+n)) (j : Fin (n+n)) : 0 ≤ pairRows a i j := by
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [pairRows,Fin.append_left,Fin.append_right]
  · rename_i i j
    unfold negA
    linarith [le_max_left (-a i j) 0]
  · exact negA0 _ _
  all_goals split <;> norm_num

theorem box_test (z w : Fin n → ℝ) :
    PrimalFeasible (m+n) (n+n) (pairRows a) (pairCap a b) (Fin.append z w) ↔
    (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧
    (∀ j, 0 ≤ 1-z j-w j) ∧
    ∀ i, PrimalObjective n (a i) z - b i ≤ ∑ j, negA a i j * (1-z j-w j) := by
  have R (i : Fin m) :
      ((∑ j, pairRows a (i.castAdd n) j * Fin.append z w j) ≤ pairCap a b (i.castAdd n)) ↔
        PrimalObjective n (a i) z - b i ≤ ∑ j, negA a i j * (1-z j-w j) := by
    rw [Fin.sum_univ_add]
    simp only [pairRows,pairCap,Fin.append_left,Fin.append_right,PrimalObjective,
      add_mul,sum_add_distrib,mul_sub,mul_one,sum_sub_distrib]
    constructor <;> intro h <;> linarith
  have D (j : Fin n) :
      ((∑ k, pairRows a (j.natAdd m) k * Fin.append z w k) ≤ pairCap a b (j.natAdd m)) ↔
        0 ≤ 1-z j-w j := by
    rw [Fin.sum_univ_add]
    simp only [pairRows,pairCap,Fin.append_right,Fin.append_left]
    simp [ite_mul]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨i,j⟩
    exact ⟨fun k => by simpa using j (k.castAdd n),fun k => by simpa only [Fin.append_right] using j (k.natAdd n),
      fun k => (D k).mp (i _),fun t => (R t).mp (i _)⟩
  rintro ⟨p,q,r,t⟩
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i => exact (R i).mpr (t i)
    | right j => exact (D j).mpr (r j)
  intro j
  cases j using Fin.addCases with
  | left j => simpa using p j
  | right j => simpa only [Fin.append_right] using q j

theorem pair_gain (v z w : Fin n → ℝ) (M : ℝ) :
    PrimalObjective (n+n) (pairVal v M) (Fin.append z w) =
    (n:ℝ)*M + PrimalObjective n v z - M*∑ j, (1-z j-w j) := by
  unfold PrimalObjective
  rw [Fin.sum_univ_add]
  simp only [pairVal,Fin.append_left,Fin.append_right,add_mul,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem exact_penalty (o : IsPrimalOpt m n v a b x) : ∃ R : ℝ, ∀ M : ℝ, R ≤ M →
    IsPrimalOpt (m+n) (n+n) (pairVal v M) (pairRows a) (pairCap a b)
      (Fin.append x (fun j => 1-x j)) := by
  obtain ⟨K,k,c⟩ := unit_cube_bound o
  obtain ⟨L,l⟩ := (Set.finite_range (fun j => K * ∑ i, negA a i j)).bddAbove
  refine ⟨L,fun M h => ⟨(box_test _ _).mpr ?_,?_⟩⟩
  · refine ⟨o.1.2,fun j => ⟨sub_nonneg.mpr (o.1.2 j).2,sub_le_self _ (o.1.2 j).1⟩,
      fun j => by simp,fun i => ?_⟩
    simpa only [sub_self,mul_zero,sum_const_zero,sub_nonpos,PrimalObjective] using o.1.1 i
  intro A F
  obtain ⟨⟨z,w⟩,rfl⟩ := (Fin.appendEquiv (α:=ℝ) n n).surjective A
  change PrimalFeasible _ _ _ _ (Fin.append z w) at F
  change PrimalObjective _ _ (Fin.append z w) ≤ _
  rw [pair_gain,pair_gain]
  obtain ⟨p,_,t,r⟩ := (box_test _ _).mp F
  have D : PrimalObjective n v z - PrimalObjective n v x ≤ M * ∑ j, (1-z j-w j) := by
    refine (c z p).trans ?_
    calc
      _ ≤ K * ∑ i, ∑ j, negA a i j * (1-z j-w j) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => max_le (r i) ?_) k
        exact sum_nonneg fun j _ => mul_nonneg (negA0 _ _) (t j)
      _ ≤ _ := by
        rw [sum_comm,mul_sum,mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [← sum_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((l ⟨j,rfl⟩).trans h) (t j)
  simp only [sub_self,sum_const_zero,mul_zero,sub_zero]
  linarith

noncomputable def downPrice (a : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i, negA a i j * p i

theorem lift_left (r : Fin n → ℝ) (j : Fin n) :
    PriceValue (m+n) (n+n) (pairRows a) (Fin.append p r) (j.castAdd n) =
      PriceValue m n a p j + downPrice a p j + r j := by
  unfold PriceValue
  rw [Fin.sum_univ_add]
  simp only [pairRows, Fin.append_left, Fin.append_right,add_mul,sum_add_distrib,downPrice]
  simp [ite_mul]

theorem lift_right (r : Fin n → ℝ) (j : Fin n) :
    PriceValue (m+n) (n+n) (pairRows a) (Fin.append p r) (j.natAdd n) =
      downPrice a p j + r j := by
  unfold PriceValue
  rw [Fin.sum_univ_add]
  simp only [pairRows, Fin.append_left, Fin.append_right,downPrice]
  simp [ite_mul]

noncomputable def project (a : Fin m → Fin n → ℝ) (M : ℝ) (p : Fin m → ℝ)
    (r u w : Fin n → ℝ) (j : Fin n) := downPrice a p j + r j + u j + w j - M

theorem dual_identity (M : ℝ) (r u w : Fin n → ℝ) :
    DualObjective (m+n) (n+n) (pairCap a b) (Fin.append p r) (Fin.append u w) =
    n*M + DualObjective m n b p (project a M p r u w) := by
  have E : (∑ i, (∑ j, negA a i j) * p i) = ∑ j, downPrice a p j := by
    simp only [downPrice,sum_mul]
    rw [sum_comm]
  unfold DualObjective
  rw [Fin.sum_univ_add,Fin.sum_univ_add (fun j => Fin.append u w j)]
  simp only [pairCap,Fin.append_left,Fin.append_right,add_mul,one_mul,project,sum_sub_distrib,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,E]
  ring

theorem compress (M : ℝ) (r u w : Fin n → ℝ) (d : DualFeasible (m+n) (n+n)
    (pairVal v M) (pairRows a) (Fin.append p r) (Fin.append u w)) :
    DualFeasible m n v a p (project a M p r u w) := by
  have L (j : Fin n) : M+v j ≤ PriceValue m n a p j + downPrice a p j + r j + u j := by
    have e := d.2.2 (j.castAdd n)
    change pairVal _ _ _ ≤ PriceValue _ _ _ _ _ + _ at e
    simpa only [lift_left,pairVal,Fin.append_left] using e
  have R (j : Fin n) : M ≤ downPrice a p j + r j + w j := by
    have e := d.2.2 (j.natAdd n)
    change pairVal _ _ _ ≤ PriceValue _ _ _ _ _ + _ at e
    simpa only [lift_right,pairVal,Fin.append_right] using e
  refine ⟨fun i => by simpa only [Fin.append_left] using d.1 (i.castAdd n),fun j => ?_,fun j => ?_⟩
  · have g : 0 ≤ u j := by simpa only [Fin.append_left] using d.2.1 (j.castAdd n)
    unfold project
    linarith [R j]
  · have g : 0 ≤ w j := by simpa only [Fin.append_right] using d.2.1 (j.natAdd n)
    change v j ≤ PriceValue m n a p j + _
    unfold project
    linarith [L j]

noncomputable def surplus (a : Fin m → Fin n → ℝ) (p : Fin m → ℝ)
    (v : Fin n → ℝ) (j : Fin n) := max (PriceValue m n a p j - v j) 0

noncomputable def pairP (a : Fin m → Fin n → ℝ) (p : Fin m → ℝ)
    (v : Fin n → ℝ) (M : ℝ) (j : Fin n) :=
  M - downPrice a p j - surplus a p v j

theorem dual_lift (d : IsDualOpt m n v a b p y) (M : ℝ)
    (r : ∀ j, 0 ≤ pairP a p v M j) :
    IsDualOpt (m+n) (n+n) (pairVal v M) (pairRows a) (pairCap a b)
      (Fin.append p (pairP a p v M)) (Fin.append y (surplus a p v)) := by
  constructor
  · refine ⟨fun i => ?_,fun j => ?_,fun j => ?_⟩
    · cases i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using d.1.1 i
      | right j => simpa only [Fin.append_right] using r j
    · cases j using Fin.addCases with
      | left j => simpa only [Fin.append_left] using d.1.2.1 j
      | right j =>
        rw [Fin.append_right]
        exact le_max_right _ _
    change pairVal _ _ _ ≤ PriceValue _ _ _ _ _ + _
    cases j using Fin.addCases with
    | left j =>
      rw [lift_left,pairVal,Fin.append_left,Fin.append_left]
      have g : v j ≤ PriceValue m n a p j + y j := d.1.2.2 j
      unfold pairP surplus
      rcases max_choice (PriceValue m n a p j - v j) 0 with e|e <;>
        rw [e] <;> linarith [d.1.2.1 j]
    | right j =>
      rw [lift_right,pairVal,Fin.append_right,Fin.append_right]
      unfold pairP
      linarith
  intro Q Y e
  obtain ⟨⟨q,t⟩,rfl⟩ := (Fin.appendEquiv (α:=ℝ) m n).surjective Q
  obtain ⟨⟨u,w⟩,rfl⟩ := (Fin.appendEquiv (α:=ℝ) n n).surjective Y
  have g : project a M p (pairP a p v M) y (surplus a p v) = y := by
    funext j
    unfold project pairP
    ring
  have a1 := d.2 _ _ (compress (a:=a) (p:=q) M t u w e)
  change _ ≤ DualObjective _ _ (pairCap a b) (Fin.append q t) (Fin.append u w)
  rw [dual_identity M,dual_identity M,g]
  exact add_le_add le_rfl a1

theorem signed_transfer (h : Audit.A4427s1.claim_1) (o : IsPrimalOpt m n v a b x)
    (d : IsDualOpt m n v a b p y) (j : Fin n) :
    (PriceValue m n a p j < v j → 1 ≤ x j) ∧ (v j < PriceValue m n a p j → x j ≤ 0) := by
  obtain ⟨R,r⟩ := exact_penalty o
  obtain ⟨L,l⟩ := (Set.finite_range fun i => downPrice a p i + surplus a p v i).bddAbove
  obtain ⟨N,u⟩ := (Set.finite_range fun i => -(v i)).bddAbove
  let M := max (max L R) (max 0 N)
  have ML : L ≤ M := le_max_of_le_left (le_max_left _ _)
  have MR : R ≤ M := le_max_of_le_left (le_max_right _ _)
  have MN : N ≤ M := le_max_of_le_right (le_max_right _ _)
  have M0 : 0 ≤ M := le_max_of_le_right (le_max_left _ _)
  have R0 (i : Fin n) : 0 ≤ pairP a p v M i := by
    have v0 : downPrice a p i + surplus a p v i ≤ M := (l ⟨i,rfl⟩).trans ML
    unfold pairP
    linarith
  have H (i : Fin (n+n)) : 0 ≤ pairVal v M i := by
    cases i using Fin.addCases with
    | left t =>
      have E : -(v t) ≤ M := (u ⟨t,rfl⟩).trans MN
      rw [pairVal,Fin.append_left]
      linarith
    | right t =>
      rw [pairVal,Fin.append_right]
      exact M0
  have n0 := Nat.zero_lt_of_lt j.isLt
  have a0 := regular_lb h (by omega) (by omega) H rowPositive (r M MR) (dual_lift d M R0)
  constructor
  · intro e
    have l0 := a0 (j.castAdd n)
    simp only [lift_left,pairVal,Fin.append_left,pairP,surplus,max_eq_right (sub_nonpos.mpr e.le)] at l0
    exact l0 (by linarith)
  intro e
  have l0 := a0 (j.natAdd n)
  simp only [lift_right,pairVal,Fin.append_right,pairP,surplus,max_eq_left (sub_nonneg.mpr e.le)] at l0
  linarith [l0 (by linarith)]

theorem solution : Audit.A4427.claim_1 ↔ Audit.A4427s1.claim_1 := by
  refine ⟨direct,?_⟩
  intro h m n v a b x p y o d
  have t := signed_transfer h o d
  constructor
  · intro j
    unfold ThresholdAlloc
    split
    · exact (t j).1 ‹_›
    exact (o.1.2 j).1
  intro gp
  refine le_trans (card_le_card ?_) (gp p)
  intro j hj
  have l := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases lt_trichotomy (PriceValue m n a p j) (v j) with r|r|r
  · exfalso
    apply l
    rw [ThresholdAlloc,ite_eq_left r]
    exact (o.1.2 j).2.antisymm ((t j).1 r)
  · exact r
  exfalso
  apply l
  rw [ThresholdAlloc,ite_eq_right (not_lt_of_ge r.le)]
  exact ((t j).2 r).antisymm (o.1.2 j).1

end Sub.S4872
