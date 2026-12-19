import Mathlib
import Audit.A5082

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7771

open Audit.A5082 Finset Module
open scoped Classical
variable {n k : ℕ} {K : Audit.A5082.SimplicialComplex n}

-- The two orders of deleting any pair of vertices give the same tuple
-- with opposite coefficients. The intermediate face belongs to K by closure.
theorem closed (K : Audit.A5082.SimplicialComplex n) (k : ℕ) (f : Cochain K k) :
    coboundary K (k+1) (coboundary K k f) = 0 := by
  apply Subtype.ext
  funext t
  change coboundaryRaw K (k+1) (coboundaryRaw K k f.val) t = 0
  rw [coboundaryRaw]
  split
  · rename_i ht
    have h := mem_filter.mp ht
    have inj : Function.Injective t := by
      have card : (univ.image t).card = (univ : Finset (Fin (k+1+2))).card := by
        rw [card_univ,Fintype.card_fin]
        exact h.2
      exact fun _ _ he => (card_image_iff.mp card) (mem_univ _) (mem_univ _) he
    have face (i : Fin (k+1+2)) :
        univ.image (t ∘ i.succAbove) ∈ K.simplicesOfDim (k+1) := by
      apply mem_filter.mpr
      refine ⟨K.down_closed _ h.1 _ ?_ (univ_nonempty.image _),?_⟩
      · intro x hx
        obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨i.succAbove j,mem_univ _,rfl⟩
      · rw [card_image_of_injective _ (inj.comp i.succAbove_right_injective),
          card_univ,Fintype.card_fin]
    let swap := fun p : Fin (k+1+2) × Fin (k+2) =>
      (p.1.succAbove p.2,p.2.predAbove p.1)
    have inv : Function.Involutive swap := by
      rintro ⟨i,j⟩
      simp [swap,Fin.succAbove_succAbove_predAbove,Fin.predAbove_predAbove_succAbove]
    let g := fun p : Fin (k+1+2) × Fin (k+2) =>
      (-1:ℝ) ^ (p.1.val+p.2.val) * f.val ((t ∘ p.1.succAbove) ∘ p.2.succAbove)
    have anti (p) : g (swap p) = -g p := by
      rcases p with ⟨i,j⟩
      have eq : (t ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
          (t ∘ i.succAbove) ∘ j.succAbove := by
        ext l
        simp [Fin.succAbove_succAbove_succAbove_predAbove]
      simp only [swap,g,eq,Fin.neg_one_pow_succAbove_add_predAbove,neg_mul]
    have sum : ∑ p, g p = 0 := by
      have e : ∑ p, g p = ∑ p, -g p :=
        Fintype.sum_equiv inv.toPerm _ _ (fun p => (neg_neg (g p)).symm.trans
          (congrArg Neg.neg (anti p)).symm)
      rw [Finset.sum_neg_distrib] at e
      linarith
    rw [Fintype.sum_prod_type] at sum
    simp only [coboundaryRaw,face,ite_true,mul_sum,←mul_assoc,←pow_add]
    exact sum
  · rfl

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem subL (h : InnerProd E) (x y z : E) :
    h.inner (x-y) z = h.inner x z - h.inner y z :=
  map_sub (h.toDual z) x y

theorem subR (h : InnerProd E) (x y z : E) :
    h.inner x (y-z) = h.inner x y - h.inner x z := by
  rw [h.symm (y-z),subL,h.symm x y,h.symm x z]

theorem addR (h : InnerProd E) (x y z : E) :
    h.inner x (y+z) = h.inner x y + h.inner x z := by
  rw [h.symm (y+z),h.add_left,h.symm x y,h.symm x z]

theorem zeroL (h : InnerProd E) (x : E) : h.inner 0 x = 0 := map_zero (h.toDual x)
theorem zeroR (h : InnerProd E) (x : E) : h.inner x 0 = 0 := (h.symm 0 x).trans (zeroL _ _)

noncomputable def restrictIP (h : InnerProd E) (U : Submodule ℝ E) : InnerProd U where
  inner x y := h.inner x y
  symm x y := h.symm x y
  nonneg x := h.nonneg x
  definite x eq := Subtype.ext (h.definite x eq)
  add_left x y z := h.add_left x y z
  smul_left a x y := h.smul_left a x y

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

-- Riesz representation on a subspace gives the orthogonal projection,
-- without changing the ambient norm or the chosen positive definite form.
noncomputable def project (h : InnerProd E) (U : Submodule ℝ E) : E →ₗ[ℝ] U :=
  (restrictIP h U).toDualEquiv.symm.toLinearMap.comp (U.subtype.dualMap.comp h.toDual)

theorem projEval (h : InnerProd E) (U : Submodule ℝ E) (x : E) (u : U) :
    h.inner (project h U x) u = h.inner x u := by
  have e : (restrictIP h U).toDualEquiv (project h U x) = U.subtype.dualMap (h.toDual x) :=
    (restrictIP h U).toDualEquiv.apply_symm_apply _
  rw [h.symm u,h.symm u x]
  exact DFunLike.congr_fun e u

theorem projSpec (h : InnerProd E) (U : Submodule ℝ E) (x : E) :
    IsOrthogonalProj h U x (project h U x) := by
  refine ⟨(project h U x).property,?_⟩
  intro u hu
  rw [subL,projEval h U x ⟨u,hu⟩,sub_self]

theorem fixes (h : InnerProd E) (U : Submodule ℝ E) {x : E} (hx : x ∈ U) :
    (project h U x : E) = x := by
  symm
  apply sub_eq_zero.mp
  apply h.definite
  exact (projSpec h U x).2 _ (U.sub_mem hx (project h U x).property)

theorem projSymm (h : InnerProd E) (U : Submodule ℝ E) (x y : E) :
    h.inner (project h U x) y = h.inner x (project h U y) := by
  rw [h.symm y,←projEval h U y (project h U x),h.symm (project h U x),projEval]

omit [FiniteDimensional ℝ F] in
theorem adj (h : InnerProd E) (l : InnerProd F) (A : E →ₗ[ℝ] F) (x : E) (y : F) :
    h.inner x (h.adjoint l A y) = l.inner (A x) y := by
  have e : h.toDualEquiv (h.adjoint l A y) = A.dualMap (l.toDual y) :=
    h.toDualEquiv.apply_symm_apply _
  exact DFunLike.congr_fun e x

omit [FiniteDimensional ℝ F] in
theorem adjR (h : InnerProd E) (l : InnerProd F) (A : E →ₗ[ℝ] F) (x : E) (y : F) :
    h.inner (h.adjoint l A y) x = l.inner y (A x) := by
  rw [h.symm x,adj,l.symm y]

theorem adjKer (h : InnerProd E) (l : InnerProd F) (A : E →ₗ[ℝ] F) (y : F) :
    h.adjoint l A (y - project l A.range y) = 0 := by
  apply h.definite
  rw [adjR]
  exact (projSpec l A.range y).2 _ ⟨_,rfl⟩

theorem kerPart (h : InnerProd E) (l : InnerProd F) (A : E →ₗ[ℝ] F) (x : E) :
    A (x - project h (h.adjoint l A).range x) = 0 := by
  apply l.definite
  rw [←adj h l A]
  exact (projSpec h _ x).2 _ ⟨_,rfl⟩

theorem perpRange (h : InnerProd E) (l : InnerProd F) (A : E →ₗ[ℝ] F)
    {x z : E} (hz : z ∈ (h.adjoint l A).range) (hx : A x = 0) :
    h.inner x z = 0 := by
  obtain ⟨y,rfl⟩ := hz
  rw [adj,hx,zeroL]

theorem mpExists (h : InnerProd E) (l : InnerProd F) (A : E →ₗ[ℝ] F) :
    ∃ D, IsMoorePenrose h l A D := by
  have surj : A.rangeRestrict.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨S,right⟩ := LinearMap.exists_rightInverse_of_surjective _ surj
  let U := (h.adjoint l A).range
  let V := A.range
  let D := U.subtype.comp ((project h U).comp (S.comp (project l V)))
  have mem (y) : D y ∈ U := (project h U _).property
  have a (y) : A (D y) = (project l V y : F) := by
    have k := kerPart h l A (S (project l V y))
    rw [map_sub,sub_eq_zero] at k
    have e := LinearMap.congr_fun right (project l V y)
    exact k.symm.trans (congrArg Subtype.val e)
  have aba (x) : A (D (A x)) = A x := (a _).trans (fixes l V ⟨x,rfl⟩)
  have b (x) : D (A x) = (project h U x : E) := by
    have gap : A (D (A x) - project h U x) = 0 := by
      rw [map_sub,aba,←map_sub]
      exact kerPart h l A x
    apply sub_eq_zero.mp
    apply h.definite
    exact perpRange h l A (U.sub_mem (mem _) (project h U x).property) gap
  refine ⟨D,LinearMap.ext aba,LinearMap.ext (fun y => ?_),?_,?_⟩
  · exact (b (D y)).trans (fixes h U (mem _))
  · intro y z
    rw [a,a,projSymm]
  · intro x z
    rw [b,b,projSymm]

theorem mpSplit {h : InnerProd E} {l : InnerProd F} {A : E →ₗ[ℝ] F} {D : F →ₗ[ℝ] E}
    (mp : IsMoorePenrose h l A D) (x : E) :
    IsOrthogonalProj h A.ker x (x - D (A x)) ∧
    IsOrthogonalProj h (h.adjoint l A).range x (D (A x)) := by
  have ker : A (x - D (A x)) = 0 := by
    have aba : A (D (A x)) = A x := LinearMap.congr_fun mp.1 x
    rw [map_sub,aba,sub_self]
  have perp (z) (hz : A z = 0) : h.inner (D (A x)) z = 0 := by
    rw [mp.2.2.2,hz,map_zero,zeroR]
  have mem : D (A x) ∈ (h.adjoint l A).range := by
    let p := project h (h.adjoint l A).range (D (A x))
    have kp : A (D (A x) - p) = 0 := kerPart h l A _
    have z : D (A x) - p = 0 := by
      apply h.definite
      rw [subL,perp _ kp,h.symm (D (A x) - p),perpRange h l A p.property kp,sub_self]
    exact (sub_eq_zero.mp z).symm ▸ p.property
  exact ⟨⟨ker,fun z hz => by rw [sub_sub_cancel];exact perp _ hz⟩,
    ⟨mem,fun _ hz => perpRange h l A hz ker⟩⟩

variable (K : Audit.A5082.SimplicialComplex n) (ip : ∀ m, InnerProd (Cochain K m))

theorem energy0 (x y : Cochain K 0) :
    (ip 0).inner x (laplacian K ip 0 y) =
      (ip 1).inner (coboundary K 0 x) (coboundary K 0 y) := by
  rw [laplacian,LinearMap.comp_apply,coboundaryAdjoint,adj]

theorem energyS (k : ℕ) (x y : Cochain K (k+1)) :
    (ip (k+1)).inner x (laplacian K ip (k+1) y) =
      (ip (k+2)).inner (coboundary K (k+1) x) (coboundary K (k+1) y) +
      (ip k).inner (coboundaryAdjoint K ip k x) (coboundaryAdjoint K ip k y) := by
  rw [laplacian,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,addR]
  exact congrArg₂ (·+·) (adj _ _ _ _ _) (adjR _ _ _ _ _).symm

theorem selfAdj (k : ℕ) (x y : Cochain K k) :
    (ip k).inner (laplacian K ip k x) y = (ip k).inner x (laplacian K ip k y) := by
  rw [(ip k).symm y]
  cases k with
  | zero => rw [energy0,energy0];exact (ip 1).symm _ _
  | succ k =>
    rw [energyS,energyS]
    exact congrArg₂ (·+·) ((ip _).symm _ _) ((ip _).symm _ _)

theorem lapNonneg (k : ℕ) (x : Cochain K k) :
    0 ≤ (ip k).inner x (laplacian K ip k x) := by
  cases k with
  | zero => rw [energy0];exact (ip _).nonneg _
  | succ k => rw [energyS];exact add_nonneg ((ip _).nonneg _) ((ip _).nonneg _)

theorem harmonic (k : ℕ) :
    (laplacian K ip k).ker = (coboundary K k).ker ⊓ prevAdjointKer K ip k := by
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_inf,LinearMap.mem_ker]
  constructor
  · intro h
    have zero : (ip k).inner x (laplacian K ip k x) = 0 := by rw [h,zeroR]
    cases k with
    | zero =>
      rw [energy0] at zero
      exact ⟨(ip 1).definite _ zero,by rw [prevAdjointKer];trivial⟩
    | succ k =>
      rw [energyS] at zero
      have e := (add_eq_zero_iff_of_nonneg ((ip _).nonneg _) ((ip _).nonneg _)).mp zero
      rw [prevAdjointKer,LinearMap.mem_ker]
      exact ⟨(ip _).definite _ e.1,(ip _).definite _ e.2⟩
  · rintro ⟨h,g⟩
    cases k with
    | zero => rw [laplacian,LinearMap.comp_apply,h,map_zero]
    | succ k =>
      rw [prevAdjointKer,LinearMap.mem_ker] at g
      rw [laplacian,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,h,g,
        map_zero,map_zero,add_zero]

theorem prevClosed (k : ℕ) :
    prevCoboundaryRange K k ≤ (coboundary K k).ker := by
  cases k with
  | zero => rw [prevCoboundaryRange];exact bot_le
  | succ k =>
    rw [prevCoboundaryRange]
    rintro _ ⟨x,rfl⟩
    exact closed _ _ _

theorem prevPerp (k : ℕ) (x : Cochain K k) (hx : x ∈ prevCoboundaryRange K k)
    (y : Cochain K k) (hy : y ∈ prevAdjointKer K ip k) : (ip k).inner x y = 0 := by
  cases k with
  | zero =>
    rw [prevCoboundaryRange,Submodule.mem_bot] at hx
    rw [hx,zeroL]
  | succ k =>
    rw [prevCoboundaryRange] at hx
    rw [prevAdjointKer,LinearMap.mem_ker] at hy
    obtain ⟨z,rfl⟩ := hx
    rw [←adj (ip k) (ip (k+1)),←coboundaryAdjoint,hy,zeroR]

theorem prevSplit (k : ℕ) (x : Cochain K k) :
    ∃ a ∈ prevCoboundaryRange K k, x-a ∈ prevAdjointKer K ip k := by
  cases k with
  | zero => exact ⟨0,Submodule.zero_mem _,by rw [prevAdjointKer];trivial⟩
  | succ k =>
    rw [prevCoboundaryRange,prevAdjointKer]
    exact ⟨_,(project (ip _) (coboundary K k).range x).property,adjKer (ip k) (ip _) _ x⟩

theorem closedSplit (k : ℕ) :
    prevCoboundaryRange K k ⊔ (laplacian K ip k).ker = (coboundary K k).ker := by
  rw [harmonic]
  apply le_antisymm (sup_le (prevClosed K k) inf_le_left)
  intro x hx
  obtain ⟨a,ha,h⟩ := prevSplit K ip k x
  exact Submodule.mem_sup.mpr ⟨a,ha,x-a,⟨Submodule.sub_mem _ hx (prevClosed K k ha),h⟩,
    add_sub_cancel _ _⟩

theorem completeSplit (k : ℕ) :
    prevCoboundaryRange K k ⊔ (laplacian K ip k).ker ⊔
      (coboundaryAdjoint K ip k).range = ⊤ := by
  rw [closedSplit]
  apply top_unique
  intro x _
  let p := project (ip k) (coboundaryAdjoint K ip k).range x
  exact Submodule.mem_sup.mpr ⟨x-p,kerPart (ip _) (ip _) _ _,p,p.property,
    sub_add_cancel _ _⟩

theorem prove_claim_2 : Audit.A5082.claim_2 := by
  intro n K ip k
  refine ⟨selfAdj K ip k,lapNonneg K ip k,?_⟩
  have disj : Disjoint (prevCoboundaryRange K k) (laplacian K ip k).ker := by
    rw [Submodule.disjoint_def,harmonic]
    intro x hx h
    exact (ip k).definite x (prevPerp K ip k x hx x h.2)
  have dims := Submodule.finrank_sup_add_finrank_inf_eq (prevCoboundaryRange K k)
    (laplacian K ip k).ker
  rw [closedSplit,disj.eq_bot,finrank_bot,add_zero] at dims
  have eq : bettiNumber K k = finrank ℝ (coboundary K k).ker -
      finrank ℝ (prevCoboundaryRange K k) := by
    cases k with
    | zero => rw [bettiNumber,prevCoboundaryRange,finrank_bot,Nat.sub_zero]
    | succ k => rw [bettiNumber,prevCoboundaryRange]
  rw [eq,dims,Nat.add_sub_cancel_left]

theorem prove_claim_3 : Audit.A5082.claim_3 := by
  intro n K ip k U V W
  have lap (v : Cochain K k) (hv : v ∈ V) :
      v ∈ (coboundary K k).ker ∧ v ∈ prevAdjointKer K ip k := by
    change v ∈ (laplacian K ip k).ker at hv
    rwa [harmonic,Submodule.mem_inf] at hv
  refine ⟨fun x hx y hy => prevPerp K ip k x hx y (lap y hy).2,?_,?_,
    completeSplit K ip k,harmonic K ip k⟩
  · exact fun _ hx _ hy => perpRange (ip k) (ip (k+1)) _ hy (prevClosed K k hx)
  · exact fun x hx _ hy => perpRange (ip k) (ip (k+1)) _ hy (lap x hx).1

theorem prove_claim_4 : Audit.A5082.claim_4 := by
  intro n G K ip grad curl curl_adj div L U V W
  obtain ⟨h1,h2,h3,all,ker⟩ := prove_claim_3 n K ip 1
  refine ⟨h1,h2,h3,all,?_⟩
  unfold div divergence
  rw [LinearMap.ker_neg]
  exact ker

theorem normal (Y : Cochain K 1) (D : Cochain K 0 →ₗ[ℝ] Cochain K 0)
    (mp : IsMoorePenrose (ip 0) (ip 0) (laplacian K ip 0) D) :
    coboundaryAdjoint K ip 0 (Y - coboundary K 0 (-(D (divergence K ip Y)))) = 0 := by
  let A := coboundary K 0
  let z := project (ip 1) A.range Y
  obtain ⟨x,hx⟩ := z.property
  have orth : coboundaryAdjoint K ip 0 (Y-z) = 0 := adjKer (ip 0) (ip 1) A Y
  rw [map_sub,sub_eq_zero,←hx] at orth
  change coboundaryAdjoint K ip 0 Y = laplacian K ip 0 x at orth
  rw [divergence,LinearMap.neg_apply,map_neg D,neg_neg,map_sub,sub_eq_zero]
  change coboundaryAdjoint K ip 0 Y =
    laplacian K ip 0 (D (coboundaryAdjoint K ip 0 Y))
  rw [orth]
  exact (LinearMap.congr_fun mp.1 x).symm

theorem residualParts (Y : Cochain K 1) (s : Cochain K 0)
    (ort : coboundaryAdjoint K ip 0 (Y-coboundary K 0 s) = 0) :
    ∃ p q : Cochain K 1,
      IsOrthogonalProj (ip 1) (coboundaryAdjoint K ip 1).range Y p ∧
      IsOrthogonalProj (ip 1) (laplacian K ip 1).ker Y q ∧
      Y - coboundary K 0 s = p + q ∧ (ip 1).inner p q = 0 := by
  let R := Y - coboundary K 0 s
  let U := (coboundaryAdjoint K ip 1).range
  let p := project (ip 1) U R
  let q := R - p
  have hp : coboundaryAdjoint K ip 0 p = 0 := by
    apply (ip 0).definite
    rw [coboundaryAdjoint,adj]
    exact perpRange (ip 1) (ip 2) (coboundary K 1) p.property (closed K 0 _)
  have hq : q ∈ (laplacian K ip 1).ker := by
    rw [harmonic,Submodule.mem_inf,prevAdjointKer,LinearMap.mem_ker,LinearMap.mem_ker]
    refine ⟨kerPart (ip 1) (ip 2) (coboundary K 1) R,?_⟩
    unfold q R
    rw [map_sub,ort,hp,sub_self]
  obtain ⟨h1,h2,h3,_,_⟩ := prove_claim_3 n K ip 1
  have mem : coboundary K 0 s ∈ prevCoboundaryRange K 1 := ⟨s,rfl⟩
  refine ⟨p,q,⟨p.property,?_⟩,⟨hq,?_⟩,?_,?_⟩
  · intro u hu
    rw [show Y - p = coboundary K 0 s + q by unfold q R; abel,(ip 1).add_left,
      h2 _ mem _ hu,h3 _ hq _ hu,add_zero]
  · intro u hu
    rw [show Y - q = coboundary K 0 s + p by unfold q R; abel,(ip 1).add_left,
      h1 _ mem _ hu,(ip 1).symm u _,h3 _ hu _ p.property,add_zero]
  · change R = p.val + (R - p.val)
    abel
  · exact ((ip 1).symm q p).trans (h3 _ hq _ p.property)

theorem prove_claim_6 : Audit.A5082.claim_6 := by
  intro n G w _ _ hw Y K ip grad curl curlAdj div L0 L1
  refine ⟨mpExists _ _ _,mpExists _ _ _,mpExists _ _ _,?_,?_,?_⟩
  · intro D h s R
    have z : coboundaryAdjoint K ip 0 R = 0 := normal K ip Y D h
    exact ⟨by rw [show div R = -(coboundaryAdjoint K ip 0 R) from rfl,z,neg_zero],
      residualParts K ip Y s z⟩
  · exact fun _ h x => (mpSplit h x).2
  · exact fun _ h x => (mpSplit h x).1

-- Theorem 5.1(i) prints ∑ᵢ wᵢᵢ in the diagonal position. A single unit edge
-- has no loops but a nonzero gradient of either endpoint indicator.
theorem basisEval (G : SimpleGraph (Fin n)) (j : Fin n) (x : Cochain (cliqueComplex G) 0) :
    (unweightedInnerProd (cliqueComplex G) 0).inner (basis0 G j) x = x.val ![j] := by
  change (1 / ((0+1).factorial : ℝ)) *
    (∑ t : Fin 1 → Fin n, (if t 0 = j then (1:ℝ) else 0) * x.val t) = _
  rw [sum_eq_single ![j]]
  · norm_num
  · intro t _ ht
    have nj : t 0 ≠ j := by
      intro h
      exact ht (by funext i; fin_cases i;exact h)
    simp [nj]
  · simp

noncomputable def edgeCost (i j : Fin 2) : ℝ := if i = j then 0 else 1

theorem edgeOK (i j : Fin 2) :
    0 < edgeCost i j ↔ (⊤ : SimpleGraph (Fin 2)).Adj i j := by
  by_cases h : i=j <;> simp [edgeCost,h]

theorem changesOnEdge :
    coboundary (cliqueComplex (⊤ : SimpleGraph (Fin 2))) 0 (basis0 ⊤ 0) ≠ 0 := by
  intro h
  have e := congrArg (fun x : Cochain (cliqueComplex (⊤ : SimpleGraph (Fin 2))) 1 =>
    x.val ![0,1]) h
  change coboundaryRaw (cliqueComplex ⊤) 0 (basis0 ⊤ (0 : Fin 2)).val ![0,1] = 0 at e
  have face : univ.image (![0,1] : Fin 2 → Fin 2) ∈
      (cliqueComplex ⊤).simplicesOfDim 1 := by
    rw [show univ.image (![0,1] : Fin 2 → Fin 2) = {0,1} by decide]
    simp only [Audit.A5082.SimplicialComplex.simplicesOfDim,cliqueComplex,mem_filter,
      mem_univ,true_and]
    refine ⟨⟨⟨0,by simp⟩,?_⟩,by decide⟩
    exact fun _ _ _ _ ne => ne
  rw [coboundaryRaw,ite_eq_left face] at e
  norm_num [Fin.sum_univ_succ,basis0,Fin.succAbove] at e

theorem refute_claim_5 : ¬Audit.A5082.claim_5 := by
  intro h
  let G : SimpleGraph (Fin 2) := ⊤
  let K := cliqueComplex G
  let ip := weightedGraphInnerProd G edgeCost (fun i j e => (edgeOK i j).mpr e)
  have diag := (h 2 G edgeCost (by simp [edgeCost,eq_comm]) (by
    intro i j; unfold edgeCost;split <;> norm_num) edgeOK 0).2.2.2 0 0
  have zero : (laplacian K ip 0 (basis0 G 0)).val ![0] = 0 := by simpa [edgeCost] using diag
  have hz : (ip 0).inner (basis0 G 0) (laplacian K ip 0 (basis0 G 0)) = 0 :=
    (basisEval G 0 _).trans zero
  rw [energy0] at hz
  exact changesOnEdge ((ip 1).definite _ hz)

-- Three strict ballots (ABC, BCA, CAB) form a Condorcet cycle. The printed
-- weak inequalities in K₂ allow constant scores even for this cyclic mean.
-- This obstruction concerns the printed region, not a strict-order version.
noncomputable def ballots (a i j : Fin 3) : ℝ :=
  let r : Fin 3 → Fin 3 → ℕ := ![![0,1,2],![2,0,1],![1,2,0]]
  if i=j then 0 else if r a i < r a j then 1 else -1

noncomputable def voters (_a i j : Fin 3) : ℝ := if i=j then 0 else 1

theorem refute_claim_11 : ¬ Audit.A5082.claim_11 := by
  intro h
  have symm : ∀ a i j, voters a i j = voters a j i := by simp [voters,eq_comm]
  have nn : ∀ a i j, 0 ≤ voters a i j := by
    intro a i j
    unfold voters
    split <;> norm_num
  have skew : ∀ a i j, ballots a i j = -ballots a j i := by
    intro a i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [ballots]
  have binary : ∀ a i j, i ≠ j → ballots a i j = 1 ∨ ballots a i j = -1 := by
    intro a i j ne
    simp only [ballots,ite_eq_right ne]
    split <;> simp
  let w := fun i j => ∑ a, voters a i j
  let avg := fun i j => if 0 < w i j then (∑ a, voters a i j * ballots a i j) / w i j else 0
  have actual : ∀ i j, avg i j =
      (![![0,1/3,-1/3],![-1/3,0,1/3],![1/3,-1/3,0]] : Fin 3 → Fin 3 → ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [avg,w,Fin.sum_univ_succ,voters,ballots]
  have feasible : avg ∈ transitiveRegionPrinted w := by
    refine ⟨?_,fun _ => 0,?_⟩
    · intro i j
      rw [actual,actual]
      fin_cases i <;> fin_cases j <;> norm_num
    · intro i j _
      simp
  obtain ⟨_,_,X,F,_,_,_,_,_,minim,fas,_,_,_,last⟩ :=
    h 3 3 voters ballots symm nn (by simp [voters]) skew binary
  have nonempty : F.Nonempty := by
    obtain ⟨σ,order⟩ := fas.2
    by_contra no
    have lt (i j) (hij : 0 < avg i j) : σ i < σ j :=
      order i j hij (fun he => no ⟨_,he⟩)
    have ab := lt 0 1 (by rw [actual];norm_num)
    have bc := lt 1 2 (by rw [actual];norm_num)
    have ca := lt 2 0 (by rw [actual];norm_num)
    exact (ab.trans bc).not_ge ca.le
  have cost : 0 < ∑ e ∈ F, w e.1 e.2 * avg e.1 e.2 := by
    apply sum_pos _ nonempty
    intro e he
    have pos : 0 < avg e.1 e.2 := fas.1 e he
    apply mul_pos _ pos
    by_contra hp
    simp [avg,hp] at pos
  have bound := (minim avg feasible)
  change (1/2:ℝ) * (∑ i, ∑ j, w i j * |X i j - avg i j|) ≤
    (1/2:ℝ) * (∑ i, ∑ j, w i j * |avg i j - avg i j|) at bound
  change (1/2:ℝ) * (∑ i, ∑ j, w i j * |X i j - avg i j|) = ∑ e ∈ F, w e.1 e.2 * avg e.1 e.2 at last
  rw [last] at bound
  simp only [sub_self,abs_zero,mul_zero,sum_const_zero] at bound
  exact cost.not_ge bound

end Sub.S7771
