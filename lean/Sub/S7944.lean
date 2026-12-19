import Mathlib
import Audit.A3800

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7944

open Audit.A3800 Matrix Finset
open scoped Classical Matrix
variable {n k : ℕ} {G H : GrGraph n} {P Q : GrMatrix n} {ε δ : ℝ}
abbrev V (n : ℕ) := Fin n → ℝ

theorem lapSym (G : GrGraph n) : (grLaplacian G)ᵀ = grLaplacian G := by
  ext i j
  by_cases eq : i=j
  · subst j;rfl
  · simp [grLaplacian,eq,Ne.symm eq,G.symmetric j i]

theorem nullConst (G : GrGraph n) {x : V n} (h : ∀ i j, x i=x j) :
    grLaplacian G *ᵥ x = 0 := by
  ext i
  rw [Matrix.mulVec,dotProduct]
  simp only [grLaplacianEntry,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    Pi.zero_apply]
  rw [sum_mul]
  apply sub_eq_zero.mpr
  exact sum_congr rfl (fun j _ => by rw [h i j])

theorem selfDot {S : GrMatrix n} (sym : Sᵀ=S) (x y : V n) :
    (S *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (S *ᵥ y) := by
  rw [dotProduct_comm (S *ᵥ x) y,←dotProduct_transpose_mulVec S x y,sym]

theorem killError (hp : grMoorePenrose (grLaplacian G) P) (x y : V n) :
    (x - grLaplacian G *ᵥ P *ᵥ x) ⬝ᵥ (grLaplacian G *ᵥ y) = 0 := by
  rw [sub_dotProduct,mulVec_mulVec _ (grLaplacian G) P,selfDot hp.2.2.1 x,
    mulVec_mulVec,hp.1,sub_self]

theorem errorConst (conn : grGraphConnected G) (hp : grMoorePenrose (grLaplacian G) P)
    (x : V n) : ∀ i j, (x-grLaplacian G *ᵥ P *ᵥ x) i = (x-grLaplacian G *ᵥ P *ᵥ x) j := by
  apply (grProvePrintedZeroEnergy n G conn _).mp
  rw [ggQuadraticDot]
  exact killError hp x _

theorem imagePerp (hp : grMoorePenrose (grLaplacian G) P) (x : V n)
    {c : V n} (hc : ∀ i j, c i=c j) : c ⬝ᵥ (P *ᵥ x) = 0 := by
  have eq : (P * grLaplacian G) *ᵥ P *ᵥ x = P *ᵥ x := by rw [mulVec_mulVec,hp.2.1]
  rw [←eq,←selfDot hp.2.2.2,←mulVec_mulVec,nullConst G hc,mulVec_zero,zero_dotProduct]

theorem mixedDot (conn : grGraphConnected G) (hp : grMoorePenrose (grLaplacian G) P)
    (hq : grMoorePenrose (grLaplacian H) Q) (x : V n) :
    (Q *ᵥ x) ⬝ᵥ (grLaplacian G *ᵥ P *ᵥ x) = grQuadratic Q x := by
  have eq := imagePerp hq x (errorConst conn hp x)
  rw [sub_dotProduct,sub_eq_zero] at eq
  rw [dotProduct_comm,ggQuadraticDot,eq]

theorem energyInv (conn : grGraphConnected G) (hp : grMoorePenrose (grLaplacian G) P)
    (x : V n) : grQuadratic (grLaplacian G) (P *ᵥ x) = grQuadratic P x := by
  rw [ggQuadraticDot,mixedDot conn hp hp]

theorem shiftedEnergy (G : GrGraph n) (x y : V n) (a : ℝ) :
    grQuadratic (grLaplacian G) (a • x - y) =
      a^2 * grQuadratic (grLaplacian G) x - 2*a*(y ⬝ᵥ grLaplacian G *ᵥ x) +
      grQuadratic (grLaplacian G) y := by
  have e : x ⬝ᵥ grLaplacian G *ᵥ y = y ⬝ᵥ grLaplacian G *ᵥ x := by
    rw [←selfDot (lapSym G),dotProduct_comm]
  simp only [ggQuadraticDot,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,e]
  ring

theorem posForm (G : GrGraph n) (x : V n) : 0 ≤ grQuadratic (grLaplacian G) x :=
  (grProvePrintedNonnegativeEnergy n G x).2

-- Complete the energy square on the common orthogonal complement of
-- the constant vectors. The tested x itself may have a constant part.
theorem reverseOrder (cg : grGraphConnected G) (ch : grGraphConnected H)
    (hp : grMoorePenrose (grLaplacian G) P) (hq : grMoorePenrose (grLaplacian H) Q)
    {a : ℝ} (pos : 0<a)
    (le : ∀ x, grQuadratic (grLaplacian G) x ≤ a*grQuadratic (grLaplacian H) x)
    (x : V n) : grQuadratic Q x ≤ a*grQuadratic P x := by
  have small := le (Q *ᵥ x)
  rw [energyInv ch hq] at small
  have nn := posForm G (a • (P *ᵥ x) - Q *ᵥ x)
  rw [shiftedEnergy,energyInv cg hp,mixedDot cg hp hq] at nn
  apply le_of_mul_le_mul_left _ pos
  linarith

theorem prove_claim_18 : Audit.A3800.claim_18 := by
  intro n G H P Q ε cg ch nn lt hp hq approx x
  constructor
  · rw [one_div,inv_mul_le_iff₀ (by positivity)]
    exact reverseOrder ch cg hq hp (by positivity) (fun x => (approx x).2) x
  · have pos := sub_pos.mpr lt
    apply reverseOrder cg ch hp hq (one_div_pos.mpr pos) _ x
    intro y
    rw [one_div,le_inv_mul_iff₀ pos]
    exact (approx _).1

theorem diffDot (u v : Fin n) (x : V n) : grVertexDifference u v ⬝ᵥ x = x u - x v := by
  simp [grVertexDifference,dotProduct,sub_mul,ite_mul,sum_sub_distrib]

theorem injected (conn : grGraphConnected G) (hp : grMoorePenrose (grLaplacian G) P)
    (u v : Fin n) : grLaplacian G *ᵥ P *ᵥ grVertexDifference u v = grVertexDifference u v := by
  let e := grVertexDifference u v
  let x := e - grLaplacian G *ᵥ P *ᵥ e
  have h : e ⬝ᵥ x = 0 := by rw [diffDot]; exact sub_eq_zero.mpr (errorConst conn hp e u v)
  have zero : x ⬝ᵥ x = 0 := by
    conv_rhs => rw [←sub_self (x ⬝ᵥ e)]
    conv_lhs => arg 2;unfold x
    rw [dotProduct_sub,killError hp,dotProduct_comm x e,h]
  have z : x = 0 := by
    by_contra ne
    have gt := (PosDef.one : (1 : GrMatrix n).PosDef).dotProduct_mulVec_pos ne
    simpa [zero] using gt
  exact (sub_eq_zero.mp z).symm

theorem resistanceNN (conn : grGraphConnected G) (hp : grMoorePenrose (grLaplacian G) P)
    (u v : Fin n) : 0 ≤ grResistance P u v :=
  (posForm G _).trans_eq (energyInv conn hp _)

theorem resistanceBound (conn : grGraphConnected G) (hp : grMoorePenrose (grLaplacian G) P)
    (x : V n) (u v : Fin n) :
    (x u-x v)^2 ≤ grResistance P u v * grQuadratic (grLaplacian G) x := by
  let e := grVertexDifference u v
  let R := grResistance P u v
  have en : grQuadratic (grLaplacian G) (P *ᵥ e) = R := energyInv conn hp _
  have eq : grLaplacian G *ᵥ P *ᵥ e = e := injected conn hp _ _
  rcases (resistanceNN conn hp u v).eq_or_lt with z|pos
  · have const := (grProvePrintedZeroEnergy n G conn _).mp (en.trans z.symm)
    have ne : grVertexDifference u v=0 := eq.symm.trans (nullConst G const)
    have ze : x u-x v=0 := by rw [←diffDot,ne,zero_dotProduct]
    rw [ze,←z];norm_num
  · have h := posForm G (((x u-x v)/R) • (P *ᵥ e) - x)
    rw [shiftedEnergy,en,eq,dotProduct_comm x e,diffDot] at h
    change (x u-x v)^2 ≤ R * _
    have rp : 0 < R := pos
    field_simp at h
    linarith

-- The projection trace controls the sum of all weighted resistances.
theorem projectionTrace (hp : grMoorePenrose (grLaplacian G) P) :
    trace (grLaplacian G * P) ≤ (n:ℝ) := by
  let A := grLaplacian G * P
  have e : Aᵀ * A = A := by
    unfold A
    rw [hp.2.2.1,←Matrix.mul_assoc,hp.1]
  have diag (i) : A i i ≤ 1 := by
    have sq : (A i i)^2 ≤ A i i := by
      calc
        _ ≤ ∑ j, (A j i)^2 := single_le_sum (f:=fun j => (A j i)^2)
          (fun _ _ => sq_nonneg _) (mem_univ i)
        _ = (Aᵀ * A) i i := by simp [Matrix.mul_apply,sq]
        _ = _ := by rw [e]
    nlinarith
  exact (sum_le_sum (s:=univ) (fun i _ => diag i)).trans_eq (by simp)

theorem diffEntry (P : GrMatrix n) (u v i : Fin n) :
    (P *ᵥ grVertexDifference u v) i = P i u - P i v := by
  simp [grVertexDifference,Matrix.mulVec,dotProduct,mul_sub,mul_ite,sum_sub_distrib]

theorem resistanceTotal (G : GrGraph n) (P : GrMatrix n) :
    ∑ u, ∑ v, G.weight u v * grResistance P u v = 2*trace (grLaplacian G * P) := by
  let a := fun i j => G.weight i j * (P i i-P j i)
  have line (i) : ∑ j, a i j = (grLaplacian G * P) i i := by
    rw [Matrix.mul_apply]
    simp only [a,grLaplacianEntry,mul_sub,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,ite_true,sum_mul]
  have split (i j) : G.weight i j * grResistance P i j = a i j + a j i := by
    rw [grResistance,ggQuadraticDot,diffDot,diffEntry,diffEntry]
    unfold a
    rw [G.symmetric j i]
    ring
  simp_rw [split,sum_add_distrib]
  rw [sum_comm (f:=fun i j => a j i)]
  simp_rw [line]
  rw [two_mul]
  rfl

theorem sketchEnergy (G : GrGraph n) (Z : Fin k → V n) :
    2 * (∑ i, grQuadratic (grLaplacian G) (Z i)) =
      ∑ u, ∑ v, G.weight u v * grSketchSq Z u v := by
  have h (i) : 2*grQuadratic (grLaplacian G) (Z i) =
      ∑ u, ∑ v, G.weight u v * (Z i u-Z i v)^2 := by
    rw [grQuadraticDoubled,grDoubledEnergy,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  rw [mul_sum]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp only [grSketchSq,mul_sum]

theorem sketchBudget (hp : grMoorePenrose (grLaplacian G) P) (he : 0<ε)
    {Z : Fin k → V n}
    (upper : ∀ u v, grSketchSq Z u v ≤ (1+ε)*grResistance P u v) :
    ∑ i, grQuadratic (grLaplacian G) (Z i) ≤ (1+ε)*n := by
  have h := projectionTrace hp
  have bound : 2 * (∑ i, grQuadratic (grLaplacian G) (Z i)) ≤
      (1+ε)*(2*trace (grLaplacian G * P)) := by
    rw [sketchEnergy,←resistanceTotal,mul_sum]
    apply sum_le_sum
    intro u _
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    rw [mul_left_comm (1+ε)]
    exact mul_le_mul_of_nonneg_left (upper u v) (G.nonnegative u v)
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+ε by positivity)]

theorem precision {w W : ℝ} (lo : grMinConductance G w) (hi : grMaxConductance G W)
    (he : 0<ε) (le : ε≤1) (nd : 0≤δ)
    (lim : δ ≤ (ε/3)*Real.sqrt (2*(1-ε)*w/((1+ε)*(n:ℝ)^3*W))) :
    δ^2 * ((1+ε)*n) ≤ (ε/3)^2 * (1-ε) := by
  obtain ⟨i,j,h⟩ := lo.2.2
  have ne : i ≠ j := by
    intro e
    subst j
    rw [G.zeroLoop] at h
    exact lo.1.ne h
  have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
  have np : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have npos : 0 < (n:ℝ) := by linarith
  have wp := lo.1
  have big := hi.1
  have small : w ≤ W := h.symm.trans_le (hi.2.1 _ _)
  have cap : 2*w ≤ (n:ℝ)^2 * W := by
    nlinarith [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ n^2 by nlinarith) big.le]
  have ep := sub_nonneg.mpr le
  have sq := pow_le_pow_left₀ nd lim 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at sq
  apply le_trans (mul_le_mul_of_nonneg_right sq (by positivity : 0 ≤ (1+ε)*n))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  field_simp
  linarith [mul_le_mul_of_nonneg_left cap ep]

noncomputable def vec (Z : Fin k → V n) (u v : Fin n) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i => Z i u-Z i v)

theorem normSq (Z : Fin k → V n) (u v : Fin n) : ‖vec Z u v‖^2 = grSketchSq Z u v := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
  simp [vec,grSketchSq]

theorem prove_claim_9 : Audit.A3800.claim_9 := by
  intro n k G P Z T w W ε δ conn hp lo hi he le nd approx solve lim u v
  have nn := resistanceNN conn hp u v
  have err (i) : grQuadratic (grLaplacian G) (Z i-T i) ≤
      δ^2*grQuadratic (grLaplacian G) (Z i) := by
    have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) (solve i) 2
    unfold grLNorm at e
    rwa [mul_pow,Real.sq_sqrt (posForm _ _),Real.sq_sqrt (posForm _ _)] at e
  let D := fun i => Z i - T i
  have budget : ∑ i, grQuadratic (grLaplacian G) (D i) ≤ (ε/3)^2*(1-ε) := by
    have e := sum_le_sum (s:=univ) (fun i _ => err i)
    rw [←mul_sum] at e
    exact e.trans ((mul_le_mul_of_nonneg_left
      (sketchBudget hp he (fun a b => (approx a b).2)) (sq_nonneg _)).trans
        (precision lo hi he le nd lim))
  have h : grSketchSq D u v ≤ (ε/3)^2 * grSketchSq Z u v := by
    calc
      _ ≤ ∑ i, grResistance P u v * grQuadratic (grLaplacian G) (D i) :=
        sum_le_sum (fun i _ => resistanceBound conn hp (D i) u v)
      _ ≤ _ := by
        rw [←mul_sum]
        linarith [mul_le_mul_of_nonneg_left budget nn,
          mul_le_mul_of_nonneg_left (approx u v).1 (sq_nonneg (ε/3))]
  have diff : vec Z u v - vec T u v = vec D u v := by
    ext i
    change (Z i u-Z i v) - (T i u-T i v) = (Z i u-T i u) - (Z i v-T i v)
    ring
  rw [←normSq T u v]
  apply grSquaredStabilityFromRelativeNorms _ ‖vec Z u v‖ ‖vec T u v‖ _
    (norm_nonneg _) (norm_nonneg _) he le
  · rw [normSq];exact (approx u v).1
  · rw [normSq];exact (approx u v).2
  · apply le_trans (abs_norm_sub_norm_le _ _)
    rw [diff]
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,normSq,normSq]

end Sub.S7944
