import Audit.A3808
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11052

open Audit.A3808 Matrix
open scoped BigOperators
variable {n k : ℕ}

private noncomputable def ancDoubledEnergy {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, G.weight i j * (x i - x j)^2

private lemma ancLaplacianEntry {n : ℕ} (G : GrGraph n) (i j : Fin n) :
    grLaplacian G i j = (if i = j then ∑ v, G.weight i v else 0) - G.weight i j := by
  by_cases h : i=j
  · subst j
    simp [grLaplacian,G.zeroLoop]
  · simp [grLaplacian,h]

private lemma ancQuadraticExpand {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) :
    grQuadratic (grLaplacian G) x =
      (∑ i, ∑ j, G.weight i j * x i^2) -
      (∑ i, ∑ j, G.weight i j * x i * x j) := by
  simp only [grQuadratic,ancLaplacianEntry,mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,zero_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    · intro j hj hji
      simp [Ne.symm hji]
    · simp
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring

private lemma ancQuadraticDoubled {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) :
    grQuadratic (grLaplacian G) x = ancDoubledEnergy G x / 2 := by
  rw [ancQuadraticExpand]
  have hswap : (∑ i, ∑ j, G.weight i j * x j^2) =
      ∑ i, ∑ j, G.weight i j * x i^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [G.symmetric j i]
  have hterm (i j : Fin n) :
      G.weight i j * (x i-x j)^2 =
      G.weight i j * x i^2 - 2*(G.weight i j*x i*x j) + G.weight i j*x j^2 := by ring
  simp only [ancDoubledEnergy,hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hswap]
  ring

private def ancPrintedNonnegativeEnergy : Prop :=
  ∀ n (G : GrGraph n) (x : Fin n → ℝ),
    grQuadratic (grLaplacian G) x = ancDoubledEnergy G x / 2 ∧
    0 ≤ grQuadratic (grLaplacian G) x

private theorem ancProvePrintedNonnegativeEnergy : ancPrintedNonnegativeEnergy := by
  intro n G x
  rw [ancQuadraticDoubled]
  refine ⟨rfl,div_nonneg ?_ (by norm_num)⟩
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (G.nonnegative i j) (sq_nonneg (x i-x j))

private def ancPrintedZeroEnergy : Prop :=
  ∀ n (G : GrGraph n), grGraphConnected G →
    ∀ x : Fin n → ℝ, grQuadratic (grLaplacian G) x = 0 ↔ ∀ i j, x i = x j

private theorem ancProvePrintedZeroEnergy : ancPrintedZeroEnergy := by
  intro n G hconn x
  rw [ancQuadraticDoubled]
  have nn (i j : Fin n) : 0 ≤ G.weight i j * (x i-x j)^2 :=
    mul_nonneg (G.nonnegative i j) (sq_nonneg _)
  constructor
  · intro h i j
    have hsum : ancDoubledEnergy G x = 0 := by linarith
    have hlocal {u v} (h : 0<G.weight u v) : x u = x v := by
      have hinner := Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg (fun j _ => nn i j)) |>.mp hsum
      have hout := Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) => nn u j) |>.mp (hinner u (Finset.mem_univ _)) v (Finset.mem_univ _)
      rcases mul_eq_zero.mp hout with hw|hx
      · exact (h.ne' hw).elim
      · have hd : x u - x v = 0 := by nlinarith [hx]
        exact sub_eq_zero.mp hd
    induction hconn.2 i j with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (hlocal edge)
  · intro h
    have z : ancDoubledEnergy G x = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [h i j]
      ring
    rw [z,zero_div]



private theorem energyAsDot (L : GrMatrix n) (x : Fin n → ℝ) :
    grQuadratic L x = x ⬝ᵥ (L *ᵥ x) := by
  simp only [grQuadratic,dotProduct,mulVec,Finset.mul_sum,mul_assoc]

private theorem deltaDot (u v : Fin n) (x : Fin n → ℝ) :
    x ⬝ᵥ grVertexDifference u v = x u - x v := by
  simp [dotProduct,grVertexDifference,mul_sub,Finset.sum_sub_distrib]

private theorem symLap (G : GrGraph n) : (grLaplacian G)ᵀ = grLaplacian G := by
  ext i j
  rw [transpose_apply,ancLaplacianEntry,ancLaplacianEntry,G.symmetric j i]
  by_cases h : i = j
  · subst j; rfl
  · simp [h,Ne.symm h]

private theorem transposeDot (M : GrMatrix n) (h : Mᵀ = M) (x y : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose,h,dotProduct_comm]

private theorem potential (G : GrGraph n) (P : GrMatrix n) (u v : Fin n)
    (hc : grGraphConnected G) (hp : grMoorePenrose (grLaplacian G) P)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (grLaplacian G *ᵥ (P *ᵥ grVertexDifference u v)) = x u - x v := by
  let L := grLaplacian G
  have he : L * (L * P) = L := by
    have h := congrArg Matrix.transpose hp.1
    rw [Matrix.transpose_mul,symLap,hp.2.2.1] at h
    exact h
  have hk : grQuadratic L (x - (L*P) *ᵥ x) = 0 := by
    rw [energyAsDot, mulVec_sub, mulVec_mulVec,he,sub_self,dotProduct_zero]
  have h0 := (ancProvePrintedZeroEnergy n G hc _).mp hk u v
  simp only [Pi.sub_apply] at h0
  rw [mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,hp.2.2.1,deltaDot]
  change ((L*P) *ᵥ x) u - ((L*P) *ᵥ x) v = _
  linarith

private theorem effBound (G : GrGraph n) (P : GrMatrix n) (u v : Fin n)
    (hc : grGraphConnected G) (hp : grMoorePenrose (grLaplacian G) P) :
    0 ≤ grResistance P u v ∧ G.weight u v * grResistance P u v ≤ 2 ∧
    ∀ x : Fin n → ℝ, (x u - x v)^2 ≤ grResistance P u v * grQuadratic (grLaplacian G) x := by
  let y := P *ᵥ grVertexDifference u v
  let R := grResistance P u v
  let L := grLaplacian G
  have d : R = y u - y v := by
    unfold R grResistance
    rw [energyAsDot, dotProduct_comm,deltaDot]
  have e : grQuadratic L y = R := by
    rw [energyAsDot,potential G P u v hc hp]
    exact d.symm
  have p := (ancProvePrintedNonnegativeEnergy n G y).2
  have nr : 0 ≤ R := e ▸ p
  refine ⟨nr,?_,?_⟩
  · by_cases z : R = 0
    · change G.weight u v * R ≤ 2
      rw [z,mul_zero]; norm_num
    have b : G.weight u v * (y u-y v)^2 ≤ ancDoubledEnergy G y := by
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => ∑ j, G.weight i j * (y i-y j)^2)
        (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (G.nonnegative i j) (sq_nonneg _)))
        (Finset.mem_univ u))
      exact Finset.single_le_sum (f := fun j => G.weight u j * (y u-y j)^2)
        (fun j _ => mul_nonneg (G.nonnegative u j) (sq_nonneg _)) (Finset.mem_univ v)
    rw [← d] at b
    change G.weight u v * R ≤ 2
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne nr (Ne.symm z))
    have h1 : R = ancDoubledEnergy G y / 2 := e.symm.trans (ancQuadraticDoubled G y)
    nlinarith only [h1,b]
  · intro x
    by_cases z : R = 0
    · have eq0 := (ancProvePrintedZeroEnergy n G hc y).mp (e.trans z)
      have hxy : x ⬝ᵥ (L *ᵥ y) = x u - x v := potential G P u v hc hp x
      have hrow : L *ᵥ y = 0 := by
        have hy : y = fun _ => y u := funext (fun j => eq0 j u)
        rw [hy]
        funext i
        simp [L,mulVec,dotProduct,ancLaplacianEntry,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
      rw [hrow,dotProduct_zero] at hxy
      change (x u-x v)^2 ≤ R * _
      rw [z,zero_mul,← hxy]; norm_num
    have hx : x ⬝ᵥ (L *ᵥ y) = x u - x v := potential G P u v hc hp x
    have hy : y ⬝ᵥ (L *ᵥ x) = x u - x v := (transposeDot L (symLap G) _ _).trans hx
    have h := (ancProvePrintedNonnegativeEnergy n G (R • x - (x u-x v) • y)).2
    change 0 ≤ grQuadratic L _ at h
    rw [energyAsDot] at e h
    simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,hx,hy,e] at h
    change _ ≤ R * grQuadratic L x
    rw [energyAsDot]
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne nr (Ne.symm z))
    nlinarith only [h]

private theorem totalEnergy (G : GrGraph n) (P : GrMatrix n) (ε : ℝ)
    (hc : grGraphConnected G) (hp : grMoorePenrose (grLaplacian G) P) (he : 0 < ε)
    (Z : Fin k → Fin n → ℝ)
    (hz : ∀ u v, grSketchSq Z u v ≤ (1+ε)*grResistance P u v) :
    (∑ i,grQuadratic (grLaplacian G) (Z i)) ≤ (n:ℝ)^2*(1+ε) := by
  have heq : (∑ i,ancDoubledEnergy G (Z i)) =
      ∑ u,∑ v,G.weight u v * grSketchSq Z u v := by
    unfold ancDoubledEnergy grSketchSq
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp_rw [ancQuadraticDoubled]
  rw [← Finset.sum_div,heq, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  have ht (u v : Fin n) : G.weight u v * grSketchSq Z u v ≤ (1+ε)*2 := by
    refine (mul_le_mul_of_nonneg_left (hz u v) (G.nonnegative u v)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (effBound G P u v hc hp).2.1 (by positivity)
  calc
    _ ≤ ∑ _u : Fin n, ∑ _v : Fin n, (1+ε)*2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
    _ = _ := by simp;ring

private theorem parameterBound {N ε δ a b : ℝ}
    (hn : 2 ≤ N) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 ≤ δ)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (hδ : δ ≤ (ε/3) * Real.sqrt (2*(1-ε)*a / ((1+ε)*N^3*b))) :
    δ^2 * (N^2 * (1+ε)) ≤ ε^2 / 9 * (1-ε) := by
  have hn' : 0 < N := by linarith
  have he0 := sub_nonneg.mpr he'
  have hh : 2*(1-ε)*a / ((1+ε)*N^3*b) ≤ (1-ε)/((1+ε)*N^2) := by
    have ht : 2*a ≤ N*b := (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right hn hb.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right ht (show 0 ≤ (1-ε)*(1+ε)*N^2 by positivity) using 1 <;> ring
  have hs := pow_le_pow_left₀ hd (hδ.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hh) (by positivity))) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hs
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ N^2 * (1+ε))).trans ?_
  field_simp
  exact le_of_eq (by ring)

private theorem errorEnergy (G : GrGraph n) (P : GrMatrix n) (ε δ : ℝ)
    (hc : grGraphConnected G) (hp : grMoorePenrose (grLaplacian G) P) (he : 0 < ε)
    (Z Y : Fin k → Fin n → ℝ)
    (hz : ∀ u v, (1-ε)*grResistance P u v ≤ grSketchSq Z u v ∧
       grSketchSq Z u v ≤ (1+ε)*grResistance P u v)
    (hd : ∀ i, grLNorm (grLaplacian G) (Z i - Y i) ≤ δ * grLNorm (grLaplacian G) (Z i))
    (hδ : δ^2 * ((n:ℝ)^2 * (1+ε)) ≤ ε^2 / 9 * (1-ε)) (u v : Fin n) :
    (∑ i, ((Z i u-Z i v)-(Y i u-Y i v))^2) ≤ ε^2 / 9 * grSketchSq Z u v := by
  let L := grLaplacian G
  let R := grResistance P u v
  have er := effBound G P u v hc hp
  have hrow (i : Fin k) : ((Z i u-Z i v)-(Y i u-Y i v))^2 ≤ R*(δ^2*grQuadratic L (Z i)) := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hd i) 2
    unfold grLNorm at hh
    rw [mul_pow,Real.sq_sqrt (ancProvePrintedNonnegativeEnergy n G _).2,
      Real.sq_sqrt (ancProvePrintedNonnegativeEnergy n G _).2] at hh
    have hu := er.2.2 (Z i-Y i)
    simp only [Pi.sub_apply] at hu
    rw [show (Z i u-Z i v)-(Y i u-Y i v)=(Z i u-Y i u)-(Z i v-Y i v) by ring]
    exact hu.trans (mul_le_mul_of_nonneg_left hh er.1)
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrow i)).trans ?_
  simp only [← Finset.mul_sum]
  have ht := totalEnergy G P ε hc hp he Z (fun i j => (hz i j).2)
  have hh := (mul_le_mul_of_nonneg_left ht (sq_nonneg δ)).trans hδ
  refine (mul_le_mul_of_nonneg_left hh er.1).trans ?_
  rw [mul_left_comm, mul_comm R]
  exact mul_le_mul_of_nonneg_left (hz u v).1 (by positivity)

private theorem compareSquares {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (a b : Fin k → ℝ)
    (h : (∑ i, (a i - b i)^2) ≤ ε^2/9 * (∑ i, (a i)^2)) :
    (1-ε)*(∑ i, (a i)^2) ≤ (∑ i,(b i)^2) ∧
    (∑ i,(b i)^2) ≤ (1+ε)*(∑ i, (a i)^2) := by
  have h1 (i : Fin k) : ε*((a i)^2-(b i)^2) ≤ ε^2/3 * (a i)^2 + 4*(a i-b i)^2 := by
    nlinarith only [sq_nonneg (ε*a i - 3*(a i-b i)),
      mul_nonneg (show 0 ≤ 1+ε by linarith) (sq_nonneg (a i-b i))]
  have h2 (i : Fin k) : ε*((b i)^2-(a i)^2) ≤ ε^2/3 * (a i)^2 + 4*(a i-b i)^2 := by
    nlinarith only [sq_nonneg (ε*a i + 3*(a i-b i)),
      mul_nonneg (sub_nonneg.mpr he') (sq_nonneg (a i-b i))]
  have hL := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h1 i)
  have hU := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h2 i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hL hU
  have h0 := mul_nonneg (sq_nonneg ε) (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (a i)))
  constructor
  · apply le_of_mul_le_mul_left _ he
    nlinarith only [hL,h,h0]
  · apply le_of_mul_le_mul_left _ he
    nlinarith only [hU,h,h0]

theorem solution : Audit.A3808.claim_9 := by
  intro n k G P Z Y wmin wmax ε δ hc hp hmin hmax he he' hd hz hrow hδ u v
  obtain ⟨i,j,hw⟩ := hmin.2.2
  have hab : wmin ≤ wmax := hw ▸ hmax.2.1 i j
  have hij : i ≠ j := by
    rintro rfl
    rw [G.zeroLoop] at hw
    exact hmin.1.ne hw
  have hn : 2 ≤ (n : ℝ) := by
    have t : 2 ≤ n := by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    exact_mod_cast t
  have hpar := parameterBound hn he he' hd hmin.1 hmax.1 hab hδ
  have herr := errorEnergy G P ε δ hc hp he Z Y hz hrow hpar u v
  obtain ⟨hlo,hhi⟩ := compareSquares he he' (fun i => Z i u-Z i v)
    (fun i => Y i u-Y i v) herr
  rw [sq, sq,mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left (hz u v).1 (sub_nonneg.mpr he')).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_left (hz u v).2 (by positivity))⟩

end Sub.S11052
