import Mathlib
import Audit.A3410
import Audit.A3410s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3410s8

open Audit.A3410 Audit.A3410s8 MeasureTheory

private def digit : Letter → Fin 3
  | .zero => 0
  | .one => 1
  | .two => 2

private def symbol (n : Fin 3) : Letter :=
  if n = 0 then .zero else if n = 1 then .one else .two

private theorem quad (x y : Fin 4 → ℝ) :
    ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ 2 = quadric x y := by
  rw [PiLp.norm_sq_eq_of_L2,quadric]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖x i - y i‖ ^ 2 = _
  rw [Real.norm_eq_abs,sq_abs]

private noncomputable def single (a : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  if a = 0 then (‖x‖ ^ 2)⁻¹
  else if a = 1 then (‖x - vecE1 4‖ ^ 2)⁻¹
  else (‖x‖ ^ 2 * ‖x - vecE1 4‖ ^ 2)⁻¹

private theorem evalOne (a : Letter) (x : Fin 4 → ℝ) :
    single (digit a) (WithLp.toLp 2 x) = letterPropagator a x := by
  have z := quad x vertexZero
  have h0 : WithLp.toLp 2 vertexZero = (0 : EuclideanSpace ℝ (Fin 4)) := rfl
  rw [h0,sub_zero] at z
  have v : vecE1 4 = WithLp.toLp 2 vertexOne := by
    ext i
    change (if i.val = 0 then (1:ℝ) else 0) = (if i = 0 then (1:ℝ) else 0)
    have e : i.val = 0 ↔ i = 0 := ⟨fun t => Fin.ext t,fun t => by rw [t]; rfl⟩
    simp only [e]
  cases a <;> norm_num [single,digit,letterPropagator,z,v,quad,mul_inv] <;> exact mul_comm _ _

private theorem pairs {n : ℕ} (x : Fin n → Fin 4 → ℝ) :
    chainPropagators n x = ∏ i : Fin (n-1),
      (quadric (x ⟨i.val, by omega⟩) (x ⟨i.val+1, by omega⟩))⁻¹ := by
  have zip : (List.ofFn x).zip (List.ofFn x).tail =
      List.ofFn (fun i : Fin (n-1) =>
        (x ⟨i.val,by omega⟩,x ⟨i.val+1,by omega⟩)) := by
    apply List.ext_getElem
    · simp
    · intro i h g
      simp only [List.getElem_zip,List.getElem_tail,List.getElem_ofFn]
  rw [chainPropagators,zip,List.map_ofFn,List.prod_ofFn]
  rfl

private noncomputable def original {n : ℕ} (w : Fin n → Fin 3)
    (x : Fin n → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (∏ i, single (w i) (x i)) *
  (∏ i : Fin (n-1), (‖x ⟨i.val,by omega⟩ - x ⟨i.val+1,by omega⟩‖ ^ 2)⁻¹)

private noncomputable def coord {n : ℕ} (w : Fin n → Letter)
    (x : Fin n → Fin 4 → ℝ) : ℝ :=
  (Real.pi ^ (2*n))⁻¹ *
    ((∏ i, letterPropagator (w i) (x i)) * chainPropagators n x)

private theorem transport {n : ℕ} (w : Fin n → Letter) :
    Integrable (original (fun i => digit (w i))) volume ↔ Integrable (coord w) volume := by
  let E : (Fin n → Fin 4 → ℝ) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin 4)) :=
    MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.toLp 2 (Fin 4 → ℝ))
  have mp : MeasurePreserving E volume volume := by
    rw [volume_pi,volume_pi]
    exact measurePreserving_pi (f:=fun _ : Fin n => @WithLp.toLp 2 (Fin 4 → ℝ))
      _ _ (fun _ => PiLp.volume_preserving_toLp (Fin 4))
  let F := original (fun i => digit (w i)) ∘ E
  have same : coord w = (fun x => (Real.pi ^ (2*n))⁻¹ * F x) := by
    funext x
    change _ = _ * original _ (fun i => WithLp.toLp 2 (x i))
    simp only [coord,original,evalOne,quad,pairs]
  have nz : IsUnit ((Real.pi ^ (2*n))⁻¹) := isUnit_iff_ne_zero.mpr (by positivity)
  rw [same,integrable_const_mul_iff nz]
  exact (mp.integrable_comp_emb E.measurableEmbedding).symm

private theorem indexEq {m n : ℕ} (u : Fin m → Fin 3) (w : Fin n → Letter)
    (e : m = n) (h : ∀ i (hi : i < m) (hj : i < n), u ⟨i,hi⟩ = digit (w ⟨i,hj⟩)) :
    Integrable (original u) volume ↔ Integrable (coord w) volume := by
  subst m
  have hu : u = fun i => digit (w i) := funext fun i => h i.val i.isLt i.isLt
  rw [hu]
  exact transport w

private theorem seqEq (w : List Letter) :
    Integrable (seqPeriodIntegrand (w.map digit)) volume ↔ sequentialPeriodWellDefined w := by
  change Integrable (original (w.map digit).get) volume ↔ Integrable (coord w.get) volume
  refine indexEq _ _ (List.length_map digit) ?_
  intro i hi hj
  simp only [List.get_eq_getElem,List.getElem_map]

private theorem endTwo (o : Option Letter) :
    o.map digit = some 2 ↔ o = some .two := by
  cases o with
  | none => simp
  | some a => cases a <;> norm_num [digit]

private theorem test (w : List Letter) :
    (Integrable (seqPeriodIntegrand (w.map digit)) volume ↔
      (w.map digit).head? = some 2 ∧ (w.map digit).getLast? = some 2) ↔
    (sequentialPeriodWellDefined w ↔ w.head? = some .two ∧ w.getLast? = some .two) := by
  rw [seqEq,List.head?_map,List.getLast?_map,endTwo,endTwo]

theorem solution : Audit.A3410.claim_8 ↔ Audit.A3410s8.claim_1 := by
  constructor
  · intro h w hw
    exact (test w).mp (h (w.map digit) (by simpa using hw))
  · intro h u hu
    have back : (u.map symbol).map digit = u := by
      have ident : digit ∘ symbol = id := by
        funext i
        fin_cases i <;> norm_num [symbol,digit]
      rw [List.map_map,ident,List.map_id]
    have good := (test (u.map symbol)).mpr (h (u.map symbol) (by simpa using hu))
    rw [back] at good
    exact good

end Sub.S3410s8
