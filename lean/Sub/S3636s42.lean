import Mathlib
import Audit.A3636
import Audit.A3636s42

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s42

open Audit.A3636 Audit.A3636s42 Finset

private def unitZ (a : ℤ) := a = 1 ∨ a = -1

private theorem zmul {a b : ℤ} (ha : unitZ a) (hb : unitZ b) : unitZ (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [unitZ]

private theorem signCast {a : ℤ} (ha : unitZ a) : sgSign (a : ℝ) := by
  rcases ha with rfl|rfl <;> norm_num [sgSign]

private theorem getInt {x : ℝ} (hx : sgSign x) : ∃ a, unitZ a ∧ x = (a : ℝ) := by
  rcases hx with rfl|rfl
  · exact ⟨1,Or.inl rfl,by simp⟩
  · exact ⟨-1,Or.inr rfl,by simp⟩

private theorem absOne {a : ℤ} (ha : unitZ a) : |(a : ℝ)| = 1 := by
  rcases ha with rfl|rfl <;> norm_num

private noncomputable def pair (p : ℤ) : SgM (Fin 2) :=
  Matrix.of fun i j => if i = j then 0 else -(p : ℝ)

private noncomputable def column (a b : ℤ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ => if i = 0 then (a : ℝ) else (b : ℝ)

private theorem columnOK {a b p : ℤ} (ha : unitZ a) (hb : unitZ b) (hp : a*b=p) :
    sgInc (pair p) (column a b) := by
  subst p
  have hp := zmul ha hb
  have n : sgSign (-(↑(a*b : ℤ) : ℝ)) := by
    rcases signCast hp with he|he <;> norm_num [sgSign,he]
  refine ⟨⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩,fun i e => ?_,fun e => ?_,fun i j h => ?_⟩
  · simp [pair]
  · simp [pair,eq_comm]
  · simp only [pair,Matrix.of_apply]
    split
    · exact Or.inl rfl
    · exact Or.inr n
  · simp only [column,Matrix.of_apply]
    exact Or.inr (by split <;> first | exact signCast ha | exact signCast hb)
  · simp [Fin.sum_univ_two,column,absOne ha,absOne hb]
    norm_num
  · fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      constructor
      · norm_num [column,pair,absOne ha,absOne hb,abs_mul]
      · intro e _ _
        norm_num [column,pair,mul_comm]

private theorem columnSigns (h : Audit.A3636.claim_42)
    {a b c d : ℤ} (ha : unitZ a) (hb : unitZ b) (hc : unitZ c) (hd : unitZ d)
    (he : a*b=c*d) : ∃ z : ℤ, unitZ z ∧ c=z*a ∧ d=z*b := by
  have nz {x y : ℤ} (hx : unitZ x) (hy : unitZ y) (i : Fin 2) (e : Fin 1) :
      column x y i e ≠ 0 := by
    have ax : |column x y i e| = 1 := by
      simp only [column,Matrix.of_apply]
      split <;> first | exact absOne hx | exact absOne hy
    exact fun eq => by simp [eq] at ax
  obtain ⟨f,hf,hw⟩ := h _ _ (pair (a*b)) (column a b) (column c d)
    (columnOK ha hb rfl) (columnOK hc hd he.symm)
    (fun i e => iff_of_false (nz ha hb i e) (nz hc hd i e))
  obtain ⟨z,hz,ez⟩ := getInt (hf 0)
  have hl := hw 0 0
  have hr := hw 1 0
  simp [column,ez] at hl hr
  exact ⟨z,hz,by exact_mod_cast hl,by exact_mod_cast hr⟩

private theorem toInt (h : Audit.A3636.claim_42) : Audit.A3636s42.claim_1 := by
  intro n m G H K ha hb
  have existsZ (e : Fin m) : ∃ z : ℤ, unitZ z ∧ ∀ i, K i e = z * H i e := by
    have hh := columnSigns h
      (ha.2.1 (G.left e) e (Or.inl rfl)) (ha.2.1 (G.right e) e (Or.inr rfl))
      (hb.2.1 (G.left e) e (Or.inl rfl)) (hb.2.1 (G.right e) e (Or.inr rfl))
      ((ha.2.2 e).trans (hb.2.2 e).symm)
    obtain ⟨z,hz,hl,hr⟩ := hh
    refine ⟨z,hz,fun i => ?_⟩
    by_cases adj : i = G.left e ∨ i = G.right e
    · rcases adj with rfl|rfl
      · exact hl
      · exact hr
    · have hu := not_ne_iff.mp (mt (ha.1 i e).mp adj)
      have hv := not_ne_iff.mp (mt (hb.1 i e).mp adj)
      simp [hu,hv]
  choose f hf he using existsZ
  exact ⟨f,hf,fun i e => he e i⟩

private def edge (a b : ℤ) (ha : unitZ a) (hb : unitZ b) : SignedGraph (Fin 2) (Fin 1) where
  left := fun _ => 0
  right := fun _ => 1
  left_ne_right := by intro;decide
  simple := fun e f _ => Subsingleton.elim e f
  sign := fun _ => -(a*b)
  sign_mem := by
    intro _
    rcases zmul ha hb with h|h <;> simp [h]

private def colZ (a b : ℤ) : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of fun i _ => if i=0 then a else b

private theorem matZ {a b c d : ℤ} (ha : unitZ a) (hb : unitZ b) (hc : unitZ c) (hd : unitZ d)
    (he : a*b=c*d) : IsIncidenceMatrix (edge a b ha hb) (colZ c d) := by
  have c0 : c ≠ 0 := by rcases hc with hc|hc <;> simp [hc]
  have d0 : d ≠ 0 := by rcases hd with hd|hd <;> simp [hd]
  refine ⟨fun i e => ?_,fun i e _ => ?_,fun e => ?_⟩
  · fin_cases i <;> simp [edge,colZ,c0,d0]
  · fin_cases i
    · exact hc
    · exact hd
  · simp [edge,colZ,he]

private theorem realSigns (h : Audit.A3636s42.claim_1)
    {a b c d : ℝ} (ha : sgSign a) (hb : sgSign b) (hc : sgSign c) (hd : sgSign d)
    (he : a*b=c*d) : ∃ z : ℝ, sgSign z ∧ c=z*a ∧ d=z*b := by
  obtain ⟨u,hu,rfl⟩ := getInt ha
  obtain ⟨v,hv,rfl⟩ := getInt hb
  obtain ⟨w,hw,rfl⟩ := getInt hc
  obtain ⟨q,hq,rfl⟩ := getInt hd
  have hp : u*v = w*q := by exact_mod_cast he
  obtain ⟨f,hf,hg⟩ := h 2 1 (edge u v hu hv) (colZ u v) (colZ w q)
    (matZ hu hv hu hv rfl) (matZ hu hv hw hq hp)
  have hl : w = f 0 * u := hg 0 0
  have hr : q = f 0 * v := hg 1 0
  exact ⟨↑(f 0),signCast (hf 0),by exact_mod_cast hl,by exact_mod_cast hr⟩

private theorem divSign {a b : ℝ} (ha : sgSign a) (hb : sgSign b) : sgSign (a / b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [sgSign]

theorem solution : Audit.A3636.claim_42 ↔ Audit.A3636s42.claim_1 := by
  refine ⟨toInt,?_⟩
  intro h V E _ _ A H K ha hb eq
  have ex (e : E) : ∃ i, H i e ≠ 0 := by
    by_contra! hz
    have hh := ha.2.2.1 e
    simp [hz] at hh
  choose i hi using ex
  have hk (e : E) := mt (eq (i e) e).mpr (hi e)
  have a (e : E) := (ha.2.1 (i e) e).resolve_left (hi e)
  have b (e : E) := (hb.2.1 (i e) e).resolve_left (hk e)
  refine ⟨fun e => K (i e) e / H (i e) e, fun e => divSign (b e) (a e),?_⟩
  intro j e
  by_cases hj : H j e = 0
  · simp [hj, (eq j e).mp hj]
  by_cases he : i e = j
  · subst j
    exact (div_mul_cancel₀ _ (hi e)).symm
  have hj' := mt (eq j e).mpr hj
  have hp := ((ha.2.2.2 _ _ he).2 e (hi e) hj).trans ((hb.2.2.2 _ _ he).2 e (hk e) hj').symm
  obtain ⟨z,_,hz,hw⟩ := realSigns h (a e) ((ha.2.1 j e).resolve_left hj)
    (b e) ((hb.2.1 j e).resolve_left hj') hp
  change K j e = K (i e) e / H (i e) e * H j e
  rw [(div_eq_iff (hi e)).mpr hz, hw]

end Sub.S3636s42
