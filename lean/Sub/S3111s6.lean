import Mathlib
import Audit.A3111
import Audit.A3111s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s6

open Finset Audit.A3111 Audit.A3111s6

private noncomputable def realN {n m : ℕ} (E : Fin m → Fin n × Fin n) : GM n m :=
  (incMat n m E).map (Int.castRingHom ℝ)

private theorem inc {n m : ℕ} (E : Fin m → Fin n × Fin n) (v : Fin n) (i : Fin m) :
    realN E v i = if v = (E i).1 ∨ v = (E i).2 then 1 else 0 := by
  simp [realN,incMat,isIncident,eq_comm]

private theorem pair {n m : ℕ} {E : Fin m → Fin n × Fin n} (h : IsSimpleEdgeFamily n m E)
    {u v : Fin n} (ne : u ≠ v) {i j : Fin m}
    (ui : isIncident E u i) (vi : isIncident E v i)
    (uj : isIncident E u j) (vj : isIncident E v j) : i = j := by
  apply h.1
  have a := h.2 i
  have b := h.2 j
  unfold isIncident at *
  apply Prod.ext <;> rcases ui with e|e <;> rcases vi with f|f <;>
    rcases uj with g|g <;> rcases vj with t|t <;> omega

private theorem simple {n m : ℕ} {E : Fin m → Fin n × Fin n} (h : IsSimpleEdgeFamily n m E) :
    SimpleN (realN E) := by
  refine ⟨fun j => ⟨_,_,(h.2 j).ne,fun i => inc E i j⟩,?_⟩
  intro i j e
  have lift (x : Fin n) (hx : isIncident E x i) : isIncident E x j := by
    have z := congrFun e x
    by_contra q
    simp [Matrix.col_apply,realN,incMat,hx,q] at z
  exact pair h (h.2 i).ne (Or.inl rfl) (Or.inr rfl)
    (lift _ (Or.inl rfl)) (lift _ (Or.inr rfl))

private theorem present {n m : ℕ} (N : GM n m) (h : SimpleN N) :
    ∃ E, IsSimpleEdgeFamily n m E ∧ N = realN E := by
  have ex (j : Fin m) : ∃ a b : Fin n, a < b ∧ ∀ i, N i j = if i = a ∨ i = b then 1 else 0 := by
    obtain ⟨a,b,ne,he⟩ := h.1 j
    rcases lt_or_gt_of_ne ne with hab|hba
    · exact ⟨a,b,hab,he⟩
    · exact ⟨b,a,hba,fun i => by simp only [he, or_comm]⟩
  choose a b hab e using ex
  let E (j) := (a j,b j)
  have he : N = realN E := by
    ext i j
    rw [inc]
    exact e j i
  refine ⟨E,⟨?_,hab⟩,he⟩
  intro i j hij
  apply h.2
  funext x
  rw [Matrix.col_apply,Matrix.col_apply,he,inc,inc,hij]

private theorem signless {n m : ℕ} {E : Fin m → Fin n × Fin n} (h : IsSimpleEdgeFamily n m E) :
    qN (realN E) = (signlessQ n m E).map (Int.castRingHom ℝ) := by
  classical
  have z (x i) : realN E x i = if isIncident E x i then (1 : ℝ) else 0 := by
    simp [realN,incMat]
  ext u v
  simp only [qN,adjN,degN,Matrix.add_apply,Matrix.diagonal_apply,Matrix.of_apply,signlessQ,
    Matrix.map_apply,degMat,adjMat,degVal,map_add,map_sum,apply_ite (Int.castRingHom ℝ),map_one,map_zero,z]
  congr 1
  by_cases ne : u = v
  · simp [ne,isAdj]
  rw [ite_eq_right ne]
  by_cases hq : isAdj E u v
  · rw [ite_eq_left hq]
    obtain ⟨_,j,uj,vj⟩ := hq
    rw [sum_eq_single j]
    · simp [uj,vj]
    · intro i _ hij
      by_cases ui : isIncident E u i
      · have vi : ¬ isIncident E v i := fun vi => hij (pair h ne ui vi uj vj)
        simp [vi]
      · simp [ui]
    · simp
  · rw [ite_eq_right hq]
    apply sum_eq_zero
    intro i _
    by_cases ui : isIncident E u i
    · have vi : ¬ isIncident E v i := fun vi => hq ⟨ne,i,ui,vi⟩
      simp [vi]
    · simp [ui]

private theorem detSq {X : Type} [Fintype X] [DecidableEq X] {n m : ℕ}
    (e : Fin n ≃ X) (M : Matrix X (Fin m) ℤ) (S : Picks m n) :
    (pickN ((M.submatrix e id).map (Int.castRingHom ℝ)) S).det ^ 2 =
      (Int.castRingHom ℝ) ((selectedDet M S.val) ^ 2) := by
  have hc : Fintype.card {j : Fin m // j ∈ S.val} = Fintype.card X := by
    rw [Fintype.card_coe,S.property, ← Fintype.card_congr e, Fintype.card_fin]
  let u := (equivByCard hc).symm
  let v := (S.val.orderIsoOfFin S.property).toEquiv
  let σ : Equiv.Perm (Fin n) := v.trans (e.trans u).symm
  let D : Matrix X X ℤ := fun x y => M x (u y).val
  have perm :
      pickN ((M.submatrix e id).map (Int.castRingHom ℝ)) S =
      ((D.submatrix e e).submatrix id σ).map (Int.castRingHom ℝ) := by
    ext i j
    have eq : u (e (σ j)) = v j := (e.trans u).apply_symm_apply (v j)
    change (Int.castRingHom ℝ) (M (e i) (v j).val) =
      (Int.castRingHom ℝ) (M (e i) (u (e (σ j))).val)
    rw [eq]
  rw [perm]
  have cast (B : Matrix (Fin n) (Fin n) ℤ) :
      (B.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) B.det :=
    ((Int.castRingHom ℝ).map_det B).symm
  rw [cast,← map_pow, Matrix.det_permute', Matrix.det_submatrix_equiv_self, mul_pow]
  have sgn : ((↑(Equiv.Perm.sign σ)) : ℤ)^2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [Int.cast_id,sgn,one_mul]
  unfold selectedDet
  rw [dite_eq_left hc]

private theorem allSq {X : Type} [Fintype X] [DecidableEq X] {n m : ℕ}
    (e : Fin n ≃ X) (M : Matrix X (Fin m) ℤ) :
    (∑ S : Picks m n, (pickN ((M.submatrix e id).map (Int.castRingHom ℝ)) S).det ^ 2) =
      (Int.castRingHom ℝ) (∑ S : Finset (Fin m), if S.card = n then (selectedDet M S) ^ 2 else 0) := by
  rw [← sum_filter]
  rw [sum_subtype _ (show ∀ x : Finset (Fin m),
      x ∈ univ.filter (fun z => z.card = n) ↔ x.card = n from fun x => by simp),map_sum]
  exact sum_congr rfl fun S _ => detSq e M S

private theorem same {X : Type} {n : ℕ} (e : Fin n ≃ X) (A B : Matrix X X ℤ) :
    (A.submatrix e e).map (Int.castRingHom ℝ) = (B.submatrix e e).map (Int.castRingHom ℝ) ↔
      A = B := by
  constructor
  · intro h
    ext i j
    obtain ⟨u,rfl⟩ := e.surjective i
    obtain ⟨v,rfl⟩ := e.surjective j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun h u) v)
  · intro h
    rw [h]

private theorem product {X : Type} {n m : ℕ} (e : Fin n ≃ X) (M : Matrix X (Fin m) ℤ) :
    ((M*M.transpose).submatrix e e).map (Int.castRingHom ℝ) =
    ((M.submatrix e id).map (Int.castRingHom ℝ)) * ((M.submatrix e id).map (Int.castRingHom ℝ)).transpose := by
  have h : (M*M.transpose).submatrix e e = (M.submatrix e id)*(M.submatrix e id).transpose := rfl
  rw [h,Matrix.map_mul]
  rfl

private theorem one {n m : ℕ} (i : Fin (n+1))
    (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (N : Matrix (Fin (n+1)) (Fin m) ℤ) :
    (let R := minorN (Q.map (Int.castRingHom ℝ)) i
     let A := dropN (N.map (Int.castRingHom ℝ)) i
     R = A * A.transpose ∧ R.det = (A * A.transpose).det ∧
       R.det = ∑ S : Picks m n, (pickN A S).det ^ 2) ↔
    (let R := rowColDelete Q i
     let B := rowDelete N i
     R = B * B.transpose ∧ R.det = (B * B.transpose).det ∧
       (B * B.transpose).det = ∑ S : Finset (Fin m), if S.card = n then (selectedDet B S)^2 else 0) := by
  let e := finSuccAboveEquiv i
  let R := rowColDelete Q i
  let B := rowDelete N i
  let C := Int.castRingHom ℝ
  let T := B * B.transpose
  have det (D : Matrix {u // u ≠ i} {u // u ≠ i} ℤ) :
      ((D.submatrix e e).map C).det = C D.det := by
    rw [← Matrix.det_submatrix_equiv_self e D]
    exact (C.map_det _).symm
  change ((R.submatrix e e).map C =
      ((B.submatrix e id).map C) * ((B.submatrix e id).map C).transpose ∧
    ((R.submatrix e e).map C).det =
      (((B.submatrix e id).map C) * ((B.submatrix e id).map C).transpose).det ∧
    ((R.submatrix e e).map C).det =
      ∑ S : Picks m n, (pickN ((B.submatrix e id).map C) S).det ^ 2) ↔ _
  rw [← product e B,same,det,det,allSq]
  have inj : Function.Injective C := Int.cast_injective
  rw [inj.eq_iff,inj.eq_iff]
  change (R = T ∧ R.det = T.det ∧ R.det = _) ↔ (R = T ∧ R.det = T.det ∧ T.det = _)
  exact ⟨fun ⟨u,v,w⟩ => ⟨u,v,v.symm.trans w⟩,fun ⟨u,v,w⟩ => ⟨u,v,v.trans w⟩⟩

private theorem transfer {n m : ℕ} {E : Fin m → Fin (n+1) × Fin (n+1)}
    (he : IsSimpleEdgeFamily (n+1) m E) :
    (let N := realN E
     qN N = N * N.transpose ∧ ∀ i, minorN (qN N) i = dropN N i * (dropN N i).transpose ∧
       (minorN (qN N) i).det = (dropN N i * (dropN N i).transpose).det ∧
       (minorN (qN N) i).det = ∑ S : Picks m n, (pickN (dropN N i) S).det ^ 2) ↔
    (let N := incMat (n+1) m E
     let Q := signlessQ (n+1) m E
     (Q = N * N.transpose) ∧ (∀ i, rowColDelete Q i = rowDelete N i * (rowDelete N i).transpose) ∧
     (∀ i, (rowColDelete Q i).det = (rowDelete N i * (rowDelete N i).transpose).det ∧
       (rowDelete N i * (rowDelete N i).transpose).det =
        ∑ S : Finset (Fin m), if S.card = n then (selectedDet (rowDelete N i) S)^2 else 0)) := by
  dsimp only
  rw [signless he]
  let N := incMat (n+1) m E
  let Q := signlessQ (n+1) m E
  have eq : Q.map (Int.castRingHom ℝ) = realN E * (realN E).transpose ↔ Q = N * N.transpose := by
    have h := same (Equiv.refl (Fin (n+1))) Q (N * N.transpose)
    rw [product] at h
    exact h
  rw [eq]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨u,fun i => ((one i Q N).mp (v i)).1,fun i => ((one i Q N).mp (v i)).2⟩
  · rintro ⟨u,v,w⟩
    exact ⟨u,fun i => (one i Q N).mpr ⟨v i,w i⟩⟩

theorem solution : Audit.A3111.claim_6 ↔ Audit.A3111s6.claim_1 := by
  constructor
  · intro h n m hn hm E he
    cases n with
    | zero => omega
    | succ n =>
      exact (transfer he).mp (h n m (by omega) (by omega) _ (simple he))
  · intro h n m hn hm N hN
    obtain ⟨E,he,rfl⟩ := present N hN
    exact (transfer he).mpr (h (n+1) m (by omega) (by omega) E he)

end Sub.S3111s6
