import Mathlib
import Audit.A3636
import Audit.A3636s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s15

open Audit.A3636 Audit.A3636s15 Finset Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private theorem expansion11 (P : ∀ i, Matrix (X i) (X i) ℝ) (G : ∀ i, rdGraph (P i))
    (B : Finset (I → Bool)) : rdNE P B = ∑ b ∈ B, rdTM P b := by
  ext u v
  have hz : ∀ b : I → Bool, b ≠ rdDiff u v → rdTM P b u v = 0 := by
    intro b hb
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    unfold rdTM rdTensor
    rw [Matrix.of_apply]
    apply Finset.prod_eq_zero (mem_univ i)
    by_cases e : u i = v i
    · have h : b i = true := by simpa [rdDiff,e] using hi
      simp [h,e,(G i).diag]
    · have h : b i = false := by simpa [rdDiff,e] using hi
      simp [h,Matrix.one_apply,e]
  rw [rdNE,Matrix.of_apply,Matrix.sum_apply]
  by_cases h : rdDiff u v ∈ B
  · rw [if_pos h,Finset.sum_eq_single_of_mem _ h (fun b _ => hz b)]
    unfold rdTM rdTensor
    rw [Matrix.of_apply]
    apply prod_congr rfl
    intro i _
    by_cases e : u i = v i <;> simp [rdDiff,e,Matrix.one_apply]
  · rw [if_neg h]
    exact (sum_eq_zero fun b hb => hz b (fun e => h (e ▸ hb))).symm

private theorem absGraph52 {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (g : rdGraph A) : rdGraph (rdAbs A) := by
  refine ⟨fun x => ?_,fun x y => ?_,fun x y h => ?_⟩
  · simp [rdAbs,g.diag]
  · exact congrArg abs (g.sym x y)
  · have ne : A x y ≠ 0 := by simpa [rdAbs] using h
    left
    rcases g.sign x y ne with e|e <;> simp [rdAbs,e]


variable {d : ℕ}

private theorem basis52 (e : Fin d ≃ I) (B : Finset (I → Bool)) (hb : rdBasis B) :
    rdBasis (B.image (fun b => fun j => b (e j))) := by
  constructor
  · intro i
    obtain ⟨b,h,h'⟩ := hb.1 (e i)
    exact ⟨_,mem_image_of_mem _ h,h'⟩
  · intro c hc
    obtain ⟨b,h,rfl⟩ := mem_image.mp hc
    obtain ⟨i,hi⟩ := hb.2 b h
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,hi⟩

private theorem abs55 (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)) :
    rdNE (fun i => rdAbs (P i)) B = rdAbs (rdNE P B) := by
  ext u v
  simp only [rdAbs,Matrix.of_apply,rdNE]
  split
  · rw [abs_prod]
    apply prod_congr rfl
    intro i _
    split <;> simp
  · simp

private theorem unitInj15 : Function.Injective (rdUnit (I := I)) := by
  intro i j h
  simpa [rdUnit] using (congrFun h i).symm

private theorem cartBasis15 : rdBasis (rdCart I) := by
  constructor
  · intro i
    exact ⟨_,mem_image_of_mem _ (mem_univ i),by simp [rdUnit]⟩
  · intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact ⟨i,by simp [rdUnit]⟩

private theorem cartSum15 (f : I → ℝ) :
    (∑ b ∈ rdCart I, ∏ i, if b i then f i else 1) = ∑ i, f i := by
  rw [rdCart,sum_image unitInj15.injOn]
  apply sum_congr rfl
  intro i _
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · simp [rdUnit]
  · intro j _ hj
    simp [rdUnit,hj]

private theorem finCart15 : cvetCartesianBasis d = rdCart (Fin d) := by
  ext b
  rw [cvetCartesianBasis,rdCart,mem_filter,sum_boole]
  simp only [mem_univ,true_and,Nat.cast_id,card_eq_one,mem_image]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    funext j
    have h : b j = true ↔ j = i := by
      simpa using (show j ∈ univ.filter (fun k => b k = true) ↔ j ∈ ({i} : Finset _) by rw [hi])
    simp [rdUnit,← h]
  · rintro ⟨i,rfl⟩
    exact ⟨i,by ext j; simp [rdUnit]⟩

private theorem reD15 {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : W ≃ V) (M : Matrix V V ℝ) (N : Matrix W W ℝ) (h : ∀ i j, |M (e i) (e j)| = N i j) :
    (∀ i j, rdD M (e i) (e j) = cvetDegreeMatrix N i j) ∧ rdAvg M = cvetAverageDegree N := by
  have deg : ∀ i, rdDeg M (e i) = ∑ j, N i j := by
    intro i
    unfold rdDeg
    rw [← e.sum_comp]
    exact sum_congr rfl fun j _ => h i j
  constructor
  · intro i j
    simp only [rdD,cvetDegreeMatrix,diagonal_apply,Equiv.apply_eq_iff_eq,deg]
  · unfold rdAvg cvetAverageDegree
    rw [← Fintype.card_congr e,← e.sum_comp]
    simp only [deg]
private theorem tm10 {W : Type} [DecidableEq W] (M : Matrix W W ℝ)
    (b : Bool) (x y : W) :
    (if b then M else 1) x y = if b then M x y else (if x = y then 1 else 0) := by
  cases b <;> simp [Matrix.one_apply]


variable {n : Fin d → ℕ}

private theorem reSum15 (P : ∀ i, Matrix (X i) (X i) ℝ) (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (e : Fin d ≃ I) (l : ∀ j, Fin (n j) ≃ X (e j))
    (h : ∀ j x y, P (e j) (l j x) (l j y) = A j x y)
    (B : Finset (I → Bool)) (x y : ∀ j, Fin (n j)) :
    (∑ b ∈ B, rdTM P b) (Equiv.piCongr e l x) (Equiv.piCongr e l y) =
      (∑ b ∈ B.image (fun b j => b (e j)),
        cvetKronFamily (fun i => cvetMatPow01 (b i) (A i))) x y := by
  have inj : Set.InjOn (fun b : I → Bool => fun j => b (e j)) ↑B := by
    intro b _ c _ hc
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hc j
  rw [sum_image inj,Matrix.sum_apply,Matrix.sum_apply]
  apply sum_congr rfl
  intro b _
  unfold rdTM rdTensor cvetKronFamily cvetMatPow01
  simp only [Matrix.of_apply,diagonal_one]
  rw [← e.prod_comp]
  apply prod_congr rfl
  intro i _
  refine (tm10 (P (e i)) (b (e i)) _ _).trans ?_
  refine Eq.trans ?_ (tm10 (A i) (b (e i)) (x i) (y i)).symm
  simp only [Equiv.piCongr_apply_apply,h,Equiv.apply_eq_iff_eq]

private theorem reTop15 (f : I → ℝ) (F : Fin d → ℝ) (e : Fin d ≃ I)
    (h : ∀ i, f (e i) = F i) (B : Finset (I → Bool)) :
    (∑ b ∈ B, ∏ i, if b i then f i else 1) =
      ∑ b ∈ B.image (fun b j => b (e j)), ∏ i, if b i then F i else 1 := by
  have inj : Set.InjOn (fun b : I → Bool => fun j => b (e j)) ↑B := by
    intro b _ c _ hc
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hc j
  rw [sum_image inj]
  apply sum_congr rfl
  intro b _
  rw [← e.prod_comp]
  simp only [h]

private def main15 (P : ∀ i, Matrix (X i) (X i) ℝ) (B : Finset (I → Bool)) : Prop :=
  rdD (rdNE P B) = ∑ b ∈ B, rdTM (fun i => rdD (P i)) b ∧
  rdAvg (rdNE P B) = ∑ b ∈ B, ∏ i, if b i then rdAvg (P i) else 1

private def second15 (G : ∀ j, Fin (n j) → Fin (n j) → Bool) (C : Finset (Fin d → Bool)) : Prop :=
  cvetDegreeMatrix (cvetNepsAdjMatrix G C) =
    ∑ b ∈ C, cvetKronFamily (fun i => cvetMatPow01 (b i) (cvetDegreeMatrix (cvetAdjMatrix (G i)))) ∧
  cvetAverageDegree (cvetNepsAdjMatrix G C) =
    ∑ b ∈ C, ∏ i, if b i then cvetAverageDegree (cvetAdjMatrix (G i)) else 1

private theorem corr15 {V W : Type} (e : W ≃ V) (M N : Matrix V V ℝ) (R S : Matrix W W ℝ)
    (h : ∀ i j, M (e i) (e j) = R i j) (k : ∀ i j, N (e i) (e j) = S i j) :
    M = N ↔ R = S := by
  constructor
  · intro he
    ext i j
    rw [← h,← k,he]
  · intro he
    ext x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    rw [h,k,he]

private theorem bridge15 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (G : ∀ j, Fin (n j) → Fin (n j) → Bool) (e : Fin d ≃ I) (l : ∀ j, Fin (n j) ≃ X (e j))
    (h : ∀ j x y, |P (e j) (l j x) (l j y)| = cvetAdjMatrix (G j) x y)
    (B : Finset (I → Bool)) :
    main15 P B ↔ second15 G (B.image (fun b j => b (e j))) := by
  let C := B.image (fun b j => b (e j))
  let E := Equiv.piCongr e l
  have he : ∀ i j, |rdNE P B (E i) (E j)| = cvetNepsAdjMatrix G C i j := by
    intro i j
    change rdAbs (rdNE P B) (E i) (E j) = _
    rw [← abs55,expansion11 _ (fun k => absGraph52 _ (g k))]
    exact reSum15 (fun i => rdAbs (P i)) (fun j => cvetAdjMatrix (G j)) e l h B i j
  have hm := reD15 E (rdNE P B) (cvetNepsAdjMatrix G C) he
  have hi := fun j => reD15 (l j) (P (e j)) (cvetAdjMatrix (G j)) (h j)
  have hd := reSum15 (fun i => rdD (P i)) (fun j => cvetDegreeMatrix (cvetAdjMatrix (G j))) e l
    (fun j => (hi j).1) B
  have ha := reTop15 (fun i => rdAvg (P i)) (fun j => cvetAverageDegree (cvetAdjMatrix (G j))) e
    (fun j => (hi j).2) B
  unfold main15 second15
  exact and_congr (corr15 E _ _ _ _ hm.1 hd) (by rw [hm.2,ha])

private theorem sumFin15 (G : ∀ i, Fin (n i) → Fin (n i) → Bool) :
    (∑ b ∈ rdCart (Fin d), cvetKronFamily (fun i =>
      cvetMatPow01 (b i) (cvetDegreeMatrix (cvetAdjMatrix (G i))))) = cvetCartesianDegreeMatrix G := by
  rw [rdCart,sum_image unitInj15.injOn]
  unfold cvetCartesianDegreeMatrix
  apply sum_congr rfl
  intro i _
  congr 1
  funext j
  by_cases e : j = i <;> simp [rdUnit,cvetMatPow01,e]

private theorem forward15 (H : Audit.A3636.claim_15) : Audit.A3636s15.claim_1 := by
  intro d hd n hn G hg B h1 h2
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : ∀ i, Nonempty (Fin (n i)) := fun i => ⟨⟨0,hn i⟩⟩
  let P := fun i => cvetAdjMatrix (G i)
  have g : ∀ i, rdGraph (P i) := by
    intro i
    refine ⟨fun x => ?_,fun x y => ?_,fun x y h => ?_⟩
    · simp [P,cvetAdjMatrix,(hg i).1]
    · simp only [P,cvetAdjMatrix,Matrix.of_apply,(hg i).2 x y]
    · by_cases e : G i x y = true
      · exact Or.inl (if_pos e)
      · exact (h (if_neg e)).elim
  have he : ∀ j x y, |P j x y| = cvetAdjMatrix (G j) x y := by
    intro j x y
    unfold P cvetAdjMatrix
    rw [Matrix.of_apply]
    split <;> simp
  have r : ∀ C, rdBasis C → second15 G C := by
    intro C h
    obtain ⟨ha,hb,_⟩ := H (Fin d) (fun j => Fin (n j)) P C g h
    have t := (bridge15 P g G (Equiv.refl _) (fun j => Equiv.refl _) he C).mp ⟨ha,hb⟩
    simpa only [Equiv.refl_apply,image_id'] using t
  have h := r B ⟨h2,h1⟩
  have p := r _ cartBasis15
  unfold second15 at p
  rw [sumFin15,cartSum15] at p
  rw [finCart15]
  exact ⟨h.1,h.2,p⟩

private theorem back15 (H : Audit.A3636s15.claim_1) : Audit.A3636.claim_15 := by
  intro I _ _ _ X _ _ _ P B g hb
  classical
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let n : Fin d → ℕ := fun j => Fintype.card (X (e j))
  let l : ∀ j, Fin (n j) ≃ X (e j) := fun j => (Fintype.equivFin (X (e j))).symm
  let G := fun j (x y : Fin (n j)) => decide (P (e j) (l j x) (l j y) ≠ 0)
  have hg : ∀ j, cvetSimpleAdj (G j) := by
    intro j
    constructor
    · intro x
      simp [G,(g _).diag]
    · intro x y
      simp only [G,(g (e j)).sym (l j x) (l j y)]
  have he : ∀ j x y, |P (e j) (l j x) (l j y)| = cvetAdjMatrix (G j) x y := by
    intro j x y
    by_cases h : P (e j) (l j x) (l j y) = 0
    · simp [cvetAdjMatrix,G,h]
    · rcases (g (e j)).sign _ _ h with hp|hp <;> simp [cvetAdjMatrix,G,hp]
  have r : ∀ C, rdBasis C → main15 P C := by
    intro C hc
    have t := basis52 e C hc
    obtain ⟨ha,hb',_⟩ := H d Fintype.card_pos n (fun j => Fintype.card_pos) G hg _ t.2 t.1
    exact (bridge15 P g G e l he C).mpr ⟨ha,hb'⟩
  have h := r B hb
  have p := r _ cartBasis15
  obtain ⟨t,w⟩ := p
  rw [cartSum15] at w
  rw [rdCart,sum_image unitInj15.injOn] at t
  exact ⟨h.1,h.2,t,w⟩

theorem solution : Audit.A3636.claim_15 ↔ Audit.A3636s15.claim_1 := by
  exact ⟨forward15,back15⟩

end Sub.S3636s15
