import Mathlib
import Audit.A3636
import Audit.A3636s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s11

open Audit.A3636 Audit.A3636s11 Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem char_iff (A B : Matrix V V ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    rdSimilar A B ↔ A.charpoly = B.charpoly := by
  constructor
  · rintro ⟨U,W,_,h,rfl⟩
    rw [charpoly_mul_comm _ W,← Matrix.mul_assoc,h,Matrix.one_mul]
  · intro h
    have he := (hA.eigenvalues_eq_eigenvalues_iff hB).mpr h
    let U : Matrix V V ℝ := hA.eigenvectorUnitary
    let W : Matrix V V ℝ := hB.eigenvectorUnitary
    have u₁ : star U * U = 1 := hA.eigenvectorUnitary.property.1
    have u₂ : U * star U = 1 := hA.eigenvectorUnitary.property.2
    have w₁ : star W * W = 1 := hB.eigenvectorUnitary.property.1
    have w₂ : W * star W = 1 := hB.eigenvectorUnitary.property.2
    let D := diagonal ((RCLike.ofReal ∘ hA.eigenvalues) : V → ℝ)
    have e₁ : A = U * D * star U := hA.spectral_theorem
    have e₂ : B = W * D * star W := by
      unfold D
      rw [he]
      exact hB.spectral_theorem
    refine ⟨W * star U,U * star W,?_,?_,?_⟩
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc W,u₁,Matrix.mul_one,w₂]
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc U,w₁,Matrix.mul_one,u₂]
    · calc
        _ = W * (star U * U) * D * (star U * U) * star W := by rw [e₁];simp only [Matrix.mul_assoc]
        _ = B := by rw [u₁,Matrix.mul_one,Matrix.mul_one,e₂]

private theorem spec11 (A : Matrix V V ℝ) (f : V → ℝ) (sym : ∀ i j, A i j = A j i) :
    rdSpec A f ↔ HasEigenvalues A f := by
  have ha : A.IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact sym j i
  have hd : (diagonal f).IsHermitian := isHermitian_diagonal_iff.mpr fun _ => by rfl
  rw [rdSpec,char_iff _ _ ha hd,charpoly_diagonal]
  rename_i d
  unfold HasEigenvalues
  rw [Subsingleton.elim d (Classical.decEq V)]

private theorem transfer11 {T : Type} [Fintype T] (e : V ≃ T) (M : Matrix V V ℝ) (N : Matrix T T ℝ)
    (f : V → ℝ) (g : T → ℝ) (ma : ∀ i j, N (e i) (e j) = M i j) (fa : ∀ i, g (e i) = f i) :
    HasEigenvalues N g ↔ HasEigenvalues M f := by
  have eq : N = Matrix.reindex e e M := by
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp [ma]
  classical
  rename_i d _
  unfold HasEigenvalues
  rw [eq,charpoly_reindex,← e.prod_comp (fun j => Polynomial.X - Polynomial.C (g j))]
  simp only [fa]
  rw [Subsingleton.elim d (Classical.decEq V)]

private theorem mean11 {T : Type} [Fintype T] (e : V ≃ T)
    (f : V → ℝ) (g : T → ℝ) (fa : ∀ i, g (e i) = f i) : rdMean g = rdMean f := by
  unfold rdMean rdNorm
  rw [← Fintype.card_congr e,← e.sum_comp (fun i => |g i|)]
  simp only [fa]

private theorem graph11 {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    rdGraph P ↔ IsSignedAdjacency P := by
  constructor
  · intro h
    exact ⟨h.sym,h.diag,fun x y => by
      by_cases e : P x y = 0
      · exact Or.inl e
      · exact Or.inr (h.sign x y e)⟩
  · rintro ⟨s,d,g⟩
    exact ⟨d,s,fun x y h => (g x y).resolve_left h⟩

private theorem active11 {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (g : rdGraph P) :
    rdActive P ↔ HasEdge P := by
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i,j,fun e => h (e ▸ g.diag _),h⟩
  · rintro ⟨i,j,_,h⟩
    exact ⟨i,j,h⟩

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

private theorem cart11 (P : ∀ i, Matrix (X i) (X i) ℝ) (G : ∀ i, rdGraph (P i)) :
    rdNE P (rdCart I) = ∑ i, rdTM P (rdUnit i) := by
  rw [expansion11 P G,rdCart,Finset.sum_image]
  intro i _ j _ h
  simpa [rdUnit] using (congrFun h i).symm

private theorem sym11 (P : ∀ i, Matrix (X i) (X i) ℝ) (G : ∀ i, rdGraph (P i))
    (B : Finset (I → Bool)) (u v : ∀ i, X i) : rdNE P B u v = rdNE P B v u := by
  rw [expansion11 P G,Matrix.sum_apply,Matrix.sum_apply]
  apply sum_congr rfl
  intro b _
  unfold rdTM rdTensor
  rw [Matrix.of_apply,Matrix.of_apply]
  apply prod_congr rfl
  intro i _
  by_cases h : b i = true
  · simpa only [if_pos h] using (G i).sym (u i) (v i)
  · simp only [if_neg h,Matrix.one_apply]
    exact if_congr eq_comm rfl rfl

variable {d : ℕ} {n : Fin d → ℕ}

private theorem kron11 (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    cartesianAdj A = kronSum A := by
  ext x y
  apply sum_congr rfl
  intro i _
  rw [← mul_prod_erase _ _ (mem_univ i)]
  rw [if_pos rfl]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [if_neg (mem_erase.mp hj).1]
  rfl

private theorem finM11 (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (g : ∀ i, rdGraph (A i)) :
    rdNE A (rdCart (Fin d)) = cartesianAdj A := by
  rw [cart11 A g,kron11]
  ext x y
  rw [Matrix.sum_apply]
  apply sum_congr rfl
  intro i _
  unfold rdTM rdTensor
  rw [Matrix.of_apply]
  apply prod_congr rfl
  intro j _
  by_cases e : j = i
  · simp [rdUnit,e]
  · simp [rdUnit,e,Matrix.one_apply,idMatrix]

private theorem meanFin11 {n : ℕ} (f : Fin n → ℝ) : rdMean f = eigenEnergy f / (n : ℝ) := by
  simp only [rdMean,rdNorm,Fintype.card_fin,eigenEnergy]

private theorem meanAll11 (f : (∀ i, Fin (n i)) → ℝ) :
    rdMean f = eigenEnergy f / (productOrder n : ℝ) := by
  simp only [rdMean,rdNorm,Fintype.card_pi,Fintype.card_fin,eigenEnergy,productOrder]

private theorem forward11 (H : Audit.A3636.claim_11) : Audit.A3636s11.claim_1 := by
  intro d hd n hn A ha f hf
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : ∀ i, Nonempty (Fin (n i)) := fun i => ⟨⟨0,hn i⟩⟩
  have g := fun i => (graph11 _).mpr (ha i)
  have sp := fun i => (spec11 _ _ (g i).sym).mpr (hf i)
  obtain ⟨_,hs,_,hle,hlt⟩ := H (Fin d) (fun i => Fin (n i)) A f g sp
  refine ⟨kron11 A,?_,rfl,?_,?_⟩
  · rw [← finM11 _ g]
    exact (spec11 _ _ (sym11 _ g _)).mp hs
  · change rdMean (eigenSumFamily f) ≤ ∑ i, rdMean (f i) at hle
    simpa only [meanAll11,meanFin11] using hle
  · rintro ⟨hd',i,j,hij,hi,hj⟩
    have ht : rdMean (eigenSumFamily f) < ∑ i, rdMean (f i) :=
      hlt (by simpa using hd') ⟨i,j,hij,(active11 _ (g i)).mpr hi,(active11 _ (g j)).mpr hj⟩
    simpa only [meanAll11,meanFin11] using ht

private theorem finResult11 (H : Audit.A3636s11.claim_1) (hd : 0 < d) (hn : ∀ i, 0 < n i)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (f : ∀ i, Fin (n i) → ℝ)
    (g : ∀ i, rdGraph (A i)) (h : ∀ i, HasEigenvalues (A i) (f i)) :
    HasEigenvalues (rdNE A (rdCart (Fin d))) (eigenSumFamily f) ∧
    rdMean (eigenSumFamily f) ≤ ∑ i, rdMean (f i) ∧
    (2 ≤ d → (∃ i j, i ≠ j ∧ rdActive (A i) ∧ rdActive (A j)) →
      rdMean (eigenSumFamily f) < ∑ i, rdMean (f i)) := by
  obtain ⟨_,hs,_,hle,hlt⟩ := H d hd n hn A (fun i => (graph11 _).mp (g i)) f h
  rw [finM11 _ g]
  refine ⟨hs,?_,?_⟩
  · simpa only [meanAll11,meanFin11] using hle
  · rintro hd' ⟨i,j,hij,hi,hj⟩
    simpa only [meanAll11,meanFin11] using
      hlt ⟨hd',i,j,hij,(active11 _ (g i)).mp hi,(active11 _ (g j)).mp hj⟩

private theorem entry11 {J : Type} [DecidableEq J] (M : Matrix V V ℝ) (i j : J) (x y : V) :
    (if rdUnit i j then M else 1) x y =
      if j = i then M x y else (if x = y then 1 else 0) := by
  by_cases e : j = i <;> simp [rdUnit,e,Matrix.one_apply]

private theorem reindex11 {J : Type} [Fintype J] [DecidableEq J] {Y : J → Type}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (P : ∀ i, Matrix (X i) (X i) ℝ) (A : ∀ i, Matrix (Y i) (Y i) ℝ)
    (g : ∀ i, rdGraph (P i)) (a : ∀ i, rdGraph (A i)) (e : J ≃ I) (l : ∀ i, Y i ≃ X (e i))
    (h : ∀ i x y, P (e i) (l i x) (l i y) = A i x y)
    (x y : ∀ i, Y i) :
    rdNE P (rdCart I) (Equiv.piCongr e l x) (Equiv.piCongr e l y) =
      rdNE A (rdCart J) x y := by
  rw [cart11 P g,cart11 A a,Matrix.sum_apply,Matrix.sum_apply,← e.sum_comp]
  apply sum_congr rfl
  intro i _
  unfold rdTM rdTensor
  rw [Matrix.of_apply,Matrix.of_apply,← e.prod_comp]
  apply prod_congr rfl
  intro j _
  refine (entry11 (P (e j)) (e i) (e j) (Equiv.piCongr e l x (e j)) (Equiv.piCongr e l y (e j))).trans ?_
  refine Eq.trans ?_ (entry11 (A j) i j (x j) (y j)).symm
  rw [Equiv.piCongr_apply_apply,Equiv.piCongr_apply_apply,h]
  simp only [Equiv.apply_eq_iff_eq]

private theorem back11 (H : Audit.A3636s11.claim_1) : Audit.A3636.claim_11 := by
  intro I _ _ _ X _ _ _ P f g h
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let n : Fin d → ℕ := fun i => Fintype.card (X (e i))
  let l : ∀ i, Fin (n i) ≃ X (e i) := fun i => (Fintype.equivFin (X (e i))).symm
  let E : (∀ i, Fin (n i)) ≃ (∀ i, X i) := Equiv.piCongr e l
  let A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ :=
    fun i => Matrix.of fun x y => P (e i) (l i x) (l i y)
  let F : ∀ i, Fin (n i) → ℝ := fun i x => f (e i) (l i x)
  let w : (∀ i, X i) → ℝ := fun x => ∑ i, f i (x i)
  have a : ∀ i, rdGraph (A i) := fun i =>
    ⟨fun x => (g _).diag _,fun x y => (g _).sym _ _,fun x y => (g _).sign _ _⟩
  have s : ∀ i, HasEigenvalues (A i) (F i) := fun i =>
    (transfer11 (l i) (A i) (P (e i)) (F i) (f (e i)) (fun _ _ => rfl) (fun _ => rfl)).mp
      ((spec11 _ _ (g _).sym).mp (h _))
  obtain ⟨hs,hle,hlt⟩ := finResult11 H Fintype.card_pos (fun i => Fintype.card_pos) A F a s
  have hw : ∀ x, w (E x) = eigenSumFamily F x := by
    intro x
    unfold w eigenSumFamily
    rw [← e.sum_comp]
    apply sum_congr rfl
    intro i _
    unfold E F
    rw [Equiv.piCongr_apply_apply]
  have hw' := transfer11 E (rdNE A (rdCart (Fin d))) (rdNE P (rdCart I)) (eigenSumFamily F) w
    (reindex11 P A g a e l (fun _ _ _ => rfl)) hw
  have sp := (spec11 _ _ (sym11 P g _)).mpr (hw'.mpr hs)
  have hm : (∑ i, rdMean (f i)) = ∑ i, rdMean (F i) := by
    rw [← e.sum_comp]
    exact sum_congr rfl fun i _ => mean11 (l i) (F i) (f (e i)) (fun _ => rfl)
  have act : ∀ i, rdActive (P (e i)) → rdActive (A i) := by
    rintro i ⟨x,y,hxy⟩
    obtain ⟨x,rfl⟩ := (l i).surjective x
    obtain ⟨y,rfl⟩ := (l i).surjective y
    exact ⟨x,y,hxy⟩
  refine ⟨cart11 P g,sp,⟨w,sp,rfl⟩,?_,?_⟩
  · change rdMean w ≤ _
    rw [hm,mean11 E _ _ hw]
    exact hle
  · rintro hd ⟨i,j,hij,hi,hj⟩
    change rdMean w < _
    rw [hm,mean11 E _ _ hw]
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact hlt hd ⟨i,j,fun he => hij (congrArg e he),act i hi,act j hj⟩

theorem solution : Audit.A3636.claim_11 ↔ Audit.A3636s11.claim_1 := by
  exact ⟨forward11,back11⟩

end Sub.S3636s11
