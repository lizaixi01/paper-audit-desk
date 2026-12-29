import Mathlib
import Audit.A3636
import Audit.A3636s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s10

open Audit.A3636 Audit.A3636s10 Finset Matrix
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
    rdSpec A f ↔ HasEigenvalueList A f := by
  have ha : A.IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact sym j i
  have hd : (diagonal f).IsHermitian := isHermitian_diagonal_iff.mpr fun _ => by rfl
  rw [rdSpec,char_iff _ _ ha hd,charpoly_diagonal]
  rfl

private theorem transfer11 {T : Type} [Fintype T] [DecidableEq T] (e : V ≃ T) (M : Matrix V V ℝ) (N : Matrix T T ℝ)
    (f : V → ℝ) (g : T → ℝ) (ma : ∀ i j, N (e i) (e j) = M i j) (fa : ∀ i, g (e i) = f i) :
    HasEigenvalueList N g ↔ HasEigenvalueList M f := by
  have eq : N = Matrix.reindex e e M := by
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp [ma]
  unfold HasEigenvalueList
  rw [eq,charpoly_reindex,← e.prod_comp (fun j => Polynomial.X - Polynomial.C (g j))]
  simp only [fa]

private theorem mean11 {T : Type} [Fintype T] (e : V ≃ T)
    (f : V → ℝ) (g : T → ℝ) (fa : ∀ i, g (e i) = f i) : rdMean g = rdMean f := by
  unfold rdMean rdNorm
  rw [← Fintype.card_congr e,← e.sum_comp (fun i => |g i|)]
  simp only [fa]

private theorem graph11 {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    rdGraph P ↔ IsSimpleSignedAdj P := by
  constructor
  · intro h
    exact ⟨h.diag,h.sym,fun x y => by
      by_cases e : P x y = 0
      · exact Or.inl e
      · exact Or.inr (h.sign x y e)⟩
  · rintro ⟨d,s,g⟩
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

private def bits10 (e : Fin d ≃ I) : (I → Bool) ≃ (Fin d → Fin 2) where
  toFun b i := if b (e i) then 1 else 0
  invFun c i := decide (c (e.symm i) = 1)
  left_inv b := by
    funext i
    cases h : b i <;> simp [h]
  right_inv c := by
    funext i
    simp only [Equiv.symm_apply_apply,decide_eq_true_eq]
    generalize (c i) = x
    fin_cases x <;> decide

private theorem bit10 (e : Fin d ≃ I) (b : I → Bool) (i : Fin d) :
    bits10 e b i = 1 ↔ b (e i) = true := by
  cases h : b (e i) <;> simp [bits10,h]

private theorem basis10 (e : Fin d ≃ I) (B : Finset (I → Bool)) :
    IsNepsBasis d (B.image (bits10 e)) ↔ rdBasis B := by
  have z : bits10 e (fun _ => false) = zeroBitVector d := by
    funext i
    simp [bits10,zeroBitVector]
  constructor
  · rintro ⟨nz,cov⟩
    constructor
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      obtain ⟨c,h,ch⟩ := cov j
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact ⟨b,hb,(bit10 e b j).mp ch⟩
    · intro b hb
      by_contra h
      have he : b = fun _ => false := by
        funext i
        have hi : b i ≠ true := fun t => h ⟨i,t⟩
        simpa using hi
      exact nz (mem_image.mpr ⟨b,hb,he ▸ z⟩)
  · rintro ⟨cov,nz⟩
    constructor
    · intro h
      obtain ⟨b,hb,hc⟩ := mem_image.mp h
      obtain ⟨i,hi⟩ := nz b hb
      have he := (bits10 e).injective (hc.trans z.symm)
      simp [he] at hi
    · intro i
      obtain ⟨b,hb,h⟩ := cov (e i)
      exact ⟨_,mem_image_of_mem _ hb,(bit10 e b i).mpr h⟩

private theorem strong10 (e : Fin d ≃ I) (B : Finset (I → Bool)) :
    B.image (bits10 e) = strongBasis d ↔ B = {fun _ => true} := by
  have o : bits10 e (fun _ => true) = oneBitVector d := by
    funext i
    simp [bits10,oneBitVector]
  rw [strongBasis,← o,← image_singleton]
  exact (Finset.image_injective (bits10 e).injective).eq_iff

private theorem entry10 (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (g : ∀ i, rdGraph (A i)) (b : Fin d → Fin 2) (u v : ∀ i, Fin (n i)) :
    nepsBetaEntry A b u v = tensorFamily (fun i => (A i) ^ (bitVal (b i))) u v := by
  unfold nepsBetaEntry tensorFamily
  split
  next h =>
    apply prod_congr rfl
    intro i _
    rcases h i with ⟨h0,e⟩|⟨h1,_⟩
    · simp [h0,bitVal,Matrix.one_apply,e]
    · simp [h1,bitVal]
  next h =>
    symm
    obtain ⟨i,hi⟩ := not_forall.mp h
    apply prod_eq_zero (mem_univ i)
    have hbit : b i = 0 ∨ b i = 1 := by omega
    rcases hbit with h0|h1
    · have e : u i ≠ v i := fun e => hi (Or.inl ⟨h0,e⟩)
      simp [h0,bitVal,Matrix.one_apply,e]
    · have e : u i = v i := by_contra fun e => hi (Or.inr ⟨h1,e⟩)
      simp [h1,bitVal,e,(g i).diag]

private theorem formula10 (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (g : ∀ i, rdGraph (A i)) (C : Finset (Fin d → Fin 2)) :
    nepsMatrix A C = nepsFormulaMatrix A C := by
  ext u v
  exact sum_congr rfl fun b _ => entry10 A g b u v

private theorem tm10 {W : Type} [DecidableEq W] (M : Matrix W W ℝ)
    (b : Bool) (x y : W) :
    (if b then M else 1) x y = if b then M x y else (if x = y then 1 else 0) := by
  cases b <;> simp [Matrix.one_apply]

private theorem power10 {W : Type} [DecidableEq W] [Fintype W] (A : Matrix W W ℝ)
    (c : Fin 2) (x y : W) :
    (A ^ bitVal c) x y = if c = 1 then A x y else (if x = y then 1 else 0) := by
  fin_cases c <;> simp [bitVal,Matrix.one_apply]

private theorem matrix10 (P : ∀ i, Matrix (X i) (X i) ℝ) (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (g : ∀ i, rdGraph (P i)) (a : ∀ j, rdGraph (A j)) (e : Fin d ≃ I)
    (l : ∀ j, Fin (n j) ≃ X (e j)) (h : ∀ j x y, P (e j) (l j x) (l j y) = A j x y)
    (B : Finset (I → Bool)) (u v : ∀ j, Fin (n j)) :
    rdNE P B (Equiv.piCongr e l u) (Equiv.piCongr e l v) =
      nepsMatrix A (B.image (bits10 e)) u v := by
  rw [formula10 _ a,expansion11 P g,Matrix.sum_apply]
  unfold nepsFormulaMatrix
  rw [sum_image (bits10 e).injective.injOn]
  apply sum_congr rfl
  intro b _
  unfold rdTM rdTensor tensorFamily
  rw [Matrix.of_apply,← e.prod_comp]
  apply prod_congr rfl
  intro i _
  refine (tm10 (P (e i)) (b (e i)) _ _).trans ?_
  refine Eq.trans ?_ (power10 (A i) (bits10 e b i) (u i) (v i)).symm
  simp only [Equiv.piCongr_apply_apply,bit10,h,Equiv.apply_eq_iff_eq]

private theorem mix10 (f : ∀ i, X i → ℝ) (F : ∀ j, Fin (n j) → ℝ)
    (e : Fin d ≃ I) (l : ∀ j, Fin (n j) ≃ X (e j)) (h : ∀ j x, f (e j) (l j x) = F j x)
    (B : Finset (I → Bool)) (u : ∀ i, Fin (n i)) :
    rdMix f B (Equiv.piCongr e l u) = nepsEigenvalues (B.image (bits10 e)) F u := by
  unfold rdMix nepsEigenvalues
  rw [sum_image (bits10 e).injective.injOn]
  apply sum_congr rfl
  intro b _
  unfold rdTV
  rw [← e.prod_comp]
  apply prod_congr rfl
  intro i _
  cases hb : b (e i) <;> simp [Equiv.piCongr_apply_apply,bits10,bitVal,hb,h]

private theorem top10 (f : ∀ i, X i → ℝ) (F : ∀ j, Fin (n j) → ℝ)
    (e : Fin d ≃ I) (l : ∀ j, Fin (n j) ≃ X (e j)) (h : ∀ j x, f (e j) (l j x) = F j x)
    (B : Finset (I → Bool)) :
    rdTop f B = nepsEnergyBound (B.image (bits10 e)) F := by
  unfold rdTop nepsEnergyBound
  rw [sum_image (bits10 e).injective.injOn]
  apply sum_congr rfl
  intro b _
  rw [← e.prod_comp]
  apply prod_congr rfl
  intro i _
  have hm : rdMean (f (e i)) = energyFrom (F i) / (n i : ℝ) := by
    rw [mean11 (l i) (F i) _ (h i)]
    simp [rdMean,rdNorm,energyFrom]
  simp only [bit10,hm]

private theorem mean10 (f : ∀ i, X i → ℝ) (F : ∀ j, Fin (n j) → ℝ)
    (e : Fin d ≃ I) (l : ∀ j, Fin (n j) ≃ X (e j)) (h : ∀ j x, f (e j) (l j x) = F j x)
    (B : Finset (I → Bool)) :
    rdMean (rdMix f B) = normalizedProductEnergy (B.image (bits10 e)) F := by
  rw [mean11 (Equiv.piCongr e l) _ _ (mix10 f F e l h B)]
  simp only [rdMean,rdNorm,Fintype.card_pi,Fintype.card_fin,normalizedProductEnergy,
    nepsEnergyExpression,orderProduct]

private theorem bridge10 (P : ∀ i, Matrix (X i) (X i) ℝ) (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (g : ∀ i, rdGraph (P i)) (a : ∀ j, rdGraph (A j))
    (f : ∀ i, X i → ℝ) (F : ∀ j, Fin (n j) → ℝ) (e : Fin d ≃ I)
    (l : ∀ j, Fin (n j) ≃ X (e j)) (h : ∀ j x y, P (e j) (l j x) (l j y) = A j x y)
    (hf : ∀ j x, f (e j) (l j x) = F j x) (B : Finset (I → Bool)) :
    let C := B.image (bits10 e)
    (rdSpec (rdNE P B) (rdMix f B) ∧ rdMean (rdMix f B) ≤ rdTop f B ∧
      (B = {fun _ => true} → rdMean (rdMix f B) = rdTop f B) ∧
      ((∀ i, rdActive (P i)) → B ≠ {fun _ => true} → rdMean (rdMix f B) < rdTop f B)) ↔
    (HasEigenvalueList (nepsMatrix A C) (nepsEigenvalues C F) ∧
      normalizedProductEnergy C F ≤ nepsEnergyBound C F ∧
      (C = strongBasis d → normalizedProductEnergy C F = nepsEnergyBound C F) ∧
      ((∀ j, HasEdge (A j)) → (normalizedProductEnergy C F = nepsEnergyBound C F ↔ C = strongBasis d))) := by
  intro C
  have hm := mean10 f F e l hf B
  have ht := top10 f F e l hf B
  have spec := transfer11 (Equiv.piCongr e l) (nepsMatrix A C) (rdNE P B)
    (nepsEigenvalues C F) (rdMix f B) (matrix10 P A g a e l h B) (mix10 f F e l hf B)
  have edge : (∀ i, rdActive (P i)) ↔ ∀ j, HasEdge (A j) := by
    constructor
    · intro ha j
      obtain ⟨x,y,hxy⟩ := ha (e j)
      obtain ⟨x,rfl⟩ := (l j).surjective x
      obtain ⟨y,rfl⟩ := (l j).surjective y
      exact (active11 _ (a j)).mp ⟨x,y,by rwa [← h]⟩
    · intro ha i
      obtain ⟨j,rfl⟩ := e.surjective i
      obtain ⟨x,y,_,hn⟩ := ha j
      exact ⟨l j x,l j y,by rwa [h]⟩
  rw [spec11 _ _ (sym11 P g B),spec,hm,ht,← strong10 e B,edge]
  constructor
  · rintro ⟨hs,hle,he,hl⟩
    refine ⟨hs,hle,he,fun ha => ⟨?_,he⟩⟩
    intro eq
    exact by_contra fun ne => (hl ha (fun hb => ne ((strong10 e B).mpr hb))).ne eq
  · rintro ⟨hs,hle,he,hi⟩
    exact ⟨hs,hle,he,fun ha ne => lt_of_le_of_ne hle (fun eq => ne ((strong10 e B).mp ((hi ha).mp eq)))⟩

private theorem forward10 (H : Audit.A3636.claim_10) : Audit.A3636s10.claim_1 := by
  intro d hd n hn A ha C hc f hf
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : ∀ i, Nonempty (Fin (n i)) := fun i => ⟨⟨0,hn i⟩⟩
  let e := Equiv.refl (Fin d)
  let l := fun i => Equiv.refl (Fin (n i))
  let B := C.image (bits10 e).symm
  have hC : B.image (bits10 e) = C := by
    simp [B,image_image]
  have hb : rdBasis B := (basis10 e B).mp (hC.symm ▸ hc)
  have g := fun i => (graph11 _).mpr (ha i)
  have hs := fun i => (spec11 _ _ (g i).sym).mpr (hf i)
  obtain ⟨_,sp,_,hle,he,hl⟩ := H (Fin d) (fun i => Fin (n i)) A B f g hb hs
  have t := (bridge10 A A g g f f e l (fun _ _ _ => rfl) (fun _ _ => rfl) B).mp
    ⟨sp,hle,he,hl⟩
  rw [hC] at t
  exact ⟨formula10 _ g _,t.1,rfl,t.2⟩

private theorem back10 (H : Audit.A3636s10.claim_1) : Audit.A3636.claim_10 := by
  intro I _ _ _ X _ _ _ P B f g hb h
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let n : Fin d → ℕ := fun i => Fintype.card (X (e i))
  let l : ∀ i, Fin (n i) ≃ X (e i) := fun i => (Fintype.equivFin (X (e i))).symm
  let A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ :=
    fun i => Matrix.of fun x y => P (e i) (l i x) (l i y)
  let F : ∀ i, Fin (n i) → ℝ := fun i x => f (e i) (l i x)
  have a : ∀ i, rdGraph (A i) := fun i =>
    ⟨fun x => (g _).diag _,fun x y => (g _).sym _ _,fun x y => (g _).sign _ _⟩
  have s : ∀ i, HasEigenvalueList (A i) (F i) := fun i =>
    (transfer11 (l i) (A i) (P (e i)) (F i) (f (e i)) (fun _ _ => rfl) (fun _ => rfl)).mp
      ((spec11 _ _ (g _).sym).mp (h _))
  obtain ⟨_,sp,_,hle,he,hi⟩ := H d Fintype.card_pos n (fun i => Fintype.card_pos)
    A (fun i => (graph11 _).mp (a i)) _ ((basis10 e B).mpr hb) F s
  have t := (bridge10 P A g a f F e l (fun _ _ _ => rfl) (fun _ _ => rfl) B).mpr
    ⟨sp,hle,he,hi⟩
  exact ⟨expansion11 P g B,t.1,⟨_,t.1,rfl⟩,t.2⟩

theorem solution : Audit.A3636.claim_10 ↔ Audit.A3636s10.claim_1 := by
  exact ⟨forward10,back10⟩

end Sub.S3636s10
