import Mathlib
import Audit.A3636
import Audit.A3636s56

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s56

open Audit.A3636 Audit.A3636s56 Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem diag56 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (hf : rdSpec A f)
    (μ : ℝ) : HasRealEigenvalue A μ ↔ ∃ i, f i = μ := by
  obtain ⟨U,W,h1,h2,h3⟩ := hf
  constructor
  · rintro ⟨v,hn,he⟩
    have hu : U.mulVec v ≠ 0 := by
      intro h
      apply hn
      rw [← Matrix.one_mulVec v,← h2,← mulVec_mulVec,h,mulVec_zero]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    have hd : (diagonal f).mulVec (U.mulVec v) = μ • U.mulVec v := by
      rw [← h3,mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,h2,
        Matrix.mul_one,← mulVec_mulVec,he,mulVec_smul]
    have t := congrFun hd i
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at t
    exact ⟨i,mul_right_cancel₀ hi t⟩
  · rintro ⟨i,rfl⟩
    let v : Fin n → ℝ := fun j => if j = i then 1 else 0
    have hd : (diagonal f).mulVec v = f i • v := by
      funext j
      rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
      by_cases h : j = i <;> simp [v,h]
    refine ⟨W.mulVec v,?_,?_⟩
    · intro h
      have t := congrArg (U.mulVec) h
      rw [mulVec_mulVec,h1,one_mulVec,mulVec_zero] at t
      have k := congrFun t i
      simp [v] at k
    · have t : A * W = W * diagonal f := by
        rw [← h3,← Matrix.mul_assoc,← Matrix.mul_assoc,h2,one_mul]
      rw [mulVec_mulVec,t,← mulVec_mulVec,hd,mulVec_smul]

private theorem zero56 (P : Matrix V V ℝ) (f : V → ℝ) (g : rdGraph P)
    (hf : rdSpec P f) : ∑ i, f i = 0 := by
  obtain ⟨U,W,_,h,h'⟩ := hf
  rw [← trace_diagonal,← h',trace_mul_comm _ W,← Matrix.mul_assoc,h,one_mul]
  exact sum_eq_zero fun i _ => g.diag i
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


private theorem exists56 (P : Matrix V V ℝ) (g : rdGraph P) : ∃ f, rdSpec P f := by
  have hp : P.IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact g.sym j i
  have hd : (diagonal hp.eigenvalues).IsHermitian := isHermitian_diagonal_iff.mpr fun _ => by rfl
  refine ⟨hp.eigenvalues,(char_iff _ _ hp hd).mpr ?_⟩
  rw [charpoly_diagonal,hp.charpoly_eq]
  simp [RCLike.ofReal_real_eq_id]

private theorem transfer56 {n : ℕ} (P : Matrix V V ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin n ≃ V) (h : ∀ i j, A i j = P (e i) (e j)) (f : V → ℝ) (hf : rdSpec P f) :
    rdSpec A (fun i => f (e i)) := by
  let R := Matrix.reindexAlgEquiv ℝ ℝ e.symm
  have ha : R P = A := by
    ext i j
    exact (h i j).symm
  have hd : R (diagonal f) = diagonal (fun i => f (e i)) := by
    ext i j
    change diagonal f (e i) (e j) = _
    simp only [diagonal_apply,Equiv.apply_eq_iff_eq]
  obtain ⟨U,W,h1,h2,h3⟩ := hf
  exact ⟨R U,R W,by rw [← map_mul,h1,map_one],by rw [← map_mul,h2,map_one],
    by rw [← ha,← map_mul,← map_mul,h3,hd]⟩

private theorem make56 (H : Audit.A3636.claim_56) (P : Matrix V V ℝ) (g : rdGraph P) (a : rdActive P)
    (f : V → ℝ) (hf : rdSpec P f) : rdMixed f := by
  obtain ⟨x,y,ha⟩ := a
  letI : Nonempty V := ⟨x⟩
  let B := rdCart (Fin 2)
  have hb : rdBasis B := by
    constructor
    · intro i
      exact ⟨_,mem_image_of_mem _ (mem_univ i),by simp [rdUnit]⟩
    · intro b h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨i,by simp [rdUnit]⟩
  have hn : 1 < B.card := by
    have hi : Function.Injective (rdUnit (I := Fin 2)) := by
      intro i j h
      simpa [rdUnit] using (congrFun h i).symm
    simp [B,rdCart,card_image_of_injective _ hi]
  exact (H (Fin 2) (fun _ => V) (fun _ => P) B (fun _ => f) (fun _ => g) hb hn
    (fun _ => ⟨x,y,ha⟩) (fun _ => hf) 0).2.2

private theorem forward56 (H : Audit.A3636.claim_56) : Audit.A3636s56.claim_1 := by
  intro n G _ s hs h
  let A := signedAdj G s
  have g : rdGraph A := by
    constructor
    · intro x
      simp [A,signedAdj]
    · intro x y
      by_cases e : G.Adj x y
      · simp only [A,signedAdj,Matrix.of_apply,if_pos e,if_pos e.symm,hs.2 _ _ e]
      · have hn : ¬G.Adj y x := fun k => e k.symm
        simp [A,signedAdj,e,hn]
    · intro x y h
      by_cases e : G.Adj x y
      · simpa [A,signedAdj,e,rdPM] using hs.1 _ _ e
      · simp [A,signedAdj,e] at h
  have ha : rdActive A := by
    obtain ⟨x,y,hxy⟩ := h
    refine ⟨x,y,?_⟩
    rcases hs.1 x y hxy with t|t <;> simp [A,signedAdj,hxy,t]
  obtain ⟨f,hf⟩ := exists56 A g
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := make56 H A g ha f hf
  exact ⟨_,_,hx,hy,(diag56 _ _ hf _).mpr ⟨x,rfl⟩,(diag56 _ _ hf _).mpr ⟨y,rfl⟩⟩

private theorem back56 (H : Audit.A3636s56.claim_1) : Audit.A3636.claim_56 := by
  intro I _ _ _ X _ _ _ P B f g _ _ ha hf i
  classical
  let n := Fintype.card (X i)
  let e : Fin n ≃ X i := (Fintype.equivFin _).symm
  let s := fun x y => P i (e x) (e y)
  let G : SimpleGraph (Fin n) :=
    ⟨fun x y => s x y ≠ 0,⟨fun x y h => by
      unfold s at *
      rwa [(g i).sym (e y) (e x)]⟩,⟨fun x h => h ((g i).diag _)⟩⟩
  have hs : IsSigning G s := ⟨fun x y h => (g i).sign _ _ h,fun x y _ => (g i).sym _ _⟩
  have h : ∃ u v, G.Adj u v := by
    obtain ⟨x,y,hn⟩ := ha i
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    exact ⟨x,y,hn⟩
  have t : ∀ x y, signedAdj G s x y = P i (e x) (e y) := by
    intro x y
    by_cases hn : P i (e x) (e y) = 0 <;> simp [signedAdj,G,s,hn]
  have hd := transfer56 _ _ e t _ (hf i)
  obtain ⟨μ,ν,hμ,hν,hu,hv⟩ := H n G s hs h
  obtain ⟨x,rfl⟩ := (diag56 _ _ hd _).mp hu
  obtain ⟨y,rfl⟩ := (diag56 _ _ hd _).mp hv
  exact ⟨⟨e x,hμ.ne'⟩,zero56 _ _ (g i) (hf i),⟨e x,hμ⟩,⟨e y,hν⟩⟩

theorem solution : Audit.A3636.claim_56 ↔ Audit.A3636s56.claim_1 := by
  exact ⟨forward56,back56⟩

end Sub.S3636s56
