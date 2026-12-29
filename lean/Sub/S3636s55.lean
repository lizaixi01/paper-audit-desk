import Mathlib
import Audit.A3636
import Audit.A3636s55

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s55

open Audit.A3636 Audit.A3636s55 Finset Matrix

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

private theorem tm55 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (b : I → Bool) (u v : ∀ i, X i) :
    rdTM (fun i => rdAbs (P i)) b u v =
      @ite ℝ (rdEdge P b u v) (Classical.propDecidable _) 1 0 := by
  classical
  unfold rdTM rdTensor
  rw [Matrix.of_apply]
  by_cases h : rdEdge P b u v
  · rw [if_pos h]
    apply prod_eq_one
    intro i _
    have hi := h i
    by_cases e : b i = true
    · rw [if_pos e] at hi
      rcases (g i).sign _ _ hi with hp|hp <;> simp [e,rdAbs,hp]
    · rw [if_neg e] at hi
      simp [e,Matrix.one_apply,hi]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    apply prod_eq_zero (mem_univ i)
    by_cases e : b i = true
    · rw [if_pos e] at hi
      simp [e,rdAbs,not_ne_iff.mp hi]
    · rw [if_neg e] at hi
      simp [e,Matrix.one_apply,hi]

private theorem beta55 {V : Fin d → Type} (G : ∀ j, SimpleGraph (V j)) (b : Fin d → Bool)
    (u v : ∀ i, V i) :
    let S := fun j => allPositive (G j).Adj
    BetaSignedEntry S b u v = @ite ℤ (BetaAdj S b u v) (Classical.propDecidable _) 1 0 := by
  intro S
  unfold BetaSignedEntry
  split
  next h =>
    apply prod_eq_one
    intro i _
    have t := h i
    by_cases e : b i = true
    · rw [if_pos e] at t ⊢
      exact if_pos t
    · rw [if_neg e]
  next => rfl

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

private theorem encode55 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (B : Finset (I → Bool)) (u v : ∀ i, X i)
    (e : Fin d ≃ I) (G : ∀ j, SimpleGraph (X (e j)))
    (he : ∀ j x y, (G j).Adj x y ↔ P (e j) x y ≠ 0) :
    let S := fun j => allPositive (G j).Adj
    let C := B.image (fun b => fun j => b (e j))
    let x := fun j => u (e j)
    let y := fun j => v (e j)
    ((nepsSigned S C).sign x y = (allPositive (nepsUnsignedAdj G C)).sign x y) ↔
      rdNE (fun i => rdAbs (P i)) B u v = prUnsigned55 P B u v := by
  classical
  intro S C x y
  have rel : ∀ b : I → Bool, BetaAdj S (fun j => b (e j)) x y ↔ rdEdge P b u v := by
    intro b
    unfold BetaAdj rdEdge x y S
    rw [← e.forall_congr_right (q := fun i => if b i then P i (u i) (v i) ≠ 0 else u i = v i)]
    apply forall_congr'
    intro i
    cases h : b (e i) <;> simp [allPositive,h,he]
  have inj : Set.InjOn (fun b : I → Bool => fun j => b (e j)) ↑B := by
    intro b _ c _ h
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun h j
  have lhs : ((nepsSigned S C).sign x y : ℝ) = rdNE (fun i => rdAbs (P i)) B u v := by
    change ((∑ b ∈ C, BetaSignedEntry S b x y : ℤ) : ℝ) = _
    unfold C
    rw [sum_image inj,Int.cast_sum,expansion11 _ (fun i => absGraph52 _ (g i)),Matrix.sum_apply]
    apply sum_congr rfl
    intro b _
    rw [tm55 _ g,show BetaSignedEntry S (fun j => b (e j)) x y = _ from beta55 G _ x y]
    simp only [Int.cast_ite,Int.cast_one,Int.cast_zero]
    exact if_congr (rel b) rfl rfl
  have ev : nepsUnsignedAdj G C x y ↔ ∃ b ∈ B, rdEdge P b u v := by
    change (∃ c ∈ C, BetaAdj S c x y) ↔ _
    constructor
    · rintro ⟨c,hc,h⟩
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
      exact ⟨b,hb,(rel b).mp h⟩
    · rintro ⟨b,hb,h⟩
      exact ⟨_,mem_image_of_mem _ hb,(rel b).mpr h⟩
  have rhs : ((allPositive (nepsUnsignedAdj G C)).sign x y : ℝ) = prUnsigned55 P B u v := by
    simp only [allPositive,Int.cast_ite,Int.cast_one,Int.cast_zero,ev,prUnsigned55,Matrix.of_apply]
  rw [← Int.cast_inj (α := ℝ),lhs,rhs]

private theorem forward55 (H : Audit.A3636.claim_55) : Audit.A3636s55.claim_1 := by
  classical
  intro d V hF G B hb
  let S := fun i => allPositive (G i).Adj
  have sa : (nepsSigned S B).sign = (allPositive (nepsUnsignedAdj G B)).sign := by
    funext u v
    letI : ∀ i, Fintype (V i) := hF
    letI : ∀ i, Nonempty (V i) := fun i => ⟨u i⟩
    have h : rdBasis B := by
      refine ⟨hb.2.2,?_⟩
      intro b h
      by_contra hn
      apply hb.2.1 b h
      funext i
      have e : b i ≠ true := fun k => hn ⟨i,k⟩
      simpa using e
    obtain ⟨b,hm⟩ := hb.1
    obtain ⟨i,_⟩ := h.2 b hm
    letI : Nonempty (Fin d) := ⟨i⟩
    let P : ∀ i, Matrix (V i) (V i) ℝ := fun i => Matrix.of fun x y =>
      if (G i).Adj x y then 1 else 0
    have he : ∀ i x y, (G i).Adj x y ↔ P i x y ≠ 0 := by
      intro i x y
      simp [P]
    have g : ∀ i, rdGraph (P i) := by
      intro i
      refine ⟨fun x => ?_,fun x y => ?_,fun x y h => ?_⟩
      · simp [P]
      · exact if_congr ((G i).adj_comm x y) rfl rfl
      · exact Or.inl (if_pos ((he i x y).mpr h))
    have hh := (H _ V P B g h).2
    have eq := (encode55 P g B u v (Equiv.refl _) G he).mpr (congrFun (congrFun hh u) v)
    simpa only [Equiv.refl_apply,image_id',S] using eq
  exact congrArg (SignedGraph.mk (nepsUnsignedAdj G B)) sa

private theorem back55 (H : Audit.A3636s55.claim_1) : Audit.A3636.claim_55 := by
  intro I _ _ _ X _ _ _ P B g hb
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let G : ∀ j, SimpleGraph (X (e j)) := fun j =>
    ⟨fun x y => P (e j) x y ≠ 0,⟨fun x y h => by rwa [(g (e j)).sym y x]⟩,
      ⟨fun x h => h ((g _).diag x)⟩⟩
  let C := B.image fun b j => b (e j)
  have hc : rdBasis C := basis52 e B hb
  have h : IsBasis C := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨b,h,_⟩ := hc.1 (e.symm i)
    refine ⟨⟨b,h⟩,?_,hc.1⟩
    intro c h he
    obtain ⟨i,hi⟩ := hc.2 c h
    simp [he] at hi
  have hh := H (fun j => inferInstanceAs (Fintype (X (e j)))) G C h
  refine ⟨abs55 P B,?_⟩
  ext u v
  exact (encode55 P g B u v e G (fun _ _ _ => Iff.rfl)).mp
    (congrArg (fun T => T.sign (fun i => u (e i)) (fun i => v (e i))) hh)

theorem solution : Audit.A3636.claim_55 ↔ Audit.A3636s55.claim_1 := by
  exact ⟨forward55,back55⟩

end Sub.S3636s55
