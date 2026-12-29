import Mathlib
import Audit.A3636
import Audit.A3636s52

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s52

open Audit.A3636 Audit.A3636s52 Finset Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private theorem support52 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i x, P i x x = 0)
    (B : Finset (I → Bool)) (u v : ∀ i, X i) :
    rdNE P B u v ≠ 0 ↔ ∃ b ∈ B, rdEdge P b u v := by
  rw [rdNE,Matrix.of_apply]
  constructor
  · intro h
    have hb : rdDiff u v ∈ B := by
      by_contra hn
      simp [hn] at h
    rw [if_pos hb,prod_ne_zero_iff] at h
    refine ⟨_,hb,fun i => ?_⟩
    by_cases e : u i = v i
    · simp [rdDiff,e]
    · simpa [rdDiff,e] using h i (mem_univ i)
  · rintro ⟨b,hb,h⟩
    have he : b = rdDiff u v := by
      funext i
      have hi := h i
      cases hi' : b i
      · simp [hi'] at hi
        simp [rdDiff,hi]
      · simp [hi'] at hi
        have hn : u i ≠ v i := fun e => hi (by rw [e,g])
        simp [rdDiff,hn]
    subst b
    rw [if_pos hb,prod_ne_zero_iff]
    intro i _
    by_cases e : u i = v i
    · simp [rdDiff,e]
    · simpa [rdDiff,e] using h i

private theorem mag52 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (B : Finset (I → Bool)) (u v : ∀ i, X i) (h : rdNE P B u v ≠ 0) :
    |rdNE P B u v| = 1 := by
  rw [rdNE,Matrix.of_apply] at h ⊢
  split
  next hb =>
    rw [if_pos hb,prod_ne_zero_iff] at h
    rw [abs_prod]
    apply prod_eq_one
    intro i hi
    have hh := h i hi
    split
    next e =>
      rw [if_pos e] at hh
      rcases (g i).sign _ _ hh with he|he <;> simp [he]
    next => exact abs_one
  next hb => simp [hb] at h

private theorem absGraph52 {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (g : rdGraph A) : rdGraph (rdAbs A) := by
  refine ⟨fun x => ?_,fun x y => ?_,fun x y h => ?_⟩
  · simp [rdAbs,g.diag]
  · exact congrArg abs (g.sym x y)
  · have ne : A x y ≠ 0 := by simpa [rdAbs] using h
    left
    rcases g.sign x y ne with e|e <;> simp [rdAbs,e]

private theorem pos52 (P : ∀ i, Matrix (X i) (X i) ℝ)
    (B : Finset (I → Bool)) (u v : ∀ i, X i) :
    0 ≤ rdNE (fun i => rdAbs (P i)) B u v := by
  rw [rdNE,Matrix.of_apply]
  split
  · apply prod_nonneg
    intro i _
    split
    · exact abs_nonneg _
    · exact zero_le_one
  · exact le_rfl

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

private theorem bridge52 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (B : Finset (I → Bool)) (hb : rdBasis B) (u v : ∀ i, X i)
    (e : Fin d ≃ I) (s : ∀ j, SigGraph (X (e j)))
    (he : ∀ j x y, (s j).edge x y ↔ P (e j) x y ≠ 0) :
    let C := B.image (fun b => fun j => b (e j))
    let x := fun j => u (e j)
    let y := fun j => v (e j)
    ((signedNepsGraph s C).edge x y ↔ ordinaryNepsAdj (fun j => (s j).edge) C x y) ↔
      |rdNE P B u v| = rdNE (fun i => rdAbs (P i)) B u v := by
  intro C x y
  have rel : ∀ b : I → Bool, NepsCoord (fun j => (s j).edge) (fun j => b (e j)) x y ↔ rdEdge P b u v := by
    intro b
    unfold NepsCoord rdEdge x y
    rw [← e.forall_congr_right (q := fun i => if b i then P i (u i) (v i) ≠ 0 else u i = v i)]
    apply forall_congr'
    intro i
    cases h : b (e i) <;> simp [h,he]
  have ne : ∀ b ∈ B, rdEdge P b u v → x ≠ y := by
    intro b h h' eq
    obtain ⟨k,hk⟩ := hb.2 b h
    obtain ⟨i,rfl⟩ := e.surjective k
    have t := h' (e i)
    rw [if_pos hk] at t
    have t' : u (e i) = v (e i) := congrFun eq i
    exact t (by rw [t',(g _).diag])
  have sg : (signedNepsGraph s C).edge x y ↔ rdNE P B u v ≠ 0 := by
    rw [support52 P (fun i => (g i).diag)]
    constructor
    · rintro ⟨w⟩
      obtain ⟨b,hb',h⟩ := mem_image.mp w.memB
      exact ⟨b,hb',(rel b).mp (h.symm ▸ w.coord)⟩
    · rintro ⟨b,h,h'⟩
      exact ⟨⟨_,mem_image_of_mem _ h,ne b h h',(rel b).mpr h',_,rfl⟩⟩
  let U := fun i => rdAbs (P i)
  have ga := fun i => absGraph52 _ (g i)
  have og : ordinaryNepsAdj (fun j => (s j).edge) C x y ↔ rdNE U B u v ≠ 0 := by
    rw [support52 U (fun i => (ga i).diag)]
    have eu : ∀ b, rdEdge U b u v ↔ rdEdge P b u v := by
      intro b
      simp [rdEdge,U,rdAbs]
    constructor
    · rintro ⟨_,c,hc,h'⟩
      obtain ⟨b,h,rfl⟩ := mem_image.mp hc
      exact ⟨b,h,(eu b).mpr ((rel b).mp h')⟩
    · rintro ⟨b,h,h'⟩
      have t := (eu b).mp h'
      exact ⟨ne b h t,_,mem_image_of_mem _ h,(rel b).mpr t⟩
  rw [sg,og]
  constructor
  · intro h
    by_cases hz : rdNE P B u v = 0
    · have hu : rdNE U B u v = 0 := by_contra fun h' => (h.mpr h') hz
      exact (congrArg abs hz).trans (abs_zero.trans hu.symm)
    · exact (mag52 P g B u v hz).trans ((mag52 U ga B u v (h.mp hz)).symm.trans
        (abs_of_nonneg (pos52 P B u v)))
  · intro h
    rw [← show |rdNE P B u v| = rdNE U B u v from h,abs_ne_zero]

private theorem forward52 (H : Audit.A3636.claim_52) : Audit.A3636s52.claim_1 := by
  classical
  intro d hd V hF hN s sym loop rev sgn B bne cov u v
  letI : ∀ j, Fintype (V j) := hF
  letI : ∀ j, Nonempty (V j) := hN
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let P : ∀ i, Matrix (V i) (V i) ℝ := fun i => Matrix.of fun x y =>
    if h : (s i).edge x y then ((s i).sign h : ℝ) else 0
  have he : ∀ i x y, (s i).edge x y ↔ P i x y ≠ 0 := by
    intro i x y
    by_cases h : (s i).edge x y
    · rcases sgn i h with e|e <;> simp [P,h,e]
    · simp [P,h]
  have G : ∀ i, rdGraph (P i) := by
    intro i
    constructor
    · intro x
      simp [P,loop]
    · intro x y
      by_cases h : (s i).edge x y
      · have e := sym i h
        simp only [P,Matrix.of_apply,dif_pos h,dif_pos e,rev i h e]
      · have hn := mt (sym i (u := y) (v := x)) h
        simp [P,h,hn]
    · intro x y h
      have e := (he i x y).mpr h
      rcases sgn i e with eq|eq <;> simp [P,e,eq,rdPM]
  have hb : rdBasis B := by
    refine ⟨cov,?_⟩
    intro b h
    by_contra hn
    apply bne b h
    funext i
    have e : b i ≠ true := fun k => hn ⟨i,k⟩
    simpa using e
  have rel := bridge52 P G B hb u v (Equiv.refl _) s he
  have h : |rdNE P B u v| = rdNE (fun i => rdAbs (P i)) B u v := congrFun (congrFun
    (H _ V P B G hb) u) v
  simpa using rel.mpr h

private theorem back52 (H : Audit.A3636s52.claim_1) : Audit.A3636.claim_52 := by
  intro I _ _ _ X _ _ _ P B g hb
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let V := fun j => X (e j)
  let s : ∀ j, SigGraph (V j) := fun j =>
    ⟨fun x y => P (e j) x y ≠ 0, fun {x y} _ => if P (e j) x y = 1 then 1 else -1⟩
  let C := B.image fun b j => b (e j)
  have hc : rdBasis C := basis52 e B hb
  have rev : ∀ j, ∀ {u v : V j} (h : (s j).edge u v) (h' : (s j).edge v u),
      (s j).sign h = (s j).sign h' := by
    intro j u v _ _
    simp only [s,(g (e j)).sym u v]
  have sgn : ∀ j, ∀ {u v : V j} (h : (s j).edge u v),
      (s j).sign h = 1 ∨ (s j).sign h = -1 := by
    intro j u v _
    simp only [s]
    split <;> simp
  have sym : ∀ j, ∀ {x y : V j}, (s j).edge x y → (s j).edge y x := by
    intro j x y
    simp only [s,(g (e j)).sym x y,imp_self]
  have loop : ∀ j x, ¬ (s j).edge x x := fun j x h => h ((g _).diag x)
  have ne : ∀ b ∈ C, b ≠ fun _ => false := by
    intro b h he
    obtain ⟨j,hi⟩ := hc.2 b h
    simp [he] at hi
  ext u v
  exact (bridge52 P g B hb u v e s (fun _ _ _ => Iff.rfl)).mp
    (H d Fintype.card_pos V (fun j => inferInstanceAs (Fintype (X (e j))))
      (fun j => inferInstanceAs (Nonempty (X (e j)))) s sym loop rev sgn C ne hc.1 _ _)

theorem solution : Audit.A3636.claim_52 ↔ Audit.A3636s52.claim_1 := by
  exact ⟨forward52,back52⟩

end Sub.S3636s52
