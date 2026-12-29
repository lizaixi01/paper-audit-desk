import Mathlib
import Audit.A3636
import Audit.A3636s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s14

open Audit.A3636 Audit.A3636s14 Finset Matrix
variable {V W : Type}

private theorem concat14 {A : Matrix V V ℝ} {x y z : V} {n k m l : ℕ} {s t : ℝ}
    (w : rdWalk A x y n k s) (r : rdWalk A y z m l t) :
    ∃ a b, rdWalk A x z a b (s*t) := by
  induction w with
  | stop => rw [one_mul];exact ⟨_,_,r⟩
  | step e _ ih =>
    obtain ⟨_,_,v⟩ := ih r
    rw [mul_assoc]
    exact ⟨_,_,rdWalk.step e v⟩

private theorem reverse14 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} {n k : ℕ} {s : ℝ}
    (w : rdWalk A x y n k s) : ∃ a b, rdWalk A y x a b s := by
  induction w with
  | stop x => exact ⟨_,_,rdWalk.stop x⟩
  | @step x y z m k t e r ih =>
    obtain ⟨_,_,v⟩ := ih
    have he : A y x ≠ 0 := by rwa [g.sym]
    have q := concat14 v (rdWalk.step he (rdWalk.stop x))
    rwa [mul_one,g.sym y x,mul_comm] at q

private theorem stable14 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} (h : rdLocal A x)
    (hy : y ∈ rdComp A x) : rdLocal A y := by
  obtain ⟨_,_,s,w⟩ := hy
  obtain ⟨_,_,r⟩ := reverse14 g w
  obtain ⟨_,_,q⟩ := concat14 w r
  have a := h _ _ _ q
  intro n k t p
  obtain ⟨_,_,v⟩ := concat14 w p
  obtain ⟨_,_,c⟩ := concat14 v r
  have b := h _ _ _ c
  rwa [mul_right_comm,a,one_mul] at b

private theorem reach14 {adj : W → W → Prop} {sg : W → W → ℤ} {i j : W} {s : ℤ}
    (r : ClosedWalkSign adj sg i j s) : GraphReach adj i j := by
  induction r with
  | nil => exact GraphReach.refl _
  | cons u _ ih => exact GraphReach.step u ih

private theorem signs14 (A : Matrix V V ℝ) (e : W ≃ V) (adj : W → W → Prop) (sg : W → W → ℤ)
    (ad : ∀ i j, adj i j ↔ A (e i) (e j) ≠ 0)
    (hs : ∀ i j, adj i j → A (e i) (e j) = (sg i j : ℝ)) :
    (∀ i j, GraphReach adj i j ↔ e j ∈ rdComp A (e i)) ∧
    (∀ i, rdLocal A (e i) ↔ ∀ s, ClosedWalkSign adj sg i i s → s = 1) := by
  have fwd : ∀ i j t, ClosedWalkSign adj sg i j t →
      ∃ n k, rdWalk A (e i) (e j) n k (t : ℝ) := by
    intro i j t w
    induction w with
    | nil x => rw [Int.cast_one];exact ⟨_,_,rdWalk.stop _⟩
    | @cons i j k t u _ ih =>
      obtain ⟨_,_,r⟩ := ih
      rw [Int.cast_mul,← hs i j u]
      exact ⟨_,_,rdWalk.step ((ad _ _).mp u) r⟩
  have back : ∀ x y n k s, rdWalk A x y n k s →
      ∃ t, ClosedWalkSign adj sg (e.symm x) (e.symm y) t ∧ s = (t : ℝ) := by
    intro x y n k s w
    induction w with
    | stop i => exact ⟨_,ClosedWalkSign.nil _,by simp⟩
    | @step x y z m k t u _ ih =>
      obtain ⟨b,r,he⟩ := ih
      have a : adj (e.symm x) (e.symm y) := (ad _ _).mpr (by simpa using u)
      have h := hs _ _ a
      simp only [Equiv.apply_symm_apply] at h
      exact ⟨_,ClosedWalkSign.cons a r,by rw [he,h,Int.cast_mul]⟩
  constructor
  · intro i j
    constructor
    · intro r
      induction r with
      | refl i => exact ⟨_,_,_,rdWalk.stop _⟩
      | step u _ ih =>
        obtain ⟨_,_,_,w⟩ := ih
        exact ⟨_,_,_,rdWalk.step ((ad _ _).mp u) w⟩
    · rintro ⟨n,k,s,w⟩
      obtain ⟨b,r,_⟩ := back _ _ _ _ _ w
      simp only [Equiv.symm_apply_apply] at r
      exact reach14 r
  · intro i
    constructor
    · intro h s r
      obtain ⟨_,_,w⟩ := fwd _ _ _ r
      exact_mod_cast h _ _ _ w
    · intro h n k s w
      obtain ⟨b,r,t⟩ := back _ _ _ _ _ w
      simp only [Equiv.symm_apply_apply] at r
      rw [t,h b r,Int.cast_one]

private theorem count14 [Fintype W] (A : Matrix V V ℝ) (g : rdGraph A)
    (e : W ≃ V) (adj : W → W → Prop) (sg : W → W → ℤ)
    (ad : ∀ i j, adj i j ↔ A (e i) (e j) ≠ 0)
    (hs : ∀ i j, adj i j → A (e i) (e j) = (sg i j : ℝ)) :
    rdB A = balancedComponentCount adj sg := by
  classical
  letI : DecidableEq (Finset W) := Classical.decEq _
  let L := (componentCollection adj).filter (fun C => BalancedOnComponent adj sg C)
  let f := fun C : Finset W => e '' (C : Set W)
  obtain ⟨r,t⟩ := signs14 A e adj sg ad hs
  have mem : ∀ i j, j ∈ componentVertexSet adj i ↔ e j ∈ rdComp A (e i) := by
    intro i j
    simpa [componentVertexSet] using r i j
  have rel : ∀ i, f (componentVertexSet adj i) = rdComp A (e i) := by
    intro i
    ext v
    obtain ⟨j,rfl⟩ := e.surjective v
    simpa [f] using mem i j
  have eq : f '' (L : Set (Finset W)) = rdSets A (rdLocal A) := by
    ext D
    constructor
    · rintro ⟨C,hC,rfl⟩
      obtain ⟨hc,hb⟩ := mem_filter.mp (show C ∈ L from hC)
      obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      have hi : i ∈ componentVertexSet adj i := (mem _ _).mpr ⟨_,_,_,rdWalk.stop _⟩
      exact ⟨e i,(t i).mpr (hb _ hi),(rel i).symm⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective v
      refine ⟨componentVertexSet adj i,?_,rel i⟩
      apply mem_filter.mpr
      refine ⟨mem_image_of_mem _ (mem_univ i),?_⟩
      intro j hj
      exact (t j).mp (stable14 g hv ((mem i j).mp hj))
  have inj : Function.Injective f := (Set.image_injective.mpr e.injective).comp Finset.coe_injective
  have ce := (Equiv.Set.image f (L : Set (Finset W)) inj).trans (Equiv.Set.congr eq)
  rw [rdB,← Nat.card_congr ce]
  change Nat.card (↥L) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl


variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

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

private theorem cartG17 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i)) :
    rdGraph (rdNE P (rdCart I)) := by
  refine ⟨?_,sym11 P g _,fun x y h => ?_⟩
  · intro x
    have h : rdDiff x x ∉ rdCart I := by
      intro hi
      obtain ⟨i,_,he⟩ := mem_image.mp hi
      have e := congrFun he i
      simp [rdDiff,rdUnit] at e
    rw [rdNE,Matrix.of_apply,if_neg h]
  · have t := mag52 P g _ _ _ h
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at t
    exact t

variable {d : ℕ}

private theorem cart14 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (S : Fin d → SignedGraphData) (gs : ∀ i, IsValidSignedGraph (S i))
    (e : Fin d ≃ I) (l : ∀ i, Fin (S i).vertexCount ≃ X (e i))
    (ad : ∀ i x y, (S i).adj x y ↔ P (e i) (l i x) (l i y) ≠ 0)
    (hs : ∀ i x y, (S i).adj x y → P (e i) (l i x) (l i y) = ((S i).sign x y : ℝ))
    (x y : ∀ i, Fin (S i).vertexCount) :
    let A := rdNE P (rdCart I)
    let u := Equiv.piCongr e l x
    let v := Equiv.piCongr e l y
    (cartAdj S x y ↔ A u v ≠ 0) ∧
      (cartAdj S x y → A u v = (cartSign S x y : ℝ)) := by
  intro A u v
  have xu : ∀ i, u (e i) = l i (x i) := Equiv.piCongr_apply_apply e l x
  have yv : ∀ i, v (e i) = l i (y i) := Equiv.piCongr_apply_apply e l y
  have ed : ∀ i, (S i).adj (x i) (y i) ↔ P (e i) (u (e i)) (v (e i)) ≠ 0 := by
    intro i
    rw [xu,yv,ad]
  have rel : ∀ i, rdEdge P (rdUnit (e i)) u v ↔
      (S i).adj (x i) (y i) ∧ (∀ j, j ≠ i → x j = y j) := by
    intro i
    constructor
    · intro h
      refine ⟨(ed i).mpr (by simpa [rdUnit] using h (e i)),?_⟩
      intro j hj
      simpa [rdUnit,hj,xu,yv] using h (e j)
    · rintro ⟨a,b⟩ j
      obtain ⟨j,rfl⟩ := e.surjective j
      by_cases he : j = i
      · subst j
        simpa [rdUnit] using (ed i).mp a
      · simpa [rdUnit,he,xu,yv] using b j he
  constructor
  · change _ ↔ rdNE P (rdCart I) u v ≠ 0
    rw [support52 _ (fun i => (g i).diag)]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨_,mem_image_of_mem _ (mem_univ (e i)),(rel i).mpr h⟩
    · rintro ⟨b,hb,h⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,(rel i).mp h⟩
  · rintro ⟨i,hi,hc⟩
    have diff : rdDiff u v = rdUnit (e i) := by
      funext j
      obtain ⟨j,rfl⟩ := e.surjective j
      by_cases he : j = i
      · subst j
        have hn : x i ≠ y i := by
          intro hx
          rw [hx] at hi
          exact (gs i).2.1 _ hi
        simp [rdDiff,rdUnit,xu,yv,hn]
      · simp [rdDiff,rdUnit,xu,yv,hc j he,he]
    have hb : rdUnit (e i) ∈ rdCart I := mem_image_of_mem _ (mem_univ _)
    rw [show A = rdNE P (rdCart I) by rfl,rdNE,Matrix.of_apply,diff,if_pos hb,cartSign]
    rw [prod_eq_single_of_mem (e i) (mem_univ _)]
    · rw [prod_eq_single_of_mem i (mem_univ _)]
      · rw [if_pos (And.intro hi hc)]
        simp [rdUnit,xu,yv,hs _ _ _ hi]
      · intro j _ hn
        have t : ¬(S j).adj (x j) (y j) := by rw [hc j hn];exact (gs j).2.1 _
        simp [t]
    · intro j _ hn
      simp [rdUnit,hn]

private theorem bridge14 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (S : Fin d → SignedGraphData) (gs : ∀ i, IsValidSignedGraph (S i))
    (e : Fin d ≃ I) (l : ∀ i, Fin (S i).vertexCount ≃ X (e i))
    (ad : ∀ i x y, (S i).adj x y ↔ P (e i) (l i x) (l i y) ≠ 0)
    (hs : ∀ i x y, (S i).adj x y → P (e i) (l i x) (l i y) = ((S i).sign x y : ℝ)) :
    (rdB (rdNE P (rdCart I)) = ∏ i, rdB (P i)) ↔
      balancedComponentCount (cartAdj S) (cartSign S) = ∏ i, bSignedGraph (S i) := by
  have h := cart14 P g S gs e l ad hs
  have r := count14 _ (cartG17 P g) (Equiv.piCongr e l) (cartAdj S) (cartSign S)
    (fun i j => (h i j).1) (fun i j => (h i j).2)
  have t : (∏ i, rdB (P i)) = ∏ i, bSignedGraph (S i) := by
    rw [← e.prod_comp]
    exact prod_congr rfl fun i _ => count14 _ (g _) (l i) _ _ (ad i) (hs i)
  rw [r,t]

private theorem empty14 {U : Type} [Fintype U] [IsEmpty U] (adj : U → U → Prop) (sign : U → U → ℤ) :
    balancedComponentCount adj sign = 0 := by
  simp [balancedComponentCount,componentCollection]

private theorem unique14 {U : Type} [Fintype U] [Subsingleton U] (v : U)
    (adj : U → U → Prop) (sign : U → U → ℤ) (h : ∀ a b, ¬adj a b) :
    balancedComponentCount adj sign = 1 := by
  classical
  have b : ∀ C, BalancedOnComponent adj sign C := by
    intro C i _ t w
    cases w with
    | nil => rfl
    | cons a _ => exact (h _ _ a).elim
  have hu : (univ : Finset U) = {v} := by
    ext x
    simp [Subsingleton.elim x v]
  simp [balancedComponentCount,componentCollection,b,hu]

private theorem forward14 (H : Audit.A3636.claim_14) : Audit.A3636s14.claim_1 := by
  classical
  intro d S gs
  by_cases hd : d = 0
  · subst d
    rw [unique14 (fun i => Fin.elim0 i) _ _ (by
      intro a b
      rintro ⟨i,_⟩
      exact Fin.elim0 i)]
    simp
  letI : Nonempty (Fin d) := ⟨⟨0,Nat.pos_of_ne_zero hd⟩⟩
  by_cases hv : ∀ i, Nonempty (Fin (S i).vertexCount)
  case neg =>
    obtain ⟨i,hi⟩ := not_forall.mp hv
    letI : IsEmpty (Fin (S i).vertexCount) := ⟨fun x => hi ⟨x⟩⟩
    letI : IsEmpty (∀ j, Fin (S j).vertexCount) := ⟨fun x => hi ⟨x i⟩⟩
    rw [empty14]
    exact (prod_eq_zero (mem_univ i) (show bSignedGraph (S i) = 0 from empty14 _ _)).symm
  letI : ∀ i, Nonempty (Fin (S i).vertexCount) := hv
  let P : ∀ i, Matrix (Fin (S i).vertexCount) (Fin (S i).vertexCount) ℝ :=
    fun i => Matrix.of fun x y => if (S i).adj x y then ((S i).sign x y : ℝ) else 0
  have ad : ∀ i x y, (S i).adj x y ↔ P i x y ≠ 0 := by
    intro i x y
    by_cases t : (S i).adj x y
    · rcases (gs i).2.2.1 x y t with e|e <;> simp [P,t,e]
    · simp [P,t]
  have hs : ∀ i x y, (S i).adj x y → P i x y = ((S i).sign x y : ℝ) := fun _ _ _ h => if_pos h
  have g : ∀ i, rdGraph (P i) := by
    intro i
    constructor
    · intro x
      simp [P,(gs i).2.1]
    · intro x y
      by_cases h : (S i).adj x y
      · rw [hs _ _ _ h,hs _ _ _ ((gs i).1 _ _ h),(gs i).2.2.2 _ _ h]
      · have hn := mt ((gs i).1 y x) h
        simp [P,h,hn]
    · intro x y h
      have t := (ad _ _ _).mpr h
      rw [hs _ _ _ t,rdPM]
      exact_mod_cast (gs i).2.2.1 x y t
  exact (bridge14 P g S gs (Equiv.refl _) (fun _ => Equiv.refl _) ad hs).mp
    (H (Fin d) (fun i => Fin (S i).vertexCount) P g)

private theorem back14 (H : Audit.A3636s14.claim_1) : Audit.A3636.claim_14 := by
  intro I _ _ _ X _ _ _ P g
  classical
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let l : ∀ i, Fin (Fintype.card (X (e i))) ≃ X (e i) :=
    fun i => (Fintype.equivFin _).symm
  let S : Fin d → SignedGraphData := fun i =>
    ⟨Fintype.card (X (e i)),fun x y => P (e i) (l i x) (l i y) ≠ 0,
       fun x y => if P (e i) (l i x) (l i y) = 1 then 1 else -1⟩
  have gs : ∀ i, IsValidSignedGraph (S i) := by
    intro i
    refine ⟨?_,fun x h => h ((g _).diag _),?_,?_⟩
    · intro x y h
      simp only [S] at *
      rwa [(g (e i)).sym (l i y) (l i x)]
    · intro x y _
      simp only [S]
      split <;> simp
    · intro x y _
      simp only [S,(g (e i)).sym (l i y) (l i x)]
  have hs : ∀ i x y, (S i).adj x y → P (e i) (l i x) (l i y) = ((S i).sign x y : ℝ) := by
    intro i x y h
    rcases (g (e i)).sign (l i x) (l i y) h with t|t <;> norm_num [S,t]
  exact (bridge14 P g S gs e l (fun _ _ _ => Iff.rfl) hs).mpr (H d S gs)

theorem solution : Audit.A3636.claim_14 ↔ Audit.A3636s14.claim_1 := by
  exact ⟨forward14,back14⟩

end Sub.S3636s14
