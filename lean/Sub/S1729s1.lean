import Mathlib
import Audit.A1729
import Audit.A1729s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1729s1

open Audit.A1729 Audit.A1729s1 Finset

variable {n k : ℕ}

private theorem parity (p : Fin k → ℕ) : oddCount p = k ↔ evenCount p = 0 := by
  have h : oddCount p = k ↔ ∀ i : Fin k, p i % 2 = 1 := by
    unfold oddCount
    have z : (univ : Finset (Fin k)).card = k := by simp
    exact (congrArg (fun t => (univ.filter (fun i => p i % 2 = 1)).card = t) z.symm).to_iff.trans (by rw [card_filter_eq_iff]; simp)
  rw [h,evenCount,card_filter_eq_zero_iff]
  simp only [mem_univ,forall_const]
  exact forall_congr' fun i => by omega

private theorem bound (p : Fin k → ℕ) (n : ℕ) :
    max (Nat.choose (totalVertices p - 2) 2 + 1)
      (sValue p * n - Nat.choose (sValue p + 1) 2 + rValue p) = forestLowerBound n p := by
  unfold sValue epsilon
  simp only [parity]
  rfl

private def reindexE (p : Fin k → ℕ) :
    (Σ i : Fin k, Fin (p i - 1)) ≃ PathEdgeIndex p :=
  Equiv.sigmaCongrRight (fun i =>
    { toFun := fun j => ⟨⟨j.val,by have := j.isLt; omega⟩,by have := j.isLt; simp; omega⟩
      invFun := fun j => ⟨j.1.val,by have := j.2; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

private theorem rbow (p : Fin k → ℕ) (color : Fin n → Fin n → ℕ) (c : CompleteEdge n → ℕ)
    (he : ∀ i j : Fin n, i ≠ j → edgeColor c i j = color i j) :
    IsRainbowLinearForestCopy p n c ↔ rainbowCopy p color := by
  unfold IsRainbowLinearForestCopy rainbowCopy
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  let f := fun e : PathEdgeIndex p => edgeColor c (v ⟨e.1,e.2.1⟩)
      (v ⟨e.1,⟨e.2.1.val+1,e.2.2⟩⟩)
  change (univ.image f).card = _ ↔ _
  rw [← card_univ,card_image_iff,coe_univ,Set.injOn_univ]
  have comp : f ∘ reindexE p = fun e : Σ i, Fin (p i - 1) =>
      color (v (pathEdgeLeft e.1 e.2)) (v (pathEdgeRight e.1 e.2)) := by
    funext e
    change edgeColor c (v (pathEdgeLeft e.1 e.2)) (v (pathEdgeRight e.1 e.2)) = _
    apply he
    intro h
    have b := congrArg (fun j : Σ i, Fin (p i) => j.2.val) (hv h)
    simp [pathEdgeLeft,pathEdgeRight] at b
  rw [← comp]
  constructor
  · exact fun h => h.comp (reindexE p).injective
  · intro h u w e
    obtain ⟨x,rfl⟩ := (reindexE p).surjective u
    obtain ⟨y,rfl⟩ := (reindexE p).surjective w
    exact congrArg _ (h e)

private theorem edgeSym (c : CompleteEdge n → ℕ) (u v : Fin n) :
    edgeColor c u v = edgeColor c v u := by
  rcases lt_trichotomy u v with a|a|a
  · simp [edgeColor,a,a.not_gt]
  · rw [a]
  · simp [edgeColor,a,a.not_gt]

private def pack (g : Fin n → Fin n → ℕ) : CompleteEdge n → ℕ :=
  fun e => g e.val.1 e.val.2

private theorem agreement (g : Fin n → Fin n → ℕ) (symm : ∀ i j, g i j = g j i)
    (u v : Fin n) (h : u ≠ v) : edgeColor (pack g) u v = g u v := by
  rcases lt_or_gt_of_ne h with a|a
  · simp [edgeColor,pack,a]
  · simpa [edgeColor,pack,a,a.not_gt] using symm v u

private theorem enough (g : Fin n → Fin n → ℕ) (symm : ∀ i j, g i j = g j i)
    (d : ℕ) (colors : Fin d → ℕ) (inj : Function.Injective colors)
    (all : ∀ i, ∃ u v, u ≠ v ∧ g u v = colors i) :
    d ≤ numberOfColors (pack g) := by
  have sub : univ.image colors ⊆ univ.image (pack g) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v,h,e⟩ := all i
    rcases lt_or_gt_of_ne h with p|p
    · exact mem_image.mpr ⟨⟨(u,v),p⟩,mem_univ _,e⟩
    · exact mem_image.mpr ⟨⟨(v,u),p⟩,mem_univ _,(symm v u).trans e⟩
  simpa [numberOfColors,card_image_of_injective _ inj] using card_le_card sub

private def counts (p : Fin k → ℕ) (n : ℕ) : Set ℕ :=
  {m | ∃ c : CompleteEdge n → ℕ, numberOfColors c = m ∧ ¬ IsRainbowLinearForestCopy p n c}

private theorem bdd (p : Fin k → ℕ) (n : ℕ) : BddAbove (counts p n) := by
  refine ⟨Fintype.card (CompleteEdge n),?_⟩
  rintro _ ⟨c,rfl,_⟩
  exact card_image_le.trans (card_univ.le)

private theorem achieved (p : Fin k → ℕ) (n : ℕ)
    (h : forestLowerBound n p ≤ arLinearForest p n) :
    arLinearForest p n ∈ counts p n := by
  change sSup (counts p n) ∈ counts p n
  apply Nat.sSup_mem _ (bdd p n)
  by_contra e
  change forestLowerBound n p ≤ sSup (counts p n) at h
  have pos : 0 < forestLowerBound n p := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  rw [Set.not_nonempty_iff_eq_empty.mp e] at h
  simp at h
  omega

theorem solution : Audit.A1729.claim_1 ↔ Audit.A1729s1.claim_1 := by
  constructor
  · intro h k p n hk hp hn
    rw [bound]
    obtain ⟨g,s,t,c,ci,r⟩ := h n k p hk hp hn
    apply (enough g s _ c ci r).trans
    apply le_csSup (bdd p n)
    exact ⟨pack g,rfl,fun z => t ((rbow p g _ (agreement g s)).mp z)⟩
  · intro h n k p hk hp hn
    have low := h k p n hk hp hn
    rw [bound] at low
    obtain ⟨c,e,x⟩ := achieved p n low
    refine ⟨edgeColor c,edgeSym c,fun z => x ((rbow p _ c (fun _ _ _ => rfl)).mpr z),?_⟩
    let S := (univ : Finset (CompleteEdge n)).image c
    have hm : forestLowerBound n p ≤ S.card := low.trans e.symm.le
    let u := S.orderEmbOfFin rfl
    refine ⟨fun i => u (Fin.castLE hm i),?_ ,?_⟩
    · intro a b f
      exact Fin.ext (congrArg (fun x : Fin S.card => x.val) (u.injective f))
    · intro i
      obtain ⟨⟨⟨a,b⟩,d⟩,_,g⟩ := mem_image.mp (orderEmbOfFin_mem S rfl (Fin.castLE hm i))
      refine ⟨a,b,ne_of_lt d,?_⟩
      rw [edgeColor,dif_pos d]
      exact g

end Sub.S1729s1
