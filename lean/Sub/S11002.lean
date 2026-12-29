import Mathlib
import Audit.A3076

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11002

open Audit.A3076 Finset
open scoped Classical BigOperators

noncomputable def shJ {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb α) (f : α → β) : ℝ :=
  ∑ x, μ.p x * Real.log ((pushDist μ f).p (f x))

noncomputable def shG {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (μ : FinProb (V → W)) (A : Finset V) : ℝ :=
  A.card * Real.log (Fintype.card W) + shJ μ (resSub A)

def ShGood {k : ℕ} {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (M : BHypergraph V) (G : KHypergraph k W) (μ : FinProb (V → W)) : Prop :=
  (∀ e ∈ M.edges, k ≤ e.card ∧ (e.card = k →
    (∀ φ, 0 < μ.p φ → e.image φ ∈ G.edges) ∧ shG μ e ≤ -Real.log (kEdgeDensity G))) ∧
  (∀ p ∈ M.rel, shG μ (p.1 ∪ p.2) + shG μ (p.1 ∩ p.2) = shG μ p.1 + shG μ p.2)

theorem sePull {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb α) (f : α → β) (g : β → ℝ) :
    (∑ y, (pushDist μ f).p y * g y) = ∑ x, μ.p x * g (f x) := by
  rw [← sum_fiberwise_of_maps_to (g := f) (s := univ) (t := univ)
    (fun _ _ => mem_univ _) (fun x => μ.p x * g (f x))]
  refine sum_congr rfl fun y _ => ?_
  rw [pushDist,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem seComp {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (μ : FinProb α) (f : α → β) (g : β → γ) (z : γ) :
    (pushDist (pushDist μ f) g).p z = (pushDist μ (g ∘ f)).p z := by
  simpa only [mul_ite,mul_one,mul_zero,← sum_filter,pushDist,Function.comp_apply] using
    sePull μ f (fun y => if g y = z then 1 else 0)

theorem seEq {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (μ : FinProb α) (f : α → β) (g : α → γ)
    (h : ∀ x y, f x = f y ↔ g x = g y) : shJ μ f = shJ μ g := by
  unfold shJ pushDist
  simp only [h]

theorem sePos {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb α) (f : α → β) {x : α} (hx : 0 < μ.p x) :
    0 < (pushDist μ f).p (f x) :=
  hx.trans_le (Finset.single_le_sum (fun y _ => μ.nonneg y) (by simp))

theorem seGibbs {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb α) (f : α → β) (ν : FinProb β) (h : ∀ x, 0 < μ.p x → 0 < ν.p (f x)) :
    (∑ x, μ.p x * Real.log (ν.p (f x))) ≤ shJ μ f := by
  let ρ := pushDist μ f
  have aux (y : β) :
      ρ.p y * Real.log (ν.p y) ≤ ρ.p y * Real.log (ρ.p y) + (ν.p y - ρ.p y) := by
    rcases (ρ.nonneg y).eq_or_lt with h0|hy
    · simpa only [← h0,zero_mul,sub_zero,zero_add] using ν.nonneg y
    have hz : 0 < ν.p y := by
      by_contra! bad
      apply hy.ne'
      exact sum_eq_zero fun x hx =>
        (μ.nonneg x).eq_or_lt.elim Eq.symm fun hx' =>
          (bad.not_gt ((mem_filter.mp hx).2 ▸ h x hx')).elim
    have le := Real.log_le_sub_one_of_pos (div_pos hz hy)
    rw [Real.log_div hz.ne' hy.ne'] at le
    have res := mul_le_mul_of_nonneg_left le hy.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hy.ne',mul_one] at res
    linarith only [res]
  have tot := sum_le_sum (s := univ) fun y _ => aux y
  rw [sum_add_distrib,sum_sub_distrib,ν.sum_eq,ρ.sum_eq,sub_self,add_zero] at tot
  unfold shJ
  rw [← sePull μ f (fun y => Real.log (ν.p y)),← sePull μ f (fun y => Real.log (ρ.p y))]
  exact tot

theorem shAll {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (μ : FinProb (V → W)) :
    shG μ univ = Fintype.card V * Real.log (Fintype.card W) + ∑ φ, μ.p φ * Real.log (μ.p φ) := by
  have inj : Function.Injective (resSub (univ : Finset V) (W := W)) :=
    fun f g h => funext fun v => congrFun h ⟨v,mem_univ v⟩
  have eq (φ : V → W) : univ.filter (fun ψ => resSub univ ψ = resSub univ φ) = {φ} := by
    ext ψ
    simp [inj.eq_iff]
  simp only [shG,shJ,card_univ,pushDist,eq,sum_singleton]

theorem shNonneg {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (μ : FinProb (V → W)) (A : Finset V) : 0 ≤ shG μ A := by
  have ne : Nonempty (V → W) := by
    by_contra! ht
    simpa using μ.sum_eq
  have : Nonempty (↥A → W) := ne.map (resSub A)
  have h := seGibbs μ (resSub A) (unifDist _) (fun _ _ =>
    div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos))
  simp only [unifDist,← sum_mul,μ.sum_eq,one_mul,one_div,Real.log_inv,Fintype.card_fun,
    Fintype.card_coe,Nat.cast_pow,Real.log_pow] at h
  exact neg_le_iff_add_nonneg'.mp h

theorem shEmpty {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (μ : FinProb (V → W)) : shG μ ∅ = 0 := by
  have eq (φ ψ : V → W) : resSub (∅ : Finset V) φ = resSub ∅ ψ := by
    ext ⟨v,hv⟩
    simp at hv
  have all (φ : V → W) : univ.filter (fun ψ => resSub ∅ ψ = resSub ∅ φ) = univ :=
    filter_true_of_mem fun ψ _ => eq ψ φ
  simp [shG,shJ,pushDist,all,μ.sum_eq]

theorem shImage {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq W]
    (μ : FinProb (V → W)) (i : U → V) (hi : Function.Injective i) (A : Finset U) :
    shG (vertexFactor μ i) A = shG μ (A.image i) := by
  let f := fun φ : V → W => φ ∘ i
  have id : shJ (vertexFactor μ i) (resSub A) = shJ μ (resSub A ∘ f) := by
    unfold vertexFactor shJ
    rw [sePull μ f (fun y => Real.log ((pushDist (pushDist μ f) (resSub A)).p (resSub A y)))]
    simp only [seComp,Function.comp_apply,f]
  rw [shG,shG,card_image_of_injective _ hi,id]
  refine congrArg (_ + ·) (seEq μ _ _ ?_)
  intro φ ψ
  constructor
  · intro h
    funext ⟨v,hv⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact congrFun h ⟨u,hu⟩
  · intro h
    funext u
    exact congrFun h ⟨i u,mem_image_of_mem i u.property⟩


theorem seJoint {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (μ : FinProb α) (f : α → β) (g : α → γ) (u : β → δ) (v : γ → δ)
    (h : ∀ x, u (f x) = v (g x)) :
    shJ μ f + shJ μ g ≤ shJ μ (fun x => (f x,g x)) + shJ μ (u ∘ f) := by
  let U := pushDist μ f
  let V := pushDist μ g
  let Z := pushDist μ (u ∘ f)
  have h₁ : IsMeasPres U Z u := fun z => (seComp μ f u z).symm
  have h₂ : IsMeasPres V Z v := by
    have he : u ∘ f = v ∘ g := funext h
    unfold Z
    rw [he]
    exact fun z => (seComp μ g v z).symm
  let ν := condIndep U V Z u v h₁ h₂
  let F : α → Fiber u v := fun x => ⟨(f x,g x),h x⟩
  have poslog (x) (hx : 0 < μ.p x) :
      0 < ν.p (F x) ∧ Real.log (ν.p (F x)) =
        Real.log (U.p (f x)) + Real.log (V.p (g x)) - Real.log (Z.p ((u ∘ f) x)) := by
    have hU : 0 < U.p (f x) := sePos μ f hx
    have hV : 0 < V.p (g x) := sePos μ g hx
    have hZ : 0 < Z.p (u (f x)) := sePos μ (u ∘ f) hx
    have hν : ν.p (F x) = U.p (f x)*V.p (g x)/Z.p (u (f x)) := ite_eq_right hZ.ne'
    rw [hν, Real.log_div (mul_pos hU hV).ne' hZ.ne', Real.log_mul hU.ne' hV.ne']
    exact ⟨div_pos (mul_pos hU hV) hZ,rfl⟩
  have gbs := seGibbs μ F ν fun x hx => (poslog x hx).1
  have eq : shJ μ F = shJ μ (fun x => (f x,g x)) := seEq μ F _ fun _ _ => Subtype.ext_iff
  rw [eq] at gbs
  rw [← sub_le_iff_le_add]
  refine le_trans (le_of_eq ?_) gbs
  unfold shJ
  rw [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.nonneg x).eq_or_lt with h0|hx
  · simp only [← h0,zero_mul,zero_add,sub_zero]
  · rw [(poslog x hx).2,mul_sub,mul_add]

theorem shSuper {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (μ : FinProb (V → W)) (A B : Finset V) :
    shG μ A + shG μ B ≤ shG μ (A ∪ B) + shG μ (A ∩ B) := by
  let u : (↥A → W) → (↥(A ∩ B) → W) := fun f i => f ⟨i.val,(mem_inter.mp i.property).1⟩
  let v : (↥B → W) → (↥(A ∩ B) → W) := fun f i => f ⟨i.val,(mem_inter.mp i.property).2⟩
  have le := seJoint μ (resSub A) (resSub B) u v (fun _ => rfl)
  have eq : shJ μ (fun x => (resSub A x,resSub B x)) = shJ μ (resSub (A ∪ B)) := by
    apply seEq
    intro f g
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨ha,hb⟩
      funext i
      rcases mem_union.mp i.property with hi|hi
      · exact congrFun ha ⟨i.val,hi⟩
      · exact congrFun hb ⟨i.val,hi⟩
    · intro h
      exact ⟨funext fun i => congrFun h ⟨i.val,mem_union_left _ i.property⟩,
        funext fun i => congrFun h ⟨i.val,mem_union_right _ i.property⟩⟩
  rw [eq] at le
  change shJ μ (resSub A) + shJ μ (resSub B) ≤
    shJ μ (resSub (A ∪ B)) + shJ μ (resSub (A ∩ B)) at le
  have hc : ((A ∪ B).card:ℝ)+(A ∩ B).card = (A.card:ℝ)+B.card := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  unfold shG
  linarith only [le,congrArg (fun t : ℝ => t*Real.log (Fintype.card W)) hc]

theorem sgMarg {Ω X Y Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Z]
    (ν : FinProb Ω) (μ : FinProb X) (η : FinProb Y) (ζ : FinProb Z)
    (a : Ω → X) (b : Ω → Y) (f : X → Z) (g : Y → Z)
    (hf : pushDist μ f = ζ) (hg : pushDist η g = ζ)
    (hc : ∀ w, f (a w) = g (b w))
    (hi : ∀ u v, a u = a v → b u = b v → u = v)
    (hs : ∀ x y, f x = g y → ∃ w, a w = x ∧ b w = y)
    (hp : ∀ w, ν.p w = μ.p (a w) * η.p (b w) / ζ.p (f (a w))) :
    pushDist ν a = μ := by
  suffices h : (pushDist ν a).p = μ.p by
    generalize pushDist ν a = ξ at h ⊢
    cases ξ
    cases μ
    congr
  funext x
  have he : (pushDist ν a).p x =
      ∑ y ∈ univ.filter (fun y => g y = f x), μ.p x * η.p y / ζ.p (f x) := by
    unfold pushDist
    dsimp only
    refine sum_bij (fun w _ => b w) ?_ ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _,(hc w).symm.trans (congrArg f (mem_filter.mp hw).2)⟩
    · intro u hu v hv huv
      exact hi u v ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) huv
    · intro y hy
      obtain ⟨w,hw,hy'⟩ := hs x y (mem_filter.mp hy).2.symm
      exact ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,hy'⟩
    · intro w hw
      rw [hp,(mem_filter.mp hw).2]
  have hz : (∑ y ∈ univ.filter (fun y => g y = f x), η.p y) = ζ.p (f x) :=
    congrArg (fun d => d.p (f x)) hg
  rw [he,← sum_div,← mul_sum,hz]
  by_cases h : ζ.p (f x) = 0
  · have hle : μ.p x ≤ ζ.p (f x) := by
      rw [← hf]
      exact single_le_sum (fun t _ => μ.nonneg t) (mem_filter.mpr ⟨mem_univ x,rfl⟩)
    rw [h,div_zero]
    exact le_antisymm (μ.nonneg x) (hle.trans_eq h)
  exact mul_div_cancel_right₀ _ h

theorem sgPull {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : FinProb X) (η : FinProb Y) (f : X → Y) (h : pushDist μ f = η) (g : Y → ℝ) :
    (∑ y, η.p y * g y) = ∑ x, μ.p x * g (f x) := by
  rw [← h, sePull]

noncomputable def sgH {X : Type} [Fintype X] (μ : FinProb X) : ℝ :=
  ∑ x, μ.p x * Real.log (μ.p x)

theorem sgEntropy {Ω X Y Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (ν : FinProb Ω) (μ : FinProb X) (η : FinProb Y) (ζ : FinProb Z)
    (a : Ω → X) (b : Ω → Y) (f : X → Z)
    (ha : pushDist ν a = μ) (hb : pushDist ν b = η) (hf : pushDist μ f = ζ)
    (hp : ∀ w, ν.p w = μ.p (a w) * η.p (b w) / ζ.p (f (a w))) :
    sgH ν + sgH ζ = sgH μ + sgH η := by
  unfold sgH
  rw [sgPull μ ζ f hf (fun z => Real.log (ζ.p z)),
    sgPull ν μ a ha (fun x => Real.log (ζ.p (f x))),
    sgPull ν μ a ha (fun x => Real.log (μ.p x)),
    sgPull ν η b hb (fun y => Real.log (η.p y)),← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : ν.p w = 0
  · simp [hw]
  have hx : μ.p (a w) ≠ 0 := fun h => hw (by rw [hp,h,zero_mul,zero_div])
  have hy : η.p (b w) ≠ 0 := fun h => hw (by rw [hp,h,mul_zero,zero_div])
  have hz : ζ.p (f (a w)) ≠ 0 := fun h => hw (by rw [hp,h,div_zero])
  rw [← mul_add, ← mul_add]
  apply congrArg (fun t => ν.p w * t)
  rw [hp,Real.log_div (mul_ne_zero hx hy) hz,Real.log_mul hx hy,sub_add_cancel]

theorem sgLaw {V₁ V₂ F W : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F] [Fintype W]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F] [DecidableEq W]
    (μ₁ : FinProb (V₁ → W)) (μ₂ : FinProb (V₂ → W))
    (i : F → V₁) (j : F → V₂) (hj : Function.Injective j)
    (hjoint : vertexFactor μ₁ i = vertexFactor μ₂ j) :
    ∃ ν : FinProb (GlueVert (V₁ := V₁) j → W),
      vertexFactor ν (glueInl j) = μ₁ ∧ vertexFactor ν (glueInr i j) = μ₂ ∧
      sgH ν + sgH (vertexFactor μ₁ i) = sgH μ₁ + sgH μ₂ := by
  let ν := coupleDist μ₁ μ₂ i j hj hjoint
  let e := glueFuncEquiv (W := W) i j hj
  let a := fun ψ : GlueVert (V₁ := V₁) j → W => ψ ∘ glueInl j
  let b := fun ψ : GlueVert (V₁ := V₁) j → W => ψ ∘ glueInr i j
  let f := fun x : V₁ → W => x ∘ i
  let g := fun y : V₂ → W => y ∘ j
  let ζ := vertexFactor μ₁ i
  have hc (w) : f (a w) = g (b w) := (e w).property
  have hin (u v) (h : a u = a v) (h' : b u = b v) : u = v :=
    e.injective (Subtype.ext (Prod.ext h h'))
  have hs (x y) (h : f x = g y) : ∃ w, a w = x ∧ b w = y := by
    obtain ⟨w,hw⟩ := e.surjective ⟨(x,y),h⟩
    exact ⟨w,congrArg (fun t => t.val.1) hw,congrArg (fun t => t.val.2) hw⟩
  have hp (w) : ν.p w = μ₁.p (a w) * μ₂.p (b w) / ζ.p (f (a w)) := by
    change (if ζ.p (f (a w)) = 0 then 0 else μ₁.p (a w) * μ₂.p (b w) / ζ.p (f (a w))) = _
    split
    · rename_i h
      rw [h,div_zero]
    · rfl
  have h₁ := sgMarg ν μ₁ μ₂ ζ a b f g rfl hjoint.symm hc hin hs hp
  have h₂ : pushDist ν b = μ₂ := by
    refine sgMarg ν μ₂ μ₁ ζ b a g f hjoint.symm rfl (fun w => (hc w).symm)
      (fun u v h h' => hin u v h' h) ?_ ?_
    · intro y x h
      obtain ⟨w,ha,hb⟩ := hs x y h.symm
      exact ⟨w,hb,ha⟩
    · intro w
      rw [hp,hc,mul_comm]
  exact ⟨ν,h₁,h₂,sgEntropy ν μ₁ μ₂ ζ a b f h₁ h₂ rfl hp⟩

theorem sgRestrict {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (ν : FinProb (V → W)) (S T X Y : Finset V)
    (hX : X ⊆ S) (hY : Y ⊆ T) (hc : S ∩ T ⊆ X ∩ Y)
    (he : shG ν (S ∪ T) + shG ν (S ∩ T) = shG ν S + shG ν T) :
    shG ν (X ∪ Y) + shG ν (X ∩ Y) = shG ν X + shG ν Y := by
  have h₁ := shSuper ν (X ∪ Y) S
  have h₂ := shSuper ν (S ∪ Y) T
  have hXS : (X ∪ Y) ∩ S = X := by
    ext v
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨h,hs⟩ => h.elim id (fun hy => (mem_inter.mp
      (hc (mem_inter.mpr ⟨hs,hY hy⟩))).1),fun h => ⟨Or.inl h,hX h⟩⟩
  have hYT : (S ∪ Y) ∩ T = Y := by
    ext v
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨h,ht⟩ => h.elim (fun hs => (mem_inter.mp
      (hc (mem_inter.mpr ⟨hs,ht⟩))).2) id,fun h => ⟨Or.inr h,hY h⟩⟩
  rw [hXS,union_comm X Y,union_assoc,union_eq_right.mpr hX,union_comm Y S,union_comm Y X] at h₁
  rw [hYT,union_assoc,union_eq_right.mpr hY] at h₂
  refine le_antisymm ?_ (shSuper ν X Y)
  rw [show X ∩ Y = S ∩ T from Subset.antisymm (inter_subset_inter hX hY) hc]
  linarith only [h₁,h₂,he]

theorem sgMaps {V₁ V₂ F : Type} [Fintype V₁] [Fintype V₂] [Fintype F]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F]
    (i : F → V₁) (j : F → V₂) (hi : Function.Injective i) (hj : Function.Injective j) :
    let a := glueInl (V₁ := V₁) j
    let b := glueInr i j
    Function.Injective a ∧ Function.Injective b ∧ univ.image a ∪ univ.image b = univ ∧
      ∀ A : Finset V₁, univ.image i ⊆ A → ∀ B : Finset V₂, univ.image j ⊆ B →
        A.image a ∩ B.image b = (univ.image i).image a := by
  intro a b
  have ha : Function.Injective a := Sum.inl_injective
  have hc (x : F) : b (j x) = a (i x) :=
    (congrFun ((glueFuncEquiv i j hj id).property) x).symm
  have hd (v : V₂) (h : v ∉ univ.image j) : b v = Sum.inr ⟨v,h⟩ := by
    simp only [b,glueInr,dite_eq_right h]
  refine ⟨ha,?_,?_,?_⟩
  · intro v w h
    by_cases hv : v ∈ univ.image j
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      rw [hc] at h
      by_cases hw : w ∈ univ.image j
      · obtain ⟨y,_,rfl⟩ := mem_image.mp hw
        rw [hc] at h
        exact congrArg j (hi (ha h))
      rw [hd _ hw] at h
      exact absurd h Sum.inl_ne_inr
    rw [hd _ hv] at h
    by_cases hw : w ∈ univ.image j
    · obtain ⟨y,_,rfl⟩ := mem_image.mp hw
      rw [hc] at h
      exact absurd h Sum.inr_ne_inl
    rw [hd _ hw] at h
    exact congrArg Subtype.val (Sum.inr.inj h)
  · apply eq_univ_of_forall
    rintro (u|v)
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨u,mem_univ _,rfl⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨v.val,mem_univ _,hd _ v.property⟩))
  · intro A hA B hB
    ext z
    constructor
    · intro h
      obtain ⟨hl,hr⟩ := mem_inter.mp h
      obtain ⟨u,_,rfl⟩ := mem_image.mp hl
      obtain ⟨v,_,he⟩ := mem_image.mp hr
      by_cases hv : v ∈ univ.image j
      · obtain ⟨x,_,rfl⟩ := mem_image.mp hv
        exact mem_image.mpr ⟨i x,mem_image_of_mem i (mem_univ _),(hc x).symm.trans he⟩
      rw [hd _ hv] at he
      exact absurd he Sum.inr_ne_inl
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      exact mem_inter.mpr
        ⟨mem_image_of_mem a (hA (mem_image_of_mem i (mem_univ x))),
          mem_image.mpr ⟨j x,hB (mem_image_of_mem j (mem_univ x)),hc x⟩⟩

theorem shGlue {V₁ V₂ F W : Type}
    [Fintype V₁] [Fintype V₂] [Fintype F] [Fintype W]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq F] [DecidableEq W]
    (μ₁ : FinProb (V₁ → W)) (μ₂ : FinProb (V₂ → W))
    (i : F → V₁) (j : F → V₂) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjoint : vertexFactor μ₁ i = vertexFactor μ₂ j) :
    ∃ ν : FinProb (GlueVert (V₁ := V₁) j → W),
      vertexFactor ν (glueInl j) = μ₁ ∧ vertexFactor ν (glueInr i j) = μ₂ ∧
      ∀ A : Finset V₁, univ.image i ⊆ A → ∀ B : Finset V₂, univ.image j ⊆ B →
      let X := A.image (glueInl j)
      let Y := B.image (glueInr i j)
      shG ν (X ∪ Y) + shG ν (X ∩ Y) = shG ν X + shG ν Y := by
  obtain ⟨ν,h₁,h₂,hEnt⟩ := sgLaw μ₁ μ₂ i j hj hjoint
  obtain ⟨ha,hb,hU,hI⟩ := sgMaps i j hi hj
  let a := glueInl (V₁ := V₁) j
  let b := glueInr i j
  let S := univ.image a
  let T := univ.image b
  have hJ : S ∩ T = (univ.image i).image a := hI _ (subset_univ _) _ (subset_univ _)
  have hcard : Fintype.card (GlueVert (V₁ := V₁) j) + Fintype.card F =
      Fintype.card V₁ + Fintype.card V₂ := by
    have hh := card_union_add_card_inter S T
    rw [hJ,show S ∪ T = univ from hU,card_image_of_injective _ ha,
      card_image_of_injective _ hi] at hh
    unfold S T at hh
    rwa [card_image_of_injective _ ha,card_image_of_injective _ hb,
      card_univ,card_univ,card_univ,card_univ] at hh
  have hfull : shG ν (S ∪ T) + shG ν (S ∩ T) = shG ν S + shG ν T := by
    rw [show S ∪ T = univ from hU,hJ,← shImage ν a ha (univ.image i),h₁,
      ← shImage μ₁ i hi univ]
    unfold S T
    rw [← shImage ν a ha univ,← shImage ν b hb univ,h₁,h₂,shAll,shAll,shAll,shAll]
    have hh := congrArg (fun m : ℕ => (m:ℝ) * Real.log (Fintype.card W)) hcard
    simp only [Nat.cast_add,add_mul] at hh
    unfold sgH at hEnt
    linarith only [hh,hEnt]
  refine ⟨ν,h₁,h₂,?_⟩
  intro A hA B hB X Y
  refine sgRestrict ν S T X Y (image_mono a (subset_univ A)) (image_mono b (subset_univ B)) ?_ hfull
  exact (hJ.trans (hI A hA B hB).symm).subset

def siE {k : ℕ} {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : KHypergraph k W) (μ : FinProb (V → W)) (e : Finset V) : Prop :=
  k ≤ e.card ∧ (e.card = k →
    (∀ φ, 0 < μ.p φ → e.image φ ∈ G.edges) ∧ shG μ e ≤ -Real.log (kEdgeDensity G))

def siR {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (μ : FinProb (V → W)) (A B : Finset V) : Prop :=
  shG μ (A ∪ B) + shG μ (A ∩ B) = shG μ A + shG μ B

theorem siEdge {k : ℕ} {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq W] (G : KHypergraph k W)
    (μ : FinProb (V → W)) (i : U → V) (hi : Function.Injective i) (e : Finset U) :
    siE G (vertexFactor μ i) e ↔ siE G μ (e.image i) := by
  unfold siE
  rw [shImage μ i hi, card_image_of_injective e hi]
  refine and_congr_right' (imp_congr_right (fun _ => and_congr_left' ?_))
  constructor
  · intro h φ hφ
    rw [image_image]
    exact h (φ ∘ i) (hφ.trans_le (single_le_sum (fun x _ => μ.nonneg x)
      (mem_filter.mpr ⟨mem_univ φ,rfl⟩)))
  · intro h ψ hψ
    unfold vertexFactor pushDist at hψ
    obtain ⟨φ,hφ,hp⟩ := (sum_pos_iff_of_nonneg (fun x _ => μ.nonneg x)).mp hψ
    rw [← (mem_filter.mp hφ).2, ← image_image]
    exact h φ hp

theorem siRel {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq W]
    (μ : FinProb (V → W)) (i : U → V) (hi : Function.Injective i) (A B : Finset U) :
    siR (vertexFactor μ i) A B ↔ siR μ (A.image i) (B.image i) := by
  simp only [siR, shImage μ i hi, image_union, image_inter _ _ hi]

theorem siBack {k : ℕ} {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq W]
    {M : BHypergraph V} {G : KHypergraph k W} {μ : FinProb (V → W)} (hm : ShGood M G μ)
    (N : BHypergraph U) (i : U → V) (hi : Function.Injective i)
    (he : ∀ e ∈ N.edges, e.image i ∈ M.edges)
    (hr : ∀ p ∈ N.rel, (p.1.image i, p.2.image i) ∈ M.rel) :
    ShGood N G (vertexFactor μ i) := by
  change (∀ e ∈ M.edges, siE G μ e) ∧ (∀ p ∈ M.rel, siR μ p.1 p.2) at hm
  change (∀ e ∈ N.edges, siE G (vertexFactor μ i) e) ∧
    (∀ p ∈ N.rel, siR (vertexFactor μ i) p.1 p.2)
  exact ⟨fun e h => (siEdge G μ i hi e).mpr (hm.1 (e.image i) (he e h)),
    fun p h => (siRel μ i hi p.1 p.2).mpr (hm.2 (p.1.image i, p.2.image i) (hr p h))⟩

theorem siIso {k : ℕ} {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq W]
    {M : BHypergraph V} {N : BHypergraph U} {G : KHypergraph k W}
    (hi : BHypergraphIso M N) (hm : ∃ μ, ShGood M G μ) : ∃ ν, ShGood N G ν := by
  obtain ⟨μ,hμ⟩ := hm
  obtain ⟨i,he,hr⟩ := hi
  have hinv (A : Finset V) : (A.image i).image i.symm = A := by
    rw [image_image]
    simp
  refine ⟨vertexFactor μ i.symm,siBack hμ N i.symm i.symm.injective ?_ ?_⟩
  · intro e h
    rw [← he] at h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rwa [hinv]
  · intro p h
    rw [← hr] at h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    simpa only [hinv] using hab

theorem siSub {k : ℕ} {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {M : BHypergraph V} {G : KHypergraph k W} {μ : FinProb (V → W)}
    (hm : ShGood M G μ) (L : Finset V) :
    ShGood (subBHypergraph M L) G (vertexFactor μ (fun x : ↥L => x.val)) := by
  have he (A : Finset V) (ha : A ⊆ L) :
      (univ.filter (fun x : ↥L => x.val ∈ A)).image Subtype.val = A := by
    ext v
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · exact fun hv => ⟨⟨v,ha hv⟩,hv,rfl⟩
  apply siBack hm _ _ Subtype.val_injective
  · intro e h
    simp only [subBHypergraph,mem_image,mem_filter] at h
    obtain ⟨a,⟨ha,hsub⟩,rfl⟩ := h
    rwa [he a hsub]
  · intro p h
    simp only [subBHypergraph,mem_image,mem_filter] at h
    obtain ⟨⟨a,b⟩,⟨hab,ha,hb⟩,rfl⟩ := h
    simpa only [he a ha, he b hb] using hab

theorem siJoint {V U F W : Type} [Fintype V] [Fintype U] [Fintype F] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq F] [DecidableEq W]
    (μ : FinProb (V → W)) (i : U → V) (j : F → U) :
    vertexFactor (vertexFactor μ i) j = vertexFactor μ (i ∘ j) := by
  suffices h : (vertexFactor (vertexFactor μ i) j).p = (vertexFactor μ (i ∘ j)).p by
    generalize vertexFactor (vertexFactor μ i) j = a at h ⊢
    generalize vertexFactor μ (i ∘ j) = b at h ⊢
    cases a
    cases b
    simp only [FinProb.mk.injEq]
    exact h
  funext z
  dsimp only [vertexFactor,pushDist]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_biUnion,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · exact fun hx => ⟨x ∘ i,hx,rfl⟩
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab ((mem_filter.mp hxa).2.symm.trans (mem_filter.mp hxb).2)

theorem siInj {V U F : Type} [Fintype F] [DecidableEq U]
    (i : F → V) (j : F → U) (hi : Function.Injective i) :
    Function.Injective (glueInr i j) := by
  intro x y h
  unfold glueInr at h
  split at h <;> split at h
  · rename_i hx hy
    have he := hi (Sum.inl.inj h)
    exact (Classical.choose_spec (mem_image.mp hx)).2.symm.trans
      ((congrArg j he).trans (Classical.choose_spec (mem_image.mp hy)).2)
  · contradiction
  · contradiction
  · exact congrArg Subtype.val (Sum.inr.inj h)

theorem siLift {k : ℕ} {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq W]
    {M : BHypergraph U} {G : KHypergraph k W} {μ : FinProb (U → W)}
    (hm : ShGood M G μ) (ν : FinProb (V → W)) (i : U → V) (hi : Function.Injective i)
    (h : vertexFactor ν i = μ) :
    (∀ e ∈ M.edges, siE G ν (e.image i)) ∧
    (∀ p ∈ M.rel, siR ν (p.1.image i) (p.2.image i)) := by
  subst μ
  exact ⟨fun e he => (siEdge G ν i hi e).mp (hm.1 e he),
    fun p hp => (siRel ν i hi p.1 p.2).mp (hm.2 p hp)⟩

theorem siEnlarge {k : ℕ} {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : KHypergraph k W} {μ : FinProb (V → W)} {A B : Finset V}
    (ha : siE G μ A) (h : A ⊆ B) : siE G μ B := by
  refine ⟨ha.1.trans (card_le_card h), fun hb => ?_⟩
  have he := eq_of_subset_of_card_le h (hb.le.trans ha.1)
  subst B
  exact ha.2 hb

theorem siGlue {k : ℕ} {V U F W : Type} [Fintype V] [Fintype U] [Fintype F] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq F] [DecidableEq W]
    {M : BHypergraph V} {N : BHypergraph U} {G : KHypergraph k W}
    {μ : FinProb (V → W)} {ν : FinProb (U → W)}
    (hm : ShGood M G μ) (hn : ShGood N G ν)
    (i : F → V) (j : F → U) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjoint : vertexFactor μ i = vertexFactor ν j) :
    ∃ ρ, ShGood (glueStar M N i j) G ρ := by
  obtain ⟨ρ,h₁,h₂,h₃⟩ := shGlue μ ν i j hi hj hjoint
  obtain ⟨he₁,hr₁⟩ := siLift hm ρ (glueInl j) Sum.inl_injective h₁
  obtain ⟨he₂,hr₂⟩ := siLift hn ρ (glueInr i j) (siInj i j hi) h₂
  refine ⟨ρ,?_,?_⟩
  · intro e he
    change siE G ρ e
    simp only [glueStar,mem_union,mem_image,mem_product,mem_filter] at he
    rcases he with (⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩) | ⟨⟨a,b⟩,⟨⟨ha,_⟩,_⟩,rfl⟩
    · exact he₁ a ha
    · exact he₂ b hb
    · exact siEnlarge (he₁ a ha) subset_union_left
  · intro p hp
    change siR ρ p.1 p.2
    simp only [glueStar,mem_union,mem_image,mem_product,mem_filter] at hp
    rcases hp with (⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩) |
      ⟨⟨a,b⟩,⟨⟨_,ha⟩,⟨_,hb⟩⟩,rfl⟩ | ⟨_,⟨⟨a,b⟩,⟨⟨_,ha⟩,⟨_,hb⟩⟩,rfl⟩,rfl⟩
    · exact hr₁ a ha
    · exact hr₂ b hb
    · exact h₃ a ha b hb
    · change siR ρ (b.image (glueInr i j)) (a.image (glueInl j))
      unfold siR
      rw [union_comm, inter_comm, add_comm (shG ρ (b.image (glueInr i j)))]
      exact h₃ a ha b hb

theorem shExist {k : ℕ} {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : KHypergraph k W) (base : ∃ μ, ShGood (trivialKReflComplex k) G μ)
    (M : BHypergraph V) (hM : IsKReflComplex k M) : ∃ μ, ShGood M G μ := by
  induction hM with
  | trivial _ hi => exact siIso hi base
  | @step V U _ _ _ _ M _ L _ X hx N hi ih =>
    obtain ⟨μ,hμ⟩ := ih
    apply siIso hi
    let i : ↥X → V := fun x => x.val
    let j : ↥X → ↥L := fun x => ⟨x.val,hx x.property⟩
    have hj : Function.Injective j :=
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥L → V) h)
    exact siGlue hμ (siSub hμ L) i j Subtype.val_injective hj
      (siJoint μ (fun y : ↥L => y.val) j).symm

noncomputable def shFlat {α : Type} [Fintype α] (S : Finset α) (h : S.Nonempty) : FinProb α where
  p := fun x => if x ∈ S then (S.card:ℝ)⁻¹ else 0
  nonneg := fun _ => by split <;> positivity
  sum_eq := by
    have hp : (S.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp]

theorem shMean {α : Type} [Fintype α] (S : Finset α) (h : S.Nonempty)
    (μ : FinProb α) (hs : ∀ x, 0 < μ.p x → x ∈ S) :
    (∑ x, μ.p x * Real.log ((shFlat S h).p x)) = -Real.log S.card := by
  calc
    _ = ∑ x, μ.p x * (-Real.log S.card) := by
      refine sum_congr rfl fun x _ => ?_
      rcases (μ.nonneg x).eq_or_lt with hx|hx
      · rw [← hx,zero_mul,zero_mul]
      · simp [shFlat,hs x hx]
    _ = _ := by rw [← sum_mul,μ.sum_eq,one_mul]

theorem shScale {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (S : Finset (V → W)) (h : S.Nonempty) :
    -Real.log ((S.card:ℝ) / (Fintype.card W:ℝ) ^ Fintype.card V) =
    Fintype.card V * Real.log (Fintype.card W) - Real.log S.card := by
  have ha : (S.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  have hb : (0:ℝ) < (Fintype.card W:ℝ) ^ Fintype.card V := by
    rw [← Nat.cast_pow,← Fintype.card_fun]
    exact Nat.cast_pos.mpr ((card_pos.mpr h).trans_le (card_le_univ _))
  rw [Real.log_div ha hb.ne',Real.log_pow]; ring

theorem shStart {k : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (G : KHypergraph k W) (hg : G.edges.Nonempty) :
    0 < kEdgeDensity G ∧ ∃ μ, ShGood (trivialKReflComplex k) G μ := by
  let S := univ.filter (fun f : Fin k → W => univ.image f ∈ G.edges)
  have h : S.Nonempty := by
    obtain ⟨e,he⟩ := hg
    let i : Fin k ≃ ↥e := (finCongr (G.unif _ he).symm).trans e.equivFin.symm
    let f (j : Fin k) := (i j).val
    have ef : univ.image f = e := by
      ext w
      constructor
      · intro hw
        obtain ⟨j,_,rfl⟩ := mem_image.mp hw
        exact (i j).property
      · intro hw
        exact mem_image.mpr ⟨i.symm ⟨w,hw⟩,mem_univ _,by simp [f]⟩
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,ef.symm ▸ he⟩⟩
  let μ := shFlat S h
  have ok : ∀ x, 0 < μ.p x → x ∈ S := by
    intro x hx
    by_contra e
    simp [μ,shFlat,e] at hx
  constructor
  · change 0 < (S.card:ℝ) / (Fintype.card W:ℝ)^k
    apply div_pos (Nat.cast_pos.mpr (card_pos.mpr h))
    have t := Nat.cast_pos (α:=ℝ) |>.mpr ((card_pos.mpr h).trans_le (card_le_univ _))
    simpa [Fintype.card_fun] using t
  refine ⟨μ,?_,by simp [trivialKReflComplex]⟩
  intro e he
  simp only [trivialKReflComplex, mem_singleton] at he
  subst e
  refine ⟨by simp,fun _ => ⟨fun φ hφ => (mem_filter.mp (ok φ hφ)).2,?_⟩⟩
  have hscale := shScale S h
  rw [Fintype.card_fin] at hscale
  rw [shAll, Fintype.card_fin,shMean S h μ ok]
  exact hscale.symm.le.trans' (by rw [sub_eq_add_neg])

theorem shCount {k : ℕ} {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : KHypergraph k V) (G : KHypergraph k W) (μ : FinProb (V → W))
    (hs : ∀ φ, 0 < μ.p φ → IsHyperHom H G φ) (hg : 0 < kEdgeDensity G)
    (hb : shG μ univ ≤ H.edges.card * (-Real.log (kEdgeDensity G))) :
    hyperHomDensity H G ≥ (kEdgeDensity G)^H.edges.card := by
  let S := @Finset.filter (V → W) (IsHyperHom H G) (Classical.decPred _) univ
  have hm : ∀ x, 0 < μ.p x → x ∈ S := fun x hx => mem_filter.mpr ⟨mem_univ _,hs x hx⟩
  have hp : S.Nonempty := by
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (μ.sum_eq.trans_ne one_ne_zero)
    exact ⟨x,hm x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))⟩
  have hgj := seGibbs μ id (shFlat S hp) (by
    intro x hx
    have e : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hp)
    simpa [id,shFlat,hm x hx] using e)
  have eq : pushDist μ id = μ := by
    cases μ
    simp [pushDist,sum_filter]
  simp only [id_eq,shMean S hp μ hm,shJ,eq] at hgj
  rw [shAll] at hb
  have t : 0 < hyperHomDensity H G := by
    apply div_pos (Nat.cast_pos.mpr (card_pos.mpr hp))
    rw [← Nat.cast_pow,← Fintype.card_fun]
    exact Nat.cast_pos.mpr ((card_pos.mpr hp).trans_le (card_le_univ _))
  apply (Real.log_le_log_iff (pow_pos hg _) t).mp
  rw [Real.log_pow]
  have sc : -Real.log (hyperHomDensity H G) =
      Fintype.card V * Real.log (Fintype.card W) - Real.log S.card := shScale S hp
  linarith only [hb,sc,hgj]

noncomputable def shPair {V : Type} [Fintype V] [DecidableEq V]
    (g : Finset V → ℝ) : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, f i * g i
  map_add' := by intro f t; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intro c f; simp [Finset.mul_sum,mul_assoc]

theorem shOne {V : Type} [Fintype V] [DecidableEq V] (g : Finset V → ℝ) (A : Finset V) :
    shPair g (ind A) = g A := by
  simp [shPair,ind,ite_mul]

theorem shCert {k : ℕ} {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (M : BHypergraph V) (G : KHypergraph k W) (μ : FinProb (V → W)) (hs : ShGood M G μ)
    (h : IsWeaklyThickK k M) : shG μ univ ≤
      ((kFrame (k:=k) M).edges.card:ℝ) * (-Real.log (kEdgeDensity G)) := by
  obtain ⟨w,hw,t,ht,e⟩ := h
  have hzero : shPair (shG μ) w = 0 := by
    clear e
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p,hp,rfl⟩ := hx
      simp only [tVec,map_add,map_sub,shOne]
      linarith only [hs.2 p hp]
    | zero => exact map_zero _
    | add _ _ _ _ h₁ h₂ => rw [map_add,h₁,h₂,zero_add]
    | smul _ _ _ h₁ => rw [map_smul,h₁,smul_zero]
  have hpos : 0 ≤ shPair (shG μ) t := by
    obtain ⟨c,a,b,ha,hb,rfl⟩ := ht
    simp only [map_add,map_smul,map_sum,tVec,map_sub,shOne,shEmpty,smul_eq_mul,mul_zero,zero_add]
    apply add_nonneg
    · refine Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ =>
        mul_nonneg (ha A B) (by linarith only [shSuper μ A B])
    · exact sum_nonneg fun A _ => mul_nonneg (hb A) (shNonneg μ A)
  have he := congrArg (shPair (shG μ)) e
  simp only [sHyper,Finset.subset_univ,filter_true,map_add,map_neg,map_sum,shOne,hzero,zero_add] at he
  have hu : shG μ univ ≤ ∑ e ∈ (kFrame (k:=k) M).edges, shG μ e := by linarith only [he,hpos]
  refine hu.trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun e he => ((hs.1 e (mem_filter.mp he).1).2 (mem_filter.mp he).2).2

theorem shSidorenko {k : ℕ} {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : KHypergraph k V) (hh : IsWeaklyThickKHyper k H)
    (G : KHypergraph k W) (hg : G.edges.Nonempty) :
    hyperHomDensity H G ≥ (kEdgeDensity G)^H.edges.card := by
  obtain ⟨M,hM,hc,rfl⟩ := hh
  obtain ⟨hp,hs⟩ := shStart G hg
  obtain ⟨μ,hm⟩ := shExist G hs M hM
  refine shCount _ G μ ?_ hp (shCert M G μ hm hc)
  exact fun φ h e he => ((hm.1 e (mem_filter.mp he).1).2 (mem_filter.mp he).2).1 φ h

theorem shEdge {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (M : BHypergraph V) (h : IsKReflComplex k M) :
    ∃ e ∈ M.edges, e.card = k := by
  induction h with
  | trivial M he =>
    obtain ⟨f,hf,_⟩ := he
    refine ⟨univ.image f,?_,by rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin]⟩
    rw [← hf]
    exact mem_image_of_mem _ (by simp [trivialKReflComplex])
  | @step V U _ _ _ _ M hm L hL X hx N he ih =>
    obtain ⟨e,he',hk⟩ := ih
    obtain ⟨f,hf,_⟩ := he
    let i := glueInl (V₁:=V) (fun x : ↥X => (⟨x.val,hx x.property⟩ : ↥L))
    have hin : Function.Injective i := fun _ _ h => Sum.inl.inj h
    refine ⟨(e.image i).image f,?_,?_⟩
    · rw [← hf]
      apply mem_image_of_mem
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ he'))
    · rw [card_image_of_injective _ f.injective,card_image_of_injective _ hin,hk]

-- [REPAIR] L215-L225, L574-L586: the frozen density predicate tests nonempty target edge sets. We include the empty-edge case explicitly below. We also allow k=0 and k=1 and use all labelled maps of each k-edge, including every ordering.
-- [REPAIR] L383 writes A ∈ V. Here A ⊆ V as required by the set function and its application at V in L579.
theorem shAllTargets {k : ℕ} {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] -- STRONGER than both guarded conclusions
    (H : KHypergraph k V) (hh : IsWeaklyThickKHyper k H) -- NOTE: for R_k use skThick
    (G : KHypergraph k W) : -- No guard on the target. This includes edgeless graphs on nonempty vertex types.
    hyperHomDensity H G ≥ (kEdgeDensity G)^H.edges.card := by -- STRONGER: full L223 for every target
  by_cases hg : G.edges.Nonempty
  · exact shSidorenko H hh G hg
  -- [REPAIR] For edgeless G, kEdgeDensity G = 0. The starting k-edge persists by shEdge, hence the exponent is positive and the bound reduces to nonnegativity.
  have e : kEdgeDensity G = 0 := by simp [kEdgeDensity,not_nonempty_iff_eq_empty.mp hg]
  have he : H.edges.Nonempty := by
    obtain ⟨M,hM,_,rfl⟩ := hh
    obtain ⟨e,hm,hc⟩ := shEdge M hM
    exact ⟨e,mem_filter.mpr ⟨hm,hc⟩⟩
  rw [e,zero_pow (card_pos.mpr he).ne']
  unfold hyperHomDensity
  positivity

theorem prove_claim_19 : claim_19 := by
  intro k V _ _ H hh W _ _ G _
  exact shAllTargets H hh G

def SkCert {V : Type} [Fintype V] [DecidableEq V] (R : Finset (Finset V × Finset V))
    (A : Finset V) (D : Finset (Finset V)) : Prop :=
  ∃ w ∈ Wb (R : Set (Finset V × Finset V)), ∃ q : Finset V → ℝ,
    inQV q ∧ -ind A + ∑ d ∈ D, ind d = w + q

theorem skAdd {V : Type} [Fintype V] [DecidableEq V] {x y : Finset V → ℝ}
    (hx : inQV x) (hy : inQV y) : inQV (x + y) := by
  obtain ⟨a,f,g,hf,hg,rfl⟩ := hx
  obtain ⟨b,m,n,hm,hn,rfl⟩ := hy
  refine ⟨a+b, fun A B => f A B + m A B, fun A => g A + n A,
    fun A B => add_nonneg (hf A B) (hm A B),fun A => add_nonneg (hg A) (hn A),?_⟩
  simp only [add_smul,sum_add_distrib]
  abel

theorem skInd {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) : inQV (ind A) := by
  refine ⟨0,fun _ _ => 0,fun x => if x = A then 1 else 0,fun _ _ => le_rfl,
    fun x => by dsimp; split <;> norm_num,?_⟩
  simp

theorem skTV {V : Type} [Fintype V] [DecidableEq V] (A B : Finset V) :
    inQV (tVec A B + (-1:ℝ) • ind (∅ : Finset V)) := by
  refine ⟨-1,fun x y => if x = A then (if y = B then 1 else 0) else 0,fun _ => 0,
    fun x y => by dsimp; split_ifs <;> norm_num,fun _ => le_rfl,?_⟩
  simp [ite_smul,add_comm]

theorem skMiss {V : Type} [Fintype V] [DecidableEq V] (D : Finset (Finset V)) (A : Finset V)
    (hsub : ∀ d ∈ D, d ⊆ A)
    (hdis : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → Disjoint d e) :
    inQV (ind A - ∑ d ∈ D, ind d) := by
  induction D using Finset.induction_on generalizing A with
  | empty => simpa using skInd A
  | @insert d D hd ih =>
    have da := hsub d (mem_insert_self ..)
    have sub : ∀ e ∈ D, e ⊆ A \ d := by
      intro e he x hx
      have h : e ∈ insert d D := mem_insert_of_mem he
      exact mem_sdiff.mpr ⟨hsub e h hx,disjoint_left.mp
        (hdis e h d (mem_insert_self ..) (by rintro rfl; contradiction)) hx⟩
    have l := ih (A \ d) sub (fun e he f hf =>
        hdis e (mem_insert_of_mem he) f (mem_insert_of_mem hf))
    have t := skAdd l (skTV d (A \ d))
    rw [sum_insert hd]
    have e : d ∪ (A \ d) = A := by exact union_sdiff_of_subset da
    have z : d ∩ (A \ d) = ∅ := by ext; simp
    convert t using 1
    rw [tVec,e,z,neg_smul,one_smul]
    abel

theorem skSingle {V : Type} [Fintype V] [DecidableEq V] (R : Finset (Finset V × Finset V))
    (A : Finset V) : SkCert R A {A} := by
  refine ⟨0,Submodule.zero_mem _,0,⟨0,fun _ _ => 0,fun _ => 0,
    fun _ _ => le_rfl,fun _ => le_rfl,by simp⟩,by simp⟩

theorem skMono {V : Type} [Fintype V] [DecidableEq V] {R : Finset (Finset V × Finset V)}
    {A : Finset V} {D E : Finset (Finset V)}
    (h : SkCert R A D) (he : D ⊆ E) : SkCert R A E := by
  obtain ⟨w,hw,q,hq,v⟩ := h
  have ok : inQV (∑ d ∈ E \ D,ind d) := by
    generalize E \ D = F
    induction F using Finset.induction_on with
    | empty => exact ⟨0,fun _ _ => 0,fun _ => 0,fun _ _ => le_rfl,fun _ => le_rfl,by simp⟩
    | insert a F ha ih => rw [sum_insert ha];exact skAdd (skInd a) ih
  refine ⟨w,hw,_,skAdd hq ok,?_⟩
  rw [← add_assoc,← v,add_assoc,add_comm (∑ d ∈ D, ind d),sum_sdiff he]

theorem skMerge {V : Type} [Fintype V] [DecidableEq V] {R : Finset (Finset V × Finset V)}
    {A B : Finset V} {D E : Finset (Finset V)}
    (hd : SkCert R A D) (he : SkCert R B E) (h : (A,B) ∈ R)
    (hsub : ∀ d ∈ D ∩ E, d ⊆ A ∩ B)
    (hdis : ∀ d ∈ D ∩ E, ∀ e ∈ D ∩ E, d ≠ e → Disjoint d e) :
    SkCert R (A ∪ B) (D ∪ E) := by
  obtain ⟨x,hx,r,hx',ex⟩ := hd
  obtain ⟨y,hy,s,hy',ey⟩ := he
  have hz : tVec A B ∈ Wb (R : Set (Finset V × Finset V)) :=
    Submodule.subset_span ⟨(A,B),h,rfl⟩
  refine ⟨x+y-tVec A B,Submodule.sub_mem _ (Submodule.add_mem _ hx hy) hz,_,
    skAdd (skAdd hx' hy') (skMiss (D ∩ E) (A ∩ B) hsub hdis),?_⟩
  rw [show (∑ d ∈ D ∪ E,ind d) = (∑ d ∈ D,ind d) + (∑ d ∈ E,ind d) - ∑ d ∈ D ∩ E,ind d from
    eq_sub_of_add_eq sum_union_inter]
  rw [tVec]
  rw [show (∑ d ∈ D, ind d) = ind A + (x+r) by rw [← ex]; abel,
      show (∑ d ∈ E, ind d) = ind B + (y+s) by rw [← ey]; abel]
  abel

def skKids {V U : Type} [Fintype V] [DecidableEq V] [DecidableEq U] (k : ℕ)
    (M : BHypergraph V) (A : Finset V) (i : V → U) : Finset (Finset U) :=
  ((kFrame (k := k) M).edges.filter (fun d => d ⊆ A)).image (Finset.image i)

def skRel {V U : Type} [Fintype V] [DecidableEq V] [DecidableEq U]
    (M : BHypergraph V) (A : Finset V) (i : V → U) (R : Finset (Finset U × Finset U)) : Prop :=
  ∀ p ∈ M.rel, p.1 ⊆ A → p.2 ⊆ A → (p.1.image i, p.2.image i) ∈ R

def skStrong {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (M : BHypergraph V)
    (A : Finset V) : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (f : V → U) (R : Finset (Finset U × Finset U)),
    Function.Injective f → skRel M A f R → SkCert R (A.image f) (skKids k M A f)

def skAll {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (M : BHypergraph V) : Prop :=
  univ ∈ M.edges ∧ ∀ A ∈ M.edges, skStrong k M A

def skMap {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (M : BHypergraph V) (N : BHypergraph U) (A : Finset V) (i : V → U) : Prop :=
  Function.Injective i ∧ (∀ d ∈ M.edges, d ⊆ A → d.image i ∈ N.edges) ∧ skRel M A i N.rel

theorem skCopy {V U Z : Type} [Fintype V] [Fintype U] [Fintype Z]
    [DecidableEq V] [DecidableEq U] [DecidableEq Z]
    {k : ℕ} {M : BHypergraph V} {N : BHypergraph U} {A : Finset V} {i : V → U}
    (hA : skStrong k M A) (hi : skMap M N A i) (T : Finset U) (ht : A.image i ⊆ T)
    (f : U → Z) (R : Finset (Finset Z × Finset Z)) (hf : Function.Injective f)
    (hr : skRel N T f R) :
    SkCert R (A.image (f ∘ i)) (skKids k M A (f ∘ i)) ∧
    skKids k M A (f ∘ i) ⊆ skKids k N T f := by
  constructor
  · apply hA _ _ (hf.comp hi.1)
    intro p hp hu hv
    have h := hr (p.1.image i, p.2.image i) (hi.2.2 p hp hu hv)
      ((image_subset_image hu).trans ht) ((image_subset_image hv).trans ht)
    simpa only [image_image] using h
  · intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hm,hk⟩ := mem_filter.mp ha
    refine mem_image.mpr ⟨a.image i,mem_filter.mpr ⟨mem_filter.mpr
      ⟨hi.2.1 a hm ha',?_⟩,(image_subset_image ha').trans ht⟩,image_image⟩
    rwa [card_image_of_injective a hi.1]

theorem skLift {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    {k : ℕ} {M : BHypergraph V} {N : BHypergraph U} {A : Finset V} {i : V → U}
    (hA : skStrong k M A) (hi : skMap M N A i) : skStrong k N (A.image i) := by
  intro Z _ _ f R hf hr
  obtain ⟨hd,hs⟩ := skCopy hA hi _ (Finset.Subset.refl _) f R hf hr
  rw [image_image]
  exact skMono hd hs

theorem skIso {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    {k : ℕ} {M : BHypergraph V} {N : BHypergraph U} (hM : skAll k M)
    (he : BHypergraphIso M N) : skAll k N := by
  obtain ⟨i,hed,hr⟩ := he
  constructor
  · rw [← hed, ← image_univ_of_surjective i.surjective]
    exact mem_image_of_mem _ hM.1
  · intro A ha
    rw [← hed] at ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    apply skLift (hM.2 B hb)
    refine ⟨i.injective, ?_, ?_⟩
    · intro d hd _
      rw [← hed]
      exact mem_image_of_mem _ hd
    · intro p hp _ _
      rw [← hr]
      exact mem_image_of_mem (fun p : Finset V × Finset V => (p.1.image i,p.2.image i)) hp

theorem skWithin {V U : Type} [Fintype V] [DecidableEq V] [DecidableEq U]
    {k : ℕ} {M : BHypergraph V} {A : Finset V} {i : V → U} {d : Finset U}
    (h : d ∈ skKids k M A i) : d ⊆ A.image i := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact image_subset_image (mem_filter.mp ha).2

theorem skDup {V U : Type} [Fintype V] [DecidableEq V] [DecidableEq U]
    {k : ℕ} {M : BHypergraph V} {X A B : Finset V} {i j : V → U}
    (hi : Function.Injective i) (hc : ∀ x ∈ A, ∀ y ∈ B, i x = j y → x ∈ X)
    (hz : InClassZk (kFrame (k := k) M) X) :
    ∀ d ∈ skKids k M A i ∩ skKids k M B j, ∀ e ∈ skKids k M A i ∩ skKids k M B j,
      d ≠ e → Disjoint d e := by
  have pull (d : Finset U) (hd : d ∈ skKids k M A i ∩ skKids k M B j) :
      ∃ a ∈ (kFrame (k := k) M).edges, a ⊆ X ∧ a.image i = d := by
    obtain ⟨hl,hr⟩ := mem_inter.mp hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
    obtain ⟨ha,hsub⟩ := mem_filter.mp ha
    refine ⟨a,ha,?_,rfl⟩
    intro x hx
    obtain ⟨y,hy,he⟩ := mem_image.mp (skWithin hr (mem_image_of_mem i hx))
    exact hc x (hsub hx) y hy he.symm
  intro d hd e he hne
  obtain ⟨a,ha,hax,rfl⟩ := pull d hd
  obtain ⟨b,hb,hbx,rfl⟩ := pull e he
  have h := hz a ha hax b hb hbx (fun h => hne (congrArg (Finset.image i) h))
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,hxy⟩ := mem_image.mp hv
  exact Finset.disjoint_left.mp h hx ((hi hxy) ▸ hy)

theorem skDouble {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    {k : ℕ} {M : BHypergraph V} {N : BHypergraph U} {X A B : Finset V} {i j : V → U}
    (hA : skStrong k M A) (hB : skStrong k M B) (hi : skMap M N A i) (hj : skMap M N B j)
    (hr : (A.image i, B.image j) ∈ N.rel)
    (hc : ∀ x ∈ A, ∀ y ∈ B, i x = j y → x ∈ X) (hz : InClassZk (kFrame (k := k) M) X) :
    skStrong k N (A.image i ∪ B.image j) := by
  intro Z _ _ f R hf hR
  obtain ⟨h₁,hs₁⟩ := skCopy hA hi _ subset_union_left f R hf hR
  obtain ⟨h₂,hs₂⟩ := skCopy hB hj _ subset_union_right f R hf hR
  have hrel := hR (A.image i,B.image j) hr subset_union_left subset_union_right
  change ((A.image i).image f, (B.image j).image f) ∈ R at hrel
  rw [image_image, image_image] at hrel
  rw [image_union, image_image, image_image]
  refine skMono (skMerge h₁ h₂ hrel ?_ ?_) (union_subset hs₁ hs₂)
  · intro d hd
    obtain ⟨hd₁,hd₂⟩ := mem_inter.mp hd
    exact subset_inter (skWithin hd₁) (skWithin hd₂)
  · exact skDup (hf.comp hi.1) (fun x hx y hy h => hc x hx y hy (hf h)) hz

theorem skOp {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {M : BHypergraph V} (hm : skAll k M)
    (L : Finset V) (hl : L ∈ M.edges) (X : Finset V) (hx : X ⊆ L)
    (hz : InClassZk (kFrame (k := k) M) X) : skAll k (rOp M L X hx) := by
  let u : ↥X → V := fun x => x.val
  let v : ↥X → ↥L := fun x => ⟨x.val,hx x.property⟩
  let N := rOp M L X hx
  let i := glueInl (V₁ := V) v
  let j : V → GlueVert (V₁ := V) v := fun x =>
    if h : x ∈ L then glueInr u v ⟨x,h⟩ else i x
  let π : GlueVert (V₁ := V) v → V := Sum.elim id (fun x => x.val.val)
  have pj (x : ↥L) : π (glueInr u v x) = x.val := by
    unfold glueInr
    split
    · rename_i h
      exact congrArg Subtype.val (Classical.choose_spec (mem_image.mp h)).2
    · rfl
  have hj : Function.Injective j := by
    have h : Function.LeftInverse π j := by
      intro x
      by_cases h : x ∈ L
      · rw [show j x = glueInr u v ⟨x,h⟩ from dite_eq_left h]
        exact pj _
      · rw [show j x = i x from dite_eq_right h]
        rfl
    exact h.injective
  have cross (x y : V) (hy : y ∈ L) (h : i x = j y) : x ∈ X := by
    rw [show j y = glueInr u v ⟨y,hy⟩ from dite_eq_left hy] at h
    unfold glueInr at h
    split at h
    · rename_i hv
      exact (Sum.inl.inj h).symm ▸ (Classical.choose (mem_image.mp hv)).property
    · exact (Sum.inl_ne_inr h).elim
  let sub := fun A : Finset V => univ.filter (fun x : ↥L => x.val ∈ A)
  have he (A : Finset V) (ha : A ⊆ L) : (sub A).image (glueInr u v) = A.image j := by
    ext w
    simp only [sub,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨x,hx',rfl⟩
      exact ⟨x.val,hx',dite_eq_left x.property⟩
    · rintro ⟨x,hx',rfl⟩
      exact ⟨⟨x,ha hx'⟩,hx',(show j x = glueInr u v ⟨x,ha hx'⟩ from dite_eq_left (ha hx')).symm⟩
  have left (A : Finset V) : skMap M N A i := by
    refine ⟨Sum.inl_injective, ?_, ?_⟩
    · intro d hd _
      simp only [N,rOp,glueStar,mem_union,mem_image]
      exact Or.inl (Or.inl ⟨d,hd,rfl⟩)
    · intro p hp _ _
      simp only [N,rOp,glueStar,mem_union,mem_image]
      exact Or.inl (Or.inl ⟨p,hp,rfl⟩)
  have right (A : Finset V) (ha : A ⊆ L) : skMap M N A j := by
    refine ⟨hj, ?_, ?_⟩
    · intro d hd hda
      simp only [N,rOp,glueStar,subBHypergraph,mem_union,mem_image,mem_filter]
      exact Or.inl (Or.inr ⟨sub d,⟨d,⟨hd,hda.trans ha⟩,rfl⟩,he d (hda.trans ha)⟩)
    · intro p hp hp₁ hp₂
      simp only [N,rOp,glueStar,subBHypergraph,mem_union,mem_image,mem_filter]
      refine Or.inl (Or.inr ⟨(sub p.1,sub p.2),⟨p,⟨hp,hp₁.trans ha,hp₂.trans ha⟩,rfl⟩,?_⟩)
      exact Prod.ext (he p.1 (hp₁.trans ha)) (he p.2 (hp₂.trans ha))

  constructor
  · have hL : univ ∈ (subBHypergraph M L).edges := by
      simp only [subBHypergraph,mem_image,mem_filter]
      refine ⟨L,⟨hl,Finset.Subset.refl _⟩,?_⟩
      exact filter_true_of_mem fun x _ => x.property
    simp only [rOp,glueStar,mem_union]
    right
    simp only [mem_image,mem_product,mem_filter]
    refine ⟨(univ,univ),⟨⟨hm.1,subset_univ _⟩,⟨hL,subset_univ _⟩⟩,?_⟩
    ext w
    simp only [mem_union,mem_image,mem_univ,true_and,iff_true]
    cases w with
    | inl a => exact Or.inl ⟨a,rfl⟩
    | inr b =>
      refine Or.inr ⟨b.val,?_⟩
      change glueInr u v b.val = Sum.inr b
      exact dite_eq_right b.property
  · intro T hT
    simp only [rOp,glueStar,subBHypergraph,mem_union,mem_image,mem_product,mem_filter] at hT
    rcases hT with (⟨A,hA,rfl⟩ | ⟨_,⟨B,⟨hB,hb⟩,rfl⟩,rfl⟩) |
      ⟨⟨A,_⟩,⟨⟨hA,hxA⟩,⟨⟨B,⟨hB,hb⟩,rfl⟩,hxB⟩⟩,rfl⟩
    · exact skLift (hm.2 A hA) (left A)
    · change skStrong k N ((sub B).image (glueInr u v))
      rw [he B hb]
      exact skLift (hm.2 B hB) (right B hb)
    · change skStrong k N (A.image i ∪ (sub B).image (glueInr u v))
      rw [he B hb]
      refine skDouble (hm.2 A hA) (hm.2 B hB) (left A) (right B hb) ?_ ?_ hz
      · rw [← he B hb]
        simp only [N,rOp,glueStar,subBHypergraph,mem_union,mem_image,mem_product,mem_filter]
        exact Or.inr (Or.inl ⟨(A,sub B),⟨⟨hA,hxA⟩,⟨⟨B,⟨hB,hb⟩,rfl⟩,hxB⟩⟩,rfl⟩)
      · exact fun x _ y hy h => cross x y (hb hy) h

theorem skBuild {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {M : BHypergraph V} (h : InClassCk k M) : IsKReflComplex k M ∧ skAll k M := by
  induction h with
  | trivial M hi =>
    refine ⟨IsKReflComplex.trivial M hi,skIso ?_ hi⟩
    constructor
    · simp [trivialKReflComplex]
    · intro A ha
      obtain rfl : A = univ := mem_singleton.mp ha
      intro U _ _ f R _ _
      apply skMono (skSingle R _)
      apply singleton_subset_iff.mpr
      exact mem_image.mpr ⟨univ,by simp [kFrame,trivialKReflComplex],rfl⟩
  | @step V U _ _ _ _ M _ L hl X hx hz N hi ih =>
    exact ⟨IsKReflComplex.step ih.1 L hl X hx N hi,skIso (skOp ih.2 L hl X hx hz) hi⟩

theorem skThick {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (H : KHypergraph k V) (h : InClassRk k H) : IsWeaklyThickKHyper k H := by
  obtain ⟨M,hm,rfl⟩ := h
  obtain ⟨hr,hu,hw⟩ := skBuild hm
  refine ⟨M,hr,?_,rfl⟩
  have hi : skRel M univ id M.rel := by
    intro p hp _ _
    simpa using hp
  have hc := hw univ hu id M.rel Function.injective_id hi
  have he : Finset.image (id : V → V) = id := funext fun _ => image_id
  simpa only [IsWeaklyThickK,sHyper,SkCert,skKids,he,id_eq,image_id] using hc

-- [REPAIR] L588-L596: the density conclusion holds also for targets without edges by shAllTargets. The construction works also for k=0 and k=1.
theorem prove_claim_20 : claim_20 := by
  intro k V _ _ H h
  have ht := skThick H h
  exact ⟨ht,fun _ _ _ G _ => shAllTargets H ht G⟩

end Sub.S11002
