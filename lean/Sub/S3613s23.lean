import Mathlib
import Audit.A3613
import Audit.A3613s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s23

open Audit.A3613 Audit.A3613s23 Finset

private def levels : (Fin 3 × Fin 2) ≃ (Fin 3 ⊕ Fin 3) where
  toFun := fun v => if v.2 = 0 then .inl v.1 else .inr v.1
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv := by rintro ⟨a,b⟩; fin_cases b <;> rfl
  right_inv := by rintro (x|x) <;> rfl

private noncomputable def primeLabel (i : Hue) := Nat.nth Nat.Prime i.val

private theorem positive (i : Hue) : 0 < (primeLabel i : ℝ) := by
  exact_mod_cast (Nat.prime_nth_prime i.val).pos

private theorem readColor {V : Type} [Fintype V] (f : V → Hue) (c : Hue) :
    (∏ i, primeLabel (f i)).factorization (primeLabel c) = mult f c := by
  have inj : Function.Injective primeLabel := by
    intro a b e
    exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOf_prime).injective e)
  rw [Nat.factorization_prod (g:= fun i => primeLabel (f i)) (fun i _ => (Nat.prime_nth_prime (f i).val).ne_zero),
    Finsupp.finsetSum_apply]
  unfold mult
  refine sum_congr rfl ?_
  intro i _
  have p : Nat.Prime (primeLabel (f i)) := Nat.prime_nth_prime _
  simp only [p.factorization,Finsupp.single_apply,inj.eq_iff]

private theorem recover {V W : Type} [Fintype V] [Fintype W] (f : V → Hue) (g : W → Hue)
    (e : (∏ i, (primeLabel (f i) : ℝ)) = ∏ j, (primeLabel (g j) : ℝ)) :
    SameWeight f g := by
  have z : (∏ i, primeLabel (f i)) = ∏ j, primeLabel (g j) := by exact_mod_cast e
  intro c
  rw [← readColor,← readColor g,z]

private theorem expandWeight {V : Type} [Fintype V] (f : V → Hue) (a : Hue → ℝ) :
    (∏ i, a (f i)) = ∏ c, a c ^ mult f c := by
  rw [← prod_fiberwise univ f]
  refine prod_congr rfl ?_
  intro c _
  calc
    _ = ∏ _ ∈ univ.filter (fun v => f v = c), a c := by
      apply prod_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by rw [prod_const,card_filter]; rfl

private theorem disj {V : Type} (n : ℕ) (G : SimpleGraph V)
    (x y : Fin n × V) : (Audit.A3613s23.disjUnion n G).Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2 := by
  rw [Audit.A3613s23.disjUnion,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    exact ⟨h.1.symm,h.2.symm⟩
  · exact fun h => ⟨fun eq => h.2.ne (congrArg Prod.snd eq),Or.inl h⟩

private theorem doubleAdj (x y : Fin 3 × Fin 2) :
    (bdc K3).Adj x y ↔ (cover tri).Adj (levels x) (levels y) := by
  rw [bdc,SimpleGraph.fromRel_adj]
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  fin_cases x <;> fin_cases y <;> simp [K3,SimpleGraph.completeGraph,cover,tri,crossG,levels,ne_comm]

private def conv {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : W ≃ V) (p : ∀ x y, H.Adj x y ↔ G.Adj (e x) (e y)) :
    Coloring G ≃ SimpleGraph.Hom H K3 where
  toFun f := ⟨fun i => f.val (e i),fun {i j} h => f.property _ _ ((p i j).mp h)⟩
  invFun f := ⟨fun i => f (e.symm i),by
    intro i j h
    apply f.map_adj
    simpa [p] using (show G.Adj (e (e.symm i)) (e (e.symm j)) by simpa using h)⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext i
    change f.val (e (e.symm i)) = f.val i
    rw [Equiv.apply_symm_apply]
  right_inv := by
    intro f
    ext i : 1
    change f (e.symm (e i)) = f i
    rw [Equiv.symm_apply_apply]

private theorem convWeight {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (e : W ≃ V) (p : ∀ x y, H.Adj x y ↔ G.Adj (e x) (e y))
    (a : Hue → ℝ) (f : Coloring G) :
    wgt a (conv G H e p f) = ∏ i, a (f.val i) :=
  Fintype.prod_equiv e _ _ (by intro; rfl)

theorem solution : Audit.A3613.claim_23 ↔ Audit.A3613s23.claim_1 := by
  have equiv (l : ℕ) :
      (∃ e : Coloring (copies (2*l) tri) ↪ Coloring (copies l (cover tri)),
        ∀ f, SameWeight f.val (e f).val ∧ ∀ a : Hue → ℝ, (∀ i, 0 < a i) →
          (∏ i, a (f.val i)) = ∏ j, a ((e f).val j)) ↔
      (∀ a : Hue → ℝ, (∀ i, 0 < a i) →
        ∃ F : SimpleGraph.Hom (Audit.A3613s23.disjUnion (2*l) K3) K3 →
            SimpleGraph.Hom (Audit.A3613s23.disjUnion l (bdc K3)) K3,
          Function.Injective F ∧ ∀ f, wgt a (F f) = wgt a f) := by
    let s := conv (copies (2*l) tri) (Audit.A3613s23.disjUnion (2*l) K3) (Equiv.refl _)
      (fun x y => disj _ _ x y)
    let t := conv (copies l (cover tri)) (Audit.A3613s23.disjUnion l (bdc K3))
      (Equiv.prodCongr (Equiv.refl _) levels)
      (fun x y => (disj _ _ x y).trans (and_congr Iff.rfl (doubleAdj x.2 y.2)))
    have sw (a : Hue → ℝ) (f) : wgt a (s f) = ∏ i, a (f.val i) := convWeight _ _ _ _ a f
    have tw (a : Hue → ℝ) (f) : wgt a (t f) = ∏ i, a (f.val i) := convWeight _ _ _ _ a f
    constructor
    · rintro ⟨e,h⟩ a ha
      refine ⟨fun f => t (e (s.symm f)), t.injective.comp (e.injective.comp s.symm.injective),?_⟩
      intro f
      obtain ⟨g,rfl⟩ := s.surjective f
      change wgt a (t (e (s.symm (s g)))) = wgt a (s g)
      rw [s.symm_apply_apply,tw,sw]
      exact ((h g).2 a ha).symm
    · intro h
      let a := fun i : Hue => (primeLabel i : ℝ)
      obtain ⟨F,inj,w⟩ := h a positive
      let e : Coloring (copies (2*l) tri) ↪ Coloring (copies l (cover tri)) :=
        ⟨fun f => t.symm (F (s f)),t.symm.injective.comp (inj.comp s.injective)⟩
      refine ⟨e,?_⟩
      intro f
      have ew : t (e f) = F (s f) := t.apply_symm_apply _
      have z : SameWeight f.val (e f).val := by
        apply recover
        exact (sw a f).symm.trans ((w _).symm.trans ((congrArg (wgt a) ew.symm).trans (tw a (e f))))
      refine ⟨z,?_⟩
      intro b _
      rw [expandWeight,expandWeight (e f).val]
      exact prod_congr rfl (fun i _ => congrArg (fun m : ℕ => b i ^ m) (z i))
  exact ⟨fun h l hl => (equiv l).mp (h l hl), fun h l hl => (equiv l).mpr (h l hl)⟩

end Sub.S3613s23
