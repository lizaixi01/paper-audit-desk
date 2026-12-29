import Mathlib
import Audit.A2868
import Audit.A2868s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2868s3

open Audit.A2868 Audit.A2868s3 SimpleGraph
open scoped Classical
universe u v

private def graph {X : Type} (J : LooplessRel X) : SimpleGraph X where
  Adj := J.Adj
  symm := ⟨fun {x y} => J.symm x y⟩
  loopless := ⟨J.loopless⟩

private theorem cycles {X : Type} (J : LooplessRel X) (l : ℕ) :
    paperCycle J l ↔ ∃ a : X, ∃ p : (graph J).Walk a a, p.IsCycle ∧ p.length = l := by
  have ge : (∃ a : X, ∃ p : (graph J).Walk a a, p.IsCycle ∧ p.length = l) → 3 ≤ l := by
    rintro ⟨a,p,h,rfl⟩
    exact h.three_le_length
  by_cases L : 3 ≤ l
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' L
    change (3 ≤ k + 3 ∧ ∃ f : Fin (k+3) → X, Function.Injective f ∧
      ∀ i : Fin (k+3), J.Adj (f i) (f (i+1))) ↔ _
    constructor
    · rintro ⟨_,f,inj,adj⟩
      have preserve : ∀ i j, (cycleGraph (k+3)).Adj i j → (graph J).Adj (f i) (f j) := by
        intro i j m
        rcases cycleGraph_adj.mp m with t | t
        · have h : i = j + 1 := (sub_eq_iff_eq_add.mp t).trans (add_comm _ _)
          rw [h]
          exact J.symm _ _ (adj j)
        · have h : j = i + 1 := (sub_eq_iff_eq_add.mp t).trans (add_comm _ _)
          rw [h]
          exact adj i
      let g : cycleGraph (k+3) →g graph J := ⟨f,fun {i j} => preserve i j⟩
      refine ⟨_, (cycleGraph.cycle k).map g,?_,by rw [Walk.length_map,cycleGraph.length_cycle]⟩
      exact (Walk.isCycle_map_iff_of_injective (f := g) inj).mpr cycleGraph.isCycle_cycle
    · rintro ⟨v,p,hp,he⟩
      refine ⟨L,(fun i => p.getVert i.val),?_,?_⟩
      · intro i j eq
        exact Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length-1 by omega)
          (show j.val ≤ p.length-1 by omega) eq)
      intro i
      change (graph J).Adj (p.getVert i.val) (p.getVert (i+1 : Fin (k+3)).val)
      have r := p.adj_getVert_succ (i := i.val) (by omega)
      rw [Fin.val_add_one]
      split
      · next h =>
          have last : i.val + 1 = p.length := by rw [h,Fin.val_last,he]
          rw [last,p.getVert_length] at r
          rwa [p.getVert_zero]
      · exact r
  · exact ⟨fun h => (L h.1).elim,fun h => (L (ge h)).elim⟩

private theorem finiteGirth {X : Type} (J : LooplessRel X) :
    paperFiniteGirthAtLeast J 6 ↔ (6 : ENat) ≤ (graph J).egirth ∧ (graph J).egirth ≠ ⊤ := by
  constructor
  · rintro ⟨⟨l,hl⟩,minimal⟩
    obtain ⟨v,p,h,e⟩ := (cycles J l).mp hl
    constructor
    · rw [le_egirth]
      intro a w r
      exact_mod_cast minimal w.length ((cycles J _).mpr ⟨a,w,r,rfl⟩)
    · intro top
      exact (egirth_eq_top.mp top) p h
  · rintro ⟨a,b⟩
    obtain ⟨x,p,hp,_⟩ := exists_egirth_eq_length.mpr (mt egirth_eq_top.mpr b)
    refine ⟨⟨_,(cycles J _).mpr ⟨x,p,hp,rfl⟩⟩,?_⟩
    intro l hl
    obtain ⟨y,w,r,rfl⟩ := (cycles J l).mp hl
    exact_mod_cast (le_egirth.mp a y w r)

private theorem rounded (q : ℕ) : cval31 q = paperCeil31_10 q := by
  unfold cval31 paperCeil31_10
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.ceil_le,div_le_iff₀ (by norm_num : (0:ℝ) < 10)]
  have r : (31 * (q:ℝ) ≤ (k:ℝ)*10) ↔ 31*q ≤ k*10 := by norm_cast
  rw [r]
  omega

private theorem chromatic {X : Type} [Fintype X] (G : LooplessRel X) (c : ℕ) :
    c < paperChromaticNumber G ↔ ¬ ∃ f : X → Fin c, paperProperColoring G c f := by
  let T : Set ℕ := {k | ∃ f : X → Fin k, paperProperColoring G k f}
  have full : T.Nonempty := by
    refine ⟨Fintype.card X,Fintype.equivFin X,?_⟩
    intro x y h he
    have p := (Fintype.equivFin X).injective he
    exact G.loopless y (p ▸ h)
  change c < sInf T ↔ _
  constructor
  · intro h r
    exact (not_le.mpr h) (Nat.sInf_le (show c ∈ T from r))
  · intro h
    by_contra! le
    obtain ⟨f,hf⟩ := (show ∃ f : X → Fin (sInf T), paperProperColoring G (sInf T) f from Nat.sInf_mem full)
    exact h ⟨fun x => Fin.castLE le (f x),fun x y a e => hf x y a (Fin.castLE_injective le e)⟩

private theorem transfer {X Y : Type*} (e : X ≃ Y) (R : X → X → Prop) (S : Y → Y → Prop)
    (h : ∀ i j, R i j ↔ S (e i) (e j)) (c : ℕ) :
    (∃ Λ : (Y → Fin c) → Fin c, ExpProper S Λ) → ∃ Λ : (X → Fin c) → Fin c, ExpProper R Λ := by
  rintro ⟨Λ,hΛ⟩
  refine ⟨fun φ => Λ (φ ∘ e.symm),?_⟩
  intro φ ψ a
  apply hΛ
  constructor
  · intro z
    exact a.1 (funext fun i => by simpa using congrFun z (e i))
  · intro i j t
    exact a.2 _ _ ((h (e.symm i) (e.symm j)).mpr (by simpa using t))

private theorem transport : Audit.A2868.claim_3.{u} → Audit.A2868.claim_3.{v} := by
  intro h X _ _ _ G a b
  let e : ULift.{u} (Fin (Fintype.card X)) ≃ X := Equiv.ulift.trans (Fintype.equivFin X).symm
  haveI : Nonempty (ULift.{u} (Fin (Fintype.card X))) := e.surjective.nonempty
  have g := (Iso.comap e G).egirth_eq
  obtain ⟨r,t⟩ := h (G.comap e) (by rw [g];exact a) (by rw [g];exact b)
  refine ⟨r,?_⟩
  intro q hq cl
  let f := Equiv.prodCongr e (Equiv.refl (Fin q))
  exact t q hq (transfer f _ _ (fun i j => by
    simp [f, StrongAdj, comap_adj]) _ cl)

private theorem base : Audit.A2868.claim_3.{0} ↔ Audit.A2868s3.claim_1 := by
  constructor
  · intro h X _ J hg
    have ⟨⟨m,hc⟩,_⟩ := hg
    obtain ⟨v,_⟩ := (cycles J m).mp hc
    haveI : Nonempty X := ⟨v⟩
    have p := (finiteGirth J).mp hg
    obtain ⟨r,t⟩ := h (graph J) p.1 p.2
    refine ⟨r,?_⟩
    intro q a
    have cl := t q a
    rw [rounded] at cl
    exact (chromatic _ _).mpr cl
  · intro h X _ _ _ G a b
    let J : LooplessRel X := ⟨G.Adj,fun _ _ e => e.symm,fun _ e => e.ne rfl⟩
    obtain ⟨r,t⟩ := h X J ((finiteGirth J).mpr ⟨a,b⟩)
    refine ⟨r,?_⟩
    intro q p
    rw [rounded]
    exact (chromatic _ _).mp (t q p)

theorem solution : Audit.A2868.claim_3.{u} ↔ Audit.A2868s3.claim_1 :=
  (Iff.intro transport.{u,0} transport.{0,u}).trans base

end Sub.S2868s3
