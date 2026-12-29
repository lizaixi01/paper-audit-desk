import Mathlib
import Audit.A2897
import Audit.A2897s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2897s3

open Audit.A2897
universe u

private theorem degree {V W : Type*} {n s : ℕ} (e : W ≃ V) (G : Fin s → SimpleGraph V)
    (h : MinDegHalf (n := n) G) : MinDegHalf (n := n) (fun i => (G i).comap e) := by
  intro i v
  have eq : degOf (fun i => (G i).comap e) i v = degOf G i (e v) :=
    Nat.card_congr (e.subtypeEquiv (by intro a; rfl))
  rw [eq]
  exact h i (e v)

private theorem move {V W : Type*} {k s : ℕ} [NeZero k] (e : W ≃ V)
    {G : Fin s → SimpleGraph V} {x : Fin k → W} {c : Fin k → Fin s}
    (hx : CycleTrans (fun i => (G i).comap e) x c) : CycleTrans G (e ∘ x) c :=
  ⟨e.injective.comp hx.1, hx.2.1, hx.2.2⟩

open Audit.A2897s3

private def closed {V : Type} {m : ℕ} [NeZero m] (x : Fin m → V) : Fin (m+1) → V :=
  Fin.lastCases (x 0) x

private theorem start {V : Type} {m : ℕ} [NeZero m] (x : Fin m → V) :
    cycleVertex (closed x) = x := by
  funext i
  change closed x i.castSucc = x i
  simp [closed]

private theorem simple {V : Type} {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : Fin m → V)
    (hx : Function.Injective x) : IsSimpleCycleSeq m (closed x) := by
  refine ⟨hm, ?_, ?_⟩
  · rw [start]
    exact fun i j h => hx h
  · change closed x (0 : Fin m).castSucc = closed x (Fin.last m)
    simp only [closed, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem step {V : Type} {m : ℕ} [NeZero m] {x : Fin (m+1) → V}
    (h : IsSimpleCycleSeq m x) (i : Fin m) :
    cycleNextVertex x i = cycleVertex x (i+1) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ a =>
    change x i.succ = x (i+1).castSucc
    by_cases he : i = Fin.last a
    · subst i
      rw [Fin.succ_last, Fin.last_add_one]
      exact h.2.2.symm
    · congr 1
      exact Fin.ext (by simp [Fin.val_add_one,he])

private theorem edges {V : Type} {m n : ℕ} [NeZero m] {G : Fin n → SimpleGraph V}
    {x : Fin m → V} {c : Fin m → Fin n} (h : CycleTrans G x c) (hm : 3 ≤ m) :
    ∀ i, (G (c i)).Adj (cycleVertex (closed x) i) (cycleNextVertex (closed x) i) := by
  intro i
  rw [step (simple hm x h.1), start]
  exact h.2.2 i

private theorem cyclic {V : Type} {m n : ℕ} [NeZero m] {G : Fin n → SimpleGraph V}
    {x : Fin (m+1) → V} {c : Fin m → Fin n} (hs : IsSimpleCycleSeq m x)
    (hc : Function.Injective c)
    (h : ∀ i, (G (c i)).Adj (cycleVertex x i) (cycleNextVertex x i)) :
    CycleTrans G (cycleVertex x) c := by
  refine ⟨fun i j => hs.2.1 i j, hc, ?_⟩
  intro i
  rw [← step hs]
  exact h i

theorem solution : Audit.A2897.claim_3.{u} ↔ Audit.A2897s3.claim_1 := by
  classical
  constructor
  · intro h n V G hn hn' hd hno
    cases n with
    | zero => omega
    | succ l =>
      letI : NeZero l := ⟨by omega⟩
      letI : Finite V := Nat.finite_of_card_ne_zero (by omega)
      letI := Fintype.ofFinite V
      let e : ULift.{u} V ≃ V := Equiv.ulift
      have hv : Fintype.card (ULift.{u} V) = l+1 :=
        (Fintype.card_congr e).trans (Nat.card_eq_fintype_card.symm.trans hn')
      have hnH : ∀ x : Fin (l+1) → ULift.{u} V, ∀ c : Fin (l+1) → Fin (l+1),
          CycleTrans (fun i => (G i).comap e) x c ∧ Function.Bijective x ∧ Function.Bijective c →
          False := by
        rintro x c ⟨hx,hb,hc⟩
        have hh := move e hx
        apply hno
        refine ⟨closed (e ∘ x),c,simple (by omega) _ hh.1,hc,?_,edges hh (by omega)⟩
        rw [start]
        exact (e.bijective.comp hb).2
      obtain ⟨x,c,hx⟩ := h l (ULift.{u} V) hv (fun i => (G i).comap e) (by omega)
        (degree e G hd) hnH
      have hh := move e hx
      change HasCycleTransversalOfLength (m := l) G
      exact ⟨closed (e ∘ x),c,simple (by omega) _ hh.1,hh.2.1,edges hh (by omega)⟩
  · intro h l _ V _ _ hv G hl hd hno
    let e := (Fintype.equivFinOfCardEq hv).symm
    let H := fun i => (G i).comap e
    have hnH : ¬ HasHamiltonianTransversal H := by
      rintro ⟨x,c,hs,hc,hsu,ha⟩
      have hcy : CycleTrans H (cycleVertex x) c := cyclic hs hc.1 ha
      exact hno _ c ⟨move e hcy, e.bijective.comp ⟨hcy.1,hsu⟩, hc⟩
    have hb : HasCycleTransversalOfLength (m := l) H :=
      h (l+1) (Fin (l+1)) H (by omega) (by simp) (degree e G hd) hnH
    obtain ⟨x,c,hs,hc,ha⟩ := hb
    have hcy : CycleTrans H (cycleVertex x) c := cyclic hs hc ha
    exact ⟨_,c,move e hcy⟩

end Sub.S2897s3
