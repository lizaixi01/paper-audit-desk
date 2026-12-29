import Mathlib
import Audit.A2824
import Audit.A2824s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2824s5

open Audit.A2824 Audit.A2824s5

private abbrev RealLp (I : Type) := lp (fun _ : I => ℝ) ⊤
private abbrev One (I : Type) := I × ℝ × ℝ
private abbrev Two (I : Type) := I × I × ℝ × ℝ × ℝ

private def Cut {I : Type} (u : Set (One I)) (v : Set (Two I)) : Set (RealLp I) :=
  {x | (∀ c ∈ u, c.2.1 * x c.1 ≤ c.2.2) ∧
    ∀ c ∈ v, c.2.2.1 * x c.1 + c.2.2.2.1 * x c.2.1 ≤ c.2.2.2.2}

private def Extends {I : Type} (W : Set (Linf I)) : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → W),
    (∀ a b : A, dInf I (f a).val (f b).val ≤ dist a b) →
    ∃ g : B → W, (∀ x : B, ∀ hx : x ∈ A, g x = f ⟨x,hx⟩) ∧
      ∀ x y : B, dInf I (g x).val (g y).val ≤ dist x y

private theorem bounded {I : Type} (x : RealLp I) :
    ∃ M : ℝ, ∀ i, |x i| ≤ M := by
  refine ⟨‖x‖, fun i => ?_⟩
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x i

private theorem summableSup {I : Type} (x : Linf I) : Memℓp x.1 ⊤ := by
  rw [memℓp_infty_iff]
  obtain ⟨M,hM⟩ := x.2
  refine ⟨M,?_⟩
  rintro _ ⟨i,rfl⟩
  simpa only [Real.norm_eq_abs] using hM i

private theorem sameDist {I : Type} (x y : RealLp I) :
    dist x y = dInf I ⟨x,bounded x⟩ ⟨y,bounded y⟩ := by
  rw [dist_eq_norm,lp.norm_eq_ciSup]
  change sSup (Set.range _) = sSup _
  congr 1
  ext r
  simp only [Set.mem_range, Set.mem_setOf_eq, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
  exact exists_congr fun i => eq_comm

private theorem bridge {I : Type} (U : Set (RealLp I)) (W : Set (Linf I))
    (h : ∀ x : RealLp I, x ∈ U ↔ (⟨x,bounded x⟩ : Linf I) ∈ W) :
    (U.Nonempty → IsInjectiveMetric U) ↔ (W.Nonempty → Extends W) := by
  let toW : U → W := fun x => ⟨⟨x.1,bounded x.1⟩,(h x.1).mp x.2⟩
  let toU : W → U := fun x =>
    ⟨⟨x.1.1,summableSup x.1⟩,(h ⟨x.1.1,summableSup x.1⟩).mpr x.2⟩
  have uw : ∀ x : U, toU (toW x) = x := fun _ => rfl
  have wu : ∀ x : W, toW (toU x) = x := fun _ => rfl
  have dU (x y : U) : dist x y = dInf I (toW x).1 (toW y).1 := sameDist x.1 y.1
  have dW (x y : W) : dist (toU x) (toU y) = dInf I x.1 y.1 := sameDist (toU x).1 (toU y).1
  constructor
  · intro k hw B _ A f hf
    have hu : U.Nonempty := ⟨_,(toU ⟨hw.choose,hw.choose_spec⟩).2⟩
    obtain ⟨g,hg,e⟩ := k hu B A (fun x => toU (f x)) (by
      rw [lipschitzWith_iff_dist_le_mul]
      exact fun x y => by simpa only [dW,NNReal.coe_one,one_mul] using hf x y)
    refine ⟨fun x => toW (g x),fun x hx => ?_,?_⟩
    · exact (congrArg toW (e ⟨x,hx⟩)).trans (wu _)
    · rw [lipschitzWith_iff_dist_le_mul] at hg
      exact fun x y => by simpa only [dU,NNReal.coe_one,one_mul] using hg x y
  · intro k hu B _ A f hf
    have hw : W.Nonempty := ⟨_,(toW ⟨hu.choose,hu.choose_spec⟩).2⟩
    rw [lipschitzWith_iff_dist_le_mul] at hf
    obtain ⟨g,e,hg⟩ := k hw B A (fun x => toW (f x)) (by
      exact fun x y => by simpa only [dU,NNReal.coe_one,one_mul] using hf x y)
    refine ⟨fun x => toU (g x),?_,?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      exact fun x y => by simpa only [dW,NNReal.coe_one,one_mul] using hg x y
    · exact fun x => (congrArg toU (e x x.2)).trans (uw _)

private def one {I : Type} (c : One I) : Audit.A2824s5.Con I := Audit.A2824s5.Con.one c.2.1 c.1 c.2.2
private def two {I : Type} (c : Two I) : Audit.A2824s5.Con I :=
  Audit.A2824s5.Con.two c.2.2.1 c.1 c.2.2.2.1 c.2.1 c.2.2.2.2

private theorem cutImage {I : Type} (u : Set (One I)) (v : Set (Two I)) :
    ((Cut u v).Nonempty → IsInjectiveMetric (Cut u v)) ↔
      ((Qset I (one '' u ∪ two '' v)).Nonempty → Extends (Qset I (one '' u ∪ two '' v))) := by
  apply bridge
  intro x
  constructor
  · intro h c hc
    rcases hc with ⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩
    · exact h.1 a ha
    · exact h.2 b hb
  · intro h
    exact ⟨fun a ha => h (one a) (Or.inl ⟨a,ha,rfl⟩),
      fun b hb => h (two b) (Or.inr ⟨b,hb,rfl⟩)⟩

theorem solution : Audit.A2824.claim_5 ↔ Audit.A2824s5.claim_1 := by
  constructor
  · intro h I S hi hs
    letI := hi
    let u : Set (One I) := {c | one c ∈ S}
    let v : Set (Two I) := {c | two c ∈ S}
    have e : one '' u ∪ two '' v = S := by
      ext c
      constructor
      · rintro (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
        · exact hz
        · exact hz
      · intro hc
        cases c with
        | one a i C => exact Or.inl ⟨(i,a,C),hc,rfl⟩
        | two a i b j C => exact Or.inr ⟨(i,j,a,b,C),hc,rfl⟩
    have aux := (cutImage u v).mp
      (h I u v (fun a ha => hs (one a) ha) (fun b hb => hs (two b) hb))
    rw [e] at aux
    exact aux
  · intro h I hi u v hu hv
    refine (cutImage u v).mpr (h I _ hi ?_)
    intro c hc
    rcases hc with ⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩
    · exact hu a ha
    · exact hv b hb

end Sub.S2824s5
