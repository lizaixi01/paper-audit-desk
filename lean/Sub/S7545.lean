import Mathlib
import Audit.A4765
import Audit.A4765s49

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7545

open Audit.A4765 Audit.A4765s49

theorem norm_equiv {L : Type} [Lattice L] {a b : L} {P : Bin L} (ab : a ≤ b) :
    onTN (Set.Icc a b) b P ↔ intervalNorm a b P := by
  constructor
  · rintro ⟨⟨closed,mono,comm,assoc,_⟩,_,unit⟩
    exact ⟨unit, fun x hx y hy => ⟨closed x hx y hy, comm x hx y hy,
      fun z hz => ⟨mono x hx y hy z hz, assoc x hx y hy z hz⟩⟩⟩
  · rintro ⟨unit,prop⟩
    have hb : b ∈ Set.Icc a b := ⟨ab,le_rfl⟩
    have bound : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, P x y ≤ x := by
      intro x hx y hy
      have h := ((prop x hx y hy).2.2 b hb).1 hy.2
      rwa [(prop x hx b hb).2.1, unit x hx] at h
    refine ⟨⟨fun x hx y hy => (prop x hx y hy).1,
      fun x hx y hy z hz => ((prop x hx y hy).2.2 z hz).1,
      fun x hx y hy => (prop x hx y hy).2.1,
      fun x hx y hy z hz => ((prop x hx y hy).2.2 z hz).2, ?_⟩,hb,unit⟩
    intro x hx y hy
    exact le_inf (bound x hx y hy) ((prop x hx y hy).2.1.le.trans (bound y hy x hx))

noncomputable def outside (a b : ℝ) (P : Bin ℝ) (x y : ℝ) : ℝ :=
  if x ∈ Set.Icc a b ∧ y ∈ Set.Icc a b then P x y else -2/(b-a)

theorem extend_norm {a b : ℝ} {P : Bin ℝ} (hp : intervalNorm a b P) (ab : a ≤ b) :
    intervalNorm a b (outside a b P) := by
  have eq (x y) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
      outside a b P x y = P x y := by simp [outside,hx,hy]
  constructor
  · intro x hx
    rw [eq b x ⟨ab,le_rfl⟩ hx]
    exact hp.1 x hx
  intro x hx y hy
  have h := hp.2 x hx y hy
  rw [eq x y hx hy,eq y x hy hx]
  refine ⟨h.1,h.2.1,?_⟩
  intro z hz
  rw [eq x z hx hz,eq y z hy hz,eq _ z h.1 hz,eq x _ hx (hp.2 y hy z hz).1]
  exact h.2.2 z hz

theorem solution : Audit.A4765.claim_49 ↔ Audit.A4765s49.claim_1 := by
  constructor
  · intro h I order a b P ends disjoint laws
    let G : Pieces ℝ I := ⟨a,b,fun i => outside (a i) (b i) (P i)⟩
    have hg : G.segments := ⟨ends,disjoint⟩
    obtain ⟨W,hw,tn⟩ := h I G hg (fun i =>
      (norm_equiv (ends i).2.1.le).mpr (extend_norm (laws i) (ends i).2.1.le))
    refine ⟨W,(norm_equiv (by norm_num : (0:ℝ) ≤ 1)).mp tn,?_⟩
    intro x hx y hy
    obtain ⟨localRule,other⟩ := hw x hx y hy
    constructor
    · intro i hi hj
      let u := (x-a i)/(b i-a i)
      let v := (y-a i)/(b i-a i)
      have rule : W x y = a i + (b i-a i) * outside (a i) (b i) (P i) u v :=
        localRule i ⟨hi,hj⟩
      have domain : u ∈ Set.Icc (a i) (b i) ∧ v ∈ Set.Icc (a i) (b i) := by
        by_contra bad
        have wpos : 0 ≤ W x y := (tn.1.1 x hx y hy).1
        have hne := sub_ne_zero.mpr (ends i).2.1.ne'
        rw [outside, ite_eq_right bad, mul_div_cancel₀ _ hne] at rule
        linarith [(ends i).2.1,(ends i).2.2]
      rw [outside, ite_eq_left domain] at rule
      exact ⟨domain.1,domain.2,rule⟩
    · intro none
      exact other (fun i hi => none ⟨i,hi⟩)
  · intro h I order G hg laws
    obtain ⟨W,tn,rule⟩ := h I G.a G.b G.r hg.1 hg.2
      (fun i => (norm_equiv (hg.1 i).2.1.le).mp (laws i))
    refine ⟨W,?_,(norm_equiv (by norm_num : (0:ℝ) ≤ 1)).mpr tn⟩
    intro x hx y hy
    obtain ⟨localRule,other⟩ := rule x hx y hy
    exact ⟨fun i hi => (localRule i hi.1 hi.2).2.2,
      fun none => other (fun ex => by obtain ⟨i,hx,hy⟩ := ex; exact none i ⟨hx,hy⟩)⟩

end Sub.S7545
