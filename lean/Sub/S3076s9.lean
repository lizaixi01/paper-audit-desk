import Mathlib
import Audit.A3076
import Audit.A3076s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3076s9

open Audit.A3076 Audit.A3076s9 Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {E : Finset (Finset V)}

private theorem edges (h₂ : ∀ e ∈ E, e.card = 2)
    (h : ∀ a b, G.Adj a b ↔ {a,b} ∈ E) (X : Finset V) :
    inducedEdges G X = spannedEdges E X := by
  ext e
  simp only [inducedEdges, spannedEdges, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a,ha,b,hb,hab,rfl⟩
    exact ⟨(h a b).mp hab,by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption⟩
  · rintro ⟨he,hx⟩
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (h₂ e he)
    exact ⟨a,hx (by simp),b,hx (by simp),(h a b).mpr he,rfl⟩

private theorem degrees (h₂ : ∀ e ∈ E, e.card = 2)
    (h : ∀ a b, G.Adj a b ↔ {a,b} ∈ E) (X : Finset V) {v : V} (hv : v ∈ X) :
    (inducedDeg G X v : ℝ) = degSpanned E X v := by
  unfold inducedDeg degSpanned
  congr 1
  refine card_bij (fun w _ => ({v,w} : Finset V)) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw,ha⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(h v w).mp ha,by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption⟩,by simp⟩
  · intro w hw z _ he
    have hne := (mem_filter.mp hw).2.ne.symm
    have hwz : w ∈ ({v,z} : Finset V) := he ▸ (by simp : w ∈ ({v,w} : Finset V))
    simpa [hne] using hwz
  · intro e he
    obtain ⟨hx,hv'⟩ := mem_filter.mp he
    obtain ⟨he,hsub⟩ := mem_filter.mp hx
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (h₂ e he)
    simp only [mem_insert,mem_singleton] at hv'
    rcases hv' with rfl | rfl
    · exact ⟨b,mem_filter.mpr ⟨hsub (by simp),(h _ _).mpr he⟩,rfl⟩
    · exact ⟨a,mem_filter.mpr ⟨hsub (by simp),((h _ _).mpr he).symm⟩,pair_comm _ _⟩

private theorem coeff (h₂ : ∀ e ∈ E, e.card = 2)
    (h : ∀ a b, G.Adj a b ↔ {a,b} ∈ E) (X : Finset V) :
    hH G X = hfun E X := by
  unfold hH hfun
  rw [edges h₂ h]
  apply congrArg (fun z => -ind X + (∑ e ∈ spannedEdges E X, ind e) - z)
  exact sum_congr rfl (fun v hv => by rw [degrees h₂ h X hv]; rfl)

theorem solution : Audit.A3076.claim_9 ↔ Audit.A3076s9.claim_1 := by
  classical
  constructor
  · intro h V _ _ E h₂ A B
    let G : SimpleGraph V :=
      { Adj := fun a b => {a,b} ∈ E
        symm := ⟨fun a b hab => by rw [pair_comm]; exact hab⟩
        loopless := ⟨fun v hv => (card_pair_eq_two_iff.mp (h₂ {v,v} hv)) rfl⟩ }
    have hc : ∀ a b, G.Adj a b ↔ {a,b} ∈ E := fun _ _ => Iff.rfl
    simpa only [coeff h₂ hc, show tVec A B = tSet A B from rfl] using h V G A B
  · intro h V _ _ G _ A B
    let E := inducedEdges G univ
    have h₂ : ∀ e ∈ E, e.card = 2 := by
      intro e he
      obtain ⟨u,_,v,_,ha,rfl⟩ := (mem_filter.mp he).2
      exact card_pair_eq_two_iff.mpr ha.ne
    have hc : ∀ a b, G.Adj a b ↔ {a,b} ∈ E := by
      intro a b
      constructor
      · intro hab
        exact mem_filter.mpr ⟨mem_univ _,a,mem_univ _,b,mem_univ _,hab,rfl⟩
      · intro he
        obtain ⟨u,_,v,_,ha,eq⟩ := (mem_filter.mp he).2
        have aa : a ∈ ({u,v} : Finset V) := by rw [← eq]; simp
        have bb : b ∈ ({u,v} : Finset V) := by rw [← eq]; simp
        have hn := card_pair_eq_two_iff.mp (h₂ {a,b} he)
        simp only [mem_insert,mem_singleton] at aa bb
        rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;> first | exact ha | exact ha.symm | contradiction
    simpa only [coeff h₂ hc, show tVec A B = tSet A B from rfl] using h E h₂ A B

end Sub.S3076s9
