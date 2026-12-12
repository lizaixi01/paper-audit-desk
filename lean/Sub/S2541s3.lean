import Mathlib
import Audit.A2541
import Audit.A2541s3

set_option autoImplicit false

namespace Sub.S2541s3

theorem solution : Audit.A2541.claim_3 ↔ Audit.A2541s3.claim_1 := by
  have pt : ∀ n : ℕ, (¬ Audit.A2541.Two n) ↔ Audit.A2541s3.AllPartitionsContainPythagoreanTriple n := by
    intro n
    constructor
    · intro hnot A B hunion hdisj
      by_contra hcon
      push_neg at hcon
      obtain ⟨hA, hB⟩ := hcon
      apply hnot
      refine ⟨fun i => if i ∈ A then true else false, ?_⟩
      intro a b c htrip hmono
      unfold Audit.A2541.Trip Audit.A2541.Py at htrip
      obtain ⟨⟨ha0, hb0, hc0, heq⟩, han, hbn, hcn⟩ := htrip
      have haI : a ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨ha0, han⟩
      have hbI : b ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hb0, hbn⟩
      have hcI : c ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hc0, hcn⟩
      have inB : ∀ i : ℕ, i ∈ Finset.Icc 1 n → i ∉ A → i ∈ B := by
        intro i hi hiA
        have hmem : i ∈ A ∪ B := by
          rw [hunion]
          exact hi
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd h hiA
        · exact h
      by_cases haA : a ∈ A
      · have hbA : b ∈ A := by
          by_contra hbA
          have e : (if a ∈ A then true else false) = (if b ∈ A then true else false) := hmono.1
          rw [if_pos haA, if_neg hbA] at e
          simp at e
        have hcA : c ∈ A := by
          by_contra hcA
          have e : (if b ∈ A then true else false) = (if c ∈ A then true else false) := hmono.2
          rw [if_pos hbA, if_neg hcA] at e
          simp at e
        exact hA ⟨a, b, c, haA, hbA, hcA, heq⟩
      · have hbA : b ∉ A := by
          intro hbA
          have e : (if a ∈ A then true else false) = (if b ∈ A then true else false) := hmono.1
          rw [if_neg haA, if_pos hbA] at e
          simp at e
        have hcA : c ∉ A := by
          intro hcA
          have e : (if b ∈ A then true else false) = (if c ∈ A then true else false) := hmono.2
          rw [if_neg hbA, if_pos hcA] at e
          simp at e
        exact hB ⟨a, b, c, inB a haI haA, inB b hbI hbA, inB c hcI hcA, heq⟩
    · intro hQ htwo
      unfold Audit.A2541.Two at htwo
      obtain ⟨f, hf⟩ := htwo
      unfold Audit.A2541s3.AllPartitionsContainPythagoreanTriple at hQ
      have hunion : ((Finset.Icc 1 n).filter (fun i => f i = true)) ∪ ((Finset.Icc 1 n).filter (fun i => f i = false)) = Finset.Icc 1 n := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi
          by_cases hfi : f i = true
          · exact Or.inl ⟨hi, hfi⟩
          · have hff : f i = false := by
              cases h : f i
              · rfl
              · exact absurd h hfi
            exact Or.inr ⟨hi, hff⟩
      have hdisj : Disjoint ((Finset.Icc 1 n).filter (fun i => f i = true)) ((Finset.Icc 1 n).filter (fun i => f i = false)) := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        simp only [Finset.mem_filter] at hiA hiB
        obtain ⟨-, htrue⟩ := hiA
        obtain ⟨-, hfalse⟩ := hiB
        rw [htrue] at hfalse
        simp at hfalse
      rcases hQ _ _ hunion hdisj with hcase | hcase
      · unfold Audit.A2541s3.ContainsPythagoreanTriple at hcase
        obtain ⟨a, b, c, ha, hb, hc, heq⟩ := hcase
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb hc
        obtain ⟨⟨ha1, han⟩, hfa⟩ := ha
        obtain ⟨⟨hb1, hbn⟩, hfb⟩ := hb
        obtain ⟨⟨hc1, hcn⟩, hfc⟩ := hc
        exact hf a b c ⟨⟨by omega, by omega, by omega, heq⟩, han, hbn, hcn⟩ ⟨by rw [hfa, hfb], by rw [hfb, hfc]⟩
      · unfold Audit.A2541s3.ContainsPythagoreanTriple at hcase
        obtain ⟨a, b, c, ha, hb, hc, heq⟩ := hcase
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb hc
        obtain ⟨⟨ha1, han⟩, hfa⟩ := ha
        obtain ⟨⟨hb1, hbn⟩, hfb⟩ := hb
        obtain ⟨⟨hc1, hcn⟩, hfc⟩ := hc
        exact hf a b c ⟨⟨by omega, by omega, by omega, heq⟩, han, hbn, hcn⟩ ⟨by rw [hfa, hfb], by rw [hfb, hfc]⟩
  unfold Audit.A2541.claim_3 Audit.A2541s3.claim_1
  constructor
  · intro h n hn hQ m hm
    exact (pt m).mp (h n hn ((pt n).mpr hQ) m hm)
  · intro h n hn hnot m hm
    exact (pt m).mpr (h n hn ((pt n).mp hnot) m hm)

end Sub.S2541s3
