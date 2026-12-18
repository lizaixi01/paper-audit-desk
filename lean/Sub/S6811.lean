import Audit.A4765
import Audit.A4765s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6811

private def d3ToFig3 (x : Audit.A4765.D3) : Audit.A4765s36.Fig3 :=
  match x.id with
  | ⟨0, _⟩ => .zero
  | ⟨1, _⟩ => .a
  | ⟨2, _⟩ => .b
  | ⟨3, _⟩ => .c
  | ⟨4, _⟩ => .d
  | ⟨5, _⟩ => .h
  | ⟨6, _⟩ => .g
  | ⟨7, _⟩ => .e
  | ⟨8, _⟩ => .f
  | ⟨9, _⟩ => .one

private def fig3ToD3 : Audit.A4765s36.Fig3 → Audit.A4765.D3
  | .zero => ⟨0⟩
  | .a => ⟨1⟩
  | .b => ⟨2⟩
  | .c => ⟨3⟩
  | .d => ⟨4⟩
  | .h => ⟨5⟩
  | .g => ⟨6⟩
  | .e => ⟨7⟩
  | .f => ⟨8⟩
  | .one => ⟨9⟩

private lemma fig3ToD3_d3ToFig3 (x : Audit.A4765.D3) : fig3ToD3 (d3ToFig3 x) = x := by
  rcases x with ⟨i⟩
  fin_cases i <;> rfl

private lemma d3ToFig3_fig3ToD3 (y : Audit.A4765s36.Fig3) : d3ToFig3 (fig3ToD3 y) = y := by
  cases y <;> rfl

private lemma d3_le_iff (x y : Audit.A4765.D3) : x ≤ y ↔ d3ToFig3 x ≤ d3ToFig3 y := by
  rcases x with ⟨i⟩; rcases y with ⟨j⟩
  change (Audit.A4765.heThree.le i j = true) ↔ d3ToFig3 ⟨i⟩ ≤ d3ToFig3 ⟨j⟩
  fin_cases i <;> fin_cases j <;> decide

private lemma d3_lt_iff (x y : Audit.A4765.D3) : x < y ↔ d3ToFig3 x < d3ToFig3 y := by
  simp only [lt_iff_le_not_ge, d3_le_iff]

private lemma semi_iff_printed (P : Audit.A4765.Bands Audit.A4765.D3)
    (a b : Fin (P.n + 1) → Audit.A4765s36.Fig3)
    (ha : ∀ i : Fin (P.n + 1), a i = d3ToFig3 (P.a i.1))
    (hb : ∀ i : Fin (P.n + 1), b i = d3ToFig3 (P.b i.1)) :
    P.semi true ↔ Audit.A4765s36.IsPrintedSemiLinearSum a b := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨x, hxa, hxb⟩ := h1 i.1 (Nat.le_of_lt_succ i.2)
      refine ⟨d3ToFig3 x, ?_, ?_⟩
      · rw [ha i]
        exact (d3_lt_iff _ _).mp hxa
      · rw [hb i]
        exact (d3_le_iff _ _).mp hxb
    · intro i j hij
      rw [hb i, ha j]
      exact (d3_le_iff _ _).mp (h2 i.1 (Nat.le_of_lt_succ i.2) j.1 (Nat.le_of_lt_succ j.2) hij)
    · intro i j hne
      rw [Set.disjoint_left]
      intro y hyi hyj
      have hne' : i.1 ≠ j.1 := fun heq => hne (Fin.ext heq)
      have hdisj := Set.disjoint_left.mp (h3 i.1 (Nat.le_of_lt_succ i.2) j.1 (Nat.le_of_lt_succ j.2) hne')
      exact hdisj
        ⟨(d3_lt_iff _ _).mpr (by rw [d3ToFig3_fig3ToD3, ← ha i]; exact hyi.1),
         (d3_lt_iff _ _).mpr (by rw [d3ToFig3_fig3ToD3, ← hb i]; exact hyi.2)⟩
        ⟨(d3_lt_iff _ _).mpr (by rw [d3ToFig3_fig3ToD3, ← ha j]; exact hyj.1),
         (d3_lt_iff _ _).mpr (by rw [d3ToFig3_fig3ToD3, ← hb j]; exact hyj.2)⟩
    · intro y i
      obtain ⟨hca, hcb⟩ := h4 i.1 (Nat.le_of_lt_succ i.2)
      constructor
      · rcases hca (fig3ToD3 y) with hle | hle
        · exact Or.inr (by rw [ha i, ← d3ToFig3_fig3ToD3 y]; exact (d3_le_iff _ _).mp hle)
        · exact Or.inl (by rw [ha i, ← d3ToFig3_fig3ToD3 y]; exact (d3_le_iff _ _).mp hle)
      · rcases hcb (fig3ToD3 y) with hle | hle
        · exact Or.inr (by rw [hb i, ← d3ToFig3_fig3ToD3 y]; exact (d3_le_iff _ _).mp hle)
        · exact Or.inl (by rw [hb i, ← d3ToFig3_fig3ToD3 y]; exact (d3_le_iff _ _).mp hle)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      let fi : Fin (P.n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      obtain ⟨y, hya, hyb⟩ := h1 fi
      refine ⟨fig3ToD3 y, ?_, ?_⟩
      · exact (d3_lt_iff _ _).mpr (by rwa [d3ToFig3_fig3ToD3, ← ha fi])
      · exact (d3_le_iff _ _).mpr (by rwa [d3ToFig3_fig3ToD3, ← hb fi])
    · intro i hi j hj hij
      let fi : Fin (P.n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      let fj : Fin (P.n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      exact (d3_le_iff _ _).mpr (by rw [← hb fi, ← ha fj]; exact h2 fi fj hij)
    · intro i hi j hj hne
      let fi : Fin (P.n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      let fj : Fin (P.n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      have hne' : fi ≠ fj := fun heq => hne (congrArg Fin.val heq)
      rw [Set.disjoint_left]
      intro x hxi hxj
      exact Set.disjoint_left.mp (h3 fi fj hne')
        ⟨by rw [ha fi]; exact (d3_lt_iff _ _).mp hxi.1,
         by rw [hb fi]; exact (d3_lt_iff _ _).mp hxi.2⟩
        ⟨by rw [ha fj]; exact (d3_lt_iff _ _).mp hxj.1,
         by rw [hb fj]; exact (d3_lt_iff _ _).mp hxj.2⟩
    · intro i hi
      let fi : Fin (P.n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      refine ⟨fun x => ?_, fun x => ?_⟩
      · rcases (h4 (d3ToFig3 x) fi).1 with hle | hle
        · exact Or.inr ((d3_le_iff _ _).mpr (by rwa [← ha fi]))
        · exact Or.inl ((d3_le_iff _ _).mpr (by rwa [← ha fi]))
      · rcases (h4 (d3ToFig3 x) fi).2 with hle | hle
        · exact Or.inr ((d3_le_iff _ _).mpr (by rwa [← hb fi]))
        · exact Or.inl ((d3_le_iff _ _).mpr (by rwa [← hb fi]))

theorem solution : Audit.A4765.claim_36 ↔ Audit.A4765s36.claim_1 := by
  have hA := semi_iff_printed Audit.A4765.exA (fun _ => Audit.A4765s36.Fig3.b)
    (fun _ => Audit.A4765s36.Fig3.g) (fun _ => rfl) (fun _ => rfl)
  have hB := semi_iff_printed Audit.A4765.exB
    (fun i => if i.1 = 0 then Audit.A4765s36.Fig3.zero else Audit.A4765s36.Fig3.g)
    (fun i => if i.1 = 0 then Audit.A4765s36.Fig3.a else Audit.A4765s36.Fig3.one)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  exact and_congr hA hB

end Sub.S6811
