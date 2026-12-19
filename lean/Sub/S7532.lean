import Mathlib
import Audit.A4765
import Audit.A4765s45

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7532

open Audit.A4765 Audit.A4765s45

theorem convertPiece {L : Type} [CompleteLattice L] {a b : L} {R : Bin L}
    (h : piece a b R) : onLeftSub (Set.Icc a b) R := by
  refine ⟨⟨fun x hx y hy => (h.2.1 x hx y hy).1, ?_, ?_, ?_, ?_⟩, h.2.2⟩
  · exact fun x hx y hy z hz => ((h.2.1 x hx y hy).2.2.2 z hz).1
  · exact fun x hx y hy => (h.2.1 x hx y hy).2.2.1
  · exact fun x hx y hy z hz => ((h.2.1 x hx y hy).2.2.2 z hz).2
  · exact fun x hx y hy => (h.2.1 x hx y hy).2.1

theorem convertBack {L : Type} [CompleteLattice L] {a b : L} {R : Bin L}
    (ab : a ≤ b) (h : onLeftSub (Set.Icc a b) R) : piece a b R := by
  obtain ⟨⟨closed,mono,comm,assoc,below⟩,cont⟩ := h
  refine ⟨?_,?_,cont⟩
  · intro y hy
    have ha : a ∈ Set.Icc a b := ⟨le_rfl,ab⟩
    exact le_antisymm ((below a ha y hy).trans inf_le_left) (closed a ha y hy).1
  · intro x hx y hy
    exact ⟨closed x hx y hy, below x hx y hy, comm x hx y hy,
      fun z hz => ⟨mono x hx y hy z hz,assoc x hx y hy z hz⟩⟩

theorem cross_eq {L : Type} [CompleteLattice L] {n : ℕ} {c : ℕ → L}
    {P : ℕ → Bin L} {T : Bin L} (cuts : chainCuts n c) (rule : follows n c P T)
    {i : ℕ} (hi : i < n) {x z : L} (hx : x ∈ Set.Ioc (c i) (c (i+1))) (hz : z ≤ c i) :
    T x z = z := by
  rw [(rule x z).2, inf_eq_right.mpr (hz.trans hx.1.le)]
  intro j hj hh
  rcases lt_or_ge j i with h|h
  · exact hx.1.not_ge (hh.1.2.trans (cut_mono cuts h hi.le))
  · exact hh.2.1.not_ge (hz.trans (cut_mono cuts h hj.le))

theorem solution : Audit.A4765.claim_45 ↔ Audit.A4765s45.claim_1 := by
  constructor
  · intro h L inst n hn c P T bot top steps comp pieces neutral rule fallback
    have cuts : chainCuts n c := by
      refine ⟨hn,bot,top,?_⟩
      intro i j hij hj
      induction j with
      | zero => omega
      | succ j ih =>
        have hs := steps j (by omega)
        rcases (show i ≤ j by omega).eq_or_lt with he|hl
        · subst i; exact hs
        · exact (ih hl (by omega)).trans hs
    have lin := cut_linear cuts (fun i hi x => (comp x i hi).symm)
    have good : goodParts n c P := by
      have ht := convertPiece (pieces (n-1) (by omega))
      rw [Nat.sub_add_cancel hn] at ht
      refine ⟨fun i hi => convertPiece (pieces i (by omega)), ⟨ht.1,?_,neutral⟩,ht.2⟩
      exact ⟨cut_mono cuts (by omega) le_rfl,le_rfl⟩
    have followsT : follows n c P T := by
      intro x y
      refine ⟨fun i hi hh => rule i hi x hh.1 y hh.2, ?_⟩
      intro none
      apply fallback
      rintro ⟨i,hi,hx,hy⟩
      exact none i hi ⟨hx,hy⟩
    intro i hi x hx y hy z hz
    have a := rule i hi x hx y hy
    have b := h L n c cuts lin P good T followsT i hi x y z ⟨hx,hy⟩ hz
    have e := (pieces i hi).2.1 x ⟨hx.1.le,hx.2⟩ y ⟨hy.1.le,hy.2⟩
    have g : P i x y ⊓ z = z := inf_eq_right.mpr (hz.trans e.1.1)
    have r := cross_eq cuts followsT hi hx hz
    have s := cross_eq cuts followsT hi hy hz
    have q : y ⊓ z = z := inf_eq_right.mpr (hz.trans hy.1.le)
    exact ⟨by rw [a], by rw [← a, b, a, g], g, r.symm, by rw [q], by rw [q,s]⟩
  · intro h L inst n c cuts lin P good T rule i hi x y z insideXY hz
    have hn := cuts.1
    have steps := fun j (hj : j < n) => cuts.2.2.2 j (j+1) (by omega) hj
    have comp : ∀ x : L, ∀ j ≤ n, x ≤ c j ∨ c j ≤ x := by
      intro v j hj
      obtain ⟨u,hu,lo,up⟩ := lin.1 v
      rcases le_or_gt j u with he|he
      · exact Or.inr ((cut_mono cuts he hu.le).trans lo)
      · exact Or.inl (up.trans (cut_mono cuts he hj))
    have pieces : ∀ j < n, piece (c j) (c (j+1)) (P j) := by
      intro j hj
      apply convertBack (steps _ hj).le
      by_cases lt : j+1 < n
      · exact good.1 j lt
      · rw [show j+1=n by omega, show j=n-1 by omega]
        exact ⟨good.2.1.1,good.2.2⟩
    have v := h L n hn c P T cuts.2.1 cuts.2.2.1 steps comp pieces good.2.1.2.2
      (fun j hj a ha b hb => (rule a b).1 j hj ⟨ha,hb⟩)
      (fun a b none => (rule a b).2 fun j hj hh => none ⟨j,hj,hh⟩)
      i hi x insideXY.1 y insideXY.2 z hz
    exact v.1.trans (v.2.1.trans v.2.2.1)

end Sub.S7532
