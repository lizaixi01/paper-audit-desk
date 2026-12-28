import Mathlib
import Audit.A3526
import Audit.A3526s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s6

open Finset Audit.A3526
open scoped Classical

private theorem matchSup (F : Finset (Finset ℕ)) :
    matchNum F = sSup {r : ℕ | ∃ M : Finset (Finset ℕ), M ⊆ F ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = r} := by
  let C := {r : ℕ | ∃ M : Finset (Finset ℕ), M ⊆ F ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = r}
  have bd : BddAbove C := by
    refine ⟨F.card,?_⟩
    rintro _ ⟨M,sub,_,rfl⟩
    exact card_le_card sub
  have ne : C.Nonempty := ⟨0,∅,empty_subset _,by simp, rfl⟩
  apply le_antisymm
  · apply Finset.sup_le
    intro M h
    obtain ⟨sub,dis⟩ := mem_filter.mp h
    exact le_csSup bd ⟨M,mem_powerset.mp sub,dis,rfl⟩
  · apply csSup_le ne
    rintro k ⟨M,sub,dis,rfl⟩
    exact Finset.le_sup (f := card) (b := M) (mem_filter.mpr ⟨mem_powerset.mpr sub,dis⟩)

private theorem number (F : Finset (Finset ℕ)) : matchNum F = Audit.A3526s6.matchingNumber F :=
  matchSup F

private theorem prev (A B : Finset ℕ) : shiftLt A B ↔ Audit.A3526s6.Prec A B := by
  constructor
  · rintro ⟨k,hA,hB,ne,ok⟩
    cases hB
    exact ⟨hA,ne,ok⟩
  · rintro ⟨h,ne,p⟩
    exact ⟨_,h,rfl,ne,p⟩

private theorem init (m k : ℕ) (F : Finset (Finset ℕ)) :
    isInitial m k F ↔ F ⊆ kSubsets m k ∧ Audit.A3526s6.IsInitial m k F := by
  constructor
  · rintro ⟨sub,h⟩
    exact ⟨sub,fun A B hb inc _ p => h A B hb inc ((prev A B).mpr p)⟩
  · rintro ⟨sub,h⟩
    refine ⟨sub,?_⟩
    intro A B hb inc p
    have b := (mem_powersetCard.mp (sub hb)).2
    have q := (prev A B).mp p
    obtain ⟨j,a,c,_,_⟩ := p
    exact h A B hb inc (by omega) q

private theorem sh (m k s : ℕ) (F : Finset (Finset ℕ)) (sub : F ⊆ kSubsets m k) :
    shadow k (slice s F ∅) = Audit.A3526s6.shadow (Audit.A3526s6.famS s F ∅) := by
  unfold Audit.A3526.shadow Audit.A3526s6.shadow
  change _ = (slice s F ∅).biUnion _
  apply Finset.biUnion_congr rfl
  intro A ha
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
  have x := (mem_powersetCard.mp (sub (mem_filter.mp hx).1)).2
  simp [x]

private theorem emptyCase (m k s : ℕ) (F : Finset (Finset ℕ))
    (sub : F ⊆ kSubsets m k) (b : matchNum F ≤ s) (z : k = 0 ∨ s = 0) :
    matchNum (shadow k (slice s F ∅)) ≤ s := by
  have inc : shadow k (slice s F ∅) ⊆ F := by
    intro B hb
    obtain ⟨A,ha,hb⟩ := mem_biUnion.mp hb
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    have mem := (mem_filter.mp hx).1
    have c := (mem_powersetCard.mp (sub mem)).2
    rcases z with rfl|rfl
    · have eq : B = X := by
        have v := (mem_powersetCard.mp hb).2
        rw [card_eq_zero.mp c]
        exact card_eq_zero.mp v
      rwa [eq]
    · have u : ({X} : Finset (Finset ℕ)).card ≤ matchNum F := by
        exact Finset.le_sup (f := card) (b := {X}) (mem_filter.mpr
          ⟨mem_powerset.mpr (singleton_subset_iff.mpr mem),by simp⟩)
      simp at u
      omega
  apply le_trans _ b
  apply Finset.sup_le
  intro M hm
  obtain ⟨p,q⟩ := mem_filter.mp hm
  exact Finset.le_sup (f := card) (b := M) (mem_filter.mpr
    ⟨mem_powerset.mpr ((mem_powerset.mp p).trans inc),q⟩)

theorem solution : Audit.A3526.claim_6 ↔ Audit.A3526s6.claim_1 := by
  constructor
  · intro h m k s F sub ok b
    rw [← number] at b
    rw [← number, ← sh m k s F sub]
    rcases Nat.eq_zero_or_pos k with z|pk
    · exact emptyCase m k s F sub b (Or.inl z)
    rcases Nat.eq_zero_or_pos s with z|ps
    · exact emptyCase m k s F sub b (Or.inr z)
    exact h m k s pk ps F ((init _ _ _).mpr ⟨sub,ok⟩) b
  · intro h m k s _ _ F ok b
    obtain ⟨sub,i⟩ := (init _ _ _).mp ok
    rw [number,sh m k s F sub]
    rw [number] at b
    exact h m k s F sub i b

end Sub.S3526s6
