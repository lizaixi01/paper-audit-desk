import Audit.A6049
import Audit.A4253s18
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11117

-- The independent version belongs to A4253.claim_18. Its registered replacement is A6049.claim_18.
open Audit.A6049 Audit.A4253s18
open scoped BigOperators
variable {n k : ℕ}


private def pointBounds (k : ℕ) (H : BMSGraph n) (c p : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ T : Finset (Fin n), T.card = l →
    (multiDeg H T : ℝ) ≤ c*p^(l-1)*((H.card : ℝ)/n)

private theorem degrees (H : BMSGraph n) (c p : ℝ) (hc : 0 < c) (hp : 0 < p) :
    bmsCodegreeBound k H c p ↔ pointBounds k H c p := by
  constructor
  · intro h l hl hkl T hT
    apply le_trans _ (h l hl hkl)
    exact_mod_cast (show multiDeg H T ≤ bmsMaximumDegree H l from
      Finset.le_sup (f := multiDeg H)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T,hT⟩))
  · intro h l hl hkl
    have hr : 0 ≤ c*p^(l-1)*((H.card : ℝ)/n) := by positivity
    apply (Nat.le_floor_iff hr).mp
    apply Finset.sup_le
    intro T hT
    apply (Nat.le_floor_iff hr).mpr
    exact h l hl hkl T (Finset.mem_powersetCard.mp hT).2

private def restrictedMaps (H : BMSGraph n) (F : Set (Finset (Fin n))) (D : ℝ) : Prop :=
  ∃ S : Finset (Finset (Fin n)), (∀ s ∈ S, (s.card : ℝ) ≤ D) ∧
    ∃ f : {s // s ∈ S} → {A // A ∉ F},
      ∃ g : {I // bmsIndependent H I} → {s // s ∈ S},
        ∀ I, (g I).val ⊆ I.val ∧ I.val \ (g I).val ⊆ (f (g I)).val

private def totalMaps (H : BMSGraph n) (F : Set (Finset (Fin n))) (D : ℝ) : Prop :=
  ∃ (S : Finset (Finset (Fin n))) (f g : Finset (Fin n) → Finset (Fin n)),
    (∀ s ∈ S, (s.card : ℝ) ≤ D) ∧
    (∀ s ∈ S, f s ∉ F) ∧
    ∀ I, IsIndepHyper H I → g I ∈ S ∧ g I ⊆ I ∧ I \ g I ⊆ f (g I)

private theorem mapConversion (H : BMSGraph n) (F : Set (Finset (Fin n))) (D : ℝ) :
    restrictedMaps H F D ↔ totalMaps H F D := by
  classical
  constructor
  · rintro ⟨S,hS,f,g,hg⟩
    let f' := fun s => if hs : s ∈ S then (f ⟨s,hs⟩).val else ∅
    let g' := fun I => if hi : bmsIndependent H I then (g ⟨I,hi⟩).val else ∅
    refine ⟨S,f',g',hS,?_,?_⟩
    · intro s hs
      simpa [f',hs] using (f ⟨s,hs⟩).property
    · intro I hi
      have hi' : bmsIndependent H I := hi
      have hm := (g ⟨I,hi'⟩).property
      have hb := hg ⟨I,hi'⟩
      simp only [g',f',dite_eq_left hi',dite_eq_left hm]
      exact ⟨hm,hb.1,hb.2⟩
  · rintro ⟨S,f,g,hS,hf,hg⟩
    refine ⟨S,hS,(fun s => ⟨f s.val,hf _ s.property⟩),
      (fun I => ⟨g I.val,(hg I.val I.property).1⟩),?_⟩
    intro I
    exact (hg I.val I.property).2


private theorem padEmptyVertex {F : Set (Finset (Fin 0))} (D : ℝ) (hD : 0 ≤ D)
    (R : ℝ) (hR : R < 1)
    (hx : totalMaps (n:=1) 0 {s | ∅ ∈ F ∧ s = Finset.univ} R) :
    totalMaps (n:=0) 0 F D := by
  obtain ⟨S,f,g,hS,hf,hg⟩ := hx
  let A : Finset (Fin 1) := Finset.univ
  have hi : IsIndepHyper (n:=1) 0 A := by simp [IsIndepHyper]
  obtain ⟨hm,_,hs⟩ := hg A hi
  have hb := (hS _ hm).trans_lt hR
  have hlt : (g A).card < 1 := by exact_mod_cast hb
  have hg0 : g A = ∅ := Finset.card_eq_zero.mp (by omega)
  have he : f (g A) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    apply hs
    rw [hg0, Finset.sdiff_empty]
    exact Finset.mem_univ x
  have hn : ∅ ∉ F := fun hv => hf (g A) hm ⟨hv,he⟩
  refine ⟨{∅},fun _ => ∅,fun _ => ∅,?_,fun _ _ => hn,?_⟩
  · simpa using hD
  · intro I _
    have hz : I = ∅ := Finset.eq_empty_of_forall_notMem (fun i => Fin.elim0 i)
    simp [hz]

private theorem emptyDegree (n k : ℕ) (c p : ℝ) :
    pointBounds k (n:=n) 0 c p := by
  intro l _ _ T _
  simp [multiDeg]

private theorem forward (h : Audit.A6049.claim_18) : Audit.A4253s18.claim_1 := by
  intro k hk c ε hc he
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := lt_min he zero_lt_one
  obtain ⟨C,hC,H⟩ := h k c δ hc hδ
  refine ⟨C,hC,?_⟩
  intro n E hu F hf ha hd p hp h1 hb
  change totalMaps E F (C*p*n)
  by_cases hn : 0 < n
  · apply (mapConversion _ _ _).mp
    refine H n hn E hu F (fun {A B} hA hAB => hf A B hA hAB) ?_ ?_ p hp h1 ?_
    · intro A hA
      exact (mul_le_mul_of_nonneg_right (min_le_left ε 1) (by positivity : 0 ≤ (n:ℝ))).trans (ha A hA)
    · intro A hA
      exact (mul_le_mul_of_nonneg_right (min_le_left ε 1)
        (by positivity : 0 ≤ (E.card:ℝ))).trans (hd A hA)
    · exact (degrees E c p hc hp).mpr hb
  · have hz : n = 0 := by omega
    subst n
    have hE : E = 0 := by
      by_contra hne
      obtain ⟨e,he'⟩ := Multiset.exists_mem_of_ne_zero hne
      have hz' : e = ∅ := Finset.eq_empty_of_forall_notMem (fun i => Fin.elim0 i)
      have hz'' := hu e he'
      simp [hz'] at hz''
      omega
    subst E
    let t : ℝ := 1 / (C+1)
    have ht : 0 < t := by unfold t; positivity
    have ht' : t < 1 := by
      apply (div_lt_one (by positivity : 0 < C+1)).mpr
      linarith
    let G : Set (Finset (Fin 1)) := {s | ∅ ∈ F ∧ s = Finset.univ}
    have inc : ∀ ⦃A B⦄, A ∈ G → A ⊆ B → B ∈ G := by
      rintro A B ⟨hF,rfl⟩ hB
      exact ⟨hF,Finset.Subset.antisymm (Finset.subset_univ _) hB⟩
    have ha' : ∀ A ∈ G, δ*(1 : ℕ) ≤ (A.card:ℝ) := by
      rintro A ⟨_,rfl⟩
      simp [δ]
    have bound : C*t*(↑(1:ℕ) : ℝ) < 1 := by
      simp only [t,Nat.cast_one,mul_one,← mul_div_assoc]
      apply (div_lt_one (by positivity : 0 < C+1)).mpr
      linarith
    apply padEmptyVertex _ (by positivity) _ bound
    apply (mapConversion _ _ _).mp
    exact H 1 (by decide) 0 (by simp [bmsUniform]) G inc ha'
      (by simp [bmsInduced]) t ht ht'
      ((degrees _ c t hc ht).mpr (emptyDegree 1 k c t))


private theorem reverseDirection (h : Audit.A4253s18.claim_1) : Audit.A6049.claim_18 := by
  intro k c ε hc he
  let l := max 1 k
  obtain ⟨C,hC,H⟩ := h l (le_max_left _ _) c ε hc he
  refine ⟨C,hC,?_⟩
  intro n hn E hu F hf ha hd p hp h1 hb
  change restrictedMaps E F (C*p*n)
  apply (mapConversion _ _ _).mpr
  by_cases hk : 1 ≤ k
  · have hl : l = k := max_eq_right hk
    rw [hl] at H
    exact H n E hu F (fun A B hA hAB => hf hA hAB) ha hd p hp h1
      ((degrees _ c p hc hp).mp hb)
  · have hk' : k = 0 := by omega
    by_cases hE : E = 0
    · subst E
      exact H n 0 (by simp) F (fun A B hA hAB => hf hA hAB) ha hd p hp h1
        (emptyDegree n l c p)
    · obtain ⟨e,he'⟩ := Multiset.exists_mem_of_ne_zero hE
      have hz : e = ∅ := Finset.card_eq_zero.mp ((hu e he').trans hk')
      refine ⟨∅,fun _ => ∅,fun _ => ∅,by simp,by simp,?_⟩
      intro I hi
      exact (hi e he' (by simp [hz])).elim

theorem solution : Audit.A6049.claim_18 ↔ Audit.A4253s18.claim_1 :=
  ⟨forward,reverseDirection⟩

end Sub.S11117
