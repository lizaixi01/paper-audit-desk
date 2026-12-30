import Mathlib
import Audit.A2540
import Audit.A2540s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2540s2

open Audit.A2540 Audit.A2540s2 Filter
open scoped Classical

private theorem counts (N : ℕ) : primeCountingPaper N = N.primeCounting := by
  rw [primeCountingPaper,← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  rw [Finset.mem_filter,Finset.mem_Icc,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩

private theorem density (A : Set ℕ) (N : ℕ) :
    relativeDensityCount A N = gtRelativeDensity A N := by
  have ht : A ∩ Set.Icc 1 N =
      (↑((Finset.Icc 1 N).filter (fun n => n ∈ A)) : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact and_comm
  rw [relativeDensityCount,gtRelativeDensity,counts,ht,Set.ncard_coe_finset,div_eq_inv_mul]

private theorem upperDensity (A : Set ℕ) (ha : ∀ p ∈ A, Nat.Prime p) :
    gtPositiveRelativeUpperDensity A ↔
      0 < limsup (fun N => relativeDensityCount A N) atTop := by
  have he : (fun N => relativeDensityCount A N) = gtRelativeDensity A := funext (density A)
  rw [he]
  have u (n : ℕ) : gtRelativeDensity A n ≤ 1 := by
    have sub : (Finset.Icc 1 n).filter (fun x => x ∈ A) ⊆ n.primesLE := by
      intro p hp
      obtain ⟨hpn,hp⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hpn).2,ha p hp⟩
    have hc := Finset.card_le_card sub
    rw [Nat.primesLE_card_eq_primeCounting] at hc
    by_cases hn : n.primeCounting = 0
    · simp [gtRelativeDensity,hn]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n.primeCounting)).mpr
    rw [one_mul]
    exact_mod_cast hc
  have l (n : ℕ) : 0 ≤ gtRelativeDensity A n := by
    unfold gtRelativeDensity
    positivity
  constructor
  · rintro ⟨δ,hδ,h⟩
    exact hδ.trans_le (le_limsup_of_frequently_le (h.mono fun _ hx => hx.2)
      (isBoundedUnder_of_eventually_le (Eventually.of_forall u)))
  intro h
  obtain ⟨δ,hδ,hb⟩ := exists_between h
  have hf := frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop l) hb
  exact ⟨δ,hδ,(hf.and_eventually (eventually_ge_atTop 2)).mono fun _ h => ⟨h.2,h.1.le⟩⟩
private def tuples (A : Set ℕ) (k : ℕ) : Set (Fin k → ℕ) :=
  {f | (∃ a d : ℕ, 0 < d ∧ ∀ i, f i = a + i.val * d) ∧ ∀ i, f i ∈ A}

private theorem rangeImage (A : Set ℕ) (k : ℕ) :
    Set.range '' tuples A k = gtProgressions A k := by
  ext S
  constructor
  · rintro ⟨f,⟨⟨a,d,hd,hf⟩,ha⟩,rfl⟩
    refine ⟨a,d,hd,congrArg Set.range (funext hf),?_⟩
    rintro _ ⟨i,rfl⟩
    exact ha i
  · rintro ⟨a,d,hd,rfl,ha⟩
    exact ⟨_,⟨⟨a,d,hd,fun _ => rfl⟩,fun i => ha ⟨i,rfl⟩⟩,rfl⟩

private theorem progressionIff (A : Set ℕ) (k : ℕ) :
    (gtProgressions A k).Infinite ↔ containsInfinitelyManyProgressions A k := by
  change (gtProgressions A k).Infinite ↔ (tuples A k).Infinite
  constructor
  · intro h ht
    apply h
    rw [← rangeImage]
    exact ht.image _
  intro h hs
  have hu : (⋃₀ gtProgressions A k).Finite := hs.sUnion (by
    rintro S ⟨a,d,_,rfl,_⟩
    exact Set.finite_range _)
  have hall : {f : Fin k → ℕ | ∀ i, f i ∈ ⋃₀ gtProgressions A k}.Finite :=
    Set.Finite.pi' fun _ => hu
  apply h
  apply hall.subset
  intro f hf i
  have hmem : Set.range f ∈ gtProgressions A k := by
    rw [← rangeImage]
    exact Set.mem_image_of_mem _ hf
  exact Set.mem_sUnion_of_mem (Set.mem_range_self i) hmem

theorem solution : Audit.A2540.claim_2 ↔ Audit.A2540s2.claim_1 := by
  constructor
  · intro h A hp hd k
    exact (progressionIff A k).mp
      (h A (fun _ h => hp h) ((upperDensity A (fun _ h => hp h)).mpr hd) k k.property)
  intro h A hp hd k hk
  exact (progressionIff A k).mpr (h A (fun _ h => hp _ h)
    ((upperDensity A hp).mp hd) ⟨k,hk⟩)

end Sub.S2540s2
