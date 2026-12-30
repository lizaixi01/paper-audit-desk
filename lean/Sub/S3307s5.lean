import Mathlib
import Audit.A3307
import Audit.A3307s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s5

open Filter Audit.A3307 Audit.A3307s5
open scoped Classical

private def up5 : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
private def move5 (F : ℕ → Finset ℕ) : Window ℕ+ := fun i => (F i).image up5

private theorem back5 (F : Window ℕ+) : move5 (fun i => (F i).image up5.symm) = F := by
  funext i
  simp [move5, Finset.image_image, Function.comp_def]

private theorem add5 (i : ℕ) (m : ℕ+) : up5 (i + m.val) = up5 i + m := by
  apply Subtype.ext
  change i + m.val + 1 = i + 1 + m.val
  omega

private noncomputable def fraction5 (S : Finset ℕ) (m : ℕ) : ℝ :=
  (((S.image (· + m) \ S) ∪ (S \ S.image (· + m))).card : ℝ) / S.card

private theorem dec5 : (fun a b : ℕ+ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℕ+) := Subsingleton.elim _ _

private theorem fraction_eq5 (S : Finset ℕ) (m : ℕ+) :
    gapSet (S.image up5) ((S.image up5).image (· + m)) = fraction5 S m.val := by
  have eq : (S.image up5).image (· + m) = (S.image (· + m.val)).image up5 := by
    simp only [Finset.image_image, Function.comp_def, add5]
  unfold gapSet fraction5
  rw [dec5]
  rw [eq, ← Finset.image_sdiff _ _ up5.injective, ← Finset.image_sdiff _ _ up5.injective,
    ← Finset.image_union, Finset.card_image_of_injective _ up5.injective,
    Finset.card_image_of_injective _ up5.injective, Finset.union_comm]

private theorem fol5 (F : ℕ → Finset ℕ) : natWin (move5 F) ↔ IsFolnerSeq F := by
  unfold IsFolnerSeq
  have counts (S : Finset ℕ) (m : ℕ) :
      (((fun x : ℕ => x + m) '' (S : Set ℕ) \ (S : Set ℕ)) ∪
       ((S : Set ℕ) \ (fun x : ℕ => x + m) '' (S : Set ℕ))).ncard =
      ((S.image (· + m) \ S) ∪ (S \ S.image (· + m))).card := by
    rw [← Finset.coe_image, ← Finset.coe_sdiff, ← Finset.coe_sdiff,
      ← Finset.coe_union, Set.ncard_coe_finset]
  simp only [counts]
  change ((∀ i, ((F i).image up5).Nonempty) ∧ ∀ m : ℕ+, stableShifts (move5 F) (· + m)) ↔
    ((∀ i, (F i).Nonempty) ∧ ∀ m : ℕ, Tendsto (fun i => fraction5 (F i) m) atTop (nhds 0))
  simp only [Finset.image_nonempty]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h m
    by_cases hm : m = 0
    · subst m
      simp [fraction5]
    · let t : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
      have ht := h t
      unfold stableShifts at ht
      rw [dec5] at ht
      simp only [move5, fraction_eq5] at ht
      exact ht
  · intro h m
    unfold stableShifts
    rw [dec5]
    simpa only [move5, fraction_eq5] using h m.val

private theorem free5 (p : Ultrafilter ℕ) :
    noAtom (p.map up5) ↔ ¬ IsPrincipalUltrafilter p := by
  constructor
  · rintro h ⟨i, hi⟩
    have ha : ({up5 i} : Set ℕ+)ᶜ ∈ p.map up5 := h (Set.finite_singleton _).compl_mem_cofinite
    have hm : i ∈ up5 ⁻¹' ({up5 i} : Set ℕ+)ᶜ := (hi _).mp (Ultrafilter.mem_map.mp ha)
    exact hm rfl
  · intro hp
    rcases (p.map up5).le_cofinite_or_eq_pure with h | ⟨x,hx⟩
    · exact h
    · have eq : p = pure (up5.symm x) := by
        have ht := congrArg (Ultrafilter.map up5.symm) hx
        simpa [Ultrafilter.map_map, Function.comp_def, Ultrafilter.map_pure] using ht
      exact (hp ⟨up5.symm x, fun A => by rw [eq]; exact Ultrafilter.mem_pure⟩).elim

private theorem dens5 (F : Window ℕ) (T : Set ℕ+) (d : ℝ) :
    densAt (move5 F) T d ↔ HasDensAlong F (up5 ⁻¹' T) d := by
  have frac (i : ℕ) : proportion T (move5 F i) =
      (((F i : Set ℕ) ∩ (up5 ⁻¹' T)).ncard : ℝ) / (F i).card := by
    have e : (F i : Set ℕ) ∩ (up5 ⁻¹' T) = ((F i).filter (fun n => up5 n ∈ T) : Set ℕ) := by
      ext x; simp
    rw [e, Set.ncard_coe_finset]
    simp only [proportion, move5, Finset.filter_image, Finset.card_image_of_injective _ up5.injective]
  simp only [densAt, HasDensAlong, frac]

private theorem rows5 {A : Set ℕ+} {D : Set ℕ}
    (e : ∀ b c, up5 b + up5 c ∈ A ↔ b + c ∈ D)
    (F : Window ℕ) (p : Ultrafilter ℕ) (d : ℕ+ → ℝ) :
    rowDens (fun b c => b + c ∈ A) (move5 F) (p.map up5) d ↔
      ∀ n, HasDensAlong F (ShiftSet D n ∩ ShiftByUltrafilter D p) (d (up5 n)) := by
  have h (n : ℕ) :
      up5 ⁻¹' {b : ℕ+ | b + up5 n ∈ A ∧ {c | b+c ∈ A} ∈ p.map up5} =
        ShiftSet D n ∩ ShiftByUltrafilter D p := by
    ext b
    change (up5 b + up5 n ∈ A ∧ {c | up5 b + c ∈ A} ∈ p.map up5) ↔
      b + n ∈ D ∧ ShiftSet D b ∈ p
    have col : up5 ⁻¹' {c | up5 b + c ∈ A} = ShiftSet D b := by
      ext c
      change up5 b + up5 c ∈ A ↔ c + b ∈ D
      rw [e b c, Nat.add_comm b c]
    rw [e b n, Ultrafilter.mem_map, col]
  constructor
  · intro hrow n
    have t := (dens5 _ _ _).mp (hrow (up5 n))
    rw [h] at t
    exact t
  · intro hall n
    obtain ⟨n,rfl⟩ := up5.surjective n
    apply (dens5 _ _ _).mpr
    rw [h]
    exact hall n

private theorem backU5 (q : Ultrafilter ℕ+) : (q.map up5.symm).map up5 = q := by
  rw [Ultrafilter.map_map]
  simp [Function.comp_def]

theorem solution : Audit.A3307.claim_5 ↔ Audit.A3307s5.claim_1 := by
  constructor
  · rintro h D ⟨F, hf, p, hp, d, hd, L, hL, ht⟩
    let A : Set ℕ+ := {x | x.val - 2 ∈ D}
    have e (b c : ℕ) : up5 b + up5 c ∈ A ↔ b + c ∈ D := by
      change (b+1 + (c+1) - 2) ∈ D ↔ _
      rw [show b+1+(c+1)-2=b+c by omega]
    have hr : positiveRows (fun b c => b+c ∈ A) (move5 F) := by
      refine ⟨p.map up5, d ∘ up5.symm, L, (free5 p).mpr hp, (rows5 e F p _).mpr ?_, ?_, hL⟩
      · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hd
      · rw [Ultrafilter.coe_map, tendsto_map'_iff]
        simpa [Function.comp_def] using ht
    obtain ⟨B,C,hB,hC,hs⟩ := h A ⟨move5 F, (fol5 F).mpr hf, hr⟩
    refine ⟨up5.symm '' B, up5.symm '' C, hB.image up5.symm.injective.injOn,
      hC.image up5.symm.injective.injOn, ?_⟩
    rintro _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩
    apply (e _ _).mp
    simpa only [Equiv.apply_symm_apply] using hs b hb c hc
  · rintro h A ⟨G, hg, q, d, L, hq, hr, ht, hL⟩
    let D : Set ℕ := {i | up5 (i+1) ∈ A}
    have e (b c : ℕ) : up5 b + up5 c ∈ A ↔ b + c ∈ D := by
      change up5 b + up5 c ∈ A ↔ up5 (b+c+1) ∈ A
      have he : up5 b + up5 c = up5 (b+c+1) := by
        apply Subtype.ext
        change b+1 + (c+1) = b+c+1+1
        omega
      rw [he]
    let F : Window ℕ := fun i => (G i).image up5.symm
    let p := q.map up5.symm
    have eF : move5 F = G := back5 G
    have ep : p.map up5 = q := backU5 q
    have hf := (fol5 F).mp (by rw [eF]; exact hg)
    have hp := (free5 p).mp (by rw [ep]; exact hq)
    have hrow := (rows5 e F p d).mp (by rw [eF, ep]; exact hr)
    have hl : Tendsto (d ∘ up5) p.toFilter (nhds L) := by
      rw [← tendsto_map'_iff, ← Ultrafilter.coe_map, ep]
      exact ht
    obtain ⟨B,C,hB,hC,hs⟩ := h D ⟨F,hf,p,hp,d ∘ up5,hrow,L,hL,hl⟩
    refine ⟨up5 '' B, up5 '' C, hB.image up5.injective.injOn, hC.image up5.injective.injOn, ?_⟩
    rintro _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩
    exact (e b c).mpr (hs b hb c hc)

end Sub.S3307s5
