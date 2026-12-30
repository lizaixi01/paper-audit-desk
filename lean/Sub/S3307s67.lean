import Mathlib
import Audit.A3307
import Audit.A3307s67

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s67

open Filter Audit.A3307 Audit.A3307s67
open scoped Classical

private def up67 : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
private def move67 (F : ℕ → Finset ℕ) : W ℕ+ := fun i => (F i).image up67

private theorem back67 (F : W ℕ+) : move67 (fun i => (F i).image up67.symm) = F := by
  funext i
  simp [move67, Finset.image_image, Function.comp_def]

private theorem add67 (i : ℕ) (m : ℕ+) : up67 (i + m.val) = up67 i + m := by
  apply Subtype.ext
  change i + m.val + 1 = i + 1 + m.val
  omega

private noncomputable def fraction67 (S : Finset ℕ) (m : ℕ) : ℝ :=
  (((S.image (· + m) \ S) ∪ (S \ S.image (· + m))).card : ℝ) / S.card

private theorem dec67 : (fun a b : ℕ+ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℕ+) := Subsingleton.elim _ _

private theorem fraction_eq67 (S : Finset ℕ) (m : ℕ+) :
    gapSet (S.image up67) ((S.image up67).image (· + m)) = fraction67 S m.val := by
  have eq : (S.image up67).image (· + m) = (S.image (· + m.val)).image up67 := by
    simp only [Finset.image_image, Function.comp_def, add67]
  unfold gapSet fraction67
  rw [dec67]
  rw [eq, ← Finset.image_sdiff _ _ up67.injective, ← Finset.image_sdiff _ _ up67.injective,
    ← Finset.image_union, Finset.card_image_of_injective _ up67.injective,
    Finset.card_image_of_injective _ up67.injective, Finset.union_comm]

private theorem fol67 (F : ℕ → Finset ℕ) : fol (move67 F) ↔ IsFolnerSequence F := by
  change ((∀ i, ((F i).image up67).Nonempty) ∧ ∀ m : ℕ+, stableShifts (move67 F) (· + m)) ↔
    ((∀ i, (F i).Nonempty) ∧ ∀ m : ℕ, Tendsto (fun i => fraction67 (F i) m) atTop (nhds 0))
  simp only [Finset.image_nonempty]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h m
    by_cases hm : m = 0
    · subst m
      simp [fraction67]
    · let t : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
      have ht := h t
      unfold stableShifts at ht
      rw [dec67] at ht
      simp only [move67, fraction_eq67] at ht
      exact ht
  · intro h m
    unfold stableShifts
    rw [dec67]
    simpa only [move67, fraction_eq67] using h m.val

private theorem sub67 {F G : W ℕ+} (hf : fol F) (hg : subW F G) : fol G := by
  obtain ⟨σ, hs, rfl⟩ := hg
  exact ⟨fun i => hf.1 (σ i), fun m => (hf.2 m).comp hs.tendsto_atTop⟩

private def toUltra67 (p : Set (Set ℕ)) (hp : IsUltrafilterOnNat p) : Ultrafilter ℕ :=
  Ultrafilter.ofComplNotMemIff
    { sets := p
      univ_sets := by
        obtain ⟨B, hb⟩ := hp.1
        exact hp.2.2.1 B Set.univ hb (Set.subset_univ B)
      sets_of_superset := fun {A B} hA hAB => hp.2.2.1 A B hA hAB
      inter_sets := fun {A B} hA hB => hp.2.1 A B hA hB }
    (fun A => (hp.2.2.2 A).symm)

private theorem family67 (u : Ultrafilter ℕ) : IsUltrafilterOnNat {A | A ∈ u} :=
  ⟨⟨Set.univ, Filter.univ_mem⟩, fun _ _ hA hB => Filter.inter_mem hA hB,
    fun _ _ hA hAB => Filter.mem_of_superset hA hAB, fun _ => Ultrafilter.compl_notMem_iff.symm⟩

private theorem upper67 (F : ℕ → Finset ℕ) (A : Set ℕ+) :
    upper (move67 F) A = upperdens F (up67 ⁻¹' A) := by
  unfold upper upperD upperdens
  apply congrArg (fun g : ℕ → ℝ => limsup g atTop)
  funext i
  simp only [proportion, move67, Finset.filter_image, Finset.card_image_of_injective _ up67.injective]
  rfl

private theorem count67 (F : W ℕ+) (A : Set ℕ+) :
    limsup (fun i => ((A ∩ (F i : Set ℕ+)).ncard : ℝ) / ((F i).card : ℝ)) atTop = upper F A := by
  unfold upper upperD
  apply congrArg (fun g : ℕ → ℝ => limsup g atTop)
  funext i
  have e : A ∩ (F i : Set ℕ+) = ((F i).filter (· ∈ A) : Set ℕ+) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset]
  rfl

private theorem link67 (F : ℕ → Finset ℕ) (u : Ultrafilter ℕ) :
    ess (move67 F) (u.map up67) ↔ (∀ A ∈ u, 0 < upperdens F A) := by
  constructor
  · intro h A hA
    have pre : up67 ⁻¹' (up67 '' A) = A := Set.preimage_image_eq _ up67.injective
    have mem : up67 '' A ∈ u.map up67 := Ultrafilter.mem_map.mpr (by rw [pre]; exact hA)
    have t := h _ mem
    rw [upper67, pre] at t
    exact t
  · intro h A hA
    rw [upper67]
    exact h _ (Ultrafilter.mem_map.mp hA)

private theorem lhs67 (F : ℕ → Finset ℕ) (u : Ultrafilter ℕ) :
    (∀ A ∈ u.map up67, 0 < limsup
      (fun i => ((A ∩ (move67 F i : Set ℕ+)).ncard : ℝ) / ((move67 F i).card : ℝ)) atTop) ↔
      ∀ A ∈ u, 0 < upperdens F A := by
  simp only [count67]
  exact link67 F u

private theorem rhs67 (F : ℕ → Finset ℕ) (u : Ultrafilter ℕ) :
    u.map up67 ∈ {q | ess (move67 F) q} ↔ IsPhiEssential F {A | A ∈ u} :=
  (link67 F u).trans ⟨fun d => ⟨family67 u, d⟩, fun h => h.2⟩

theorem solution : Audit.A3307.claim_67 ↔ Audit.A3307s67.claim_1 := by
  constructor
  · intro h F p hp hf
    let u := toUltra67 p hp
    have a := h (move67 F) ((fol67 F).mpr hf) (move67 F) ⟨id, strictMono_id, rfl⟩ (u.map up67)
    exact (rhs67 F u).symm.trans (a.symm.trans (lhs67 F u))
  · intro h P hp Q sub q
    let F : ℕ → Finset ℕ := fun i => (Q i).image up67.symm
    let u := q.map up67.symm
    have hQ : move67 F = Q := back67 Q
    have hu : u.map up67 = q := by
      rw [show u = q.map up67.symm from rfl, Ultrafilter.map_map]
      simp [Function.comp_def]
    have hf : fol (move67 F) := hQ.symm ▸ sub67 hp sub
    have a := h F {A | A ∈ u} (family67 u) ((fol67 F).mp hf)
    rw [← hQ, ← hu]
    exact (lhs67 F u).trans (a.symm.trans (rhs67 F u).symm)

end Sub.S3307s67
