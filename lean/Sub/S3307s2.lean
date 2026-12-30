import Mathlib
import Audit.A3307
import Audit.A3307s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s2

open Filter Audit.A3307 Audit.A3307s2

private abbrev e : ℕ ≃o ℕ+ := OrderIso.pnatIsoNat.symm
private def agrees (F : Window ℕ+) (Φ : ℕ+ → Set ℕ+) :=
  ∀ i, (F i : Set ℕ+) = Φ (e i)

private theorem reindex {u : ℕ → ℝ} {v : ℕ+ → ℝ}
    (hv : ∀ i, u i = v (e i)) (x : ℝ) :
    Tendsto u atTop (nhds x) ↔ Tendsto v atTop (nhds x) := by
  have eq : u = v ∘ e := funext hv
  rw [eq, ← tendsto_map'_iff, e.map_atTop]

private theorem shift_gap (P : Finset ℕ+) (m : ℕ+) :
    gapSet P (P.image (· + m)) =
    (((shiftSet (P : Set ℕ+) m \ (P : Set ℕ+)) ∪
     ((P : Set ℕ+) \ shiftSet (P : Set ℕ+) m)).ncard : ℝ) / ((P : Set ℕ+).ncard : ℝ) := by
  unfold gapSet
  have h : shiftSet (P : Set ℕ+) m = ↑(P.image (· + m)) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_image]
    rfl
  have hd : (fun a b : ℕ+ => Classical.propDecidable (a = b)) = instDecidableEqPNat :=
    Subsingleton.elim _ _
  rw [h, ← hd]
  letI : DecidableEq ℕ+ := fun a b => Classical.propDecidable (a = b)
  rw [Finset.union_comm, ← Finset.coe_sdiff, ← Finset.coe_sdiff, ← Finset.coe_union,
      Set.ncard_coe_finset, Set.ncard_coe_finset]

private theorem fol_match {F : Window ℕ+} {Φ : ℕ+ → Set ℕ+} (he : agrees F Φ) :
    natWin F ↔ IsFolnerSeq Φ := by
  have H : (∀ i, (F i).Nonempty) ↔ (∀ j, (Φ j).Finite ∧ (Φ j).Nonempty) := by
    constructor
    · intro h j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [← he i]
      exact ⟨(F i).finite_toSet, (h i).to_set⟩
    · intro h i
      have a := (h (e i)).2
      rw [← he i] at a
      exact Finset.coe_nonempty.mp a
  unfold natWin IsFolnerSeq
  rw [H]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro m
  unfold stableShifts
  apply reindex
  intro i
  rw [← he i]
  have hd : (fun a b : ℕ+ => Classical.propDecidable (a = b)) = instDecidableEqPNat :=
    Subsingleton.elim _ _
  have k := shift_gap (F i) m
  rw [← hd] at k
  exact k

private theorem density_match (F : Window ℕ+) (Φ : {Ψ // IsFolnerSeq Ψ})
    (he : agrees F Φ.val) (A : Set ℕ+) : upperD F A = upperDensity Φ A := by
  let d := fun N => ((A ∩ Φ.val N).ncard : ℝ) / ((Φ.val N).ncard : ℝ)
  have eq : (fun i => proportion A (F i)) = d ∘ e := by
    classical
    funext i
    have H : ↑((F i).filter (· ∈ A)) = A ∩ (F i : Set ℕ+) := by
      ext n
      rw [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, and_comm]
      rfl
    change proportion A (F i) = ((A ∩ Φ.val (e i)).ncard : ℝ) / ((Φ.val (e i)).ncard : ℝ)
    unfold proportion
    rw [← he i, ← H, Set.ncard_coe_finset,Set.ncard_coe_finset]
  unfold upperD
  rw [eq, limsup_comp,e.map_atTop,limsup_eq]
  change sInf _ = sInf {a : ℝ | ∃ N₀, ∀ N, N₀ ≤ N → d N ≤ a}
  congr 1
  ext a
  exact eventually_atTop

theorem solution : Audit.A3307.claim_2 ↔ Audit.A3307s2.claim_1 := by
  classical
  constructor
  · rintro h A ⟨Φ,hpos⟩
    let F : Window ℕ+ := fun i => (Φ.property.1 (e i)).1.toFinset
    have he : agrees F Φ.val := fun i => Set.Finite.coe_toFinset _
    obtain ⟨B,C,b,c,H⟩ := h A ⟨F,(fol_match he).mpr Φ.property,
      by rw [density_match F Φ he A]; exact hpos⟩
    refine ⟨B,C,b,c,?_⟩
    rintro _ ⟨i,hi,j,hj,rfl⟩
    exact H i hi j hj
  · rintro h A ⟨F,hF,hpos⟩
    let Ψ := fun j => (F (e.symm j) : Set ℕ+)
    have he : agrees F Ψ := by
      intro i
      simp [Ψ]
    let Φ : {Ψ // IsFolnerSeq Ψ} := ⟨Ψ,(fol_match he).mp hF⟩
    obtain ⟨B,C,b,c,H⟩ := h A ⟨Φ, by rw [← density_match F Φ he A]; exact hpos⟩
    exact ⟨B,C,b,c,fun i hi j hj => H ⟨i,hi,j,hj,rfl⟩⟩

end Sub.S3307s2
