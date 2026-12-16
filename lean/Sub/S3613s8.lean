import Mathlib
import Audit.A3613
import Audit.A3613s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s8

open scoped Classical

theorem solution : Audit.A3613.claim_8 ↔ Audit.A3613s8.claim_1 := by
  have hard_iff : ∀ a b : Bool,
      Audit.A3613.hard a b ↔ Audit.A3613s8.k2LoopAdj a b := by
    intro a b
    cases a <;> cases b <;>
      simp [Audit.A3613.hard, Audit.A3613s8.k2LoopAdj]
  have key1 : ∀ (V : Type) (G : SimpleGraph V) (f : V → Bool),
      Audit.A3613.IsHom G Audit.A3613.hard f ↔
        f ∈ Audit.A3613s8.homSet G Audit.A3613s8.k2LoopAdj := by
    intro V G f
    exact forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun _ => hard_iff (f i) (f j)
  have key2 : ∀ (V : Type) (G : SimpleGraph V) (f : V → Bool),
      Audit.A3613.Stable G f ↔
        (f ⁻¹' {true}) ∈ Audit.A3613s8.indepSets G := by
    intro V G f
    constructor
    · intro h u hu v hv hij
      exact h u v hij hu hv
    · intro h u v hij hu hv
      exact h u hu v hv hij
  have injφ : ∀ (V : Type) (f g : V → Bool),
      f ⁻¹' {true} = g ⁻¹' {true} → f = g := by
    intro V f g h
    funext v
    have hv : f v = true ↔ g v = true := by
      constructor
      · intro hf
        exact Set.ext_iff.mp h v |>.mp hf
      · intro hg
        exact Set.ext_iff.mp h v |>.mpr hg
    cases hfv : f v <;> cases hgv : g v <;>
      simp_all
  constructor
  · intro h8 V fv G
    obtain ⟨hIff, _⟩ := h8 V G
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      have hstable : Audit.A3613.Stable G f :=
        (hIff f).mp ((key1 V G f).mpr hf)
      exact (key2 V G f).mp hstable
    · intro f _ g _ hfg
      exact injφ V f g hfg
    · intro I hI
      classical
      refine ⟨fun v => if v ∈ I then true else false, ?_, ?_⟩
      · have hstable : Audit.A3613.Stable G (fun v => if v ∈ I then true else false) := by
          intro u v hij hu hv
          by_cases huI : u ∈ I
          · by_cases hvI : v ∈ I
            · exact hI u huI v hvI hij
            · simp [huI, hvI] at hv
          · simp [huI] at hu
        have hhom : Audit.A3613.IsHom G Audit.A3613.hard
            (fun v => if v ∈ I then true else false) := (hIff _).mpr hstable
        exact (key1 V G _).mp hhom
      · ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        by_cases hv : v ∈ I
        · simp [hv]
        · simp [hv]
  · intro h1 V fv G
    obtain ⟨hmaps, _, hsurj⟩ := h1 V G
    have pointwise : ∀ x : V → Bool,
        Audit.A3613.IsHom G Audit.A3613.hard x ↔ Audit.A3613.Stable G x := by
      intro x
      have hmem : x ∈ Audit.A3613s8.homSet G Audit.A3613s8.k2LoopAdj ↔
          (x ⁻¹' {true}) ∈ Audit.A3613s8.indepSets G := by
        constructor
        · intro hx
          exact hmaps hx
        · intro hx
          obtain ⟨g, hg, hfg⟩ := hsurj hx
          have : x = g := injφ V x g hfg.symm
          exact this ▸ hg
      exact (key1 V G x).trans (hmem.trans (key2 V G x).symm)
    refine ⟨pointwise, ?_⟩
    have hset : Finset.univ.filter (Audit.A3613.IsHom G Audit.A3613.hard) =
        Finset.univ.filter (Audit.A3613.Stable G) := by
      apply Finset.filter_congr
      intro x _
      exact pointwise x
    unfold Audit.A3613.homCount Audit.A3613.nIS
    rw [hset]

end Sub.S3613s8
