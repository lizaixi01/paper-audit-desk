import Audit.A3307
import Audit.A3307s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s53

open Filter Topology
open scoped Classical

private def extensionProperty (A : Type) : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : A → K),
    (∃! g : Ultrafilter A → K, Continuous g ∧ ∀ a, g (pure a) = f a) ∧
    (∀ g : Ultrafilter A → K, Continuous g → (∀ a, g (pure a) = f a) →
      ∀ (p : Ultrafilter A) (x : K), (∀ V ∈ 𝓝 x, f ⁻¹' V ∈ p) ↔ g p = x)

private theorem continuous_map {A B : Type} (f : A → B) :
    Continuous (fun p : Ultrafilter A => p.map f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨s,rfl⟩
  exact ultrafilter_isOpen_basic (f ⁻¹' s)

private theorem inverse_map {A B : Type} (e : A ≃ B) (p : Ultrafilter A) :
    (p.map e).map e.symm = p := by
  rw [Ultrafilter.map_map]
  have he : (e.symm : B → A) ∘ e = id := funext e.symm_apply_apply
  rw [he,Ultrafilter.map_id]

private theorem inverse_mem {A B K : Type} (e : A ≃ B) (f : B → K)
    (p : Ultrafilter B) (V : Set K) :
    (f ∘ e) ⁻¹' V ∈ p.map e.symm ↔ f ⁻¹' V ∈ p := by
  rw [Ultrafilter.mem_map]
  have he : e.symm ⁻¹' ((f ∘ e) ⁻¹' V) = f ⁻¹' V := by
    ext b
    change f (e (e.symm b)) ∈ V ↔ f b ∈ V
    rw [e.apply_symm_apply]
  rw [he]

private theorem transport {A B : Type} (e : A ≃ B) (H : extensionProperty A) :
    extensionProperty B := by
  intro K _ _ _ f
  let fA : A → K := f ∘ e
  obtain ⟨g,hg,huniq⟩ := (H K fA).1
  let candidate : Ultrafilter B → K := fun p => g (p.map e.symm)
  constructor
  · refine ⟨candidate,⟨hg.1.comp (continuous_map e.symm),?_⟩,?_⟩
    · intro b
      unfold candidate
      rw [Ultrafilter.map_pure,hg.2]
      change f (e (e.symm b)) = f b
      rw [e.apply_symm_apply]
    · intro other hother
      let back : Ultrafilter A → K := fun p => other (p.map e)
      have hback : Continuous back ∧ ∀ a, back (pure a) = fA a := by
        refine ⟨hother.1.comp (continuous_map e),?_⟩
        intro a
        unfold back
        rw [Ultrafilter.map_pure,hother.2]
        rfl
      have he := huniq back hback
      funext p
      have hp := congrArg (fun F : Ultrafilter A → K => F (p.map e.symm)) he
      change other ((p.map e.symm).map e) = candidate p at hp
      have hinv := inverse_map e.symm p
      rw [Equiv.symm_symm] at hinv
      rw [hinv] at hp
      exact hp
  · intro F hF hbase p x
    let back : Ultrafilter A → K := fun u => F (u.map e)
    have hb : ∀ a, back (pure a) = fA a := by
      intro a
      unfold back
      rw [Ultrafilter.map_pure,hbase]
      rfl
    have hnear := (H K fA).2 back (hF.comp (continuous_map e)) hb (p.map e.symm) x
    change (∀ V ∈ 𝓝 x, (f ∘ e) ⁻¹' V ∈ p.map e.symm) ↔
      F ((p.map e.symm).map e) = x at hnear
    have hinv := inverse_map e.symm p
    rw [Equiv.symm_symm] at hinv
    rw [hinv] at hnear
    constructor
    · intro hv
      exact hnear.mp (fun V hV => (inverse_mem e f p V).mpr (hv V hV))
    · intro hx V hV
      exact (inverse_mem e f p V).mp (hnear.mpr hx V hV)

private theorem second_normalized : Audit.A3307s53.claim_1 ↔ extensionProperty ℕ := by
  unfold Audit.A3307s53.claim_1 extensionProperty
  constructor
  · intro h K _ _ _ f
    refine ⟨(h f).1,?_⟩
    intro g hg hb p x
    exact ⟨fun hn => ((h f).2 g hg hb p x).mpr hn |>.symm,
      fun he => ((h f).2 g hg hb p x).mp he.symm⟩
  · intro h K _ _ _ f
    refine ⟨(h K f).1,?_⟩
    intro g hg hb p x
    exact ⟨fun he => ((h K f).2 g hg hb p x).mpr he.symm,
      fun hn => ((h K f).2 g hg hb p x).mp hn |>.symm⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3307.claim_53 ↔ Audit.A3307s53.claim_1 := by
  constructor
  · intro h
    exact second_normalized.mpr (transport Equiv.pnatEquivNat h)
  · intro h
    exact transport Equiv.pnatEquivNat.symm (second_normalized.mp h)

end Sub.S3307s53
