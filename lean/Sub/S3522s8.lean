import Mathlib
import Audit.A3522
import Audit.A3522s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3522s8

open SimpleGraph Audit.A3522 Audit.A3522s8
universe u
open scoped Classical

private theorem sameLambda {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    lambdaOne G = graphSpectralRadius G := by
  classical
  have mat : adjacencyMatrixOf G = G.adjMatrix ℝ := by
    ext x y
    simp [adjacencyMatrixOf,SimpleGraph.adjMatrix]
  have spec : {μ : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧ (adjacencyMatrixOf G).mulVec v = μ • v} =
      spectrum ℝ (G.adjMatrix ℝ) := by
    ext μ
    rw [mat,← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum]
    constructor
    · rintro ⟨v,ne,e⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector (x:=v) ⟨Module.End.mem_eigenspace_iff.mpr e,ne⟩
    · intro h
      obtain ⟨v,hv⟩ := h.exists_hasEigenvector
      exact ⟨v,hv.2,hv.apply_eq_smul⟩
  unfold lambdaOne
  rw [spec,(adjMatrix_isHermitian G).spectrum_real_eq_range_eigenvalues]
  apply IsGreatest.csSup_eq
  constructor
  · have pos : 0 < Fintype.card V := Fintype.card_pos
    unfold graphSpectralRadius
    rw [dif_pos pos]
    let i : Fin (Fintype.card V) := ⟨0,pos⟩
    let f : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    refine ⟨f i,?_⟩
    change (adjMatrix_isHermitian G).eigenvalues₀ (f.symm (f i)) = _
    rw [f.symm_apply_apply]
    rfl
  · rintro _ ⟨i,rfl⟩
    exact graph_eig_le_spectralRadius G i

private theorem sameNet {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    IsRNet G r S ↔ isRNet G r (↑S : Set V) := by
  refine forall_congr' fun v => exists_congr fun w => and_congr_right fun _ => ?_
  constructor
  · intro le
    have nt : G.edist v w ≠ ⊤ := ne_top_of_le_ne_top (by simp) le
    obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top nt
    exact ⟨p,Nat.cast_le (α:=ℕ∞) |>.mp (hp.trans_le le)⟩
  · rintro ⟨p,hp⟩
    exact (edist_le p).trans (Nat.cast_le.mpr hp)

private theorem moved {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {S : Finset V} {r : ℕ} (h : Audit.A3522.IsRNet G r S) :
    Audit.A3522.IsRNet H r (S.map f.toEquiv.toEmbedding) := by
  intro v
  obtain ⟨x,rfl⟩ := f.surjective v
  obtain ⟨y,hy,le⟩ := h x
  exact ⟨f y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,by rw [f.edist_eq]; exact le⟩


private theorem bij {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (S : Finset V) (X : Set V) (Y : Set W)
    (hx : ∀ x, x ∈ X ↔ x ∉ S)
    (hy : ∀ y, y ∈ Y ↔ y ∉ S.map f.toEquiv.toEmbedding) :
    Set.BijOn f X Y := by
  have eq (v : V) : f v ∈ Y ↔ v ∈ X := by
    rw [hy,hx,Finset.mem_map_equiv]
    change f.toEquiv.symm (f.toEquiv v) ∉ S ↔ _
    rw [f.toEquiv.symm_apply_apply]
  refine ⟨fun _ m => (eq _).mpr m, f.injective.injOn, ?_⟩
  intro y mem
  obtain ⟨x,rfl⟩ := f.surjective y
  exact ⟨x,(eq x).mp mem,rfl⟩

theorem solution : Audit.A3522.claim_8 ↔ Audit.A3522s8.claim_1.{u} := by
  constructor
  · intro h r hr V _ _ G _ S hs hne
    let f := Iso.map (Fintype.equivFin V) G
    let T := S.map f.toEquiv.toEmbedding
    let X : Set V := (↑Sᶜ : Set V)
    let Y := {v | v ∉ T}
    have b : Set.BijOn f X Y := bij f S X Y (fun _ => Finset.mem_compl) (fun _ => Iff.rfl)
    obtain ⟨x,hx⟩ := hne
    letI : Nonempty V := ⟨x⟩
    letI : Nonempty X := ⟨⟨x,hx⟩⟩
    have le := h _ r hr _ T (moved f ((sameNet G r S).mpr hs)) ⟨f x,b.mapsTo hx⟩
    rw [sameLambda (G.induce X),sameLambda G,graphIso_spectralRadius f,
      graphIso_spectralRadius (f.induce b)]
    exact le
  · intro h n r hr G S hs X hne
    classical
    let f := Iso.map (Equiv.ulift.{u} (α:=Fin n)).symm G
    let T := S.map f.toEquiv.toEmbedding
    let Y : Set (ULift.{u} (Fin n)) := (↑Tᶜ : Set _)
    have b : Set.BijOn f X Y := bij f S X Y (fun _ => Iff.rfl) (fun _ => Finset.mem_compl)
    obtain ⟨x,hx⟩ := hne
    letI : Nonempty (ULift.{u} (Fin n)) := ⟨f x⟩
    letI : Nonempty Y := ⟨⟨f x,b.mapsTo hx⟩⟩
    have le := h r hr _ _ T ((sameNet _ r T).mp (moved f hs)) ⟨f x,b.mapsTo hx⟩
    rw [sameLambda,sameLambda] at le
    rw [graphIso_spectralRadius f,graphIso_spectralRadius (f.induce b)]
    exact le

end Sub.S3522s8
