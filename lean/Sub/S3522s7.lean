import Mathlib
import Audit.A3522
import Audit.A3522s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3522s7

open SimpleGraph
universe u

private theorem bound (m n r : ℕ) :
    m ≤ ⌈(n:ℝ) / ((r:ℝ) + 1)⌉₊ ↔ (m:ℤ) ≤ ⌈(n:ℚ) / ((r:ℚ)+1)⌉ := by
  rw [← Nat.cast_le (α:=ℤ), Int.natCast_ceil_eq_ceil (by positivity),
      ← Rat.ceil_cast (α:=ℝ)]
  push_cast
  rfl

private theorem moved {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {S : Finset V} {r : ℕ} (h : Audit.A3522.IsRNet G r S) :
    Audit.A3522.IsRNet H r (S.map f.toEquiv.toEmbedding) := by
  intro v
  obtain ⟨x,rfl⟩ := f.surjective v
  obtain ⟨y,hy,le⟩ := h x
  exact ⟨f y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,by rw [f.edist_eq]; exact le⟩

private theorem same {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (con : G.Connected) (r) (S) :
    Audit.A3522.IsRNet G r S ↔ Audit.A3522s7.IsRNet V G r S := by
  unfold Audit.A3522.IsRNet Audit.A3522s7.IsRNet
  refine forall_congr' fun v => exists_congr fun w => and_congr_right fun _ => ?_
  rw [← (con v w).coe_dist_eq_edist, dist_comm, Nat.cast_le]

theorem solution : Audit.A3522.claim_7 ↔ Audit.A3522s7.claim_1.{u} := by
  constructor
  · intro h n r hn hr V _ _ G _ card con
    let f := Iso.comap (Fintype.equivFinOfCardEq card).symm G
    obtain ⟨S,hs,le⟩ := h n r hn hr _ (f.connected_iff.mpr con)
    exact ⟨_,(same G con r _).mp (moved f hs),
      by rw [Finset.card_map]; exact (bound _ n r).mp le⟩
  · intro h n r hn hr G con
    classical
    let f := Iso.comap (Equiv.ulift.{u} (α:=Fin n)) G
    obtain ⟨S,hs,le⟩ := h n r hn hr (ULift.{u} (Fin n)) _
      (by rw [Fintype.card_ulift,Fintype.card_fin]) (f.connected_iff.mpr con)
    exact ⟨_,moved f ((same _ (f.connected_iff.mpr con) r _).mpr hs),
      by rw [Finset.card_map]; exact (bound _ n r).mpr le⟩

end Sub.S3522s7
