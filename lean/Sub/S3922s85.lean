import Audit.A3922
import Audit.A3922s85

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3922s85

open Polynomial

private theorem field_degree {F : Type} [Field F] (p : Polynomial F)
    {k : ℕ} (hk : 0 < k) : p.natDegree < k ↔ p.degree < (k : WithBot ℕ) := by
  by_cases hp : p = 0
  · rw [hp, natDegree_zero, degree_zero, Nat.cast_withBot]
    exact ⟨fun _ => WithBot.bot_lt_coe _, fun _ => hk⟩
  · exact natDegree_lt_iff_degree_lt hp

private theorem field_degree_eq {F : Type} [Field F] (p : Polynomial F)
    {k : ℕ} (hk : 0 < k) (h : p.natDegree = k) : p.degree = (k : WithBot ℕ) := by
  have hp : p ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at h
    exact hk.ne' h.symm
  rw [degree_eq_natDegree hp, h, Nat.cast_withBot]

private theorem point_distance {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (D : Finset F) (u : ↥D → F) (w : F → F) (r : Polynomial F)
    (hw : ∀ x (hx : x ∈ D), w x = u ⟨x,hx⟩) :
    Audit.A3922.hamRS D u (Audit.A3922.evalRS D r) =
      Audit.A3922s85.wordDist (D : Set F) w (fun x => r.eval x) := by
  unfold Audit.A3922.hamRS Audit.A3922s85.wordDist
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext x
  change x ∈ D.filter _ ↔ x ∈ D ∧ w x ≠ r.eval x
  rw [Finset.mem_filter]
  exact and_congr_right fun hx => by
    rw [Audit.A3922.extRS, dif_pos hx, Audit.A3922.extRS, dif_pos hx, ← hw x hx]
    rfl

private theorem distance_agrees {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (D : Finset F) {k : ℕ} (hk : 0 < k) (u : ↥D → F) (w : F → F)
    (hw : ∀ x (hx : x ∈ D), w x = u ⟨x,hx⟩) :
    Audit.A3922.distRS D k u = Audit.A3922s85.minDist (D : Set F) w k := by
  unfold Audit.A3922.distRS Audit.A3922s85.minDist
  apply congrArg sInf
  ext n
  constructor
  · rintro ⟨v, ⟨r, hr, rfl⟩, hd⟩
    exact ⟨r, (field_degree r hk).mpr hr, (point_distance D u w r hw).symm.trans hd⟩
  · rintro ⟨r, hr, hd⟩
    exact ⟨Audit.A3922.evalRS D r, ⟨r, (field_degree r hk).mp hr, rfl⟩,
      (point_distance D u w r hw).trans hd⟩

private theorem matches_interpolation {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (D : Finset F) (u : ↥D → F) (x : F) (hx : x ∈ D) :
    (Audit.A3922.polyRS D u).eval x = u ⟨x,hx⟩ := by
  unfold Audit.A3922.polyRS
  have h := Lagrange.eval_interpolate_at_node (v := id)
    (Audit.A3922.extRS D u) (Set.injOn_id _) hx
  rw [Audit.A3922.extRS, dif_pos hx] at h
  exact h

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3922.claim_85 ↔ Audit.A3922s85.claim_1 := by
  unfold Audit.A3922.claim_85 Audit.A3922s85.claim_1 Audit.A3922.deepRS
  dsimp only
  constructor
  · intro first F _ _ D hD hmax hmin hq w p hsize hmem k hdeg hlo hhi
    classical
    let finiteD : D.Finite := Set.toFinite D
    let T := finiteD.toFinset
    have hT : (T : Set F) = D := finiteD.coe_toFinset
    rw [← hT, Set.ncard_coe_finset] at hD hmax hmin hsize
    let u : ↥T → F := fun x => w x.val
    have hi : Audit.A3922.polyRS T u = p := by
      symm
      unfold Audit.A3922.polyRS
      refine Lagrange.eq_interpolate_of_eval_eq (Audit.A3922.extRS T u) (Set.injOn_id _)
        ((field_degree p hD).mp hsize) ?_
      intro x hx
      rw [Audit.A3922.extRS, dif_pos hx]
      exact hmem x (hT ▸ hx)
    have hp := field_degree_eq p (Nat.zero_lt_succ k) hdeg
    rw [← hi] at hp
    have h := first F T k u hmax hmin hq hlo hhi hp
    have hk := (show (0 : ℕ) < 2 from Nat.zero_lt_succ 1).trans hlo
    rw [distance_agrees T hk u w (fun _ _ => rfl)] at h
    rw [← hT, Set.ncard_coe_finset]
    exact h
  · intro second F _ _ _ D k u hmax hmin hq hlo hhi hdegree
    let p := Audit.A3922.polyRS D u
    have hk := (show (0 : ℕ) < 2 from Nat.zero_lt_succ 1).trans hlo
    have hlt : p.degree < (D.card : WithBot ℕ) :=
      Lagrange.degree_interpolate_lt _ (fun _ _ _ _ he => he)
    have hdeg : p.natDegree = k + 1 := by
      unfold Polynomial.natDegree
      change p.degree = ((k + 1 : ℕ) : WithBot ℕ) at hdegree
      rw [hdegree, Nat.cast_withBot, WithBot.unbotD_coe]
    have hsize : p.natDegree < D.card := by
      rw [hdegree, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe, ← hdeg] at hlt
      exact hlt
    have hD : 0 < D.card := (hdeg ▸ Nat.zero_lt_succ k : 0 < p.natDegree).trans hsize
    have hn := Set.ncard_coe_finset D
    have h := second F (D : Set F) (hn.symm ▸ hD) (hn.symm ▸ hmax) (hn.symm ▸ hmin) hq
      (fun x => p.eval x) p (hn.symm ▸ hsize) (fun _ _ => rfl) k hdeg hlo hhi
    rw [Set.ncard_coe_finset] at h
    rw [distance_agrees D hk u (fun x => p.eval x) (matches_interpolation D u)]
    exact h

end Sub.S3922s85
