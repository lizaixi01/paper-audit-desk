import Mathlib
import Audit.A3549
import Audit.A3549s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s13

open Audit.A3549

variable {R : Type} [CommRing R]

private def right (I J : Ideal R) (S : Subring (R × R)) (d : R →+* S) : Prop :=
  let u := S.subtype
  let a := Ideal.comap ((RingHom.fst R R).comp u) J
  let b := Ideal.comap u (Ideal.prod ⊤ J)
  let c := a ⊓ b
  let z := Ideal.map d J
  (a = Ideal.comap u (Ideal.prod J ⊤) ∧
   a = Ideal.comap u (Ideal.prod J (J ⊔ I)) ∧
   (∀ x : S, x ∈ a ↔ ∃ j ∈ J, ∃ i ∈ I, x.1 = (j, j + i)) ∧
   (J = I → ∀ x : S, x ∈ a ↔ x.1 ∈ Ideal.prod I I)) ∧
  (b = Ideal.comap u (Ideal.prod ⊤ J) ∧
   (∀ x : S, x ∈ b ↔ ∃ j ∈ J, ∃ i ∈ I, x.1 = (j+i, j))) ∧
  (c = Ideal.comap u (Ideal.prod J J) ∧
   (∀ x : S, x ∈ c ↔ ∃ j ∈ J, ∃ i' ∈ I ⊓ J, x.1 = (j, j+i')) ∧
   (∀ x : S, x ∈ c ↔ ∃ j₁ ∈ J, ∃ j₂ ∈ J, x.1 = (j₁, j₂) ∧ j₁ - j₂ ∈ I)) ∧
  (∀ x : S, x ∈ z ↔ ∃ j ∈ J, ∃ i'' ∈ J * I, x.1 = (j, j+i'')) ∧
  (z ≤ c) ∧
  ((a = b) ↔ I ≤ J) ∧
  ((I ⊔ J = ⊤) → z = c) ∧
  (Ideal.comap d a = J ∧ Ideal.comap d b = J ∧
   Ideal.comap d z = J ∧ Ideal.comap d c = J)

private theorem moveRight (I J : Ideal R) {S T : Subring (R × R)}
    (d : R →+* S) (e : R →+* T) (h : S = T) (he : ∀ r, (d r).val = (e r).val) :
    right I J S d ↔ right I J T e := by
  subst T
  have : d = e := RingHom.ext fun r => Subtype.ext (he r)
  rw [this]

private theorem same (I : Ideal R) : RJoinI R I = Audit.A3549s13.RJoinI R I := by
  ext p
  change (∃ r : R, ∃ i ∈ I, p.1 = r ∧ p.2 = r + i) ↔ p.2 - p.1 ∈ I
  constructor
  · rintro ⟨r, i, hi, h, k⟩
    rw [h,k,add_sub_cancel_left]
    exact hi
  · intro u
    exact ⟨p.1, p.2-p.1, u, rfl, by abel⟩

private theorem blockI (I : Ideal R) :
    Subtype.val '' (J1I R I I : Set (RJoinI R I)) = (Ideal.prod I I : Set (R × R)) := by
  ext p
  constructor
  · rintro ⟨x,h,rfl⟩
    have u : x.1.1 ∈ I := h
    obtain ⟨r, i, hi, v, w⟩ := x.2
    refine ⟨u, ?_⟩
    rw [v] at u
    change x.val.2 ∈ I
    rw [w]
    exact I.add_mem u hi
  · intro y
    have z : p.1 ∈ I ∧ p.2 ∈ I := y
    have h : p ∈ RJoinI R I := ⟨p.1,p.2-p.1,I.sub_mem z.2 z.1,rfl,by abel⟩
    exact ⟨⟨p,h⟩,z.1,rfl⟩

private theorem diagI (I J : Ideal R) (u : J = I) :
    ∀ x : RJoinI R I, x ∈ J1I R I J ↔ x.1 ∈ Ideal.prod I I := by
  subst J
  exact fun x => ⟨fun h => show x.val ∈ (Ideal.prod I I : Set (R × R)) from
    blockI I ▸ (show x.val ∈ Subtype.val '' (J1I R I I : Set (RJoinI R I)) from ⟨x,h,rfl⟩),
    fun h => (show x.val.1 ∈ I ∧ x.val.2 ∈ I from h).1⟩

private theorem coords (p : R × R) (I J : Ideal R) :
    (p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 - p.2 ∈ I) ↔
    ∃ j₁ ∈ J, ∃ j₂ ∈ J, p = (j₁,j₂) ∧ j₁-j₂ ∈ I := by
  constructor
  · exact fun h => ⟨_,h.1,_,h.2.1,rfl,h.2.2⟩
  · rintro ⟨a,ha,b,hb,rfl,h⟩
    exact ⟨ha,hb,h⟩

theorem solution : Audit.A3549.claim_13 ↔ Audit.A3549s13.claim_1 := by
  unfold Audit.A3549.claim_13
  change _ ↔ ∀ (A : Type) [CommRing A] (I J : Ideal A), I ≠ ⊤ → I ≠ ⊥ →
    right I J (Audit.A3549s13.RJoinI A I) (Audit.A3549s13.diagHom A I)
  apply forall_congr'
  intro A
  apply forall_congr'
  intro inst
  apply forall_congr'
  intro I
  conv_rhs =>
    rw [forall_comm]
    intro u
    rw [forall_comm]
  have exch (P Q B : Prop) : (P → Q → B) ↔ (Q → P → B) :=
    ⟨fun f b a => f a b, fun f a b => f b a⟩
  rw [exch]
  apply imp_congr_right
  intro u
  apply imp_congr_right
  intro v
  apply forall_congr'
  intro J
  rw [← moveRight I J (deltaI A I) (Audit.A3549s13.diagHom A I) (same I) (fun _ => rfl)]
  unfold right
  dsimp only
  have hh : J = I → ∀ x : RJoinI A I, x ∈ J1I A I J ↔ x.1 ∈ Ideal.prod I I := diagI I J
  rw [blockI]
  simp only [Set.ext_iff, Set.mem_setOf_eq, SetLike.mem_coe, coords, Prod.ext_iff,
    J1I, J2I, JI, J0I, vPrimeI, uPrimeI, eq_self, true_and, and_true] at hh ⊢
  rw [eq_true hh, and_true]

end Sub.S3549s13
