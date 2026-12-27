import Mathlib
import Audit.A2925
import Audit.A2925s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2925s4

open Audit.A2925
open Audit.A2925s4

private theorem abc {n : ℕ} (C : EuclideanSpace ℝ (Fin n) → Bool) (a b c : ℝ) :
    eapCountTriangle C a b c ↔ HasMonoABC n C a b c := by
  constructor
  · rintro ⟨p,q,r,d,e,f,g,h⟩
    exact ⟨q,p,r,g.symm,g.trans h,(dist_comm q p).trans d,e,f⟩
  · rintro ⟨q,p,r,g,h,d,e,f⟩
    exact ⟨p,q,r,(dist_comm p q).trans d,e,f,g.symm,g.trans h⟩

private theorem equi {n : ℕ} (C : EuclideanSpace ℝ (Fin n) → Bool) {a : ℝ} (ha : 0 < a) :
    HasMonoEquilateral n C a ↔ eapCountTriangle C a a a :=
  (and_iff_right ha).trans (abc C a a a).symm

theorem solution : Audit.A2925.claim_4 ↔ Audit.A2925s4.claim_1 := by
  constructor
  · rintro h n hn a b c ⟨ha,hb,hc,h1,h2,h3⟩ C
    rw [← abc, equi C ha, equi C hb, equi C hc]
    exact h n hn C a b c ha hb hc h1 (by rwa [add_comm]) h3
  · intro h n hn C a b c ha hb hc h1 h2 h3
    rw [abc, ← equi C ha, ← equi C hb, ← equi C hc]
    exact h n hn a b c ⟨ha,hb,hc,h1,by rwa [add_comm],h3⟩ C

end Sub.S2925s4
