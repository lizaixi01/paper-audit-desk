import Audit.A4338
import Audit.A4338s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4380

open Audit.A4338s2 Set
open scoped Classical

theorem section_at {n : ℕ} {c : Clocks n} {lo hi : ℝ} (h : valid c lo hi)
    (r : Reception n) (i j : Fin n) (k : ℕ) :
    effective c r (c i k) j i ↔ j ≠ i ∧ j ∈ r (c i k) i := by
  have m : StrictMono (c i) :=
    strictMono_nat_of_lt_succ fun p => sub_pos.mp (h.1.trans_le (h.2.2 i p).1)
  refine ⟨fun ⟨a,p,hp,hj⟩ => ⟨a,?_⟩,fun ⟨a,z⟩ =>
    ⟨a,k,⟨le_rfl,m (Nat.lt_succ_self _)⟩,z⟩⟩
  have pk := m.le_iff_le.mp hp.1
  have kp := m.lt_iff_lt.mp hp.2
  rwa [show k = p by omega]

theorem sample_edges (v : Audit.A4338.claim_2) : Audit.A4338s2.claim_1 := by
  intro n c lo hi h w r hw i k
  let W : Fin n → Fin n → ℝ := fun x y => if y ∈ r (c x k) x then w (c x k) x y else 0
  let E : Digraph n := fun y x => y ≠ x ∧ 0 < w (c x k) x y
  let E₀ : Digraph n := fun y x => effective c r (c x k) y x
  have spec (y x : Fin n) : E₀ y x ↔ W x y ≠ 0 := by
    unfold E₀
    rw [section_at h]
    by_cases b : y ∈ r (c x k) x
    · have a := hw.2 x k y b
      simp [W,b,a.1,a.2.ne']
    · simp [W,b]
  have inc (y x : Fin n) (g : E₀ y x) : E y x :=
    hw.2 x k y ((section_at h r x y k).mp g).2
  obtain ⟨eq,sub⟩ := v _ E E₀ W spec inc i
  constructor
  · ext j
    have e : E₀ j i ↔ W i j ≠ 0 := Set.ext_iff.mp eq j
    change j ∈ r (c i k) i ↔ j ≠ i ∧ E₀ j i
    rw [e]
    by_cases b : j ∈ r (c i k) i
    · have a := hw.2 i k j b
      simp [W,b,a.1,a.2.ne']
    · simp [W,b]
  · intro j hj
    exact sub hj.2

noncomputable def twoWeights (P : Prop) : Weights 2 :=
  fun _ x y => if x = 0 ∧ y = 1 ∧ P then 1 else 0

def twoRecv (a : ℝ) : Reception 2 :=
  fun _ x => {y | x = 0 ∧ y = 1 ∧ a ≠ 0}

noncomputable def unitClock : Clocks 2 := fun _ k => k

theorem unit_ok : valid unitClock 1 1 := by
  refine ⟨one_pos,by simp [unitClock],?_⟩
  intro i k
  simp [unitClock]

theorem from_samples (u : Audit.A4338s2.claim_1) : Audit.A4338.claim_2 := by
  intro V E E₀ a support sub i
  have readback (j : V) :
      (a i j ≠ 0 ↔ E₀ j i) ∧ (E₀ j i → E j i) := by
    have legal : allowed (twoWeights (E j i)) (twoRecv (a i j)) unitClock := by
      constructor
      · intro t x y
        unfold twoWeights
        split <;> norm_num
      · intro x k y hy
        obtain ⟨hx,ey,nz⟩ := hy
        have e := sub _ _ ((support _ _).mpr nz)
        simp [twoWeights,hx,ey,e]
    obtain ⟨eq,inc⟩ := u _ _ _ _ unit_ok _ _ legal 0 0
    let t := unitClock 0 0
    let G := effective unitClock (twoRecv (a i j)) t
    have ge : 1 ∈ inNeighbors G 0 ↔ E₀ j i := by
      change (1 : Fin 2) ≠ 0 ∧ effective unitClock _ (unitClock 0 0) 1 0 ↔ _
      rw [section_at unit_ok,support j i]
      simp [twoRecv]
    have av : 1 ∈ inNeighbors (edges (twoWeights (E j i) t)) 0 ↔ E j i := by
      by_cases e : E j i <;> simp [inNeighbors,edges,twoWeights,e]
    have rc : 1 ∈ twoRecv (a i j) t 0 ↔ a i j ≠ 0 := by simp [twoRecv]
    exact ⟨rc.symm.trans ((Set.ext_iff.mp eq 1).trans ge),
      fun z => av.mp (inc (ge.mpr z))⟩
  exact ⟨Set.ext fun j => (readback j).1.symm,fun j => (readback j).2⟩

theorem solution : Audit.A4338.claim_2 ↔ Audit.A4338s2.claim_1 :=
  ⟨sample_edges,from_samples⟩

end Sub.S4380
