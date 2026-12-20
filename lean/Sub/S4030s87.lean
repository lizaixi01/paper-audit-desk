import Mathlib
import Audit.A4030
import Audit.A4030s87

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4030s87

-- Revalidation of the structural proof in Sub.S8115 originally submitted by ysuny1172.
open Polynomial Audit.A4030 Audit.A4030s87

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {D : Finset K} {k : ℕ}

omit [Fintype K] in
theorem belowDegree {p : K[X]} (hk : 0 < k) :
    p.natDegree < k ↔ p.degree < (k : WithBot ℕ) := by
  by_cases z : p = 0
  · simp [z,hk]
  exact natDegree_lt_iff_degree_lt z

omit [Fintype K] in
theorem sameDifference (D : Finset K) (a b : K[X]) :
    hamRS D (evalRS D a) (evalRS D b) = mismatches D a b := by
  classical
  unfold hamRS mismatches
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right fun hx => by rw [extEvalRS _ hx,extEvalRS _ hx]

omit [Fintype K] in
theorem translateLeast (hk : 0 < k) (u : K[X]) :
    deepRS D k (evalRS D u) ↔ deep D k u := by
  let A : Set ℕ := {m | ∃ f : K[X], f.natDegree < k ∧ mismatches D u f = m}
  have eq : distRS D k (evalRS D u) = sInf A := by
    unfold distRS
    apply congrArg sInf
    ext t
    constructor
    · rintro ⟨_,⟨f,hf,rfl⟩,e⟩
      exact ⟨f,(belowDegree hk).mpr hf,(sameDifference D u f).symm.trans e⟩
    rintro ⟨f,hf,e⟩
    exact ⟨_,⟨f,(belowDegree hk).mp hf,rfl⟩,(sameDifference D u f).trans e⟩
  have m : sInf A ∈ A := Nat.sInf_mem ⟨_,0,by simp [hk],rfl⟩
  rw [deepRS,eq]
  constructor
  · intro h
    exact ⟨h ▸ m,fun _ h' => h ▸ Nat.sInf_le h'⟩
  intro h
  exact le_antisymm (Nat.sInf_le h.1) (h.2 m)

theorem bridgeWord (hk : 0 < k) (u : ↥D → K) :
    deepRS D k u ↔ deep D k (polyRS D u) := by
  rw [← translateLeast hk,evalPolyRS]

-- Both versions use exactly the same words. The equivalence below
-- works at any positive interpolation degree r and any evaluation set.
theorem fixedDegree (D : Finset K) {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    (∀ u : ↥D → K, (polyRS D u).degree = (r:WithBot ℕ) → ¬ deepRS D k u) ↔
    (∀ p : K[X], p.natDegree = r → p.natDegree < D.card → ¬ deep D k p) := by
  constructor
  · intro left p deg short
    have nz : p ≠ 0 := by intro e; simp [e] at deg;omega
    have bd := (natDegree_lt_iff_degree_lt nz).mp short
    exact mt (translateLeast hk p).mpr (left (evalRS D p)
      (by rw [polyEvalRS bd];exact (degree_eq_iff_natDegree_eq nz).mpr deg))
  intro right u h
  have deg := natDegree_eq_of_degree_eq_some h
  have bd := degRS D u
  rw [h] at bd
  have size : r < D.card := by exact_mod_cast bd
  exact mt (bridgeWord hk u).mp (right _ deg (deg.trans_lt size))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4030.claim_87 ↔ Audit.A4030s87.claim_1 := by
  apply forall_congr'
  intro c
  constructor
  · rintro ⟨B,h⟩
    refine ⟨B+1,?_⟩
    intro F _ _ D k p
    dsimp only
    intro large diff lo hi deg short
    classical
    exact (fixedDegree D (by omega : 0<k) (Nat.succ_pos k)).mp
      (fun u => h F (by omega) D k u (by omega) lo (by omega) (by omega)) p deg short
  rintro ⟨Q,h⟩
  refine ⟨Q,?_⟩
  intro F _ _ _ large D k u diff lo hi _
  have sub := Finset.card_le_univ D
  exact (fixedDegree D (by omega : 0<k) (Nat.succ_pos k)).mpr
    (fun p => h F D k p large.le (by omega) lo (by omega)) u

end Sub.S4030s87
