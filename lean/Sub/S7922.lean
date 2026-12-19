import Mathlib
import Audit.A4030
import Audit.A4030s87

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7922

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

theorem solution : Audit.A4030.claim_87 ↔ Audit.A4030s87.claim_1 := by
  constructor
  · intro old c
    obtain ⟨B,hB⟩ := old c
    refine ⟨B+1,?_⟩
    intro F _ _ D k p
    dsimp only
    intro large diff lo hi deg short h
    classical
    have nz : p ≠ 0 := by intro e; simp [e] at deg
    have bound := (natDegree_lt_iff_degree_lt nz).mp short
    exact hB F (by omega) D k (evalRS D p) (by omega) lo (by omega) (by omega)
      (by rw [polyEvalRS bound]; exact (degree_eq_iff_natDegree_eq nz).mpr deg)
      ((translateLeast (by omega : 0 < k) p).mpr h)
  intro other c
  obtain ⟨Q,hQ⟩ := other c
  refine ⟨Q,?_⟩
  intro F _ _ _ large D k u diff lo hi _ deg h
  have a := natDegree_eq_of_degree_eq_some deg
  have b := degRS D u
  rw [deg] at b
  have short : k+1 < D.card := by exact_mod_cast b
  have sub := Finset.card_le_univ D
  exact hQ F D k (polyRS D u) large.le (by omega) lo (by omega) a (a.trans_lt short)
    ((bridgeWord (by omega : 0 < k) u).mp h)

end Sub.S7922
