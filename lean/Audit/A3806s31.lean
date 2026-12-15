import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s31

open Classical in
noncomputable def suppVec {k : ℕ} {F : Type*} [Field F] (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

open Classical in
noncomputable def nbrCoord {k h : ℕ} (E : Finset (Fin k × Fin h)) (j : Fin h) : Finset (Fin k) :=
  (E.filter (fun p => p.2 = j)).image Prod.fst

open Classical in
noncomputable def nbrParity {k h : ℕ} (E : Finset (Fin k × Fin h)) (i : Fin k) : Finset (Fin h) :=
  (E.filter (fun p => p.1 = i)).image Prod.snd

open Classical in
noncomputable def supportsMatchingG {k h : ℕ} {F : Type*} [Field F]
    (E : Finset (Fin k × Fin h)) (c : Fin h → (Fin k → F)) : Prop :=
  ∀ j : Fin h, suppVec (c j) = nbrCoord E j

open Classical in
noncomputable def perfectMatchingIJ {k h : ℕ} (E : Finset (Fin k × Fin h))
    (I : Finset (Fin h)) (J : Finset (Fin k)) : Prop :=
  ∃ e : (↑I : Type _) ≃ (↑J : Type _), ∀ i : (↑I : Type _), (((e i) : Fin k), (i : Fin h)) ∈ E

open Classical in
noncomputable def genPosMap {k h : ℕ} {F : Type*} [Field F]
    (c : Fin h → (Fin k → F)) (I : Finset (Fin h)) (J : Finset (Fin k))
    (x : (↑I : Type _) → F) : (↑J : Type _) → F :=
  fun j => ∑ i : (↑I : Type _), c ((i : Fin h)) ((j : Fin k)) * x i

open Classical in
noncomputable def generalPositionG {k h : ℕ} {F : Type*} [Field F]
    (E : Finset (Fin k × Fin h)) (c : Fin h → (Fin k → F)) : Prop :=
  ∀ (I : Finset (Fin h)) (J : Finset (Fin k)), perfectMatchingIJ E I J →
    Function.Bijective (genPosMap c I J)

open Classical in
noncomputable def gammaJ {k h : ℕ} (E : Finset (Fin k × Fin h)) (J : Finset (Fin h)) (I : Finset (Fin k)) :
    Finset (Fin h) :=
  (I.biUnion (nbrParity E)) ∩ J

open Classical in
noncomputable def claim_1 : Prop :=
  ∀ (n k h : ℕ) (F : Type*) [Field F] [Fintype F],
    n = k + h → n ≤ Fintype.card F →
    ∀ (E : Finset (Fin k × Fin h)) (c : Fin h → (Fin k → F)),
      supportsMatchingG E c → generalPositionG E c →
      {S : Finset (Fin k) |
        ∃ v ∈ Submodule.span F (Set.range c), suppVec v = S} =
      {S : Finset (Fin k) |
        ∃ (J : Finset (Fin h)) (I : Finset (Fin k)),
          S = (J.biUnion (nbrCoord E)) \ I ∧
          ∀ I' ⊆ I, (gammaJ E J I').card > I'.card}

end Audit.A3806s31
