import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9266

def listsOfLen (q : ℕ) : ℕ → Finset (List (Fin q))
  | 0 => {[]}
  | m + 1 => Finset.univ.biUnion (fun a => (listsOfLen q m).image (fun l => a :: l))

noncomputable def delS {q : ℕ} (s : ℕ) (y : List (Fin q)) : Finset (List (Fin q)) :=
  @Finset.filter (List (Fin q)) (fun x => List.Sublist x y)
    (fun x => Classical.propDecidable _) (listsOfLen q (y.length - s))

noncomputable def exactDelSet {q : ℕ} (s : ℕ) (y : List (Fin q)) : Finset (List (Fin q)) :=
  if s ≤ y.length then delS s y else ∅

def claim_1 : Prop :=
  ∀ q s : ℕ, ∀ x y : List (Fin q), ∀ σ : Fin q,
    (exactDelSet s (x ++ y)).card ≤
      (exactDelSet s (x ++ [σ] ++ y)).card

end Audit.A9266
