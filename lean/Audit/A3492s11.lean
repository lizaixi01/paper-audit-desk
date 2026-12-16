import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s11

noncomputable def harmonic (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1)

noncomputable def argmaxPred (s : Finset ℕ) (p : ℕ → ℕ) : ℕ :=
  if hs : s.Nonempty then
    Classical.choose (Finset.exists_max_image s p hs)
  else
    0

def optGo (k : ℕ) : List ℕ → Finset ℕ → ℕ
  | [], _ => 0
  | z :: rest, cache =>
      if z ∈ cache ∨ cache.card < k then
        optGo k rest (insert z cache)
      else
        ((cache.image fun e => 1 + optGo k rest (insert z (cache.erase e))).min).getD
          (1 + optGo k rest (insert z cache))

def optCost (k : ℕ) (σ : List ℕ) : ℕ :=
  optGo k σ ∅

noncomputable def pmExpected (k : ℕ) (h : ℕ → ℕ) (Hk : ℝ) :
    List ℕ → ℕ → Finset ℕ → Finset ℕ → Finset ℕ → List (ℕ × ℕ) → (ℕ → ℕ) → ℝ
  | [], _, _, _, _, _, _ => 0
  | z :: rest, i, cache, marked, stale, chains, pred =>
      let pred' := Function.update pred z (h i)
      if z ∈ cache ∨ cache.card < k then
        pmExpected k h Hk rest (i + 1) (insert z cache) (insert z marked)
          stale chains pred'
      else
        let stale' := if marked.card = k then cache else stale
        let marked' := if marked.card = k then ∅ else marked
        let chains' := if marked.card = k then [] else chains
        let unmarked := cache \ marked'
        let restChains := chains'.filter fun q => q.1 ≠ z
        if z ∉ stale' then
          let e := argmaxPred unmarked pred'
          1 + pmExpected k h Hk rest (i + 1) (insert z (cache.erase e))
            (insert z marked') stale' ((e, 1) :: chains') pred'
        else
          let oldLen := ((chains'.find? fun q => q.1 = z).map Prod.snd).getD 1
          let newLen := oldLen + 1
          if (newLen : ℝ) ≤ Hk then
            let e := argmaxPred unmarked pred'
            1 + pmExpected k h Hk rest (i + 1) (insert z (cache.erase e))
              (insert z marked') stale' ((e, newLen) :: restChains) pred'
          else
            (∑ e ∈ unmarked,
              (1 + pmExpected k h Hk rest (i + 1) (insert z (cache.erase e))
                (insert z marked') stale' ((e, newLen) :: restChains) pred'))
              / (unmarked.card : ℝ)

noncomputable def predictiveMarkerCost (k : ℕ) (h : ℕ → ℕ) (σ : List ℕ) : ℝ :=
  pmExpected k h (harmonic k) σ 1 ∅ ∅ ∅ [] (fun _ => 0)

noncomputable def nextAppearance (σ : List ℕ) (i : Fin σ.length) : ℕ :=
  if hex : ∃ j : Fin σ.length, i.val < j.val ∧ σ.get j = σ.get i then
    (Classical.choose hex).val + 1
  else
    σ.length + 1

noncomputable def absLossError (h : ℕ → ℕ) (σ : List ℕ) : ℝ :=
  ∑ i : Fin σ.length, |(nextAppearance σ i : ℝ) - (h (i.val + 1) : ℝ)|

noncomputable def crPML1printed (ε : ℝ) (k n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (σ : List ℕ) (h : ℕ → ℕ),
    σ.length = n ∧
    0 < optCost k σ ∧
    absLossError h σ ≤ ε * (optCost k σ : ℝ) ∧
    r = predictiveMarkerCost k h σ / (optCost k σ : ℝ)}

def claim_1 : Prop :=
  ∀ (n k : ℕ) (ε : ℝ), 0 ≤ ε → 0 < k →
    crPML1printed ε k n ≤
      min (2 + 2 * (14 * ε) ^ ((1 : ℝ) / 3)) (4 * harmonic k)

end Audit.A3492s11
