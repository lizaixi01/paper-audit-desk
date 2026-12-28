import Mathlib
import Audit.A3304
import Audit.A3304s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3304s7

open Audit.A3304 Audit.A3304s7 Finset
open scoped Classical

private def shift (n : ℕ) : Fin n ↪ ℕ where
  toFun i := i.val + 1
  inj' := by intro i j e; exact Fin.ext (Nat.succ.inj e)

private theorem ground (n : ℕ) : groundSet n = (univ.map (shift n)) := by
  ext i
  rw [groundSet,mem_Icc,mem_map]
  constructor
  · rintro ⟨l,h⟩
    exact ⟨⟨i-1,by omega⟩,mem_univ _,Nat.sub_add_cancel l⟩
  · rintro ⟨v,_,rfl⟩
    exact ⟨Nat.succ_pos _,v.isLt⟩

private theorem layers (n m : ℕ) :
    mSubsets n m = (blayer n m).map (mapEmbedding (shift n)).toEmbedding := by
  have e : blayer n m = (univ : Finset (Fin n)).powersetCard m := by
    ext X
    simp [blayer,mem_powersetCard]
  rw [mSubsets,ground,powersetCard_map,e]

private theorem good {n m : ℕ} {T : Finset (Finset (Fin n))} :
    T ⊆ blayer n m ↔ ∀ X ∈ T, X.card = m := by
  simp [Finset.subset_iff,blayer]

private theorem convertBound (ε c : ℝ) (n m r : ℕ) (mn : m ≤ n) (T : Finset (Finset (Fin n))) :
    uniformProbability n m (eventSet ε r n m (T.map (mapEmbedding (shift n)).toEmbedding))
      ≤ Real.exp (-(c * m)) ↔
      (((blayer n m).filter fun X => ε * (m.choose r : ℝ) <
        ((X.powersetCard r ∩ T).card : ℝ)).card : ℝ) ≤ Real.exp (-(c*m)) * (n.choose m : ℝ) := by
  have den : (mSubsets n m).card = n.choose m := by
    simp [mSubsets,ground]
  have pos : (0:ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos mn
  rw [uniformProbability,den,div_le_iff₀ pos,eventSet,layers,filter_map,card_map]
  have eq (X : Finset (Fin n)) :
      (((X.map (shift n)).powersetCard r) ∩ T.map (mapEmbedding (shift n)).toEmbedding).card =
        (X.powersetCard r ∩ T).card := by
    rw [powersetCard_map,← map_inter,card_map]
  simp only [Function.comp_def, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,eq]

theorem solution : Audit.A3304.claim_7 ↔ Audit.A3304s7.claim_1 := by
  constructor
  · intro h ε p q r
    obtain ⟨c,η,b,hc,hη,H⟩ := h ε r p q
    refine ⟨c,hc,η,hη,b,?_⟩
    intro n m bm mn T sub ht
    rw [layers,subset_map_iff] at sub
    obtain ⟨U,ok,rfl⟩ := sub
    rw [card_map] at ht
    exact (convertBound ε c n m r mn U).mpr (H n m U bm mn (good.mp ok) ht)
  · intro h ε r p q
    obtain ⟨c,hc,η,hη,b,H⟩ := h ε p q r
    refine ⟨c,η,b,hc,hη,?_⟩
    intro n m T bm mn ok ht
    apply (convertBound ε c n m r mn T).mp
    apply H n m bm mn
    · rw [layers,map_subset_map]
      exact good.mpr ok
    · rwa [card_map]

end Sub.S3304s7
