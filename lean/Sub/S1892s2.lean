import Mathlib
import Audit.A1892
import Audit.A1892s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1892s2

open Audit.A1892 Audit.A1892s2 Finset

private theorem degree (n k : ℕ) (hk : 0 < k) (hn : k < n) (i : Fin n) :
    (kStar n k hk hn).degree i = graphDegree n (Audit.A1892.starEdge k) i.val := by
  change (univ.filter (fun j : Fin n => Audit.A1892s2.starEdge n k i j = true)).card = _
  rw [graphDegree,← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,List.toFinset_range]
  have e : ∀ j : Fin n, Audit.A1892s2.starEdge n k i j = true ↔
      Audit.A1892.starEdge k i.val j.val = true := by
    intro j
    simp [Audit.A1892s2.starEdge,Audit.A1892.starEdge,Fin.ext_iff]
  refine Finset.card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · exact fun j hj => mem_filter.mpr ⟨mem_range.mpr j.isLt,(e j).mp (mem_filter.mp hj).2⟩
  · intro j hj
    obtain ⟨r,t⟩ := mem_filter.mp hj
    let a : Fin n := ⟨j,mem_range.mp r⟩
    exact ⟨a,mem_filter.mpr ⟨mem_univ _, (e a).mpr t⟩,rfl⟩

private theorem index (n k : ℕ) (hk : 0 < k) (hn : k < n) :
    multiplicativeZagreb1 (kStar n k hk hn) 1 = (degreeProduct n (Audit.A1892.starEdge k) : ℝ) := by
  rw [multiplicativeZagreb1,degreeProduct,← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range,← Fin.prod_univ_eq_prod_range, Nat.cast_prod]
  change (∏ i : Fin n, ((kStar n k hk hn).degree i : ℝ) ^ (1 : ℝ)) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_one,degree]

private theorem same (n k : ℕ) (hk : 0 < k) (hn : k < n) :
    multiplicativeZagreb1 (kStar n k hk hn) 1 =
      (((n-k : ℕ) : ℝ) ^ ((1 : ℝ)*(k : ℝ))) * ((k : ℝ) ^ ((1 : ℝ)*((n-k : ℕ) : ℝ))) ↔
    degreeProduct n (Audit.A1892.starEdge k) = (n-k)^k*k^(n-k) := by
  rw [index,one_mul,one_mul,Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast (Iff.rfl : degreeProduct n (Audit.A1892.starEdge k) = (n-k)^k*k^(n-k) ↔
    degreeProduct n (Audit.A1892.starEdge k) = (n-k)^k*k^(n-k))

theorem solution : Audit.A1892.claim_2 ↔ Audit.A1892s2.claim_1 := by
  constructor
  · exact fun h n k hk hn => (same n k hk hn).mpr (h k n hk hn)
  · exact fun h k n hk hn => (same n k hk hn).mp (h n k hk hn)

end Sub.S1892s2
