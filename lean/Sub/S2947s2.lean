import Mathlib
import Audit.A2947
import Audit.A2947s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s2

open Finset Audit.A2947 Audit.A2947s2



private noncomputable def occ {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    Finset (Fin k → Fin n) := by
  classical
  exact univ.filter fun a => StrictMono a ∧ ∀ i j, p i < p j ↔ q (a i) < q (a j)

private theorem mem_occ {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) (a : Fin k → Fin n) :
    a ∈ occ p q ↔ StrictMono a ∧ ∀ i j, p i < p j ↔ q (a i) < q (a j) := by
  simp [occ]

private theorem occ_card {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    (occ p q).card = classicalCount k p n q := by
  classical
  unfold classicalCount meshCount meshOccs
  apply card_bij (fun a _ => univ.image a)
  · intro a ha
    obtain ⟨hm,hrel⟩ := (mem_occ p q a).mp ha
    have hc : (univ.image a).card = k := by
      rw [card_image_of_injective _ hm.injective,card_univ,Fintype.card_fin]
    have he := orderEmbOfFin_unique hc (fun i => mem_image_of_mem a (mem_univ i)) hm
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hc,?_,?_⟩
    · intro i j
      simpa only [← he] using (hrel i j).symm
    · intro x _
      exact notMem_empty _
  · intro a ha b hb h
    have ma := ((mem_occ p q a).mp ha).1
    have mb := ((mem_occ p q b).mp hb).1
    have hc : (univ.image a).card = k := by
      rw [card_image_of_injective _ ma.injective,card_univ,Fintype.card_fin]
    have ha' := orderEmbOfFin_unique hc (fun i => mem_image_of_mem a (mem_univ i)) ma
    have hb' := orderEmbOfFin_unique hc (f := b) (by intro i; rw [h]; exact mem_image_of_mem b (mem_univ i)) mb
    exact ha'.trans hb'.symm
  · intro S hS
    obtain ⟨hc,hrel,_⟩ := (mem_filter.mp hS).2
    refine ⟨S.orderEmbOfFin hc, (mem_occ _ _ _).mpr ⟨(S.orderEmbOfFin hc).strictMono,?_⟩, S.image_orderEmbOfFin_univ hc⟩
    intro i j
    exact (hrel i j).symm


private theorem cnt (u v : PermData) :
    patternCount u v = classicalCount u.1 u.2 v.1 v.2 := by
  classical
  rcases u with ⟨k,p⟩
  rcases v with ⟨n,q⟩
  rw [patternCount, ← occ_card, ← Nat.card_eq_fintype_card]
  change Nat.card { ab : (Fin k → Fin n) × (Fin k → Fin n) //
    StrictMono ab.1 ∧ StrictMono ab.2 ∧ ∀ i : Fin k, ab.2 (p i) = q (ab.1 i) } = (occ p q).card
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  apply card_bij (fun a _ => (a, fun i => q (a (p.symm i))))
  · intro a ha
    obtain ⟨hm,hrel⟩ := (mem_occ p q a).mp ha
    refine mem_filter.mpr ⟨mem_univ _,hm,?_,?_⟩
    · intro i j h
      exact (hrel _ _).mp (by simpa only [Equiv.apply_symm_apply] using h)
    · intro i
      exact congrArg (fun j => q (a j)) (p.symm_apply_apply i)
  · intro a _ b _ h
    exact congrArg Prod.fst h
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,h⟩ := (mem_filter.mp hab).2
    have hmono : StrictMono b := hb
    have e : ∀ i, q (a i) = b (p i) := fun i => (h i).symm
    refine ⟨a, (mem_occ _ _ _).mpr ⟨ha,?_⟩, ?_⟩
    · intro i j
      rw [e,e]
      exact hmono.lt_iff_lt.symm
    · refine Prod.ext rfl ?_
      funext i
      simp only [e, Equiv.apply_symm_apply]

private theorem below (u v : PermObj) : lePattern u v ↔ permLe u v := by
  rw [lePattern,cnt,permLe]

private theorem bound {u v : PermObj} (h : permLe u v) : u.1 ≤ v.1 := by
  rw [permLe, ← occ_card, card_pos] at h
  obtain ⟨a,ha⟩ := h
  have hc := Fintype.card_le_of_injective a ((mem_occ _ _ _).mp ha).1.injective
  simpa using hc

private theorem inc : Pfun = P_inc := by
  funext u v
  rw [Pfun,P_inc,cnt]

private theorem inv : PinvFun = P_inv := by
  funext u v
  unfold PinvFun P_inv P_inc permSize
  rw [cnt]
  split
  · next h =>
      rw [← Int.ofNat_sub (bound ((below _ _).mp h)), zpow_natCast]
  · next h =>
      have hn := mt (below u v).mpr h
      have hz : classicalCount u.1 u.2 v.1 v.2 = 0 := Nat.eq_zero_of_not_pos hn
      simp [hz]

private theorem conv_eq (F G : PermObj → PermObj → ℂ) (u v : PermObj) :
    conv F G u v = incMul F G u v := by
  classical
  rw [conv,patternsUpTo,permSize,sum_filter,sum_sigma,incMul]
  simp only [below]
  symm
  have hsub : Icc u.1 v.1 ⊆ range (v.1 + 1) :=
    fun _ hm => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hm).2)
  apply sum_subset hsub
  intro m hm hn
  apply sum_eq_zero
  intro p _
  apply ite_eq_right
  intro h
  exact hn (mem_Icc.mpr ⟨bound h.1,Nat.lt_succ_iff.mp (mem_range.mp hm)⟩)

private theorem stats (g : PermObj → ℂ) (v : PermObj) :
    statSum g v = ∑ m ∈ range (v.1 + 1), ∑ p : Equiv.Perm (Fin m),
        if permLe ⟨m, p⟩ v then g ⟨m, p⟩ * P_inc ⟨m, p⟩ v else 0 := by
  rw [statSum,belowFinset,patternsUpTo,permSize,sum_filter,sum_sigma]
  simp only [below,cnt,P_inc]

private theorem istats (f : PermObj → ℂ) (v : PermObj) :
    inverseStatSum f v = ∑ m ∈ range (v.1 + 1), ∑ p : Equiv.Perm (Fin m),
      if permLe ⟨m, p⟩ v then f ⟨m, p⟩ * (-1 : ℂ) ^ ((v.1 : ℤ) - (m : ℤ)) * P_inc ⟨m, p⟩ v else 0 := by
  rw [inverseStatSum,belowFinset,patternsUpTo,permSize,sum_filter,sum_sigma]
  refine sum_congr rfl fun m hm => sum_congr rfl fun p _ => ?_
  have hle : m ≤ v.1 := Nat.lt_succ_iff.mp (mem_range.mp hm)
  simp only [below,cnt,P_inc,permSize,← Int.ofNat_sub hle,zpow_natCast,mul_assoc]

theorem solution : Audit.A2947.claim_2 ↔ Audit.A2947s2.claim_1 := by
  unfold Audit.A2947.claim_2 Audit.A2947s2.claim_1 isInverseP
  simp only [below,inc,inv,conv_eq,stats,istats]
  refine and_congr ?_ Iff.rfl
  have d : idInc = incDelta := by
    funext x y
    unfold idInc incDelta
    by_cases h : x = y <;> simp [h]
  rw [d]
  constructor
  · exact fun h => ⟨fun u v huv => (h u v huv).1, fun u v huv => (h u v huv).2⟩
  · exact fun h u v huv => ⟨h.1 u v huv,h.2 u v huv⟩

end Sub.S2947s2
