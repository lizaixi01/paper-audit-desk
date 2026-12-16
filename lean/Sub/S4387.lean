import Audit.A4292
import Audit.A4292s34

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4387

open Audit.A4292.Friedman0405020LateReadback Audit.A4292.Friedman0405020TangleReadback
open Finset Matrix Filter
open Audit.A4292s34 hiding adjacency
open scoped Classical

theorem paired_adjacency {n d : ℕ} (g : Trial n d 1) :
    adjacency (permutationGraph g) = Audit.A4292s34.adjacency (d:=d) (j:=1) g := by
  ext u v
  let H := permutationGraph g
  have goal : adjacency H u v = ((↑((univ.filter fun e =>
      H.source e = u ∧ H.target e = v).card)) : ℝ) := by
    unfold adjacency
    congr 2
    ext e
    simp only [outgoing,mem_filter,mem_univ,true_and]
  change adjacency H u v = ∑ i, ((if g i u = v then 1 else 0) +
    if (1 : Fin 4).val < 2 ∧ g i v = u then 1 else 0 : ℝ)
  simp only [show (1 : Fin 4).val < 2 by decide,true_and,sum_add_distrib]
  rw [goal,← sum_boole]
  rw [Fintype.sum_prod_type]
  simp only [H,Fintype.sum_bool,PairedGraph.target,permutationGraph,Bool.not_true,
    Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,add_comm]
  have inner (u v : Fin n) (j : Fin (d/2)) :
      (∑ x : Fin n, if x = u ∧ g j x = v then (1 : ℝ) else 0) =
        if g j u = v then 1 else 0 := by simp [ite_and]
  congr 1
  · exact sum_congr rfl (fun j _ => inner u v j)
  · refine sum_congr rfl (fun j _ => ?_)
    simp_rw [and_comm]
    exact inner v u j

theorem cyclic_match {n : ℕ} (p : Equiv.Perm (Fin (n+2))) :
    isFullCycle p ↔ p.IsCycle ∧ ∀ x, p x ≠ x := by
  constructor
  · intro h
    have a (x) : p x ≠ x := by
      intro hfix
      obtain ⟨y,hy⟩ := exists_ne x
      obtain ⟨k,hk⟩ := h x y
      exact hy (hk.symm.trans (Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix k))
    refine ⟨⟨0,a _,?_⟩,a⟩
    intro y _
    obtain ⟨k,hk⟩ := h 0 y
    exact ⟨(k:ℤ),by simpa using hk⟩
  · rintro ⟨h,a⟩ x y
    obtain ⟨k,_,_,hk⟩ := (h.sameCycle (a x) (a y)).exists_pow_eq p
    exact ⟨k,hk⟩

theorem same_high {n d : ℕ} {E : Type} [Fintype E] (G : PairedGraph (Fin (n+2)) E)
    (A : AM (n+2)) (ha : adjacency G = A) :
    (boundSecond (rootEdge d)).admits n (sortedSpectrum G) ↔ secondHigh A d := by
  subst A
  let i := Fin.cast (Fintype.card_fin (n+2)).symm (1 : Fin (n+2))
  have hi : i.val = 1 := by simp [i]
  constructor
  · exact fun h => ⟨adjacencyHermitian G,i,hi,h⟩
  · rintro ⟨_,j,hj,ht⟩
    have e : j = i := Fin.ext (hj.trans hi.symm)
    subst j
    exact ht

theorem uniform_compat {T : Type} [Fintype T] (U V P Q : T → Prop)
    (ok : ∀ x, U x ↔ V x) (ev : ∀ x, U x → (P x ↔ Q x)) :
    uniformOf U P = uniformOf V Q := by
  unfold uniformOf
  have h : U = V := funext fun x => propext (ok x)
  subst V
  dsimp only
  rw [filter_congr (s := univ.filter U) (p:=P) (q:=Q) (fun x hx => ev x (mem_filter.mp hx).2)]

theorem cycle_score (d n : ℕ) : modelEvent .cyclicPermutations d n (boundSecond (rootEdge d)) =
    modelMass d 1 (n+2) (fun A => secondHigh A d) := by
  unfold modelEvent permutationEvent modelMass
  refine uniform_compat (T:=Trial (n+2) d 1) _ (admissible (d:=d) (j:=1)) _
    (fun g => secondHigh (Audit.A4292s34.adjacency (d:=d) (j:=1) g) d) ?_ ?_
  · intro g
    simp [admissible,cyclic_match]
  · intro g _
    exact same_high _ _ (paired_adjacency (d:=d) g)

theorem match_adjacency {n d : ℕ} (g : Fin d → Equiv.Perm (Fin n))
    (h : ∀ i, Function.Involutive (g i)) :
    adjacency (matchingGraph g h) = Matrix.of (fun x y => ∑ i, if g i x = y then 1 else 0) := by
  ext u v
  let H := matchingGraph g h
  have goal : adjacency H u v = ((↑((univ.filter fun e =>
      H.source e = u ∧ H.target e = v).card)) : ℝ) := by
    unfold adjacency
    congr 2
    ext e
    simp only [outgoing,mem_filter,mem_univ,true_and]
  rw [Matrix.of_apply,goal,← sum_boole,Fintype.sum_prod_type]
  simp [H,PairedGraph.target,matchingGraph,ite_and]

theorem matchings_score (d n : ℕ) : modelEvent .matchings d n (boundSecond (rootEdge d)) =
    modelMass d 2 (n+2) (fun A => secondHigh A d) := by
  unfold modelEvent matchingEvent modelMass
  refine uniform_compat (T:=Trial (n+2) d 2) _ (admissible (d:=d) (j:=2)) _
    (fun g => secondHigh (Audit.A4292s34.adjacency (d:=d) (j:=2) g) d) ?_ ?_
  · intro g
    simp [admissible,Finset.card_eq_zero,Finset.filter_eq_empty_iff,forall_and]
  · intro g hg
    have mat (h : ∀ i, Function.Involutive (g i)) : adjacency (matchingGraph g h) =
        Audit.A4292s34.adjacency (d:=d) (j:=2) g := by
      rw [match_adjacency]
      ext u v
      simp only [Audit.A4292s34.adjacency,Matrix.of_apply,
        show ¬(2 : Fin 4).val < 2 by decide,false_and,ite_false,add_zero]
    constructor
    · rintro ⟨h,x⟩
      exact (same_high _ _ (mat h)).mp x
    · exact fun x => ⟨hg.1,(same_high _ _ (mat hg.1)).mpr x⟩

theorem nearMatchings_score (d n : ℕ) : modelEvent .nearMatchings d n (boundSecond (rootEdge d)) =
    modelMass d 3 (n+2) (fun A => secondHigh A d) := by
  unfold modelEvent matchingEvent modelMass
  refine uniform_compat (T:=Trial (n+2) d 3) _ (admissible (d:=d) (j:=3)) _
    (fun g => secondHigh (Audit.A4292s34.adjacency (d:=d) (j:=3) g) d) ?_ ?_
  · intro g
    simp [admissible,Finset.card_eq_one_iff_existsUnique,forall_and]
  · intro g hg
    have mat (h : ∀ i, Function.Involutive (g i)) : adjacency (matchingGraph g h) =
        Audit.A4292s34.adjacency (d:=d) (j:=3) g := by
      rw [match_adjacency]
      ext u v
      simp only [Audit.A4292s34.adjacency,Matrix.of_apply,
        show ¬(3 : Fin 4).val < 2 by decide,false_and,ite_false,add_zero]
    constructor
    · rintro ⟨h,x⟩
      exact (same_high _ _ (mat h)).mp x
    · exact fun x => ⟨hg.1,(same_high _ _ (mat hg.1)).mpr x⟩

theorem shift_model (m : Model) (d : ℕ) (j : Fin 4) (s : ℕ) (b : ℝ)
    (domain : ∀ n, modelDomain m n ↔ sizeOK j (n+2))
    (prob : ∀ n, modelEvent m d n (boundSecond (rootEdge d)) =
      modelMass d j (n+2) (fun A => secondHigh A d)) :
    lowerSpectralAsymptotic m d (s:ℤ) b ↔ lowerTail d j s b := by
  have change_pow (x : ℝ) : x^((s:ℤ)+1) = x^(s+1) := by
    rw [← zpow_natCast x (s+1)]
    push_cast
    rfl
  constructor
  · rintro ⟨C,hC,N,h⟩
    refine ⟨C,hC.le,eventually_atTop.2 ⟨N,?_⟩⟩
    intro n hn ok
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' ok.1
    have g := h k hn ((domain k).mpr ok)
    rw [prob,change_pow,zpow_natCast] at g
    push_cast
    exact g
  · rintro ⟨C,hC,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    refine ⟨C+1,by linarith,N,?_⟩
    intro n hn ok
    have g := hN (n+2) hn ((domain n).mp ok)
    push_cast at g
    rw [prob,change_pow,zpow_natCast]
    exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (show C ≤ C+1 by linarith) (by positivity)) _) g

theorem cycle_shift (d s : ℕ) :
    lowerSpectralAsymptotic .cyclicPermutations d (s:ℤ) (1/2) ↔ lowerTail d 1 s (1/2) :=
  shift_model _ _ _ _ _ (fun n => by simp [modelDomain,sizeOK]) (cycle_score d)

theorem match_shift (d : ℕ) : lowerSpectralAsymptotic .matchings d ⌊matchingExponent d⌋ (1/2) ↔
    lowerTail d 2 ⌊Real.sqrt ((d:ℝ)-1)⌋₊ (1/2) := by
  unfold matchingExponent
  rw [← Int.natCast_floor_eq_floor (Real.sqrt_nonneg _)]
  exact shift_model _ _ _ _ _ (fun n => by simp [modelDomain,sizeOK]) (matchings_score d)

theorem near_shift (d : ℕ) : lowerSpectralAsymptotic .nearMatchings d ⌊permutationExponent d⌋ 1 ↔
    lowerTail d 3 ⌊(Real.sqrt ((d:ℝ)-1)+1)/2⌋₊ 1 := by
  unfold permutationExponent
  rw [← Int.natCast_floor_eq_floor (by positivity)]
  exact shift_model _ _ _ _ _ (fun n => by simp [modelDomain,sizeOK]) (nearMatchings_score d)

theorem cycle_shift_even (s : ℕ) : lowerSpectralAsymptotic .cyclicPermutations (2*s)
    (if s=2 then 2 else ⌊matchingExponent (2*s)⌋) (1/2) ↔ lowerTail (2*s) 1
    (if 2*s=4 then 2 else ⌊Real.sqrt (((2*s:ℕ):ℝ)-1)⌋₊) (1/2) := by
  simp only [show 2*s=4 ↔ s=2 by omega]
  unfold matchingExponent
  rw [← Int.natCast_floor_eq_floor (Real.sqrt_nonneg _)]
  split
  · exact cycle_shift _ 2
  · exact cycle_shift _ _

theorem solution : Audit.A4292.claim_34 ↔ Audit.A4292s34.claim_1 := by
  constructor
  · rintro ⟨hc,hm,hn⟩ d hd
    refine ⟨?_,(match_shift d).mp (hm d hd),(near_shift d).mp (hn d hd)⟩
    intro he
    obtain ⟨s,hs⟩ := he
    rw [←two_mul] at hs
    subst d
    exact (cycle_shift_even s).mp (hc _ (by omega))
  · intro h
    exact ⟨fun s hs => (cycle_shift_even s).mpr ((h _ (by omega)).1 (even_two_mul s)),
      fun d hd => (match_shift d).mpr (h d hd).2.1,
      fun d hd => (near_shift d).mpr (h d hd).2.2⟩

end Sub.S4387
