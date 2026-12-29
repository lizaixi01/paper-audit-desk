import Audit.A2678
import Audit.A2678s11
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10795

open Audit.A2678 Audit.A2678s11 Polynomial Finset
open scoped Classical
private noncomputable def evP (p : Polynomial ℝ) : CR :=
  fun z => p.eval₂ Complex.ofRealHom z
private noncomputable def buildP {n : ℕ} (c : ℝ) (a : Fin n → ℝ) : Polynomial ℝ :=
  C c * ∏ i, (X - C (a i))

private theorem evReal (p : Polynomial ℝ) (x : ℝ) :
    evP p (x : ℂ) = ((p.eval x : ℝ) : ℂ) :=
  Polynomial.eval₂_at_apply Complex.ofRealHom x

private theorem evInj : Function.Injective evP := by
  intro p q h
  apply Polynomial.funext
  intro r
  apply Complex.ofReal_injective
  rw [← evReal,← evReal,h]

private theorem evBuild {n : ℕ} (c : ℝ) (a : Fin n → ℝ) (z : ℂ) :
    evP (buildP c a) z = (c : ℂ) * ∏ i, (z - a i) := by
  let e := Polynomial.eval₂RingHom Complex.ofRealHom z
  change e (C c * ∏ i, (X - C (a i))) = _
  rw [map_mul,map_prod]
  simp only [map_sub]
  change Polynomial.eval₂ _ _ _ * ∏ i, (Polynomial.eval₂ _ _ X -
    Polynomial.eval₂ _ _ (C (a i))) = _
  simp only [eval₂_C,eval₂_X]
  rfl

private theorem evSum {I : Type} [Fintype I] (g : I → Polynomial ℝ) (z : ℂ) :
    evP (∑ i, g i) z = ∑ i, evP (g i) z :=
  Polynomial.eval₂_finsetSum Complex.ofRealHom _ g z

private theorem rootCompat (p q : Polynomial ℝ) : rootLe (evP p) (evP q) ↔ MaxRootLE p q := by
  have aux (f : Polynomial ℝ) (x : ℝ) : maxroot (evP f) x ↔ IsLargestRoot f x := by
    simp only [maxroot,IsLargestRoot,Polynomial.IsRoot,evReal,Complex.ofReal_eq_zero]
  simp only [rootLe,MaxRootLE,aux]

private theorem ofFact {n : ℕ} {g : CR} {a : Fin n → ℝ} (hg : factored g a) :
    ∃ p : Polynomial ℝ, RealRootedDegreePositive n p ∧ evP p = g := by
  obtain ⟨_,c,hc,he⟩ := hg
  refine ⟨buildP c a, ⟨c,a,hc,rfl⟩,?_⟩
  exact funext fun z => (evBuild c a z).trans (he z).symm

private theorem toFact {n : ℕ} {p : Polynomial ℝ} (hp : RealRootedDegreePositive n p) :
    ∃ a : Fin n → ℝ, factored (evP p) a := by
  obtain ⟨c,r,hc,rfl⟩ := hp
  refine ⟨r ∘ Tuple.sort r,Tuple.monotone_sort r,c,hc,fun z => ?_⟩
  exact (evBuild c r z).trans (congrArg ((c:ℂ) * ·)
    (Equiv.prod_comp (Tuple.sort r) (fun i => z-(r i:ℂ))).symm)

private theorem wordP {n : ℕ} (a : Fin n → ℝ) :
    ∏ i, (X - C (a i)) = ((List.ofFn a : Multiset ℝ).map (fun x => X-C x)).prod := by
  rw [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
  rfl

private theorem topP {n : ℕ} (c : ℝ) (a : Fin n → ℝ) : (buildP c a).coeff n = c := by
  have h := (Polynomial.monic_prod_X_sub_C a univ).coeff_natDegree
  have hd : (∏ i, (X-C (a i))).natDegree = n := by
    rw [wordP,Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
    simp
  rw [hd] at h
  rw [buildP,coeff_C_mul,h,mul_one]

private theorem uniqueP {n : ℕ} {c d : ℝ} {a b : Fin n → ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (ha : Monotone a) (hb : Monotone b) (he : buildP c a = buildP d b) : a = b := by
  have t := congrArg Polynomial.roots he
  rw [buildP,buildP,roots_C_mul _ hc,roots_C_mul _ hd,wordP,wordP,
    roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at t
  exact List.ofFn_injective (List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr ha)
    (List.sortedLE_ofFn_iff.mpr hb) (Multiset.coe_eq_coe.mp t))

private theorem fromCommon {n : ℕ} {ι : Type} {P : ι → Polynomial ℝ} [Nonempty ι]
    (h : common n (fun i => evP (P i))) : CommonInterlaces n P := by
  obtain ⟨b,_,hb⟩ := h
  refine ⟨inferInstance,buildP 1 b,fun i => ?_⟩
  obtain ⟨a,⟨_,c,hc,e⟩,bound⟩ := hb i
  refine ⟨1,c,b,a,one_ne_zero,hc.ne',rfl,?_,bound⟩
  apply evInj
  exact funext fun z => (e z).trans (evBuild c a z).symm

private theorem monoSplit {n : ℕ} {a : Fin n → ℝ} {b : Fin (n+1) → ℝ}
    (h : ∀ i, b i.castSucc ≤ a i ∧ a i ≤ b i.succ) :
    Monotone a ∧ Monotone b := by
  refine ⟨?_,Fin.monotone_iff_le_succ.mpr (fun i => (h i).1.trans (h i).2)⟩
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ k =>
    apply Fin.monotone_iff_le_succ.mpr
    exact fun i => (h i.castSucc).2.trans (h i.succ).1

private theorem toCommon {n : ℕ} {ι : Type} {P : ι → Polynomial ℝ}
    (hp : ∀ i, 0 ≤ (P i).coeff (n+1))
    (h : CommonInterlaces n P) : common n (fun i => evP (P i)) := by
  obtain ⟨⟨j⟩,g,hg⟩ := h
  obtain ⟨c,_,a,b,hc,_,e,_,ij⟩ := hg j
  have ma := (monoSplit ij).1
  refine ⟨a,ma,fun i => ?_⟩
  obtain ⟨d,k,r,s,hd,hk,gd,eq,ir⟩ := hg i
  have t := uniqueP hc hd ma (monoSplit ir).1 (e.symm.trans gd)
  subst r
  refine ⟨s,⟨(monoSplit ir).2,k,?_,?_⟩,ir⟩
  · have hi := hp i
    change P i = buildP k s at eq
    rw [eq,topP k s] at hi
    exact lt_of_le_of_ne hi (Ne.symm hk)
  · dsimp only
    rw [eq]
    exact evBuild k s

private abbrev Routes {m : ℕ} (S : Fin m → Type) := (i : Fin m) → S i

private noncomputable def clusterP {m : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)]
    (P : Routes S → Polynomial ℝ) (s : Routes S) (i : Fin m) (t : S i) : Polynomial ℝ :=
  ∑ a, if (∀ j : Fin m, j < i → a j = s j) ∧ a i = t then P a else 0

private theorem patchP {m : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)]
    (P : Routes S → Polynomial ℝ) (s : Routes S) (k : ℕ) (hk : k < m)
    (u : (j : Fin k) → S (Fin.castLE (Nat.le_of_lt hk) j))
    (hs : ∀ j, s (Fin.castLE (Nat.le_of_lt hk) j) = u j)
    (t : S ⟨k,hk⟩) : SumAfterPrefix S P k hk u t = clusterP P s ⟨k,hk⟩ t := by
  dsimp only [SumAfterPrefix,clusterP]
  refine Finset.sum_congr ?_ ?_
  · ext; simp
  intro a _
  have test : (∀ j : Fin k, a (Fin.castLE (Nat.le_of_lt hk) j) = u j) ↔
      ∀ j : Fin m, j < ⟨k,hk⟩ → a j = s j := by
    constructor
    · intro h j hj
      exact (h ⟨j.val,hj⟩).trans (hs ⟨j.val,hj⟩).symm
    · intro h j
      exact (h _ (show Fin.castLE (Nat.le_of_lt hk) j < ⟨k,hk⟩ from j.isLt)).trans (hs j)
  simp only [test]

private theorem evCluster {m : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)]
    (P : Routes S → Polynomial ℝ) (s : Routes S) (i : Fin m) (t : S i) (z : ℂ) :
    evP (clusterP P s i t) z =
      ∑ a : Routes S, if (∀ j : Fin m, j < i → a j = s j) ∧ a i = t then evP (P a) z else 0 := by
  unfold clusterP
  rw [evSum]
  apply sum_congr rfl
  intro a _
  split <;> simp [evP]

private theorem clusterNonneg {n m : ℕ} {S : Fin m → Type} [∀ i, Fintype (S i)]
    {P : Routes S → Polynomial ℝ} (hp : ∀ s, RealRootedDegreePositive (n+1) (P s))
    (s : Routes S) (i : Fin m) (t : S i) : 0 ≤ (clusterP P s i t).coeff (n+1) := by
  unfold clusterP
  rw [Polynomial.finsetSum_coeff]
  apply sum_nonneg
  intro a _
  split
  · obtain ⟨c,r,hc,e⟩ := hp a
    change P a = buildP c r at e
    rw [e,topP]
    exact hc.le
  · simp

private theorem toPolys (h : Audit.A2678.claim_11) : Audit.A2678s11.claim_1 := by
  intro m S inst P hf
  obtain ⟨n, hP, hC⟩ := hf
  have inhabited (k : ℕ) (hk : k < m) : Nonempty (S ⟨k,hk⟩) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      exact (hC k hk fun j => Classical.choice (ih j.val j.isLt (j.isLt.trans hk))).1
  let l (i) := Fintype.card (S i)
  have hl (i) : 0 < l i := Fintype.card_pos_iff.mpr (inhabited i i.isLt)
  let e : ∀ i, Fin (l i) ≃ S i := fun i => (Fintype.equivFin _).symm
  let E : ChoiceAt l ≃ Routes S := Equiv.piCongrRight e
  let f : ChoiceAt l → CR := fun s => evP (P (E s))
  have fam : family n l f := by
    refine ⟨fun s => toFact (hP (E s)),fun s i => ?_⟩
    have part : CommonInterlaces n (clusterP P (E s) i) := by
      have v := hC i i.isLt (fun j => E s (Fin.castLE (Nat.le_of_lt i.isLt) j))
      simp only [patchP P (E s) i.val i.isLt _ (fun _ => rfl)] at v
      exact v
    have base := toCommon (clusterNonneg hP (E s) i) part
    obtain ⟨r,mr,hr⟩ := base
    refine ⟨r,mr,fun j => ?_⟩
    have eq : (fun z => ∑ a : ChoiceAt l, if (∀ k : Fin m, k < i → a k = s k) ∧
        a i = j then f a z else 0) = evP (clusterP P (E s) i (e i j)) := by
      funext z
      rw [evCluster,← Equiv.sum_comp E]
      refine sum_congr rfl fun a _ => ?_
      have test : ((∀ k : Fin m, k < i → E a k = E s k) ∧ E a i = e i j) ↔
          ((∀ k : Fin m, k < i → a k = s k) ∧ a i = j) := by
        constructor
        · rintro ⟨ha,hj⟩
          exact ⟨fun k hk => (e k).injective (ha k hk),(e i).injective hj⟩
        · rintro ⟨ha,hj⟩
          exact ⟨fun k hk => congrArg (e k) (ha k hk),congrArg (e i) hj⟩
      simp only [test,f]
    dsimp only
    rw [eq]
    exact hr (e i j)
  obtain ⟨s,hs⟩ := h n m l f hl fam
  refine ⟨E s,(rootCompat _ _).mp ?_⟩
  have eq : (fun z => ∑ t, f t z) = evP (∑ t, P t) := by
    funext z
    rw [evSum,← Equiv.sum_comp E]
  rw [← eq]
  exact hs

private theorem fromPolys (h : Audit.A2678s11.claim_1) : Audit.A2678.claim_11 := by
  intro n m l f hl hf
  let S : Fin m → Type := fun i => Fin (l i)
  have hpoly (s : ChoiceAt l) :
      ∃ p : Polynomial ℝ, RealRootedDegreePositive (n+1) p ∧ evP p = f s := by
    obtain ⟨a,ha⟩ := hf.1 s
    exact ofFact ha
  choose P hp he using hpoly
  have part (k : ℕ) (hk : k < m) (u : (j : Fin k) → S (Fin.castLE (Nat.le_of_lt hk) j)) :
      CommonInterlaces n (fun t => SumAfterPrefix S P k hk u t) := by
    let i : Fin m := ⟨k,hk⟩
    let s : ChoiceAt l := fun j =>
      if hj : j.val < k then u ⟨j.val,hj⟩ else ⟨0,hl j⟩
    have hs (j : Fin k) : s (Fin.castLE (Nat.le_of_lt hk) j) = u j := by
      dsimp only [s]
      rw [dite_eq_left (show (Fin.castLE (Nat.le_of_lt hk) j).val < k from j.isLt)]
      rfl
    have ne : Nonempty (S i) := ⟨⟨0,hl i⟩⟩
    apply fromCommon
    have eq : (fun t => evP (SumAfterPrefix S P k hk u t)) =
        (fun t : Fin (l i) => fun z => ∑ a : ChoiceAt l,
          if (∀ j : Fin m, j < i → a j = s j) ∧ a i = t then f a z else 0) := by
      funext t z
      rw [patchP (S:=S) P s k hk u hs,evCluster]
      apply sum_congr rfl
      intro a _
      simp only [he,i]
    rw [eq]
    exact hf.2 s i
  obtain ⟨s,hs⟩ := h m S P ⟨n,hp,part⟩
  have g := (rootCompat _ _).mpr hs
  have eq : evP (∑ t, P t) = (fun z => ∑ t, f t z) := by
    funext z
    rw [evSum]
    simp only [he]
  rw [eq,he] at g
  exact ⟨s,g⟩

theorem solution : Audit.A2678.claim_11 ↔ Audit.A2678s11.claim_1 :=
  ⟨toPolys,fromPolys⟩

end Sub.S10795
