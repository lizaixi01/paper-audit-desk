import Mathlib
import Audit.A2678
import Audit.A2678s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s31

open Audit.A2678 MvPolynomial

private noncomputable def inc {ι : Type} [DecidableEq ι] (z : ι → ℂ) (i : ι) (t : ℂ) :=
  fun j => z j + if j = i then t else 0

private theorem partialEval {ι : Type} [DecidableEq ι] (z : ι → ℂ) (i : ι)
    (p : MvPolynomial ι ℂ) :
    HasDerivAt (fun t => eval (inc z i t) p) (eval z (pderiv i p)) (0:ℂ) := by
  have vz : inc z i 0 = z := by funext j; simp [inc]
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0:ℂ) a
  | add p q hp hq =>
    simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t => eval (inc z i t) (X j)) (eval z (pderiv i (X j))) (0:ℂ) := by
      by_cases eq : j = i
      · subst j
        simpa [inc] using (hasDerivAt_id' (0:ℂ)).const_add (z i)
      · simpa [inc,eq,pderiv_X_of_ne eq] using hasDerivAt_const (0:ℂ) (z j)
    simpa only [pderiv_mul,map_add,map_mul,Pi.mul_def,vz] using hp.mul hj

private noncomputable def atMat {d} {ι : Type} [Fintype ι]
    (M : Mat d) (A : ι → Mat d) (z : ι → ℂ) := M + ∑ i, z i • A i

private theorem shift {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Mat d) (A : ι → Mat d) (z : ι → ℂ) (i : ι) (t : ℂ) :
    atMat M A (inc z i t) = atMat M A z + t • A i := by
  simp [atMat,inc,add_smul,ite_smul,Finset.sum_add_distrib,add_assoc]

private theorem dir {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Mat d} {A : ι → Mat d} {F : Mat d → ℂ} {p : MvPolynomial ι ℂ}
    (eq : ∀ z, F (atMat M A z) = eval z p) (z : ι → ℂ) (i : ι) :
    deriv (fun t : ℂ => F (atMat M A z + t • A i)) 0 = eval z (pderiv i p) := by
  have f : (fun t : ℂ => F (atMat M A z + t • A i)) = fun t => eval (inc z i t) p := by
    funext t
    rw [← shift,eq]
  rw [f]
  exact (partialEval z i p).deriv

private noncomputable def D {ι : Type} (i : ι) (p : MvPolynomial ι ℂ) := p - pderiv i p

private theorem commute {ι : Type} (i j : ι) (p : MvPolynomial ι ℂ) : D i (D j p) = D j (D i p) := by
  unfold D
  rw [map_sub,map_sub,pderiv_comm i j p]
  abel

private theorem pushD {ι : Type} (l : List ι) (i : ι) (p : MvPolynomial ι ℂ) :
    l.foldl (fun q j => D j q) (D i p) = D i (l.foldl (fun q j => D j q) p) := by
  induction l generalizing p with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [commute j i,ih]

private theorem productD {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Mat d} {A : ι → Mat d} {p : MvPolynomial ι ℂ}
    (eq : ∀ z, Matrix.det (atMat M A z) = eval z p) (l : List ι) (z : ι → ℂ) :
    (l.foldr (fun i F => act (A i) F) Matrix.det) (atMat M A z) =
    eval z (l.foldl (fun q i => D i q) p) := by
  induction l generalizing z with
  | nil => exact eq z
  | cons i l ih =>
    rw [List.foldr_cons,List.foldl_cons,pushD]
    exact (congrArg₂ (fun a b : ℂ => a - b) (ih z) (dir ih z i)).trans (map_sub (eval z) _ _).symm

open Audit.A2678s31

private theorem dlSub {ι : Type} (l : List ι) (p q : MvPolynomial ι ℂ) :
    derivList l (p-q) = derivList l p - derivList l q := by
  induction l generalizing p q with
  | nil => rfl
  | cons i l ih =>
    simp only [derivList,List.foldl_cons,map_sub]
    exact ih _ _

private theorem expandD {ι : Type} [DecidableEq ι] (l : List ι) (nodup : l.Nodup)
    (p : MvPolynomial ι ℂ) (z : ι → ℂ) :
    eval z (l.foldl (fun q i => D i q) p) =
      ∑ S ∈ l.toFinset.powerset, (-1 : ℂ)^S.card *
        eval z (derivList (l.filterMap (fun i => if i ∈ S then some i else none)) p) := by
  induction l generalizing p with
  | nil => simp [derivList]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nodup
    have hi' : i ∉ l.toFinset := by simpa only [List.mem_toFinset] using hi
    rw [List.foldl_cons,ih hl,List.toFinset_cons,Finset.sum_powerset_insert hi',← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro S hS
    have hn : i ∉ S := fun h => hi' (Finset.mem_powerset.mp hS h)
    have eq : l.filterMap (fun j => if j ∈ insert i S then some j else none) =
        l.filterMap (fun j => if j ∈ S then some j else none) := by
      apply List.filterMap_congr
      intro j hj
      have ne : j ≠ i := by rintro rfl;exact hi hj
      simp [ne]
    rw [Finset.card_insert_of_notMem hn,pow_succ]
    simp only [List.filterMap_cons,hn,Finset.mem_insert_self,↓reduceIte,eq]
    rw [show D i p = p - pderiv i p from rfl,dlSub,map_sub]
    have cons (a : List ι) : derivList (i :: a) p = derivList a (pderiv i p) := rfl
    rw [cons]
    ring

private theorem charEq {m d} (A : Fin m → Mat d) (x : ℂ) : mixed A x = mixedCharVal A x := by
  have eq (z) : Matrix.det (atMat (x • (1 : Mat d)) A z) = eval z (detLinX A x) := by
    unfold detLinX
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    by_cases h : i = j <;>
      simp [atMat,Matrix.sum_apply,Matrix.one_apply,h,RingHom.mapMatrix_apply,map_sum]
  have e := productD eq (List.finRange m) (fun _ => 0)
  rw [expandD _ (List.nodup_finRange m),List.toFinset_finRange,Finset.powerset_univ] at e
  unfold mixed mixedCharVal
  simpa only [atMat,zero_smul,Finset.sum_const_zero,add_zero] using e

private theorem pushPartial {ι : Type} (l : List ι) (i : ι) (p : MvPolynomial ι ℂ) :
    derivList l (pderiv i p) = pderiv i (derivList l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons j l ih =>
    simp only [derivList,List.foldl_cons] at ih ⊢
    rw [pderiv_comm j i,ih]

private theorem pure {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Mat d) (l : List ι) (z : ι → ℂ) :
    ((l.map A).foldr (fun B (F : Mat d → ℂ) M => deriv (fun t : ℂ => F (M + t • B)) 0)
      Matrix.det) (atMat 0 A z) = eval z (derivList l (detLin A)) := by
  induction l generalizing z with
  | nil =>
    change Matrix.det (atMat 0 A z) = eval z (detLin A)
    unfold detLin
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp [atMat,Matrix.sum_apply,RingHom.mapMatrix_apply,map_sum]
  | cons i l ih =>
    have c : derivList (i :: l) (detLin A) = pderiv i (derivList l (detLin A)) :=
      pushPartial l i _
    rw [c]
    exact dir ih z i

private theorem picked {m k} (S : Finset (Fin m)) :
    (List.finRange m).filterMap (fun i => if i ∈ S then some (Sum.inl i : Fin m ⊕ Fin k) else none) =
    (S.sort (· ≤ ·)).map Sum.inl := by
  have es : (S.sort (· ≤ ·)) = (List.finRange m).filter (fun i => decide (i ∈ S)) := by
    refine S.sortedLT_sort.eq_of_mem_iff ?_ (by simp)
    exact ((List.sortedLT_finRange m).pairwise.sublist List.filter_sublist).sortedLT
  rw [es]
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons i l ih => by_cases h : i ∈ S <;> simp [h,ih]

private theorem mdEq {d m} (A : Fin m → Mat d) (S : Finset (Fin m)) :
    md ((S.sort (· ≤ ·)).map A) = mixedDiscrimFinset A S := by
  let B : Fin m ⊕ Fin (d-S.card) → Mat d := Sum.elim (fun i => if i ∈ S then A i else 0) (fun _ => 1)
  let l := (S.sort (· ≤ ·)).map (Sum.inl : Fin m → Fin m ⊕ Fin (d-S.card)) ++
    (List.finRange (d-S.card)).map Sum.inr
  have idList : l.map B = (S.sort (· ≤ ·)).map A ++ List.replicate (d-S.card) (1 : Mat d) := by
    unfold l
    rw [List.map_append,List.map_map,List.map_map]
    have eq : B ∘ Sum.inr = fun _ => (1 : Mat d) := rfl
    rw [eq,List.map_const',List.length_finRange]
    congr 1
    apply List.map_congr_left
    intro a ha
    have h := (Finset.mem_sort (· ≤ ·)).mp ha
    simp [B,h]
  have y := pure B l (fun _ => 0)
  rw [idList] at y
  simp only [atMat,zero_smul,Finset.sum_const_zero,add_zero] at y
  unfold md mixedDiscrimFinset
  simp only [List.length_map,Finset.length_sort,picked]
  exact congrArg (· / ((d - S.card).factorial : ℂ)) y

theorem solution : Audit.A2678.claim_31 ↔ Audit.A2678s31.claim_1 := by
  constructor
  · intro h d m A x
    simpa only [charEq,mdEq] using h d m A x
  · intro h d m A x
    simpa only [charEq,mdEq] using h d m A x

end Sub.S2678s31
