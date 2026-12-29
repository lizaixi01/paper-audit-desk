import Audit.A9837
import Audit.A9837s3
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10851

open Audit.A9837 Real Filter Set
open scoped Topology
variable {m n p r : ℕ}

private theorem rowShort (L : Fin m → Fin n → ℝ) (h : m ≤ n) :
    printedRows L (firstCols m n) = printedRows L (Fin.castLE h) := by
  have aux (q : ℕ) (e : q = m) (u : q ≤ n) :
      printedRows L (Fin.castLE u) = printedRows L (Fin.castLE h) := by
    subst q
    rfl
  exact aux _ (min_eq_left h) (min_le_right m n)

private theorem rowFull (L : Fin m → Fin n → ℝ) (h : n ≤ m) :
    printedRows L (firstCols m n) = multiRows L := by
  have aux (q : ℕ) (e : q = n) (u : q ≤ n) :
      printedRows L (Fin.castLE u) = multiRows L := by
    subst q
    rfl
  exact aux _ (min_eq_right h) (min_le_right m n)

private theorem colsAsWritten (L : Fin m → Fin n → ℝ) :
    multiRows (transR L) =
      fun t : ℝ => ∏ j, Gamma (1 + (∑ i, L i j) * t) / ∏ i, Gamma (1 + L i j*t) := by
  funext t
  simp only [multiRows,multiR,scaledR,transR,Finset.sum_mul]

private theorem transferShort : Audit.A9837s3.claim_1 ↔
    ∀ (m n p : ℕ), 0 < m → 0 < n → 0 < p →
    ∀ (L : Fin m → Fin n → ℝ) (w y : Fin p → ℝ), positiveGrid L → okWeight w →
      (∀ k, 0 < y k) → m ≤ n →
        multiRows (transR L) (meanR w y) / gMean w y (multiRows (transR L)) ≤
        gMean w y (printedRows L (firstCols m n)) / printedRows L (firstCols m n) (meanR w y) := by
  constructor
  · intro sol m n p a b c L w y h hw hy e
    rw [colsAsWritten,rowShort L e]
    simpa only [meanR,gMean,printedRows,Finset.sum_mul] using sol m n p a b c L w y h hw.1 hw.2 hy e
  · intro sol m n p a b c L w y h hw ws hy e
    have u := sol m n p a b c L w y h ⟨hw,ws⟩ hy e
    rw [colsAsWritten,rowShort L e] at u
    simpa only [meanR,gMean,printedRows,Finset.sum_mul] using u

private def extendGrid (L : Fin m → Fin n → ℝ) (r : ℕ) (x : ℝ) (i : Fin m) :
    Fin (n+r) → ℝ := Fin.addCases (L i) (fun _ => x)

private theorem paddedRows (L : Fin m → Fin n → ℝ) (r : ℕ) :
    multiRows (extendGrid L r 0) = multiRows L := by
  funext t
  refine Finset.prod_congr rfl ?_
  intro i _
  unfold multiR
  rw [Fin.sum_univ_add,Fin.prod_univ_add]
  simp [scaledR,extendGrid]

private theorem paddedColumns (L : Fin m → Fin n → ℝ) (r : ℕ) :
    multiRows (transR (extendGrid L r 0)) = multiRows (transR L) := by
  funext t
  unfold multiRows
  rw [Fin.prod_univ_add]
  simp [multiR,transR,scaledR,extendGrid]


private theorem gammaOfLimit (v : ℝ → ℝ) (hv : 0 ≤ v 0)
    (h : Tendsto v (𝓝[>] 0) (𝓝 (v 0))) :
    0 < Gamma (1 + v 0) ∧ Tendsto (fun x => Gamma (1 + v x)) (𝓝[>] 0)
      (𝓝 (Gamma (1 + v 0))) := by
  have p : 0 < 1 + v 0 := add_pos_of_pos_of_nonneg one_pos hv
  refine ⟨Gamma_pos_of_pos p,?_⟩
  have d := Real.differentiableAt_Gamma (s := 1+v 0)
    (fun i => ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg i)) p))
  exact d.continuousAt.tendsto.comp (tendsto_const_nhds.add h)

private theorem gridLimit (A : ℝ → Fin m → Fin n → ℝ)
    (q : ∀ i j, 0 ≤ A 0 i j)
    (d : ∀ i j, Tendsto (fun x => A x i j) (𝓝[>] 0) (𝓝 (A 0 i j)))
    (t : ℝ) (ht : 0 < t) :
    0 < multiRows (A 0) t ∧ Tendsto (fun x => multiRows (A x) t) (𝓝[>] 0)
      (𝓝 (multiRows (A 0) t)) := by
  have term (i : Fin m) : 0 < multiR (scaledR (A 0 i) t) ∧
      Tendsto (fun x => multiR (scaledR (A x i) t)) (𝓝[>] 0) (𝓝 (multiR (scaledR (A 0 i) t))) := by
    have nn (j : Fin n) := mul_nonneg (q i j) ht.le
    have ti (j : Fin n) : Tendsto (fun x => A x i j*t) (𝓝[>] 0) (𝓝 (A 0 i j*t)) :=
      (d i j).mul tendsto_const_nhds
    have tp (j : Fin n) := gammaOfLimit (fun x => A x i j*t) (nn j) (ti j)
    have tn := gammaOfLimit (fun x => ∑ j, A x i j*t) (Finset.sum_nonneg (fun j _ => nn j))
      (tendsto_finsetSum Finset.univ (fun j _ => ti j))
    have pd := Finset.prod_pos (s := Finset.univ) (fun j _ => (tp j).1)
    exact ⟨div_pos tn.1 pd,tn.2.div
      (tendsto_finsetProd Finset.univ (fun j _ => (tp j).2)) pd.ne'⟩
  exact ⟨Finset.prod_pos (fun i _ => (term i).1),
    tendsto_finsetProd Finset.univ (fun i _ => (term i).2)⟩

private theorem geomLimit (A : ℝ → Fin m → Fin n → ℝ)
    (q : ∀ i j, 0 ≤ A 0 i j)
    (d : ∀ i j, Tendsto (fun x => A x i j) (𝓝[>] 0) (𝓝 (A 0 i j)))
    (w y : Fin p → ℝ) (hy : ∀ k, 0 < y k) :
    0 < gMean w y (multiRows (A 0)) ∧
    Tendsto (fun x => gMean w y (multiRows (A x))) (𝓝[>] 0) (𝓝 (gMean w y (multiRows (A 0)))) := by
  have a (k : Fin p) := gridLimit A q d (y k) (hy k)
  exact ⟨Finset.prod_pos (fun k _ => Real.rpow_pos_of_pos (a k).1 (w k)),
    tendsto_finsetProd Finset.univ (fun k _ => (a k).2.rpow_const (.inl (a k).1.ne'))⟩


private theorem longerViaSquare (s : Audit.A9837s3.claim_1)
    (a : 0 < n+r) (c : 0 < p) (L : Fin (n+r) → Fin n → ℝ)
    (w y : Fin p → ℝ) (hL : positiveGrid L) (hw : okWeight w) (hy : ∀ k, 0 < y k) :
    multiRows (transR L) (meanR w y) / gMean w y (multiRows (transR L)) ≤
      gMean w y (multiRows L) / multiRows L (meanR w y) := by
  let A := extendGrid L r
  have gen (i : Fin (n+r)) (j : Fin (n+r)) :
      (∀ x, 0 < x → 0 < A x i j) ∧ 0 ≤ A 0 i j ∧
      Tendsto (fun x => A x i j) (𝓝[>] 0) (𝓝 (A 0 i j)) := by
    induction j using Fin.addCases with
    | left j =>
      simp only [A,extendGrid,Fin.addCases_left]
      exact ⟨fun _ _ => hL i j,(hL i j).le,tendsto_const_nhds⟩
    | right j =>
      simp only [A,extendGrid,Fin.addCases_right]
      exact ⟨fun _ h => h,le_rfl,tendsto_nhdsWithin_of_tendsto_nhds tendsto_id⟩
  have pos (i j : Fin (n+r)) := (gen i j).2.1
  have conv (i j : Fin (n+r)) := (gen i j).2.2
  let B := fun x => transR (A x)
  have posB (i j : Fin (n+r)) : 0 ≤ B 0 i j := pos j i
  have convB (i j : Fin (n+r)) : Tendsto (fun x => B x i j) (𝓝[>] 0)
      (𝓝 (B 0 i j)) := conv j i
  haveI : NeZero p := ⟨c.ne'⟩
  have z : 0 < meanR w y :=
    Finset.sum_pos (fun i _ => mul_pos (hw.1 i).1 (hy i)) Finset.univ_nonempty
  have rz := gridLimit A pos conv _ z
  have rg := geomLimit A pos conv w y hy
  have cz := gridLimit B posB convB _ z
  have cg := geomLimit B posB convB w y hy
  have u := cz.2.div cg.2 cg.1.ne'
  have v := rg.2.div rz.2 rz.1.ne'
  have ineq : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      multiRows (B x) (meanR w y) / gMean w y (multiRows (B x)) ≤
      gMean w y (multiRows (A x)) / multiRows (A x) (meanR w y) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have e := transferShort.mp s _ _ _ a a c (A x) w y (fun i j => (gen i j).1 x hx)
      hw hy le_rfl
    rw [rowFull _ le_rfl] at e
    exact e
  have res := le_of_tendsto_of_tendsto u v ineq
  simpa only [B,A,paddedColumns,paddedRows] using res

theorem solution : Audit.A9837.claim_3 ↔ Audit.A9837s3.claim_1 := by
  constructor
  · intro t
    apply transferShort.mpr
    intro m n p a b c L w y g e v _
    haveI : NeZero m := ⟨a.ne'⟩
    haveI : NeZero n := ⟨b.ne'⟩
    haveI : NeZero p := ⟨c.ne'⟩
    exact (t m n p L g w y e v).2
  · intro s m n p _ _ _ L g w y hw hy
    refine ⟨⟨?_,fun u => ⟨Fin.castLE u,fun _ => rfl⟩⟩,?_⟩
    · rintro ⟨ι,q⟩
      by_contra! u
      let j : Fin m := ⟨n,u⟩
      exact (ι j).isLt.ne (q j)
    · rcases le_total m n with l|l
      · exact transferShort.mp s m n p (NeZero.pos m) (NeZero.pos n) (NeZero.pos p)
          L w y g hw hy l
      · rw [rowFull L l]
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
        exact longerViaSquare s (NeZero.pos _) (NeZero.pos _) L w y g hw hy

end Sub.S10851
