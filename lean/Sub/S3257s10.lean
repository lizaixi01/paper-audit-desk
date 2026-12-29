import Mathlib
import Audit.A3257
import Audit.A3257s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3257s10

open Audit.A3257 Audit.A3257s10 Finset

theorem qTransfer {ι : Type} (s : Finset ι) (u v : ι → ℤ) (b : Prop) [Decidable b] :
    ((∑ i ∈ s, (-1 : QT) ^ u i * qVal ^ v i) = if b then 1 else 0) ↔
    ∀ x : ℚ, x ≠ 0 → (∑ i ∈ s, (-1 : ℚ) ^ u i * x ^ v i) = if b then 1 else 0 := by
  let n := s.sup (fun i => (-v i).toNat)
  let p : Polynomial ℚ := ∑ i ∈ s,
    Polynomial.C ((-1 : ℚ) ^ u i) * Polynomial.X ^ (v i + (n : ℤ)).toNat
  let r : Polynomial ℚ := if b then Polynomial.X ^ n else 0
  have spec {K : Type} [Field K] [Algebra ℚ K] (z : K) (hz : z ≠ 0) :
      Polynomial.aeval z p = Polynomial.aeval z r ↔
      (∑ i ∈ s, (-1 : K) ^ u i * z ^ v i) = if b then 1 else 0 := by
    have left : Polynomial.aeval z p = (∑ i ∈ s, (-1 : K) ^ u i * z ^ v i) * z ^ n := by
      unfold p
      rw [map_sum, sum_mul]
      apply sum_congr rfl
      intro i hi
      have a : (-v i).toNat ≤ n := le_sup (f := fun j => (-v j).toNat) hi
      have w : 0 ≤ v i + (n : ℤ) := by omega
      rw [map_mul, Polynomial.aeval_C, map_zpow₀, map_neg, map_one, map_pow,
        Polynomial.aeval_X, ← zpow_natCast, Int.toNat_of_nonneg w, zpow_add₀ hz,
        zpow_natCast, mul_assoc]
    have right : Polynomial.aeval z r = (if b then (1 : K) else 0) * z ^ n := by
      by_cases h : b <;> simp [r,h]
    rw [left,right,mul_left_inj' (pow_ne_zero n hz)]
  have qt : Transcendental ℚ qVal :=
    (transcendental_algebraMap_iff
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QT)).mpr
      (MvPolynomial.transcendental_X ℚ 0)
  have nz : qVal ≠ 0 := qt.ne_zero
  rw [← spec qVal nz, (transcendental_iff_injective.mp qt).eq_iff]
  constructor
  · intro e x hx
    exact (spec x hx).mp (congrArg (Polynomial.aeval x) e)
  · intro h
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0 : ℚ)).infinite_compl.mono
    intro x hx
    change Polynomial.eval x p = Polynomial.eval x r
    simpa [Polynomial.aeval_def] using (spec x hx).mpr (h x hx)

theorem memComp (l : List ℕ) (n : ℕ) :
    l ∈ compositions n ↔ l.sum = n ∧ ∀ x ∈ l, 0 < x := by
  simp only [compositions,List.mem_toFinset]
  induction l generalizing n with
  | nil =>
    cases n <;> simp [compositionsList]
  | cons a l ih =>
    cases n with
    | zero =>
      simp [compositionsList]
      omega
    | succ n =>
      simp only [compositionsList,List.mem_flatMap,List.mem_range,List.mem_map,
        List.cons.injEq,List.sum_cons]
      constructor
      · rintro ⟨j,hj,l',hm,hj',he⟩
        subst a
        subst l'
        obtain ⟨eq,hp⟩ := (ih _).mp hm
        exact ⟨by omega, by simpa using hp⟩
      · rintro ⟨hs,hp⟩
        have ha := hp a List.mem_cons_self
        refine ⟨a - 1, by omega, l, (ih _).mpr ⟨by omega, ?_⟩, by omega, rfl⟩
        exact fun x hx => hp x (List.mem_cons_of_mem _ hx)

theorem allmem (l : List ℕ) (a b : ℕ) (ha : l.length ≤ a) (hb : l.sum ≤ b) :
    l ∈ allLists a b := by
  induction l generalizing a with
  | nil => cases a <;> simp [allLists]
  | cons x t ih =>
    simp only [List.length_cons] at ha
    simp only [List.sum_cons] at hb
    cases a with
    | zero => omega
    | succ a =>
      rw [allLists]
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_range.mpr (by omega),mem_image.mpr ⟨t, ih a (by omega) (by omega), rfl⟩⟩)

theorem sameComps (n : ℕ) : compositionsOf n = compositions n := by
  ext l
  rw [compositionsOf,mem_filter,memComp]
  exact and_iff_right_of_imp fun h => allmem l _ _
    ((l.length_le_sum_of_one_le h.2).trans_eq h.1) h.1.le

open scoped Classical

theorem descent (l : List ℕ) (s x : ℕ) :
    x ∈ desAux s l ↔ ∃ k, 1 ≤ k ∧ k < l.length ∧ s + (l.take k).sum = x := by
  induction l generalizing s with
  | nil => simp [desAux]
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [desAux, List.not_mem_nil, List.length_cons, List.length_nil]
      constructor
      · exact False.elim
      · rintro ⟨k,hk,hk',_⟩
        omega
    | cons b t =>
      rw [desAux,List.mem_cons,ih]
      simp only [List.length_cons]
      constructor
      · rintro (eq | ⟨k,hk,hlt,he⟩)
        · exact ⟨1,by omega,by omega,by simpa using eq.symm⟩
        · exact ⟨k+1,by omega,by omega,by simpa [Nat.add_assoc] using he⟩
      · rintro ⟨k,hk,hlt,he⟩
        cases k with
        | zero => omega
        | succ k =>
          by_cases h : k = 0
          · subst k
            left
            simpa using he.symm
          · right
            exact ⟨k,by omega,by omega,by simpa [Nat.add_assoc] using he⟩

theorem asList (x : ℕ) (l : List ℕ) : x ∈ desList l ↔ x ∈ des l := by
  simp only [desList, descent, zero_add, des, mem_image,mem_Ico, and_assoc]

theorem refinement (a b : List ℕ) (h : a.sum = b.sum) :
    leComp a b = true ↔ compLe a b := by
  simp only [leComp, List.all_eq_true, List.contains_iff_mem, asList, compLe, h,
    true_and, Finset.subset_iff]

theorem sameInterval (g a : List ℕ) (h : g.sum = a.sum) :
    (compositionsOf a.sum).filter (fun b => leComp g b ∧ leComp b a) =
    (compositions a.sum).filter (fun b => compLe g b ∧ compLe b a) := by
  classical
  rw [sameComps]
  ext b
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro hb
  have hs := ((memComp b _).mp hb).1
  rw [refinement g b (h.trans hs.symm),refinement b a hs]

theorem zerosInPrefix (v : List ℕ) (b : ℕ) (hb : b ≤ v.length) :
    (v.take b).count 0 = ∑ i ∈ range b, if v.getD i 0 = 0 then 1 else 0 := by
  induction b generalizing v with
  | zero => simp
  | succ b ih =>
    cases v with
    | nil => simp at hb
    | cons a t =>
      rw [List.take_succ_cons,List.count_cons,sum_range_succ',ih t (by simpa using hb)]
      simp only [List.getD_cons_succ,List.getD_cons_zero,beq_iff_eq]

theorem countSlice (v : List ℕ) {n : ℕ} (hv : v.length = n)
    (a b : ℕ) (hb : a + b ≤ n) :
    ((v.drop a).take b).count 0 =
      ((univ : Finset (Fin n)).filter (fun i => v.getD i.val 0 = 0 ∧
        a ≤ i.val ∧ i.val < a + b)).card := by
  rw [zerosInPrefix _ b (by rw [List.length_drop,hv];omega), card_filter,
    Fin.sum_univ_eq_sum_range
      (fun i => if v.getD i 0 = 0 ∧ a ≤ i ∧ i < a+b then (1 : ℕ) else 0)]
  have he : (range n).filter (fun i => a ≤ i ∧ i < a+b) = Ico a (a+b) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  have hs : (∑ i ∈ range n, if v.getD i 0 = 0 ∧ a ≤ i ∧ i < a+b then (1 : ℕ) else 0) =
      ∑ i ∈ Ico a (a+b), if v.getD i 0 = 0 then 1 else 0 := by
    rw [← he,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : a ≤ i ∧ i < a+b <;> simp [hi]
  rw [hs,sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem doffSlice (v : List ℕ) {n : ℕ} (hv : v.length = n)
    (l : List ℕ) (a w : ℕ) (h : a + l.sum ≤ n) :
    doffAux w l (v.drop a) =
      ∑ k ∈ range l.length, (w - k) *
        ((univ : Finset (Fin n)).filter (fun i => v.getD i.val 0 = 0 ∧
           a + (l.take k).sum ≤ i.val ∧ i.val < a + (l.take (k+1)).sum)).card := by
  induction l generalizing a w with
  | nil => simp [doffAux]
  | cons x t ih =>
    rw [List.sum_cons] at h
    rw [doffAux,List.drop_drop,ih (a + x) (w-1) (by omega),List.length_cons,sum_range_succ',
      countSlice _ hv a x (by omega), add_comm]
    simp only [List.take_succ_cons,List.take_zero,List.sum_cons,List.sum_nil,Nat.add_zero,
      Nat.sub_zero, Nat.sub_sub,add_comm 1]
    simp only [add_assoc]
    rfl

theorem doffEq (l t : List ℕ) (n : ℕ) (hl : l.sum = n) (ht : t.sum = n) :
    doffDP l t = doff l (DPN n t) := by
  have len (x : List ℕ) : (DPList x).length = x.sum := by
    induction x with
    | nil => rfl
    | cons a v ih => simpa [DPList] using congrArg (a + ·) ih
  have h := doffSlice (DPList t) ((len t).trans ht) l 0 (l.length-1) (by omega)
  simp only [List.drop_zero,Nat.zero_add] at h
  exact h

theorem sameIdentity (g a : List ℕ) (hg : g.sum = a.sum) (hle : leComp g a = true)
    (q : ℚ) :
    ((∑ b ∈ (compositions a.sum).filter (fun b => compLe g b ∧ compLe b a),
      (-1 : ℚ) ^ ((a.length : ℤ) - (b.length : ℤ)) *
      q ^ (((a.length : ℤ) - (b.length : ℤ)) + (doff b (DPN a.sum g) : ℤ) -
        (doff a.reverse (DPN a.sum b.reverse) : ℤ))) = if g = a then 1 else 0) ↔
    ((∑ b ∈ (compositionsOf a.sum).filter (fun b => leComp g b ∧ leComp b a),
      (-1 : ℚ) ^ ((a.length : ℤ) - (b.length : ℤ)) *
      q ^ (((a.length : ℤ) - (b.length : ℤ)) + (doffDP b g : ℤ) -
        (doffDP a.reverse b.reverse : ℤ))) = if (leComp g a ∧ g ≠ a) then 0 else 1) := by
  rw [sameInterval g a hg]
  apply iff_of_eq
  congr 1
  · refine sum_congr rfl ?_
    intro b hb
    have hs := ((memComp b _).mp (mem_filter.mp hb).1).1
    rw [doffEq b g a.sum hs hg, doffEq a.reverse b.reverse a.sum
      (by simp) (by simpa using hs)]
  · by_cases h : g = a <;> simp only [h,hle,ne_eq] <;> simp_all

theorem solution : Audit.A3257.claim_10 ↔ Audit.A3257s10.claim_1 := by
  constructor
  · intro h q hq g a hg ha hs hl
    have x := h a.sum a ((memComp _ _).mpr ⟨rfl,ha⟩)
      g ((memComp _ _).mpr ⟨hs,hg⟩) ((refinement _ _ hs).mp hl)
    exact (sameIdentity g a hs hl q).mp ((qTransfer _ _ _ _).mp x q hq)
  · intro h n a ha g hg hl
    obtain ⟨hs,pa⟩ := (memComp _ _).mp ha
    subst n
    obtain ⟨he,pg⟩ := (memComp _ _).mp hg
    have hle := (refinement g a he).mpr hl
    apply (qTransfer _ _ _ _).mpr
    intro q hq
    exact (sameIdentity g a he hle q).mpr (h q hq g a pg pa he hle)

end Sub.S3257s10
