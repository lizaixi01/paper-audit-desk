import Mathlib
import Audit.A3777

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10960

open Audit.A3777 Finset
open scoped Classical InnerProductSpace
abbrev CellZ (m n : ℕ) := Fin m × Fin n
variable {m n : ℕ}

def occZ (A : Finset (CellZ m n)) (B : Finset (Sym2 (CellZ m n))) (c : CellZ m n) : Prop :=
  c ∈ A ∨ ∃ e ∈ B, c ∈ e

noncomputable def gramZ (A : Finset (CellZ m n)) (B : Finset (Sym2 (CellZ m n)))
    (c d : CellZ m n) : ℝ :=
  if c = d then (if occZ A B c then 1 else 0) else (if s(c,d) ∈ B then 1 else 0)

def lawZ {r : ℕ} (A : Finset (CellZ m n)) (B : Finset (Sym2 (CellZ m n)))
    (x : CellZ m n → EuclideanSpace ℝ (Fin r)) : Prop :=
  ∀ (i k : Fin m) (j l : Fin n),
    inner ℝ (x (i,j)) (x (k,l)) + inner ℝ (x (i,l)) (x (k,j)) =
      gramZ A B (i,j) (k,l) + gramZ A B (i,l) (k,j)

noncomputable def singleCoeffZ (x : CellZ m n) (i : Fin m) (j : Fin n) : ℝ :=
  if (i,j) = x then 1 else 0

noncomputable def pairCoeffZ (e : Sym2 (CellZ m n)) (i : Fin m) (j : Fin n) : ℝ :=
  if (i,j) ∈ e then 1 else 0

theorem singleFormZ (x : CellZ m n) : bilin (singleCoeffZ x) = cellMon x := by
  let g (y : CellZ m n) := MvPolynomial.C (singleCoeffZ x y.1 y.2) * cellMon y
  have eq : bilin (singleCoeffZ x) = ∑ y, g y := (Fintype.sum_prod_type g).symm
  rw [eq, Finset.sum_eq_single_of_mem x (mem_univ _)]
  · simp [g, singleCoeffZ]
  · intro y _ h
    simp [g, singleCoeffZ, h]

theorem pairFormZ (e : Sym2 (CellZ m n)) (he : ¬ e.IsDiag) :
    (bilin (pairCoeffZ e)) ^ 2 = twoEdgeSq e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have ne : x ≠ y := mt Sym2.mk_isDiag_iff.mpr he
    have add : bilin (pairCoeffZ s(x,y)) = bilin (singleCoeffZ x) + bilin (singleCoeffZ y) := by
      unfold bilin
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h : pairCoeffZ s(x,y) i j = singleCoeffZ x i j + singleCoeffZ y i j := by
        by_cases eq : (i,j) = x
        · simp [pairCoeffZ, singleCoeffZ, eq, ne]
        · simp [pairCoeffZ, singleCoeffZ, Sym2.mem_iff, eq]
      rw [h, map_add, add_mul]
    rw [add, singleFormZ, singleFormZ]
    rfl

theorem coeffGramZ {A : Finset (CellZ m n)} {B : Finset (Sym2 (CellZ m n))}
    (aug : isAugGraph A B) (c d : CellZ m n) :
    (∑ x ∈ A, singleCoeffZ x c.1 c.2 * singleCoeffZ x d.1 d.2) +
    (∑ e ∈ B, pairCoeffZ e c.1 c.2 * pairCoeffZ e d.1 d.2) = gramZ A B c d := by
  have first : (∑ x ∈ A, singleCoeffZ x c.1 c.2 * singleCoeffZ x d.1 d.2) =
      if c ∈ A then (if d = c then (1:ℝ) else 0) else 0 := by
    simp only [singleCoeffZ, Prod.mk.eta, ite_mul, one_mul, zero_mul, sum_ite_eq]
  rw [first]
  by_cases eq : c = d
  · subst d
    by_cases p : ∃ e ∈ B, c ∈ e
    · obtain ⟨e, he, ce⟩ := p
      have na := aug.2.2.1 e he c ce
      have occ : occZ A B c := Or.inr ⟨e, he, ce⟩
      rw [sum_eq_single_of_mem e he]
      · simp [gramZ, occ, na, pairCoeffZ, ce]
      · intro f hf ne
        have cf := aug.2.2.2 e he f hf ne.symm c ce
        simp [pairCoeffZ, cf]
    · have zero : (∑ e ∈ B, pairCoeffZ e c.1 c.2 * pairCoeffZ e c.1 c.2) = 0 := by
        refine sum_eq_zero fun e he => ?_
        have nh : c ∉ e := fun ce => p ⟨e, he, ce⟩
        simp [pairCoeffZ, nh]
      rw [zero]
      simp [gramZ, occZ, p]
  · have second : (∑ e ∈ B, pairCoeffZ e c.1 c.2 * pairCoeffZ e d.1 d.2) =
        ∑ e ∈ B, if e = s(c,d) then (1:ℝ) else 0 := by
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e = s(c,d)
      · subst e
        simp [pairCoeffZ]
      by_cases hc : c ∈ e
      · have hd : d ∉ e := fun hd => he (Sym2.eq_of_ne_mem eq hc hd (by simp) (by simp))
        simp [pairCoeffZ, hd, he]
      · simp [pairCoeffZ, hc, he]
    rw [second, sum_ite_eq']
    simp [gramZ, eq, Ne.symm eq]

theorem modelZ {A : Finset (CellZ m n)} {B : Finset (Sym2 (CellZ m n))}
    (aug : isAugGraph A B) :
    ∃ a : Fin (A.card+B.card) → Fin m → Fin n → ℝ,
      PG A B = ∑ p, (bilin (a p)) ^ 2 ∧
      ∀ c d : CellZ m n, (∑ p, a p c.1 c.2 * a p d.1 d.2) = gramZ A B c d := by
  let e : Fin (A.card+B.card) ≃ (↥A ⊕ ↥B) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let f : (↥A ⊕ ↥B) → Fin m → Fin n → ℝ :=
    Sum.elim (fun x => singleCoeffZ x.val) (fun x => pairCoeffZ x.val)
  refine ⟨fun p => f (e p), ?_, ?_⟩
  · rw [e.sum_comp (fun q => (bilin (f q))^2), Fintype.sum_sum_type, PG]
    apply congrArg₂ (· + ·)
    · rw [← sum_coe_sort A (fun x => cellMon x ^ 2)]
      exact sum_congr rfl fun x _ => congrArg (fun g => g^2) (singleFormZ x.val).symm
    · rw [← sum_coe_sort B twoEdgeSq]
      exact sum_congr rfl fun x _ => (pairFormZ x.val (aug.2.1 x.val x.property)).symm
  · intro c d
    rw [e.sum_comp (fun q => f q c.1 c.2 * f q d.1 d.2), Fintype.sum_sum_type]
    have cg := coeffGramZ aug c d
    rw [← sum_coe_sort A, ← sum_coe_sort B] at cg
    exact cg

theorem polarZ {r s : ℕ} (a : Fin r → Fin m → Fin n → ℝ) (b : Fin s → Fin m → Fin n → ℝ)
    (eq : (∑ p, (bilin (a p)) ^ 2) = ∑ p, (bilin (b p)) ^ 2)
    (i k : Fin m) (j l : Fin n) :
    (∑ p, a p i j * a p k l) + (∑ p, a p i l * a p k j) =
    (∑ p, b p i j * b p k l) + (∑ p, b p i l * b p k j) := by
  let e (u v : ℝ) : (Fin m ⊕ Fin n) → ℝ :=
    Sum.elim (fun x => (if i = x then 1 else 0) + (if k = x then u else 0))
      (fun y => (if j = y then 1 else 0) + (if l = y then v else 0))
  have eval (D : Fin m → Fin n → ℝ) (u v : ℝ) :
      MvPolynomial.eval (e u v) (bilin D) =
        D i j + D i l * v + D k j * u + D k l * (u*v) := by
    simp [bilin, cellMon, e, add_mul, mul_add, sum_add_distrib, mul_ite, ite_mul]
    ring
  have coeff {d : ℕ} (M : Fin d → Fin m → Fin n → ℝ) :
      let f := ∑ p, (bilin (M p)) ^ 2
      MvPolynomial.eval (e 1 1) f - MvPolynomial.eval (e 1 (-1)) f -
        MvPolynomial.eval (e (-1) 1) f + MvPolynomial.eval (e (-1) (-1)) f =
        8 * ((∑ p, M p i j * M p k l) + (∑ p, M p i l * M p k j)) := by
    simp only [map_sum, map_pow, eval, ← sum_sub_distrib, ← sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun p _ => ?_
    ring
  have ha := coeff a
  have hb := coeff b
  dsimp only at ha hb
  rw [eq] at ha
  linarith

def defectZ {r : ℕ} (A : Finset (CellZ m n)) (B : Finset (Sym2 (CellZ m n)))
    (x : CellZ m n → EuclideanSpace ℝ (Fin r)) (c d : CellZ m n) : Prop :=
  inner ℝ (x c) (x d) ≠ gramZ A B c d

theorem flipDefZ {A : Finset (CellZ m n)} {B : Finset (Sym2 (CellZ m n))}
    {r : ℕ} {x : CellZ m n → EuclideanSpace ℝ (Fin r)} {c d : CellZ m n}
    (h : defectZ A B x c d) : defectZ A B x d c := by
  have sym : gramZ A B d c = gramZ A B c d := by
    by_cases he : c = d
    · rw [he]
    · simp [gramZ, he, Ne.symm he, Sym2.eq_swap]
  unfold defectZ
  rw [real_inner_comm, sym]
  exact h

theorem turnDefZ {A : Finset (CellZ m n)} {B : Finset (Sym2 (CellZ m n))}
    {r : ℕ} {x : CellZ m n → EuclideanSpace ℝ (Fin r)} {i k : Fin m} {j l : Fin n}
    (law : lawZ A B x) (h : defectZ A B x (i,j) (k,l)) :
    defectZ A B x (i,l) (k,j) := by
  intro e
  exact h (add_right_cancel ((law i k j l).trans (congrArg (_ + ·) e.symm)))

theorem supportDefZ {A : Finset (CellZ m n)} {B : Finset (Sym2 (CellZ m n))}
    {r : ℕ} {x : CellZ m n → EuclideanSpace ℝ (Fin r)} {c d : CellZ m n}
    (law : lawZ A B x) (h : defectZ A B x c d) : occZ A B c := by
  by_contra hc
  have hd : inner ℝ (x c) (x c) = gramZ A B c c := by
    have z := law c.1 c.1 c.2 c.2
    simp only [Prod.mk.eta] at z
    linarith
  simp [gramZ, hc] at hd
  have nb : s(c,d) ∉ B := fun e => hc (Or.inr ⟨_, e, Sym2.mem_mk_left _ _⟩)
  exact h (by simp [gramZ, hd, hc, nb])

theorem excludesZ {A : Finset (CellZ m n)} {B : Finset (Sym2 (CellZ m n))}
    {r : ℕ} {x : CellZ m n → EuclideanSpace ℝ (Fin r)} {i k : Fin m} {j l : Fin n}
    (free : ¬ hasGenC4 A B) (law : lawZ A B x) (h : defectZ A B x (i,j) (k,l)) :
    i ≠ k ∧ j ≠ l ∧ s((i,j),(k,l)) ∉ B := by
  have hi : i ≠ k := by
    rintro rfl
    have z := law i i j l
    have a : gramZ A B (i,l) (i,j) = gramZ A B (i,j) (i,l) := by
      by_cases e : j = l
      · rw [e]
      · simp [gramZ, e, Ne.symm e, Sym2.eq_swap]
    rw [a, real_inner_comm (x (i,j)) (x (i,l))] at z
    apply h
    linarith
  have hj : j ≠ l := by
    rintro rfl
    apply h
    linarith [law i k j j]
  have other := turnDefZ law h
  refine ⟨hi, hj, ?_⟩
  intro he
  exact free (Or.inr (Or.inl ⟨i,k,j,l,hi,hj,he,supportDefZ law other,
    supportDefZ law (flipDefZ other)⟩))

theorem twinsZ {A : Finset (CellZ m n)} {B : Finset (Sym2 (CellZ m n))}
    {r : ℕ} {x : CellZ m n → EuclideanSpace ℝ (Fin r)} {c d : CellZ m n}
    (free : ¬ hasGenC4 A B) (law : lawZ A B x) (he : s(c,d) ∈ B) : x c = x d := by
  have diag (y : CellZ m n) (hy : y ∈ s(c,d)) : inner ℝ (x y) (x y) = 1 := by
    have occ : occZ A B y := Or.inr ⟨_, he, hy⟩
    have z := law y.1 y.1 y.2 y.2
    simp only [Prod.mk.eta, gramZ, occ, ite_true] at z
    linarith
  have off : inner ℝ (x c) (x d) = gramZ A B c d := by
    by_contra hn
    exact (excludesZ free law (i := c.1) (k := d.1) (j := c.2) (l := d.2) hn).2.2 he
  have occ : occZ A B c := Or.inr ⟨_, he, Sym2.mem_mk_left _ _⟩
  simp [gramZ, he, occ] at off
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    diag c (Sym2.mem_mk_left _ _), diag d (Sym2.mem_mk_right _ _),
    real_inner_comm (x c) (x d), off]
  norm_num

theorem singleDefZ {A : Finset (CellZ m n)} {B : Finset (Sym2 (CellZ m n))}
    {r : ℕ} {x : CellZ m n → EuclideanSpace ℝ (Fin r)} {i k : Fin m} {j l : Fin n}
    (aug : isAugGraph A B) (free : ¬ hasGenC4 A B) (law : lawZ A B x)
    (h : defectZ A B x (i,j) (k,l)) : (i,j) ∈ A := by
  rcases supportDefZ law h with ok | ⟨e, he, hc⟩
  · exact ok
  obtain ⟨⟨p,q⟩, rfl⟩ := Sym2.mem_iff_exists.mp hc
  obtain ⟨hi, hj, hn⟩ := excludesZ free law h
  have ne : (p,q) ≠ (k,l) := by
    intro ht
    rw [ht] at he
    exact hn he
  have nd : (k,l) ∉ s((i,j),(p,q)) := by
    simp [Sym2.mem_iff, hi.symm, Ne.symm ne]
  have np : s((p,q),(k,l)) ∉ B := by
    intro e'
    have heq : s((i,j),(p,q)) = s((p,q),(k,l)) := by
      by_contra bad
      exact aug.2.2.2 _ he _ e' bad (p,q) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    rw [heq] at nd
    exact nd (Sym2.mem_mk_right _ _)
  have other : defectZ A B x (p,q) (k,l) := by
    intro contra
    apply h
    rw [twinsZ free law he, contra]
    simp [gramZ, ne, hi, hn, np]
  obtain ⟨hp, hq, _⟩ := excludesZ free law other
  have cross := turnDefZ law h
  have cross' := turnDefZ law other
  apply False.elim
  apply free
  refine Or.inr (Or.inr ⟨i,p,k,j,q,l,he,hi.symm,hp.symm,hj.symm,hq.symm,
    supportDefZ law (flipDefZ h), supportDefZ law (flipDefZ cross),
    supportDefZ law (flipDefZ cross'), supportDefZ law cross, supportDefZ law cross', ?_⟩)
  rintro ⟨hip,hjq⟩
  simp [hi.symm, hp.symm, hj.symm, hq.symm, hip, hjq]

theorem cycleZ {A : Finset (CellZ m n)} {B : Finset (Sym2 (CellZ m n))}
    {r : ℕ} {x : CellZ m n → EuclideanSpace ℝ (Fin r)}
    (aug : isAugGraph A B) (free : ¬ hasGenC4 A B) (law : lawZ A B x) :
    ∀ c d, inner ℝ (x c) (x d) = gramZ A B c d := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  by_contra h
  have t := turnDefZ law h
  obtain ⟨hi, hj, _⟩ := excludesZ free law h
  exact aug.1 ⟨i,k,j,l,hi,hj,singleDefZ aug free law h,singleDefZ aug free law t,
    singleDefZ aug free law (flipDefZ t),singleDefZ aug free law (flipDefZ h)⟩

theorem rankZ {A : Finset (CellZ m n)} {B : Finset (Sym2 (CellZ m n))} {r : ℕ}
    {x : CellZ m n → EuclideanSpace ℝ (Fin r)} (aug : isAugGraph A B)
    (h : ∀ c d, inner ℝ (x c) (x d) = gramZ A B c d) : A.card + B.card ≤ r := by
  have pick (e : Sym2 (CellZ m n)) : ∃ c, c ∈ e := by
    induction e using Sym2.inductionOn with
    | _ c d => exact ⟨c, Sym2.mem_mk_left c d⟩
  choose rep mem using pick
  let f : ↥A ⊕ ↥B → CellZ m n := Sum.elim Subtype.val (fun e => rep e.val)
  have owner (i : ↥A ⊕ ↥B) (e : ↥B) (hi : f i ∈ e.val) : i = Sum.inr e := by
    rcases i with a | b
    · exact (aug.2.2.1 e.val e.property _ hi a.property).elim
    · apply congrArg Sum.inr
      apply Subtype.ext
      by_contra ne
      exact aug.2.2.2 _ b.property _ e.property ne _ (mem b.val) hi
  have inj : Function.Injective f := by
    intro i j eq
    rcases j with a | e
    · rcases i with b | d
      · exact congrArg Sum.inl (Subtype.ext eq)
      · have hd := owner (Sum.inl a) d (by rw [← eq]; exact mem d.val)
        exact hd.symm
    · apply owner
      rw [eq]
      exact mem e.val
  have orth : Orthonormal ℝ (fun i => x (f i)) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [h]
    by_cases eq : i = j
    · subst j
      have occ : occZ A B (f i) := by
        rcases i with a | e
        · exact Or.inl a.property
        · exact Or.inr ⟨e.val, e.property, mem e.val⟩
      simp [gramZ, occ]
    · have absent : s(f i, f j) ∉ B := by
        intro present
        let e : ↥B := ⟨s(f i, f j), present⟩
        exact eq ((owner i e (Sym2.mem_mk_left _ _)).trans
          (owner j e (Sym2.mem_mk_right _ _)).symm)
      simp [gramZ, eq, inj.ne eq, absent]
  simpa using orth.linearIndependent.fintype_card_le_finrank

-- [REPAIR] The introductory convention m ≥ n in L149 is unnecessary here. All rectangle and inner-product arguments work in both orientations, so the statement uses only the local bounds m,n ≥ 2 in L292.
-- [REPAIR] PROOF_COMPLETION: The five occupied cells in condition 3 are automatically distinct for a nondegenerate pair by the displayed index inequalities. We obtain both the upper bound and the Gram identities from the displayed sum of squares, then polarize at four choices of signs to treat an arbitrary real decomposition.
theorem prove_claim_1 : claim_1 := by
  intro m n _ _ A B aug free
  obtain ⟨b,hb,gram⟩ := modelZ aug
  let S := {r : ℕ | IsSumOfSquaresOfBilin (PG A B) r}
  have yes : A.card + B.card ∈ S := ⟨b,hb⟩
  apply le_antisymm (Nat.sInf_le yes)
  let r := sInf S
  have hr : r ∈ S := Nat.sInf_mem ⟨_,yes⟩
  obtain ⟨a,ha⟩ := hr
  let x : CellZ m n → EuclideanSpace ℝ (Fin r) := fun c => WithLp.toLp 2 (fun i => a i c.1 c.2)
  have law : lawZ A B x := by
    intro i k j l
    rw [← gram, ← gram]
    simp only [x,PiLp.inner_apply,WithLp.ofLp_toLp,Real.inner_apply]
    exact polarZ a b (ha.symm.trans hb) i k j l
  exact rankZ aug (cycleZ aug free law)

theorem allPairsZ {A : Finset (Fin 4 × Fin 4)} (h : ¬ hasC4 A) (hc : A.card = 9) :
    ∀ j q : Fin 4, j ≠ q → ∃ i, (i,j) ∈ A ∧ (i,q) ∈ A := by
  let R (i : Fin 4) := univ.filter fun j => (i,j) ∈ A
  let T (i : Fin 4) := (R i).powersetCard 2
  have dis : Set.PairwiseDisjoint (↑(univ : Finset (Fin 4))) T := by
    intro i _ k _ ne
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨si, sz⟩ := mem_powersetCard.mp hs
    have sk := (mem_powersetCard.mp ht).1
    obtain ⟨j, q, hq, rfl⟩ := card_eq_two.mp sz
    exact h ⟨i,k,j,q,ne,hq,(mem_filter.mp (si (by simp))).2,(mem_filter.mp (si (by simp))).2,
      (mem_filter.mp (sk (by simp))).2,(mem_filter.mp (sk (by simp))).2⟩
  have cnt : (∑ i, (R i).card) = 9 := (thm3_1_aux3 A h).1.symm.trans hc
  have localBound (d : ℕ) (hd : d ≤ 4) : 2*d ≤ d.choose 2 + 3 := by
    interval_cases d <;> decide
  have low : (∑ i, 2 * (R i).card) ≤ ∑ i, ((T i).card + 3) := by
    apply sum_le_sum
    intro i _
    unfold T
    rw [card_powersetCard]
    exact localBound _ (by simpa using card_le_univ (R i))
  rw [← mul_sum, cnt, sum_add_distrib, sum_const, card_univ, Fintype.card_fin] at low
  have eq : univ.biUnion T = (univ : Finset (Fin 4)).powersetCard 2 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro s hs
      obtain ⟨i,_,ht⟩ := mem_biUnion.mp hs
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp ht).2⟩
    · rw [card_biUnion dis, card_powersetCard, card_univ, Fintype.card_fin]
      norm_num [Nat.choose_two_right] at low ⊢
      omega
  intro j q hne
  have sub : ({j,q} : Finset (Fin 4)) ∈ univ.biUnion T := by
    rw [eq, mem_powersetCard]
    exact ⟨subset_univ _, card_eq_two.mpr ⟨j,q,hne,rfl⟩⟩
  obtain ⟨i,_,ht⟩ := mem_biUnion.mp sub
  have both := (mem_powersetCard.mp ht).1
  exact ⟨i,(mem_filter.mp (both (by simp))).2,(mem_filter.mp (both (by simp))).2⟩

theorem saturateZ {A : Finset (Fin 4 × Fin 4)} (h : ¬ hasC4 A) (hc : A.card = 9) :
    (∀ j q : Fin 4, j ≠ q → ∃ i, (i,j) ∈ A ∧ (i,q) ∈ A) ∧
    (∀ i p : Fin 4, i ≠ p → ∃ j, (i,j) ∈ A ∧ (p,j) ∈ A) := by
  let B := A.image Prod.swap
  have hb (i j : Fin 4) : (i,j) ∈ B ↔ (j,i) ∈ A := by
    simp [B, Prod.swap]
  have free : ¬ hasC4 B := by
    rintro ⟨i,k,j,l,hik,hjl,a,b,c,d⟩
    exact h ⟨j,l,i,k,hjl,hik,(hb _ _).mp a,(hb _ _).mp c,(hb _ _).mp b,(hb _ _).mp d⟩
  have card : B.card = 9 := (card_image_of_injective _ Prod.swap_injective).trans hc
  refine ⟨allPairsZ h hc, ?_⟩
  intro i p hne
  obtain ⟨j,a,b⟩ := allPairsZ free card i p hne
  exact ⟨j,(hb _ _).mp a,(hb _ _).mp b⟩

theorem low44Z : SimpleGraph.zarankiewicz 4 4 2 2 = 9 ∧ 10 ≤ zL 4 4 := by
  let A : Finset (Fin 4 × Fin 4) :=
    {(0,0),(0,1),(0,2),(1,0),(1,3),(2,1),(2,3),(3,2),(3,3)}
  let B : Finset (Sym2 (Fin 4 × Fin 4)) := {s((1,2),(3,1))}
  have size : A.card = 9 := by unfold A; decide
  have free : ¬ hasC4 A := by unfold A hasC4; decide
  have zar : SimpleGraph.zarankiewicz 4 4 2 2 = 9 := by
    apply le_antisymm
    · rw [thm3_1_aux1]
      intro F hF
      have bd := zar_two_mul_le F hF
      rw [show (4 : ℕ).choose 2 = 6 by decide] at bd
      omega
    · rw [← size]
      exact zar_ge A free
  have aug : isAugGraph A B := by
    refine ⟨free, ?_, ?_, ?_⟩
    · intro e he
      obtain rfl := mem_singleton.mp he
      decide
    · intro e he c hc
      obtain rfl := mem_singleton.mp he
      rcases Sym2.mem_iff.mp hc with rfl | rfl <;> unfold A <;> decide
    · intro e he f hf ne
      exact (ne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim
  let occ (x : Fin 4 × Fin 4) := x ∈ A ∨ ∃ e ∈ B, x ∈ e
  have gap : ¬ occ (1,1) := by unfold occ A B; decide
  have gap3 : ∀ k l : Fin 4, k ≠ 1 → k ≠ 3 → l ≠ 2 → l ≠ 1 →
      occ (k,l) → occ (k,2) → occ (3,l) → False := by
    intro k l ki kp lj lq kl kj pl
    rcases (show k = 0 ∨ k = 2 by omega) with rfl | rfl
    · rcases (show l = 0 ∨ l = 3 by omega) with rfl | rfl
      · exact absurd pl (by unfold occ A B; decide)
      · exact absurd kl (by unfold occ A B; decide)
    · exact absurd kj (by unfold occ A B; decide)
  have ng : ¬ hasGenC4 A B := by
    rintro (cycle | ⟨i,k,j,l,_,_,e,il,kj⟩ |
      ⟨i,p,k,j,q,l,e,ki,kp,lj,lq,kl,kj,kq,il,pl,_⟩)
    · exact free cycle
    · simp only [B, mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at e
      rcases e with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ | ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
      · exact gap il
      · exact gap kj
    · simp only [B, mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at e
      rcases e with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ | ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
      · exact gap3 k l ki kp lj lq kl kj pl
      · exact gap3 k l kp ki lq lj kl kq il
  refine ⟨zar, ?_⟩
  have lower := zL_ge A B aug (size.trans zar.symm) ng
  simpa only [size, B, card_singleton] using lower

def occ44Z (A : Finset (Fin 4 × Fin 4)) (B : Finset (Sym2 (Fin 4 × Fin 4))) (x : Fin 4 × Fin 4) : Prop :=
  x ∈ A ∨ ∃ e ∈ B, x ∈ e

theorem holesZ {A : Finset (Fin 4 × Fin 4)} {B : Finset (Sym2 (Fin 4 × Fin 4))}
    (aug : isAugGraph A B) (hc : A.card = 9) (hb : 2 ≤ B.card) (x y z w : Fin 4 × Fin 4)
    (hn : [x,y,z,w].Nodup) (hx : ¬occ44Z A B x) (hy : ¬occ44Z A B y)
    (hz : ¬occ44Z A B z) (hw : ¬occ44Z A B w) : False := by
  let D := B.biUnion Sym2.toFinset
  have hD : D.card = B.card * 2 := by
    have dis : (B : Set (Sym2 (Fin 4 × Fin 4))).PairwiseDisjoint Sym2.toFinset := by
      intro e he f hf hne
      refine disjoint_left.mpr fun c hce hcf => ?_
      exact aug.2.2.2 e he f hf hne c (Sym2.mem_toFinset.mp hce) (Sym2.mem_toFinset.mp hcf)
    unfold D
    rw [card_biUnion dis]
    calc
      _ = ∑ _e ∈ B, 2 :=
        sum_congr rfl fun e he => e.card_toFinset_of_not_isDiag (aug.2.1 e he)
      _ = _ := by simp
  have ad : Disjoint A D := by
    refine disjoint_left.mpr fun c ha hd => ?_
    obtain ⟨e, he, hce⟩ := mem_biUnion.mp hd
    exact aug.2.2.1 e he c (Sym2.mem_toFinset.mp hce) ha
  have dd : Disjoint [x,y,z,w].toFinset (A ∪ D) := by
    refine disjoint_left.mpr fun c hcl hco => ?_
    have ho : occ44Z A B c := by simpa [occ44Z, D] using hco
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl|rfl|rfl|rfl
    · exact hx ho
    · exact hy ho
    · exact hz ho
    · exact hw ho
  have cap := card_le_univ ([x,y,z,w].toFinset ∪ (A ∪ D))
  rw [card_union_of_disjoint dd, card_union_of_disjoint ad, hD, hc,
    List.toFinset_card_of_nodup hn] at cap
  norm_num at cap
  omega

theorem fourthZ (i j k : Fin 4) : ∃ l : Fin 4, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  revert i j k
  decide

theorem fourHolesZ {A : Finset (Fin 4 × Fin 4)} {B : Finset (Sym2 (Fin 4 × Fin 4))}
    (aug : isAugGraph A B) (hc : A.card = 9) (free : ¬ hasGenC4 A B) :
    B.card ≤ 1 := by
  by_contra! many
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < B.card by omega)
  induction e using Sym2.inductionOn with
  | _ x y =>
  obtain ⟨i,j⟩ := x
  obtain ⟨p,q⟩ := y
  have ne : (i,j) ≠ (p,q) := mt Sym2.mk_isDiag_iff.mpr (aug.2.1 _ he)
  have left : (i,j) ∉ A := aug.2.2.1 _ he _ (by simp)
  have right : (p,q) ∉ A := aug.2.2.1 _ he _ (by simp)
  obtain ⟨col,row⟩ := saturateZ aug.1 hc
  have no (k l : Fin 4) (ki : k ≠ i) (kp : k ≠ p) (lj : l ≠ j) (lq : l ≠ q)
      (kj : occ44Z A B (k,j)) (kq : occ44Z A B (k,q))
      (il : occ44Z A B (i,l)) (pl : occ44Z A B (p,l)) : ¬occ44Z A B (k,l) := by
    intro kl
    apply free
    refine Or.inr (Or.inr ⟨i,p,k,j,q,l,he,ki,kp,lj,lq,kl,kj,kq,il,pl,?_⟩)
    rintro ⟨ip,jq⟩
    simp [ki,kp,lj,lq,ip,jq]
  have ip : i ≠ p := by
    rintro rfl
    have jq : j ≠ q := fun e => ne (by rw [e])
    obtain ⟨k,kj,kq⟩ := col j q jq
    have ki : k ≠ i := by rintro rfl; contradiction
    obtain ⟨l,il,kl⟩ := row i k ki.symm
    have lj : l ≠ j := by rintro rfl; contradiction
    have lq : l ≠ q := by rintro rfl; contradiction
    exact no k l ki ki lj lq (.inl kj) (.inl kq) (.inl il) (.inl il) (.inl kl)
  have jq : j ≠ q := by
    rintro rfl
    obtain ⟨l,il,pl⟩ := row i p ip
    have lj : l ≠ j := by rintro rfl; contradiction
    obtain ⟨k,kj,kl⟩ := col j l lj.symm
    have ki : k ≠ i := by rintro rfl; contradiction
    have kp : k ≠ p := by rintro rfl; contradiction
    exact no k l ki kp lj lj (.inl kj) (.inl kj) (.inl il) (.inl pl) (.inl kl)
  obtain ⟨k,kj,kq⟩ := col j q jq
  obtain ⟨l,il,pl⟩ := row i p ip
  have ki : k ≠ i := by rintro rfl; contradiction
  have kp : k ≠ p := by rintro rfl; contradiction
  have lj : l ≠ j := by rintro rfl; contradiction
  have lq : l ≠ q := by rintro rfl; contradiction
  have hk := no k l ki kp lj lq (.inl kj) (.inl kq) (.inl il) (.inl pl)
  obtain ⟨u,ui,up,uk⟩ := fourthZ i p k
  obtain ⟨v,vj,vq,vl⟩ := fourthZ j q l
  have gap1 : ∃ y, y ≠ v ∧ ¬occ44Z A B (u,y) := by
    by_cases a : occ44Z A B (u,j)
    · by_cases b : occ44Z A B (u,q)
      · exact ⟨l,vl.symm,no u l ui up lj lq a b (.inl il) (.inl pl)⟩
      exact ⟨q,vq.symm,b⟩
    exact ⟨j,vj.symm,a⟩
  have gap2 : ∃ x, ¬occ44Z A B (x,v) := by
    by_cases a : occ44Z A B (i,v)
    · by_cases b : occ44Z A B (p,v)
      · exact ⟨k,no k v ki kp vj vq (.inl kj) (.inl kq) a b⟩
      exact ⟨p,b⟩
    exact ⟨i,a⟩
  obtain ⟨y,yv,hy⟩ := gap1
  obtain ⟨x',hx⟩ := gap2
  have opp : ¬occ44Z A B (i,q) ∨ ¬occ44Z A B (p,j) := by
    by_contra! w
    exact free (Or.inr (Or.inl ⟨i,p,j,q,ip,jq,he,w.1,w.2⟩))
  rcases opp with h|h
  · exact holesZ aug hc many _ _ _ _ (by simp [ui,ki,uk,vq,Ne.symm vl,yv]) hy hk hx h
  · exact holesZ aug hc many _ _ _ _ (by simp [up,kp,uk,vj,Ne.symm vl,yv]) hy hk hx h

-- [REPAIR] PROOF_COMPLETION: L637–684 rely on an incomplete list and L680–682 count cells belonging to other candidates. We bypass the list. Every pair of columns and every pair of rows has a common neighbor. Degenerate pairs trigger condition 3. A nondegenerate pair forces four distinct holes, contradicting the presence of two disjoint pairs in addition to the nine single cells.
theorem prove_claim_4 : claim_4 := by
  obtain ⟨hz,low⟩ := low44Z
  refine le_antisymm ?_ low
  unfold zL at low ⊢
  apply csSup_le (by
    -- Nonemptiness follows from the positive lower bound and sSup of the empty set.
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at low
    simp at low)
  rintro r ⟨A,B,aug,sz,free,rfl⟩
  rw [hz] at sz
  have := fourHolesZ aug sz free
  omega

end Sub.S10960
