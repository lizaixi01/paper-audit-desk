import Mathlib
import Audit.A3257

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8355

open Audit.A3257 Finset Finset.HasAntidiagonal
open scoped Classical

-- Proposition 5.4 of arXiv 1008.0828v2, via the already established
-- composition expansion 5.5 and the operator relation 3.2.
-- Sorting uses an identity between two series of creation operators.

-- The degree argument for truncating the defining sum is included here
-- since the corresponding auxiliary lemmas of Audit.A3257 are private.
abbrev SF := SymFunc QT
abbrev Opr := Module.End QT SF

lemma degSum (a b : ℕ+ →₀ ℕ) : monomDeg (a + b) = monomDeg a + monomDeg b :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

lemma oneDegree (r : ℕ+) : monomDeg (Finsupp.single r 1) = r.val := by
  unfold monomDeg
  rw [Finsupp.sum_single_index (by simp), mul_one]

lemma shiftedHom (n : ℕ) : pleth1m qVal (hSym QT n) ∈ homDeg QT n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [hSym, map_one]
      intro m hm
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one, ne_eq] at hm
      by_cases h : m = 0
      · simp [h, monomDeg]
      · simp [h, Ne.symm h] at hm
    | succ n =>
      rw [hSym, map_smul, map_sum]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro k _
      rw [map_mul]
      let r : ℕ+ := ⟨k.val+1, Nat.succ_pos _⟩
      have e : pleth1m qVal (pSym QT r) = (1 - qVal ^ r.val) • (MvPolynomial.X r : SF) :=
        MvPolynomial.aeval_X _ _
      rw [e, smul_mul_assoc]
      apply Submodule.smul_mem
      intro m hm
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have ea : a = Finsupp.single r 1 := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X'] at ha
        by_contra h
        exact ha (if_neg (Ne.symm h))
      rw [ea, degSum, oneDegree, ih (n - k.val) (by omega) b hb]
      dsimp [r]
      omega

lemma derivWeight (r : ℕ+) (e : ℕ) (P : SF) {m : ℕ+ →₀ ℕ}
    (hm : m ∈ (((pDerivOp QT r)^e) P).support) :
    ∃ t ∈ P.support, monomDeg t = monomDeg m + r.val * e := by
  induction e generalizing m with
  | zero => exact ⟨m, hm, by simp⟩
  | succ e ih =>
    rw [pow_succ'] at hm
    change m ∈ ((r.val : QT) • MvPolynomial.pderiv r (((pDerivOp QT r)^e) P)).support at hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_pderiv] at hm
    obtain ⟨t,ht,et⟩ := ih (m := m + Finsupp.single r 1) (by
      rw [MvPolynomial.mem_support_iff]
      intro h
      exact hm (by rw [h, zero_mul, smul_zero]))
    exact ⟨t, ht, by rw [et, degSum, oneDegree, Nat.mul_succ]; omega⟩

lemma multiWeight (a : ℕ+ →₀ ℕ) (s : Finset ℕ+) (P : SF)
    (h : (s : Set ℕ+).Pairwise (fun r t =>
       Commute ((pDerivOp QT r) ^ a r) ((pDerivOp QT t) ^ a t)))
    {m : ℕ+ →₀ ℕ}
    (hm : m ∈ ((s.noncommProd (fun r => (pDerivOp QT r) ^ a r) h) P).support) :
    ∃ t ∈ P.support, monomDeg t = monomDeg m + ∑ r ∈ s, r.val * a r := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.noncommProd_empty] at hm
    exact ⟨m, hm, by simp⟩
  | insert r s hr ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hr] at hm
    obtain ⟨b,hb,eb⟩ := derivWeight r (a r) _ hm
    obtain ⟨t,ht,et⟩ := ih _ hb
    exact ⟨t, ht, by rw [et, eb, Finset.sum_insert hr, add_assoc]⟩

lemma perpVanish (r : ℕ) (P : SF) (h : weightedDeg P < r) :
    perpOp (pleth1m qVal (hSym QT r)) P = 0 := by
  unfold perpOp
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have hd : monomDeg a = r := shiftedHom r a ha
  suffices monomPerp a P = 0 by rw [LinearMap.smul_apply, this, smul_zero]
  apply MvPolynomial.support_eq_empty.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  unfold monomPerp at hm
  obtain ⟨t,ht,et⟩ := multiWeight a a.support P _ hm
  change monomDeg t = monomDeg m + monomDeg a at et
  have ht' : monomDeg t ≤ weightedDeg P := Finset.le_sup (f := monomDeg) ht
  omega

lemma truncOp (j : ℕ) (P : SF) (N : ℕ) (h : weightedDeg P ≤ N) :
    Cop qVal j P = ((-qVal⁻¹) ^ ((j : ℤ) - 1)) • ∑ r ∈ range (N + 1),
      (qVal⁻¹ ^ r) • (hSymZ QT (j + (r : ℤ)) * perpOp (pleth1m qVal (hSym QT r)) P) := by
  unfold Cop
  congr 1
  apply finsum_eq_sum_of_support_subset
  intro r hr
  simp only [Function.mem_support, ne_eq] at hr
  simp only [mem_coe, mem_range]
  by_contra h'
  exact hr (by rw [perpVanish r P (by omega), mul_zero, smul_zero])

noncomputable def create (j : ℕ) : Opr where
  toFun := Cop qVal j
  map_add' P Q := by
    let N := max (weightedDeg (P+Q)) (max (weightedDeg P) (weightedDeg Q))
    rw [truncOp j (P+Q) N (le_max_left _ _),
        truncOp j P N ((le_max_left _ _).trans (le_max_right _ _)),
        truncOp j Q N ((le_max_right _ _).trans (le_max_right _ _))]
    simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib]
  map_smul' c P := by
    let N := max (weightedDeg (c • P)) (weightedDeg P)
    rw [truncOp j (c • P) N (le_max_left _ _), truncOp j P N (le_max_right _ _)]
    change _ = c • _
    rw [smul_comm c]
    congr 1
    rw [smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_smul, mul_smul_comm, smul_comm c]

-- The coefficient when there are j larger parts and t copies
-- of the least part. T is a triangular number.
def triNum (n : ℕ) : ℕ := n.choose 2

lemma triStep (n : ℕ) : triNum (n+1) = triNum n + n := by
  unfold triNum
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

lemma qNZ : qVal ≠ 0 := by
  intro e
  exact MvPolynomial.X_ne_zero (0 : Fin 2)
    ((map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QT)).mp e)

noncomputable def poch (n : ℕ) : QT := qPoch qVal qVal n

lemma pochSucc (n : ℕ) : poch (n+1) = poch n * (1 - qVal ^ (n+1)) := by
  simp only [poch, qPoch, prod_range_succ, pow_succ']

lemma pochNZ (n : ℕ) : poch n ≠ 0 := by
  unfold poch qPoch
  apply prod_ne_zero_iff.mpr
  intro j _
  rw [← pow_succ']
  unfold qVal
  rw [← map_pow, ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ) QT), ← map_sub,
    Ne, map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QT)]
  intro e
  have h := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) e
  simp at h

lemma pochZero : poch 0 = 1 := by simp [poch, qPoch]

noncomputable def normP (n : ℕ) : QT := qVal⁻¹ ^ triNum n * poch n

lemma normNZ (n : ℕ) : normP n ≠ 0 := mul_ne_zero
  (pow_ne_zero _ (inv_ne_zero qNZ)) (pochNZ n)

lemma normSucc (n : ℕ) : normP (n+1) = qVal⁻¹ ^ n * (1 - qVal ^ (n+1)) * normP n := by
  unfold normP
  rw [triStep, pow_add, pochSucc]
  ring

noncomputable def binQ (j t : ℕ) : QT := normP (j+t) / (poch j * normP t)

lemma binLeft (t : ℕ) : binQ 0 t = 1 := by
  rw [binQ, zero_add, pochZero, one_mul, div_self (normNZ _)]

lemma binRight (j : ℕ) : binQ (j+1) 0 = qVal⁻¹ ^ j * binQ j 0 := by
  have e (i : ℕ) : binQ i 0 = qVal⁻¹ ^ triNum i := by
    unfold binQ normP
    simp only [Nat.add_zero, pochZero, show triNum 0 = 0 by rfl, pow_zero, one_mul, mul_one]
    exact mul_div_cancel_right₀ _ (pochNZ _)
  rw [e, e, triStep, pow_add, mul_comm]

lemma binStep (j t : ℕ) :
    binQ (j+1) (t+1) = qVal⁻¹ ^ (j+t+1) * binQ j (t+1) + binQ (j+1) t := by
  have h : qVal⁻¹ ^ (j+t+1) * (1 - qVal ^ (j+t+1+1)) =
      qVal⁻¹ ^ (j+t+1) * (1 - qVal ^ (j+1)) + qVal⁻¹ ^ t * (1 - qVal ^ (t+1)) := by
    rw [show j+t+1 = t+(j+1) by omega, inv_pow, inv_pow,
      pow_succ qVal (t+(j+1)), pow_succ qVal t, pow_add qVal t (j+1)]
    field_simp [qNZ]
    ring
  unfold binQ
  rw [show j+1+(t+1) = j+t+1+1 by omega, show j+1+t = j+t+1 by omega,
    show j+(t+1) = j+t+1 by omega]
  field_simp [pochNZ, normNZ]
  rw [normSucc (j+t+1), h, pochSucc, normSucc t]
  ring

-- Endomorphism-valued formal series, with multiplication in composition order.
abbrev SeriesC := PowerSeries Opr

lemma mulScaleL (c : QT) (U V : SeriesC) : (c • U) * V = c • (U * V) := by
  apply PowerSeries.ext
  intro d
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_mul,
    Finset.smul_sum, smul_mul_assoc]

lemma mulScaleR (c : QT) (U V : SeriesC) : U * (c • V) = c • (U * V) := by
  apply PowerSeries.ext
  intro d
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_mul,
    Finset.smul_sum, mul_smul_comm]

noncomputable def modes (r : ℕ) : SeriesC :=
  PowerSeries.mk (fun i => if r ≤ i then create i else 0)

noncomputable def leadMode (r : ℕ) : SeriesC :=
  PowerSeries.C (create r) * PowerSeries.X ^ r

lemma modeSplit (r : ℕ) : modes r = modes (r+1) + leadMode r := by
  apply PowerSeries.ext
  intro n
  simp only [modes, leadMode, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul_X_pow]
  split_ifs <;> first | omega | simp_all

lemma exchangePair (i j : ℕ) :
    qVal • (create i * create (j+1)) + qVal • (create j * create (i+1)) =
      create (i+1) * create j + create (j+1) * create i := by
  apply LinearMap.ext
  intro P
  have h := Audit.A3257.prove_claim_1.1 (i : ℤ) ((j : ℤ) + 1) P
  rw [add_sub_cancel_right] at h
  have e := sub_eq_sub_iff_add_eq_add.mp h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Nat.cast_add, Nat.cast_one]
  change qVal • Cop qVal i (Cop qVal ((j : ℤ) + 1) P) +
    qVal • Cop qVal j (Cop qVal ((i : ℤ) + 1) P) =
      Cop qVal ((i : ℤ) + 1) (Cop qVal j P) + Cop qVal ((j : ℤ) + 1) (Cop qVal i P)
  exact e.trans (add_comm _ _)

-- Remove a factor X from the upper series. The defect is antisymmetric
-- under interchange of the two summation indices on each antidiagonal.
lemma modeExchange (r : ℕ) : qVal • (modes r * modes (r+1)) = modes (r+1) * modes r := by
  let B : SeriesC := PowerSeries.mk fun i => if r ≤ i then create (i+1) else 0
  have shift : modes (r+1) = B * PowerSeries.X := by
    apply PowerSeries.ext
    intro d
    cases d with
    | zero => simp [modes, PowerSeries.coeff_zero_mul_X]
    | succ n => simp only [PowerSeries.coeff_succ_mul_X, modes, B,
        PowerSeries.coeff_mk, Nat.succ_le_succ_iff]
  have aux : qVal • (modes r * B) = B * modes r := by
    apply PowerSeries.ext
    intro d
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.smul_sum]
    let f (p : ℕ × ℕ) := qVal •
      (PowerSeries.coeff p.1 (modes r) * PowerSeries.coeff p.2 B)
    let g (p : ℕ × ℕ) := PowerSeries.coeff p.1 B * PowerSeries.coeff p.2 (modes r)
    change (∑ p ∈ antidiagonal d, f p) = (∑ p ∈ antidiagonal d, g p)
    apply smul_right_injective Opr (by norm_num : (2 : QT) ≠ 0)
    change (2 : QT) • (∑ p ∈ antidiagonal d, f p) = (2 : QT) • (∑ p ∈ antidiagonal d, g p)
    rw [two_smul, two_smul]
    calc
      _ = ∑ p ∈ antidiagonal d, (f p + f p.swap) := by
        rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_swap]
      _ = ∑ p ∈ antidiagonal d, (g p + g p.swap) := by
        apply Finset.sum_congr rfl
        intro p _
        simp only [f, g, modes, B, PowerSeries.coeff_mk, Prod.fst_swap, Prod.snd_swap]
        by_cases hp : r ≤ p.1
        · by_cases hq : r ≤ p.2
          · simp only [if_pos hp, if_pos hq]
            exact exchangePair p.1 p.2
          · simp [hq]
        · simp [hp]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_swap]
  rw [shift, ← mul_assoc, ← mulScaleL, aux, mul_assoc, mul_assoc,
    PowerSeries.X_mul]

lemma modePass (r k : ℕ) :
    modes r ^ k * modes (r+1) = qVal⁻¹ ^ k • (modes (r+1) * modes r ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have flip : modes r * modes (r+1) = qVal⁻¹ • (modes (r+1) * modes r) := by
      rw [← modeExchange, inv_smul_smul₀ qNZ]
    rw [pow_succ, mul_assoc, flip, mulScaleR, ← mul_assoc, ih, mulScaleL, mul_assoc,
      smul_smul, pow_succ' qVal⁻¹]

lemma addRow {G : Type*} [AddCommMonoid G] (k : ℕ)
    (F L R : ℕ → ℕ → G)
    (hL : F (k+1) 0 = L k 0) (hR : F 0 (k+1) = R 0 k)
    (h : ∀ j t, j + t + 1 = k → F (j+1) (t+1) = L j (t+1) + R (j+1) t) :
    (∑ t ∈ range (k+1+1), F (k+1-t) t) =
      (∑ t ∈ range (k+1), L (k-t) t) + (∑ t ∈ range (k+1), R (k-t) t) := by
  rw [sum_range_succ' _ (k+1), sum_range_succ _ k,
    sum_range_succ' (fun t => L (k-t) t) k, sum_range_succ (fun t => R (k-t) t) k]
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_self, hL, hR]
  have e : (∑ t ∈ range k, F (k-t) (t+1)) =
      ∑ t ∈ range k, (L (k-(t+1)) (t+1) + R (k-t) t) := by
    apply Finset.sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    rw [show k-t = k-(t+1)+1 by omega]
    exact h _ _ (by omega)
  rw [e, Finset.sum_add_distrib]
  ac_rfl

noncomputable def grouped (r j t : ℕ) : SeriesC :=
  binQ j t • (modes (r+1) ^ j * leadMode r ^ t)

-- The powers on the right contain only larger parts, followed by all t
-- copies of r. Moving one upper series past k modes costs q to the minus k.
lemma modeBinomial (r k : ℕ) : modes r ^ k =
    ∑ t ∈ range (k+1), grouped r (k-t) t := by
  induction k with
  | zero => simp [grouped, binLeft]
  | succ k ih =>
    have e (P : SeriesC) : P * modes r = P * modes (r+1) + P * leadMode r := by
      rw [modeSplit, mul_add]
    rw [pow_succ, e, modePass, ih, Finset.mul_sum, Finset.smul_sum, Finset.sum_mul]
    symm
    apply addRow k (grouped r)
      (fun j t => qVal⁻¹ ^ k • (modes (r+1) * grouped r j t))
      (fun j t => grouped r j t * leadMode r)
    · rw [grouped, grouped, binRight, mulScaleR, smul_smul, pow_succ', mul_assoc]
    · rw [grouped, grouped, binLeft, binLeft, one_smul, one_smul, pow_succ, mul_assoc]
    · intro j t he
      rw [grouped, grouped, grouped, ← he, binStep, add_smul, mulScaleR, mulScaleL,
        smul_smul, pow_succ' (modes (r+1)), pow_succ (leadMode r)]
      simp only [mul_assoc]

lemma groupedCoeff (r j t n : ℕ) :
    PowerSeries.coeff n (grouped r j t) =
    if r*t ≤ n then binQ j t •
      (PowerSeries.coeff (n-r*t) (modes (r+1)^j) * create r ^ t) else 0 := by
  unfold grouped leadMode
  rw [PowerSeries.coeff_smul, (PowerSeries.commute_X_pow _ _).mul_pow, ← pow_mul,
    ← mul_assoc, PowerSeries.coeff_mul_X_pow', ← map_pow]
  split_ifs
  · rw [PowerSeries.coeff_mul_C]
  · rw [smul_zero]

noncomputable def wordMap (a : List ℕ) : Opr := (a.map create).prod

lemma wordCons (i : ℕ) (a : List ℕ) :
    wordMap (i :: a) = create i * wordMap a := by simp [wordMap]

lemma wordAct (a : List ℕ) : wordMap a 1 = CComp qVal a := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [wordCons]
    change create i (wordMap a 1) = Cop qVal i (CComp qVal a)
    rw [ih]
    rfl

lemma memC (a : List ℕ) (n : ℕ) :
    a ∈ compositions n ↔ (∀ i ∈ a, 1 ≤ i) ∧ a.sum = n := by
  induction a generalizing n with
  | nil =>
    cases n <;> simp [compositions, compositionsList]
  | cons x a ih =>
    cases n with
    | zero =>
      simp only [compositions, compositionsList, List.mem_toFinset, List.mem_singleton,
        List.cons_ne_nil, List.forall_mem_cons, List.sum_cons]
      constructor
      · exact False.elim
      · rintro ⟨⟨h, _⟩, e⟩
        omega
    | succ n =>
      simp only [compositions, compositionsList, List.mem_toFinset, List.mem_flatMap,
        List.mem_range, List.mem_map, List.cons.injEq, List.forall_mem_cons, List.sum_cons]
      constructor
      · rintro ⟨j, hj, b, hb, rfl, rfl⟩
        obtain ⟨h,e⟩ := (ih (n-j)).mp (List.mem_toFinset.mpr hb)
        exact ⟨⟨by omega, h⟩, by omega⟩
      · rintro ⟨⟨hx,h⟩, e⟩
        refine ⟨x-1, by omega, a, ?_, by omega, rfl⟩
        exact List.mem_toFinset.mp ((ih (n-(x-1))).mpr ⟨h, by omega⟩)

def chains (n k : ℕ) := (compositions n).filter (fun a => a.length = k)

lemma chainMem (a : List ℕ) (n k : ℕ) :
    a ∈ chains n k ↔ ((∀ i ∈ a, 1 ≤ i) ∧ a.sum = n) ∧ a.length = k := by
  rw [chains, mem_filter, memC]

lemma chainZero (n : ℕ) : chains n 0 = if n = 0 then {[]} else ∅ := by
  ext a
  rw [chainMem]
  cases a <;> split_ifs <;> simp_all [eq_comm]

lemma chainBound {a : List ℕ} {n k : ℕ} (h : a ∈ chains n (k+1)) :
    a.headD 0 - 1 ∈ range n := by
  rw [chainMem] at h
  cases a with
  | nil => simp at h
  | cons i a =>
    simp only [List.forall_mem_cons, List.sum_cons] at h
    rw [mem_range]
    change i-1 < n
    omega

lemma compCoeff (n k : ℕ) : PowerSeries.coeff n (modes 1 ^ k) =
    ∑ a ∈ chains n k, wordMap a := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, chainZero]
    split_ifs <;> simp [wordMap]
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
      ← Finset.sum_fiberwise_of_maps_to (fun a ha => chainBound (n := n) (k := k) ha) wordMap]
    simp only [ih]
    have e (i : ℕ) : PowerSeries.coeff (i+1) (modes 1) = create (i+1) := by
      simp [modes]
    have z : PowerSeries.coeff 0 (modes 1) = 0 := by simp [modes]
    simp only [e, z, zero_mul, add_zero, Finset.mul_sum, Finset.sum_const_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    apply Finset.sum_bij (fun a _ => (i+1) :: a)
    · intro a ha
      obtain ⟨⟨h,e'⟩,l⟩ := (chainMem _ _ _).mp ha
      rw [mem_filter, chainMem]
      simp only [List.forall_mem_cons, List.sum_cons, List.length_cons, List.headD_cons]
      exact ⟨⟨⟨⟨by omega,h⟩,by omega⟩,by omega⟩,by omega⟩
    · intro a _ b _ hab
      exact (List.cons.inj hab).2
    · intro a ha
      rw [mem_filter, chainMem] at ha
      cases a with
      | nil => simp at ha
      | cons x a =>
        simp only [List.forall_mem_cons, List.sum_cons, List.length_cons, List.headD_cons] at ha
        refine ⟨a, (chainMem _ _ _).mpr ⟨⟨ha.1.1.1.2, by omega⟩, by omega⟩, ?_⟩
        congr 1
        omega
    · intro a _
      exact (wordCons _ _).symm

-- Decreasing words split uniquely into a larger word and a constant suffix.
noncomputable def ordered (r n k : ℕ) : Finset (List ℕ) :=
  ((partitions n).filter (fun a => a.length = k)).filter (fun a => ∀ i ∈ a, r ≤ i)

lemma ordMem {r : ℕ} (hr : 1 ≤ r) (a : List ℕ) (n k : ℕ) :
    a ∈ ordered r n k ↔ (∀ i ∈ a, r ≤ i) ∧ a.Pairwise (· ≥ ·) ∧ a.sum = n ∧ a.length = k := by
  simp only [ordered, partitions, mem_filter, memC]
  constructor
  · rintro ⟨⟨⟨⟨_,s⟩,p⟩,l⟩,h⟩
    exact ⟨h,p,s,l⟩
  · rintro ⟨h,p,s,l⟩
    exact ⟨⟨⟨⟨fun i hi => hr.trans (h i hi),s⟩,p⟩,l⟩,h⟩

lemma peel (r : ℕ) (a : List ℕ) (h : ∀ i ∈ a, r ≤ i) (p : a.Pairwise (· ≥ ·)) :
    ∃ b : List ℕ, (∀ i ∈ b, r+1 ≤ i) ∧ a = b ++ List.replicate (a.count r) r := by
  induction a with
  | nil => exact ⟨[], by simp⟩
  | cons i a ih =>
    rw [List.forall_mem_cons] at h
    rw [List.pairwise_cons] at p
    obtain ⟨b, hb, e⟩ := ih h.2 p.2
    by_cases eq : i = r
    · subst i
      have eb : b = [] := by
        cases b with
        | nil => rfl
        | cons z b =>
          have hz := hb z (by simp)
          have hz' := p.1 z (by rw [e]; simp)
          omega
      rw [eb, List.nil_append] at e
      refine ⟨[], by simp, ?_⟩
      rw [List.count_cons_self, List.replicate_succ, List.nil_append]
      exact congrArg (List.cons r) e
    · refine ⟨i :: b, List.forall_mem_cons.mpr ⟨by omega,hb⟩, ?_⟩
      simp only [List.count_cons_of_ne eq, List.cons_append]
      exact congrArg (List.cons i) e

lemma repsSum (t r : ℕ) : (List.replicate t r).sum = r*t := by
  induction t with
  | zero => simp
  | succ t ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.mul_succ, add_comm]

lemma repsCount {r : ℕ} {b : List ℕ} (h : ∀ i ∈ b, r+1 ≤ i) (t : ℕ) :
    (b ++ List.replicate t r).count r = t := by
  have h0 : b.count r = 0 := List.count_eq_zero.mpr (fun hr => by have := h r hr; omega)
  rw [List.count_append, h0, zero_add]
  simp

lemma ordExtend {r n k t : ℕ} (hr : 1 ≤ r) (ht : t ≤ k) (htn : r*t ≤ n)
    {b : List ℕ} (h : b ∈ ordered (r+1) (n-r*t) (k-t)) :
    b ++ List.replicate t r ∈ (ordered r n k).filter (fun a => a.count r = t) := by
  obtain ⟨hb,p,s,l⟩ := (ordMem (Nat.succ_pos r) _ _ _).mp h
  rw [mem_filter, ordMem hr]
  refine ⟨⟨?_,?_,?_,?_⟩, repsCount hb t⟩
  · intro x hx
    rcases List.mem_append.mp hx with h' | h'
    · exact (Nat.le_succ r).trans (hb x h')
    · exact le_of_eq (List.mem_replicate.mp h').2.symm
  · rw [List.pairwise_append]
    refine ⟨p, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro x hx y hy
    have := hb x hx
    have := (List.mem_replicate.mp hy).2
    omega
  · rw [List.sum_append, repsSum, s, Nat.sub_add_cancel htn]
  · rw [List.length_append, List.length_replicate, l, Nat.sub_add_cancel ht]

lemma ordShrink {r n k t : ℕ} (hr : 1 ≤ r) {a : List ℕ}
    (h : a ∈ (ordered r n k).filter (fun b => b.count r = t)) :
    r*t ≤ n ∧ ∃ b ∈ ordered (r+1) (n-r*t) (k-t), b ++ List.replicate t r = a := by
  rw [mem_filter, ordMem hr] at h
  obtain ⟨⟨ha,p,s,l⟩,c⟩ := h
  obtain ⟨b,hb,e⟩ := peel _ _ ha p
  rw [c] at e
  rw [e, List.sum_append, repsSum] at s
  rw [e, List.length_append, List.length_replicate] at l
  rw [e, List.pairwise_append] at p
  exact ⟨by omega, b, (ordMem (Nat.succ_pos r) _ _ _).mpr ⟨hb,p.1,by omega,by omega⟩,e.symm⟩

lemma wordSuffix (b : List ℕ) (t r : ℕ) :
    wordMap (b ++ List.replicate t r) = wordMap b * create r ^ t := by
  simp [wordMap, List.prod_append]

lemma nAsSum (a : List ℕ) :
    nPart a = ∑ i ∈ range a.length, i * (a[i]?).getD 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold nPart
  apply Finset.sum_congr rfl
  intro i _
  simp [getElem?_pos]

lemma appendStat (b : List ℕ) (r : ℕ) :
    nPart (b ++ [r]) = nPart b + b.length*r := by
  rw [nAsSum, nAsSum, List.length_append, List.length_singleton, sum_range_succ,
    List.getElem?_append_right (le_refl b.length), Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [List.getElem?_append_left (mem_range.mp hi)]

lemma suffixStat (b : List ℕ) (r t : ℕ) :
    nPart (b ++ List.replicate t r) + triNum b.length*r =
      nPart b + triNum (b.length+t)*r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ', ← List.append_assoc, appendStat, List.length_append,
      List.length_replicate, ← add_assoc b.length, triStep, add_mul (triNum _)]
    omega

noncomputable def denQ (N : ℕ) (a : List ℕ) : QT :=
  ∏ i ∈ Icc 1 N, poch (a.count i)

lemma mults {r N : ℕ} {b : List ℕ} (hr : r ∈ Icc 1 N) (hb : ∀ i ∈ b, r+1 ≤ i)
    (t : ℕ) :
    MPart N (b ++ List.replicate t r) = MPart N b + triNum (t+1) ∧
    denQ N (b ++ List.replicate t r) = denQ N b * poch t := by
  have h0 : b.count r = 0 := List.count_eq_zero.mpr (fun h => by have := hb r h; omega)
  have hcount (i : ℕ) (hi : i ∈ (Icc 1 N).erase r) :
      (b ++ List.replicate t r).count i = b.count i := by
    have h := (mem_erase.mp hi).1
    rw [List.count_append]
    simp [List.count_replicate, Ne.symm h]
  constructor
  · unfold MPart multPart
    rw [← sum_erase_add _ _ hr, ← sum_erase_add _ (fun i => (b.count i + 1).choose 2) hr,
      repsCount hb, h0, show Nat.choose (0+1) 2 = 0 by rfl, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hcount i hi]
  · unfold denQ
    rw [← prod_erase_mul _ _ hr, ← prod_erase_mul _ (fun i => poch (b.count i)) hr,
      repsCount hb, h0, pochZero, mul_one]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hcount i hi]

def exponentQ (N r k : ℕ) (a : List ℕ) : ℤ :=
  -(nPart a : ℤ) - (k : ℤ) + (MPart N a : ℤ) + ((r : ℤ)-1) * (triNum k : ℤ)

noncomputable def factorQ (N r k : ℕ) (a : List ℕ) : QT :=
  qVal ^ exponentQ N r k a * (poch k / denQ N a)

lemma binForm (j t : ℕ) :
    binQ j t = qVal ^ ((triNum t : ℤ) - (triNum (j+t) : ℤ)) *
      (poch (j+t) / (poch j * poch t)) := by
  unfold binQ normP
  rw [zpow_sub₀ qNZ, zpow_natCast, zpow_natCast, inv_pow, inv_pow]
  field_simp [qNZ, pochNZ]

lemma factorSuffix {N r j : ℕ} {b : List ℕ} (hr : r ∈ Icc 1 N)
    (hb : ∀ i ∈ b, r+1 ≤ i) (hj : b.length = j) (t : ℕ) :
    factorQ N r (j+t) (b ++ List.replicate t r) =
      binQ j t * factorQ N (r+1) j b := by
  obtain ⟨hm,hd⟩ := mults hr hb t
  have he : exponentQ N r (j+t) (b ++ List.replicate t r) =
      ((triNum t : ℤ) - (triNum (j+t) : ℤ)) + exponentQ N (r+1) j b := by
    have hs := congrArg (fun z : ℕ => (z : ℤ)) (suffixStat b r t)
    rw [hj] at hs
    unfold exponentQ
    rw [hm, triStep]
    push_cast at hs ⊢
    linear_combination -hs
  unfold factorQ
  rw [he, hd, zpow_add₀ qNZ, binForm]
  have hden : denQ N b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => pochNZ _)
  field_simp [pochNZ, hden]

noncomputable def partSum (N r n k : ℕ) : Opr :=
  ∑ a ∈ ordered r n k, factorQ N r k a • wordMap a

lemma coeffBeyond {N r n : ℕ} (hr : N < r) (hn : n ≤ N) (k : ℕ) :
    PowerSeries.coeff n (modes r ^ k) = partSum N r n k := by
  have pos : 1 ≤ r := by omega
  unfold partSum
  cases k with
  | zero =>
    have empty : ordered r n 0 = if n = 0 then {[]} else ∅ := by
      ext a
      rw [ordMem pos]
      cases a <;> split_ifs <;> simp_all [eq_comm]
    rw [empty, pow_zero, PowerSeries.coeff_one]
    split_ifs
    · have hM : MPart N [] = 0 := by
        unfold MPart multPart
        apply sum_eq_zero
        intro i _
        simp
      have hd : denQ N [] = 1 := by simp [denQ, pochZero]
      simp [factorQ, exponentQ, hM, hd, wordMap, triNum, nPart, pochZero]
    · simp
  | succ k =>
    have empty : ordered r n (k+1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a h
      rw [ordMem pos] at h
      cases a with
      | nil => simp at h
      | cons i a =>
        simp only [List.forall_mem_cons, List.sum_cons] at h
        omega
    rw [empty, sum_empty, pow_succ', PowerSeries.coeff_mul]
    apply sum_eq_zero
    intro ij hij
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [modes, PowerSeries.coeff_mk, if_neg (show ¬ r ≤ ij.1 by omega), zero_mul]

lemma sortModes (N d : ℕ) :
    ∀ (r : ℕ), 1 ≤ r → r+d = N+1 → ∀ (n k : ℕ), n ≤ N →
      PowerSeries.coeff n (modes r ^ k) = partSum N r n k := by
  induction d with
  | zero =>
    intro r _ e n k hn
    exact coeffBeyond (by omega) hn k
  | succ d ih =>
    intro r hr e n k hn
    have hcnt (a : List ℕ) (ha : a ∈ ordered r n k) : a.count r ∈ range (k+1) := by
      have hl := ((ordMem hr _ _ _).mp ha).2.2.2
      have hc : a.count r ≤ a.length := List.count_le_length
      rw [mem_range]
      omega
    rw [modeBinomial, map_sum, partSum, ← Finset.sum_fiberwise_of_maps_to hcnt]
    apply Finset.sum_congr rfl
    intro t ht
    have htk : t ≤ k := Nat.le_of_lt_succ (mem_range.mp ht)
    rw [groupedCoeff]
    split_ifs with htn
    · rw [ih (r+1) (by omega) (by omega) (n-r*t) (k-t) (by omega),
        partSum, sum_mul, smul_sum]
      apply Finset.sum_bij (fun b _ => b ++ List.replicate t r)
      · intro b hb
        exact ordExtend hr htk htn hb
      · intro a _ b _ h
        exact List.append_cancel_right h
      · intro a ha
        obtain ⟨b,hb,e'⟩ := (ordShrink hr ha).2
        exact ⟨b,hb,e'⟩
      · intro b hb
        obtain ⟨h,_,_,hl⟩ := (ordMem (Nat.succ_pos r) _ _ _).mp hb
        have fac := factorSuffix (N := N) (mem_Icc.mpr ⟨hr, by omega⟩) h hl t
        rw [Nat.sub_add_cancel htk] at fac
        rw [wordSuffix, fac, smul_mul_assoc, smul_smul]
    · symm
      apply Finset.sum_eq_zero
      intro a ha
      exact (htn (ordShrink hr ha).1).elim

theorem prove_claim_7 : Audit.A3257.claim_7 := by
  intro n k h
  have e : ordered 1 n k = (partitions n).filter (fun a => a.length = k) := by
    apply Finset.filter_true_of_mem
    intro a ha
    exact ((memC a n).mp ((mem_filter.mp (mem_filter.mp ha).1).1)).1
  have iden := sortModes n n 1 le_rfl (by omega) n k le_rfl
  rw [compCoeff, partSum, e] at iden
  have result := congrArg (fun L : Opr => L 1) iden
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, wordAct] at result
  rw [Audit.A3257.prove_claim_8 n k h]
  change (∑ a ∈ chains n k, CComp qVal a) = _
  rw [result]
  apply Finset.sum_congr rfl
  intro a _
  simp only [factorQ, exponentQ, Nat.cast_one, sub_self, zero_mul, add_zero]
  rfl

end Sub.S8355
