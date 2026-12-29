import Audit.A3828
import Audit.A3828s3
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10799

open Audit.A3828 Audit.A3828s3 Filter Topology Matrix Finset
open scoped BigOperators MatrixOrder ComplexOrder
variable {d n r : ℕ}

private theorem moveSet (S T : Finset (Fin n)) (h : S.card = T.card) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, e i ∈ T ↔ i ∈ S := by
  let l : {i // i ∈ S} ≃ {i // i ∈ T} := Fintype.equivOfCardEq (by simpa using h)
  let r : {i // i ∉ S} ≃ {i // i ∉ T} := Fintype.equivOfCardEq (by
    simp [Fintype.card_subtype_compl, h])
  let s := Equiv.sumCompl (fun i => i ∈ S)
  refine ⟨s.symm.trans ((Equiv.sumCongr l r).trans (Equiv.sumCompl (fun i => i ∈ T))), ?_⟩
  intro i
  obtain ⟨u, rfl⟩ := s.surjective i
  cases u with
  | inl a =>
    rw [Equiv.trans_apply, s.symm_apply_apply]
    exact iff_of_true (l a).property a.property
  | inr a =>
    rw [Equiv.trans_apply, s.symm_apply_apply]
    exact iff_of_false (r a).property a.property

private theorem chooseTwo (k : ℕ) (h : 2 ≤ k) (h' : k+2 ≤ n) :
    n.choose 2 ≤ n.choose k := by
  have half (j : ℕ) (h₀ : 2 ≤ j) (h₁ : j ≤ n/2) : n.choose 2 ≤ n.choose j := by
    induction j, h₀ using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hk : k ≤ n/2
  · exact half k h hk
  · rw [← Nat.choose_symm (show k ≤ n by omega)]
    exact half _ (by omega) (by omega)

private theorem orbitSize {p : Fin d → ℝ} {δ : ℝ} {w : Fin n → Fin d}
    (hw : w ∈ bsSupportedFrequencyWindow p n δ) (a : Fin d)
    (ha : 2 ≤ bsFrequencyCount w a) (hb : bsFrequencyCount w a + 2 ≤ n) :
    n.choose 2 ≤ (bsSupportedFrequencyWindow p n δ).card := by
  let pos (x : Fin n → Fin d) := univ.filter fun i => x i = a
  have ce : (pos w).card = bsFrequencyCount w a := card_filter _ _
  refine (chooseTwo _ ha hb).trans ?_
  have eq : (powersetCard (pos w).card (univ : Finset (Fin n))).card =
      n.choose (bsFrequencyCount w a) := by simp [ce]
  rw [← eq]
  apply card_le_card_of_surjOn pos
  intro S hS
  obtain ⟨e, he⟩ := moveSet S (pos w) (mem_powersetCard.mp hS).2
  have ct (b : Fin d) : bsFrequencyCount (w ∘ e) b = bsFrequencyCount w b :=
    Equiv.sum_comp e (fun i => if w i = b then 1 else (0:ℕ))
  refine ⟨w ∘ e, ?_, ?_⟩
  · simpa only [Finset.mem_coe, bsSupportedFrequencyWindow, mem_filter, mem_univ, ct] using hw
  · ext i
    simpa [pos] using he i

private theorem editTwo (w : Fin n → Fin d) (a b : Fin d) (ha : 2 ≤ bsFrequencyCount w a) :
    ∃ v : Fin n → Fin d, ∀ c, bsFrequencyCount v c + (if a = c then 2 else 0) =
                              bsFrequencyCount w c + (if b = c then 2 else 0) := by
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq
    (show 2 ≤ (univ.filter fun i => w i = a).card by rw [card_filter]; exact ha)
  let v := fun i => if i ∈ T then b else w i
  refine ⟨v, fun c => ?_⟩
  have mv (i : Fin n) : (if v i = c then 1 else 0 : ℕ) +
      (if i ∈ T then (if a=c then 1 else 0) else 0) =
      (if w i = c then 1 else 0) + (if i ∈ T then (if b=c then 1 else 0) else 0) := by
    by_cases hi : i ∈ T
    · simp [v,hi,(mem_filter.mp (hT hi)).2,add_comm]
    · simp [v,hi]
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => mv i)
  have ec (m : ℕ) : (∑ i, if i ∈ T then m else 0) = 2*m := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, ht, smul_eq_mul]
  simpa only [bsFrequencyCount, sum_add_distrib, ec, mul_ite, mul_one, mul_zero] using eq

private theorem totalFreq (w : Fin n → Fin d) : ∑ a, bsFrequencyCount w a = n := by
  simp only [bsFrequencyCount]
  rw [sum_comm]
  simp

private theorem twoBound {p : Fin d → ℝ} (hp : bsProbability p)
    {a b : Fin d} (hab : a ≠ b) : p a + p b ≤ 1 := by
  rw [← hp.2, ← sum_pair (f:=p) hab]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hp.1 i

private theorem windowSize {p : Fin d → ℝ} (hp : bsProbability p) {δ : ℝ}
    (hn : d < n) (hn' : 5 ≤ n)
    (hs : ∀ a, ∃ b, a ≠ b ∧ 4 ≤ p b * n)
    (hw : (bsSupportedFrequencyWindow p n δ).Nonempty) :
    n.choose 2 ≤ (bsSupportedFrequencyWindow p n δ).card := by
  obtain ⟨w, hw⟩ := hw
  have hh := (mem_filter.mp hw).2
  have hm : ∃ a, 2 ≤ bsFrequencyCount w a := by
    by_contra! h
    have hin := sum_le_sum (s := univ)
      (fun i _ => show bsFrequencyCount w i ≤ 1 from Nat.le_of_lt_succ (h i))
    simp [totalFreq] at hin
    omega
  obtain ⟨a, ha⟩ := hm
  by_cases ok : bsFrequencyCount w a + 2 ≤ n
  · exact orbitSize hw a ha ok
  obtain ⟨b, ab, hb⟩ := hs a
  have lb : bsFrequencyCount w b ≤ 1 ∧ bsFrequencyCount w a ≤ n := by
    have hh' : bsFrequencyCount w a + bsFrequencyCount w b ≤ n := by
      calc
        _ = ∑ i ∈ ({a,b} : Finset _), bsFrequencyCount w i := (sum_pair ab).symm
        _ ≤ ∑ i, bsFrequencyCount w i := sum_le_sum_of_subset (subset_univ _)
        _ = n := totalFreq w
    omega
  have pa : p a ≠ 0 := by
    intro e
    have hh' := hh a
    rw [ite_eq_left e] at hh'
    omega
  have pb : p b ≠ 0 := by intro e; rw [e, zero_mul] at hb; norm_num at hb
  have ua := hh a
  have ub := hh b
  rw [ite_eq_right pa, abs_lt] at ua
  rw [ite_eq_right pb, abs_lt] at ub
  obtain ⟨v, hv⟩ := editTwo w a b ha
  have ea : bsFrequencyCount v a + 2 = bsFrequencyCount w a := by simpa [ab.symm] using hv a
  have eb : bsFrequencyCount v b = bsFrequencyCount w b + 2 := by simpa [ab] using hv b
  refine orbitSize (w:=v) ?_ a (by omega) (by omega)
  apply mem_filter.mpr
  refine ⟨mem_univ _, fun c => ?_⟩
  by_cases ac : a = c
  · subst c
    rw [ite_eq_right pa, abs_lt]
    have t := mul_le_mul_of_nonneg_right (twoBound hp ab) (Nat.cast_nonneg (α:=ℝ) n)
    have w₁ : (n:ℝ) ≤ bsFrequencyCount w a + (1:ℝ) := by exact_mod_cast (show n ≤ bsFrequencyCount w a + 1 by omega)
    have e₁ : (bsFrequencyCount v a:ℝ) + 2 = bsFrequencyCount w a := by exact_mod_cast ea
    constructor <;> linarith
  by_cases bc : b = c
  · subst c
    rw [ite_eq_right pb, abs_lt]
    have w₂ : (bsFrequencyCount w b:ℝ) ≤ 1 := by exact_mod_cast lb.1
    have e₂ : (bsFrequencyCount v b:ℝ) = bsFrequencyCount w b + (2:ℝ) := by exact_mod_cast eb
    constructor <;> linarith
  have ec : bsFrequencyCount v c = bsFrequencyCount w c := by simpa [ac,bc] using hv c
  rw [ec]
  exact hh c

private theorem forcedAtom {p : Fin d → ℝ} (hp : bsProbability p)
    {u : ℕ → ℝ} {L : ℝ} (hne : bsEventuallyNonemptyWindows p u)
    (ht : Tendsto (fun n : ℕ => ((bsSupportedFrequencyWindow p n (u n)).card:ℝ) / n)
      atTop (𝓝 L)) : ∃ a, p a = 1 := by
  by_contra! h
  have hlarge : ∀ᶠ n : ℕ in atTop, ∀ a, ∃ b, a ≠ b ∧ 4 ≤ p b * n := by
    rw [eventually_all]
    intro a
    have ex : ∃ b, a ≠ b ∧ 0 < p b := by
      by_contra! hn
      apply h a
      rw [← hp.2, sum_eq_single a]
      · intro b _ hb
        exact le_antisymm (hn b hb.symm) (hp.1 b)
      · simp
    obtain ⟨b, ab, hb⟩ := ex
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (4 / p b))] with n h₁
    exact ⟨b, ab, by rw [mul_comm]; exact (div_le_iff₀ hb).mp h₁⟩
  have hgt := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*(L+1)+1))
  obtain ⟨n, hw, hs, hn, hn', hu, hb⟩ :=
    (show ∀ᶠ n : ℕ in atTop, (bsSupportedFrequencyWindow p n (u n)).Nonempty ∧
      (∀ a, ∃ b, a ≠ b ∧ 4 ≤ p b * n) ∧ d < n ∧ 5 ≤ n ∧
      ((bsSupportedFrequencyWindow p n (u n)).card:ℝ) / n < L+1 ∧
      2*(L+1)+1 ≤ (n:ℝ) from
        hne.and (hlarge.and ((eventually_gt_atTop d).and ((eventually_ge_atTop 5).and
          ((ht.eventually_lt_const (by linarith : L < L+1)).and hgt))))).exists
  have he : (n.choose 2:ℝ) ≤ (bsSupportedFrequencyWindow p n (u n)).card := by
    exact_mod_cast windowSize hp hn hn' hs hw
  rw [Nat.cast_choose_two] at he
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  linarith [(div_lt_iff₀ pn).mp hu, mul_le_mul_of_nonneg_left hb pn.le]

private theorem atomLaw {p : Fin d → ℝ} (hp : bsProbability p) {a : Fin d} (ha : p a = 1) (b : Fin d) :
    p b = if a=b then 1 else 0 := by
  split
  · exact ‹a=b› ▸ ha
  · exact le_antisymm (by linarith [twoBound hp ‹a≠b›]) (hp.1 _)

private theorem sameSeq {p : Fin d → ℝ} (hp : bsProbability p) (n : ℕ) (δ : ℝ) :
    typicalSeqs d n p δ = bsSupportedFrequencyWindow p n δ := by
  classical
  ext w
  simp only [typicalSeqs, bsSupportedFrequencyWindow, mem_filter, mem_univ, true_and,
    bsFrequencyCount, ← card_filter]
  constructor
  · rintro ⟨ha, hb⟩ i
    split
    · apply card_eq_zero.mpr
      ext j
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro e
      have := ha j
      rw [e, ‹p i = 0›] at this
      exact lt_irrefl _ this
    · exact hb i ((hp.1 i).lt_of_ne (Ne.symm ‹p i ≠ 0›))
  · intro h
    constructor
    · intro j
      apply (hp.1 _).lt_of_ne
      intro e
      have ht := h (w j)
      rw [ite_eq_left e.symm] at ht
      apply (lt_irrefl (0:ℕ))
      exact (card_pos.mpr (show (univ.filter (fun i => w i = w j)).Nonempty from
        ⟨j, mem_filter.mpr ⟨mem_univ j, rfl⟩⟩)).trans_le ht.le
    · intro i hi
      simpa [hi.ne'] using h i

private theorem onlyWord {p : Fin d → ℝ} (hp : bsProbability p) {a : Fin d} (ha : p a = 1)
    (hn : 0 < n) :
    bsSupportedFrequencyWindow p n 1 = {fun _ => a} := by
  classical
  rw [← sameSeq hp]
  ext w
  simp only [typicalSeqs, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    funext i
    by_contra hn'
    have := h.1 i
    rw [atomLaw hp ha, ite_eq_right (Ne.symm hn')] at this
    exact lt_irrefl _ this
  · intro h
    subst w
    refine ⟨fun _ => by simp [ha], ?_⟩
    intro i hi
    have eq : a = i := by
      by_contra g
      simp [atomLaw hp ha, g] at hi
    subst i
    simp [ha,hn]

variable {I : Type} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type) := Matrix I I ℂ
private def ortho (v : I → I → ℂ) : Prop :=
  ∀ i j, (∑ k, star (v i k) * v j k) = if i = j then 1 else 0

private theorem splitMatrix {A : Mat I} {v : I → I → ℂ} {p : I → ℝ}
    (hv : IsEigenDecomp A v p) :
    (Matrix.of (fun i j => v j i))ᴴ * (Matrix.of (fun i j => v j i)) = 1 ∧
    A = Matrix.of (fun i j => v j i) * diagonal (fun i => (p i:ℂ)) *
      (Matrix.of (fun i j => v j i))ᴴ := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, hv.1 i j, Matrix.one_apply]
  · ext i j
    rw [hv.2.1, Matrix.mul_apply]
    simp only [mul_diagonal, conjTranspose_apply, Matrix.of_apply, mul_comm (v _ _) ((_ : ℝ):ℂ)]

private theorem canonical {A : Mat I} (hp : A.PosSemidef) :
    ∃ v, IsEigenDecomp A v hp.1.eigenvalues := by
  let U := hp.1.eigenvectorUnitary
  refine ⟨fun i j => U.val j i, ?_, ?_, hp.eigenvalues_nonneg⟩
  · intro i j
    have e : U.valᴴ * U.val = 1 := U.property.1
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun e i) j
  · intro i j
    have e : A = U.val * diagonal (fun i => (hp.1.eigenvalues i : ℂ)) * U.valᴴ :=
      hp.1.spectral_theorem
    rw [congrFun (congrFun e i) j, Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    rw [mul_diagonal, conjTranspose_apply, mul_comm (U.val i k)]

private theorem decompRoots {A : Mat I} {v : I → I → ℂ} {p : I → ℝ}
    (h : IsEigenDecomp A v p) :
    univ.val.map p = A.charpoly.roots.map Complex.re := by
  obtain ⟨hu,hd⟩ := splitMatrix h
  rw [hd, charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul,
    charpoly_diagonal, Polynomial.roots_prod]
  · simp [Multiset.map_map]
  · simp [prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem entropyFixed {A : Mat I} {v w : I → I → ℂ} {p q : I → ℝ}
    (hp : IsEigenDecomp A v p) (hq : IsEigenDecomp A w q) :
    bsDiscreteEntropy p = bsDiscreteEntropy q := by
  have eq := (decompRoots hp).trans (decompRoots hq).symm
  have e := congrArg (fun s => (Multiset.map (fun x => x * bsLogTwo x) s).sum) eq
  rw [Multiset.map_map, Multiset.map_map] at e
  exact congrArg Neg.neg e

private theorem vnFixed {A : Mat I} {v : I → I → ℂ} {p : I → ℝ}
    (hp : IsEigenDecomp A v p) : vnEntropy A = bsDiscreteEntropy p := by
  classical
  have same (q : I → ℝ) :
      -(∑ i, if q i = 0 then 0 else q i * (Real.log (q i) / Real.log 2)) = bsDiscreteEntropy q := by
    unfold bsDiscreteEntropy bsLogTwo
    congr 1
    exact sum_congr rfl fun i _ => by by_cases hi : q i = 0 <;> simp [hi]
  unfold vnEntropy
  conv_rhs => rw [← csInf_singleton (bsDiscreteEntropy p)]
  congr 1
  ext x
  constructor
  · rintro ⟨w,q,hq,rfl⟩
    exact (same q).trans (entropyFixed hq hp)
  · rintro (rfl : x = _)
    exact ⟨v,p,hp,(same p).symm⟩

private theorem bsFixed {A : Mat I} {v : I → I → ℂ} {p : I → ℝ}
    (hp : IsEigenDecomp A v p) : bsVonNeumannEntropy A = bsDiscreteEntropy p := by
  have hs : A.PosSemidef := by
    rw [(splitMatrix hp).2]
    exact (posSemidef_diagonal_iff.mpr (fun i => by
      exact Complex.nonneg_iff.mpr ⟨hp.2.2 i,rfl⟩)).mul_mul_conjTranspose_same _
  obtain ⟨u,hu⟩ := canonical hs
  rw [bsVonNeumannEntropy, dite_eq_left hs.1]
  exact entropyFixed hu hp

private theorem orthoPower {v : Fin d → Fin d → ℂ} (hv : ortho v) (n : ℕ) :
    ortho (ketProd (n:=n) v) := by
  intro a b
  have h : (∑ s : Fin n → Fin d, star (ketProd v a s) * ketProd v b s) =
      ∏ i, ∑ j, star (v (a i) j) * v (b i) j := by
    rw [Fintype.prod_sum (κ:=fun _ => Fin d)]
    simp only [ketProd, star_prod, prod_mul_distrib]
  rw [h]
  unfold ortho at hv
  simp only [hv]
  by_cases eq : a=b
  · simp [eq]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp eq
    rw [ite_eq_right eq]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem dimWord {v : Fin d → Fin d → ℂ} (hv : ortho v) (p : Fin d → ℝ)
    (n : ℕ) (δ : ℝ) : Module.finrank ℂ (typicalSubspace d n v p δ) =
    (typicalSeqs d n p δ).card := by
  classical
  let S := typicalSeqs d n p δ
  let f : S → (Fin n → Fin d) → ℂ := fun x => ketProd v x.val
  have li : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have ht := congrArg (fun x => ∑ j, star (f i j) * x j) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, sum_const_zero,
      Finset.mul_sum] at ht
    rw [sum_comm] at ht
    have he (k : S) : ∑ j, star (f i j) * (g k * f k j) =
        if i=k then g k else 0 := by
      simp_rw [mul_left_comm (star (f i _)) (g k)]
      rw [← Finset.mul_sum, show (∑ j, star (f i j) * f k j) =
        if i.val = k.val then 1 else 0 from orthoPower hv n i.val k.val]
      simp [mul_ite]
    simpa only [he, sum_ite_eq, mem_univ, ite_true] using ht
  have hh : typicalSubspace d n v p δ = Submodule.span ℂ (Set.range f) := by
    unfold typicalSubspace
    congr 1
    ext y
    exact ⟨fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩, fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩⟩
  rw [hh, finrank_span_eq_card li, Fintype.card_coe]

private theorem asPSD {J : Type} [Fintype J] {A : Mat J} :
    IsPosSemidefMat A ↔ A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  have eq (x : J → ℂ) :
      (∑ i, ∑ j, star (x i) * A i j * x j) = star x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  constructor
  · rintro ⟨he,hp⟩
    have hh : A.IsHermitian := Matrix.ext fun i j => (he i j).symm
    refine ⟨hh, fun x => Complex.nonneg_iff.mpr ⟨?_, (hh.im_star_dotProduct_mulVec_self x).symm⟩⟩
    rw [← eq]
    exact hp x
  · rintro ⟨he,hp⟩
    refine ⟨fun i j => (congrFun (congrFun he.eq i) j).symm, fun x => ?_⟩
    rw [eq]
    exact (Complex.nonneg_iff.mp (hp x)).1

private theorem specProb {A : Mat (Fin d)} {v : Fin d → Fin d → ℂ} {p : Fin d → ℝ}
    (hd : A.trace = 1) (hv : IsEigenDecomp A v p) : bsProbability p := by
  obtain ⟨hu, ha⟩ := splitMatrix hv
  rw [ha, trace_mul_cycle, hu, Matrix.one_mul, trace_diagonal, ← Complex.ofReal_sum] at hd
  exact ⟨hv.2.2, Complex.ofReal_injective (by simpa using hd)⟩

private noncomputable def weights (p : Fin d → ℝ) (n : ℕ) (a : Fin n → Fin d) : ℝ :=
  ∏ j, p (a j)
private noncomputable def tensor (A : Mat (Fin d)) (n : ℕ) : Mat (Fin n → Fin d) :=
  fun x y => ∏ j, A (x j) (y j)

private theorem tensorEigen {A : Mat (Fin d)} {v : Fin d → Fin d → ℂ} {p : Fin d → ℝ}
    (hv : IsEigenDecomp A v p) (n : ℕ) :
    IsEigenDecomp (tensor A n) (ketProd v) (weights p n) := by
  refine ⟨orthoPower hv.1 n, fun a b => ?_, fun i => prod_nonneg fun j _ => hv.2.2 _⟩
  unfold tensor
  simp_rw [hv.2.1]
  rw [Fintype.prod_sum (κ:=fun _ => Fin d)]
  simp only [weights, ketProd, Complex.ofReal_prod, star_prod, prod_mul_distrib]

private theorem tensorH {p : Fin d → ℝ} (hp : bsProbability p) (n : ℕ) :
    bsDiscreteEntropy (weights p n) = n * bsDiscreteEntropy p := by
  let f (i j : Fin n) (a : Fin d) := p a * if j=i then bsLogTwo (p a) else 1
  have fi (i : Fin n) (x : Fin n → Fin d) :
      ∏ j, f i j (x j) = weights p n x * bsLogTwo (p (x i)) := by
    unfold f weights
    rw [prod_mul_distrib]
    simp
  have row (x : Fin n → Fin d) :
      weights p n x * bsLogTwo (weights p n x) = ∑ i, ∏ j, f i j (x j) := by
    simp_rw [fi]
    rw [← Finset.mul_sum]
    by_cases hx : weights p n x = 0
    · simp [hx]
    have he : ∀ j ∈ univ, p (x j) ≠ 0 := prod_ne_zero_iff.mp hx
    simp only [weights, bsLogTwo, Real.log_prod he, sum_div]
  have col (i : Fin n) :
      (∑ x : Fin n → Fin d, ∏ j, f i j (x j)) = ∑ a, p a * bsLogTwo (p a) := by
    rw [← Fintype.prod_sum (f:=f i)]
    rw [prod_eq_single i]
    · simp [f]
    · intro j _ ne
      simp [f, ne, hp.2]
    · simp
  unfold bsDiscreteEntropy
  simp_rw [row]
  rw [sum_comm]
  simp [col]

private theorem bsTensorEntropy {A : Mat (Fin d)} (hp : A.PosSemidef) (ht : A.trace = 1)
    (n : ℕ) : bsVonNeumannEntropy (tensor A n) = n * bsVonNeumannEntropy A := by
  obtain ⟨v,hv⟩ := canonical hp
  rw [bsFixed (tensorEigen hv n), tensorH (specProb ht hv), bsFixed hv]

private theorem vonTensorEntropy {A : Mat (Fin d)} (hp : A.PosSemidef) (ht : A.trace = 1)
    (n : ℕ) : vnEntropy (tensor A n) = n * vnEntropy A := by
  obtain ⟨v,hv⟩ := canonical hp
  rw [vnFixed (tensorEigen hv n), tensorH (specProb ht hv), vnFixed hv]

private theorem traceOut {A : Mat (Fin d)} (N : BsChannel d r)
    (ht : A.trace = 1) : (bsKrausApply N A).trace = 1 := by
  unfold bsKrausApply
  rw [trace_sum]
  simp_rw [trace_mul_cycle _ A]
  rw [← trace_sum, ← Matrix.sum_mul, N.complete, Matrix.one_mul, ht]

private theorem cpOut {A : Mat (Fin d)} {Φ : Mat (Fin d) →ₗ[ℂ] Mat (Fin r)}
    (hc : IsCompletelyPositive Φ) (hp : A.PosSemidef) : (Φ A).PosSemidef := by
  let M : Mat (Fin d × Fin 1) := A.submatrix Prod.fst Prod.fst
  have hs : IsPosSemidefMat M := asPSD.mpr (hp.submatrix _)
  exact (asPSD.mp (hc 1 M hs)).submatrix (fun i => (i, (0:Fin 1)))

private theorem diagAtom {p : Fin d → ℝ} (hp : bsProbability p) :
    IsEigenDecomp (bsDiagonalDensity p) (fun i j => if i=j then 1 else 0) p := by
  refine ⟨fun i j => ?_, fun a b => ?_, hp.1⟩
  · simp [mul_ite]
  · simp [bsDiagonalDensity, diagonal_apply, mul_ite, eq_comm]
    split <;> simp_all

private theorem firstPower (N : BsChannel d r) (A : Mat (Fin d)) (n : ℕ) :
    bsKrausApplyPower N n (tensor A n) = tensor (bsKrausApply N A) n := by
  ext x y
  simp only [bsKrausApplyPower, tensor, bsKrausApply, Matrix.sum_apply, Matrix.mul_apply,
    bsTensorKrausOperator, conjTranspose_apply, star_prod]
  rw [Fintype.prod_sum (κ:=fun _ => Fin N.count)]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.prod_sum (κ:=fun _ => Fin d)]
  refine sum_congr rfl fun b _ => ?_
  rw [prod_mul_distrib, Fintype.prod_sum (κ:=fun _ => Fin d)]
  simp only [prod_mul_distrib]

private theorem oneMatrix {A : Mat (Fin d)} (Φ : Mat (Fin d) →ₗ[ℂ] Mat (Fin r))
    (a b : Fin r) : Φ A a b =
    ∑ i, ∑ j, A i j * Φ (fun u v => if u=i ∧ v=j then 1 else 0) a b := by
  have e : A = ∑ i, ∑ j, A i j • Matrix.of (fun (u v : Fin d) => if u=i ∧ v=j then (1:ℂ) else 0) := by
    ext x y
    simp [Matrix.sum_apply, Matrix.of_apply, ite_and, mul_ite]
  conv_lhs => rw [e]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

private theorem secondPower (Φ : Mat (Fin d) →ₗ[ℂ] Mat (Fin r)) (A : Mat (Fin d)) (n : ℕ) :
    tensorPowMap n Φ (tensor A n) = tensor (Φ A) n := by
  ext x y
  unfold tensorPowMap tensor
  simp_rw [oneMatrix (A:=A) Φ]
  rw [Fintype.prod_sum (κ:=fun _ => Fin d)]
  apply sum_congr rfl
  intro a _
  rw [Fintype.prod_sum (κ:=fun _ => Fin d)]
  simp only [prod_mul_distrib]

private theorem projectorFirst {p : Fin d → ℝ} (hp : bsProbability p) {a : Fin d}
    (ha : p a = 1) (hn : 0 < n) :
    bsNormalizedFrequencyProjector p n 1 = tensor (bsDiagonalDensity p) n := by
  classical
  ext x y
  simp only [bsNormalizedFrequencyProjector, onlyWord hp ha hn, card_singleton, Nat.cast_one,
    inv_one, mem_singleton, tensor, bsDiagonalDensity, diagonal_apply]
  by_cases eq : x = y
  · subst y
    by_cases h : x = (fun _ => a)
    · simp [h,ha]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      simp only [ite_true, ite_eq_right h]
      exact (prod_eq_zero (mem_univ i) (by simp [atomLaw hp ha,Ne.symm hi])).symm
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
    rw [ite_eq_right eq]
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

private theorem projectorSecond {A : Mat (Fin d)} {v : Fin d → Fin d → ℂ}
    {p : Fin d → ℝ} (hv : IsEigenDecomp A v p) (hp : bsProbability p) {a : Fin d}
    (ha : p a = 1) (hn : 0 < n) : piMatrix d n v p 1 = tensor A n := by
  classical
  have h (i j) : A i j = v a i * star (v a j) := by
    rw [hv.2.1, sum_eq_single a]
    · simp [ha]
    · intro k _ hk
      simp [atomLaw hp ha,Ne.symm hk]
    · simp
  have eq : projMatrix d n v p 1 =
      (fun i j => ketProd v (fun _ => a) i * star (ketProd v (fun _ => a) j)) := by
    unfold projMatrix
    rw [sameSeq hp, onlyWord hp ha hn]
    change (∑ α ∈ ({fun _ => a} : Finset (Fin n → Fin d)), Matrix.of
      (fun s t => ketProd v α s * star (ketProd v α t))) = _
    rw [Finset.sum_singleton]
    rfl
  ext i j
  simp only [piMatrix, dimWord hv.1 p, sameSeq hp, onlyWord hp ha hn,
    card_singleton, Nat.cast_one, div_one, one_mul, eq,
    ketProd, star_prod, tensor, h, prod_mul_distrib]

private theorem firstDensity {p : Fin d → ℝ} (hp : bsProbability p) :
    (bsDiagonalDensity p).PosSemidef ∧ (bsDiagonalDensity p).trace = 1 := by
  constructor
  · exact posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨hp.1 i,rfl⟩
  · rw [bsDiagonalDensity, trace_diagonal, ← Complex.ofReal_sum, hp.2, Complex.ofReal_one]

private theorem entropyZero {p : Fin d → ℝ} (hp : bsProbability p) {a : Fin d}
    (ha : p a = 1) : bsDiscreteEntropy p = 0 := by
  simp [bsDiscreteEntropy, bsLogTwo, atomLaw hp ha, ite_mul]

private theorem limFirst {p : Fin d → ℝ} (hp : bsProbability p) {a : Fin d}
    (ha : p a = 1) (N : BsChannel d r) : bsOutputEntropyLimit N p (fun _ => 1) := by
  obtain ⟨hd,ht⟩ := firstDensity hp
  have ps : (bsKrausApply N (bsDiagonalDensity p)).PosSemidef :=
    Matrix.posSemidef_sum _ (fun j _ => hd.mul_mul_conjTranspose_same (N.operators j))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [projectorFirst hp ha hn, firstPower, bsTensorEntropy ps (traceOut N ht)]
  exact (mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)).symm

private theorem limSecond {A : Mat (Fin d)} {v : Fin d → Fin d → ℂ}
    {p : Fin d → ℝ} (hd : IsDensityMat A) (hv : IsEigenDecomp A v p)
    {a : Fin d} (ha : p a = 1) {Φ : Mat (Fin d) →ₗ[ℂ] Mat (Fin r)}
    (ht : IsTracePreserving Φ) (hc : IsCompletelyPositive Φ) :
    Tendsto (fun n : ℕ => (1 / (n:ℝ)) * vnEntropy (tensorPowMap n Φ (piMatrix d n v p 1)))
      atTop (𝓝 (vnEntropy (Φ A))) := by
  have ps := cpOut hc (asPSD.mp hd.1)
  have tr : (Φ A).trace = 1 := (ht A).trans hd.2
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [projectorSecond hv (specProb hd.2 hv) ha hn, secondPower, vonTensorEntropy ps tr]
  field_simp

private def ident (d : ℕ) : BsChannel d d where
  count := 1
  operators := fun _ => 1
  complete := by simp

private theorem toLinear (h : Audit.A3828.claim_3) : Audit.A3828s3.claim_1 := by
  intro d r m A N E hd tn cn te ce
  obtain ⟨v,hv⟩ := canonical (asPSD.mp hd.1)
  let p := (asPSD.mp hd.1).1.eigenvalues
  have hp : bsProbability p := specProb hd.2 hv
  obtain ⟨u,_,ne,lim,_⟩ := h d d d p (ident d) (ident d) hp
  obtain ⟨a,ha⟩ := forcedAtom hp ne lim
  refine ⟨v,p,fun _ => 1,hv,?_,?_,limSecond hd hv ha tn cn,limSecond hd hv ha te ce⟩
  · intro n hn
    rw [sameSeq hp, onlyWord hp ha hn]
    exact ⟨one_pos,singleton_nonempty _⟩
  · rw [vnFixed hv, entropyZero hp ha]
    apply tendsto_one_div_atTop_nhds_zero_nat.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [dimWord hv.1, sameSeq hp, onlyWord hp ha hn]

private theorem toKraus (h : Audit.A3828s3.claim_1) : Audit.A3828.claim_3 := by
  intro d r m p N E hp
  let A := bsDiagonalDensity p
  let U : Mat (Fin d) →ₗ[ℂ] Mat (Fin d) := LinearMap.id
  have cp : IsCompletelyPositive U := fun _ _ hs => hs
  have tp : IsTracePreserving U := fun _ => rfl
  obtain ⟨ps,tr⟩ := firstDensity hp
  obtain ⟨v,q,u,hv,non,lim,_⟩ := h d d d A U U ⟨asPSD.mpr ps,tr⟩ tp cp tp cp
  have hq := specProb tr hv
  have hw : bsEventuallyNonemptyWindows q u := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← sameSeq hq]
    exact (non n hn).2
  have hl : Tendsto (fun n : ℕ => ((bsSupportedFrequencyWindow q n (u n)).card:ℝ) / n)
      atTop (𝓝 (vnEntropy A)) := by
    simpa only [dimWord hv.1, sameSeq hq, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using lim
  obtain ⟨i,hi⟩ := forcedAtom hq hw hl
  have e : univ.val.map q = univ.val.map p :=
    (decompRoots hv).trans (decompRoots (diagAtom hp)).symm
  have mem : (1:ℝ) ∈ univ.val.map p := by
    rw [← e]
    exact Multiset.mem_map.mpr ⟨i,by simp,hi⟩
  obtain ⟨a,_,ha⟩ := Multiset.mem_map.mp mem
  refine ⟨fun _ => 1, fun _ _ => one_pos, ?_, ?_, limFirst hp ha N, limFirst hp ha E⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [onlyWord hp ha hn]
    exact singleton_nonempty _
  · rw [entropyZero hp ha]
    apply tendsto_one_div_atTop_nhds_zero_nat.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [onlyWord hp ha hn]

theorem solution : Audit.A3828.claim_3 ↔ Audit.A3828s3.claim_1 :=
  ⟨toLinear, toKraus⟩

end Sub.S10799
