import Mathlib
import Audit.A6035

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11058

open Audit.A6035 Matrix Finset
open scoped Classical Fin.CommRing

-- The odd circulant lemmas through oddDeterminant are reused from our previous submission 7943 for Lemma 2.2.
abbrev HalfIx (n : ℕ) := Fin (n / 2)
abbrev FullIx (n : ℕ) := (HalfIx n ⊕ HalfIx n) ⊕ Unit

def posIx {n : ℕ} (i : HalfIx n) : Fin n := ⟨i.val+1,by have := i.isLt; unfold HalfIx at i; omega⟩

theorem posInject {n : ℕ} : Function.Injective (posIx (n := n)) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  exact Nat.add_right_cancel he

theorem posNonzero {n : ℕ} [NeZero n] (i : HalfIx n) : posIx i ≠ 0 := by
  intro h
  exact Nat.succ_ne_zero _ (Fin.val_eq_zero_iff.mpr h)

theorem posSeparated {n : ℕ} [NeZero n] (hn : Odd n) (i j : HalfIx n) : posIx i ≠ -posIx j := by
  intro h
  have he := congrArg Fin.val h
  rw [Fin.val_neg, ite_eq_right (posNonzero _)] at he
  change i.val + 1 = n - (j.val+1) at he
  obtain ⟨m,hm⟩ := hn
  have hi : i.val < n/2 := i.isLt
  have hj : j.val < n/2 := j.isLt
  omega

theorem signedIndex {n : ℕ} [NeZero n] (x : Fin n) :
    x = 0 ∨ ∃ i : HalfIx n, x = posIx i ∨ x = -posIx i := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  have h : x.val ≠ 0 := mt Fin.val_eq_zero_iff.mp hx
  by_cases hh : x.val ≤ n/2
  · refine ⟨⟨x.val-1,by omega⟩,Or.inl ?_⟩
    exact Fin.ext (show x.val = x.val-1+1 by omega)
  · let i : HalfIx n := ⟨n-x.val-1,by omega⟩
    refine ⟨i,Or.inr (Fin.ext ?_)⟩
    rw [Fin.val_neg, ite_eq_right (posNonzero i)]
    change x.val = n - (n-x.val-1+1)
    omega

def secondCenter (n : ℕ) [NeZero n] : Fin n := ((n/2+1:ℕ):Fin n)

theorem twiceCenter {n : ℕ} [NeZero n] (hn : Odd n) :
    secondCenter n + secondCenter n = 1 := by
  unfold secondCenter
  obtain ⟨m,hm⟩ := hn
  rw [← Nat.cast_add, show n/2+1+(n/2+1) = n+1 by omega, Nat.cast_succ, Fin.natCast_self, zero_add]

def edgeVec (R : Type) [CommRing R] {n : ℕ} [NeZero n]
    (c x : Fin n) : Fin n → R := Pi.single (c+x) 1 - Pi.single (c-x) 1

def oddColumns (R : Type) [CommRing R] (n : ℕ) [NeZero n] : FullIx n → (Fin n → R)
  | .inl (.inl i) => edgeVec R 0 (posIx i)
  | .inl (.inr i) => edgeVec R (secondCenter n) (posIx i)
  | .inr _ => Pi.single 0 1

-- The two reflections generate translation by one. This makes the displayed
-- columns span without any assumption that two is invertible in the ring.
theorem oddSpans (R : Type) [CommRing R] {n : ℕ} [NeZero n] (hn : Odd n) :
    ⊤ ≤ Submodule.span R (Set.range (oddColumns R n)) := by
  let W := Submodule.span R (Set.range (oddColumns R n))
  have hW (i : FullIx n) : oddColumns R n i ∈ W :=
    Submodule.subset_span (Set.mem_range_self _)
  have hbalance (c : Fin n) (hc : c = 0 ∨ c = secondCenter n) (x : Fin n) :
      edgeVec R c x ∈ W := by
    have hp (i : HalfIx n) : edgeVec R c (posIx i) ∈ W := by
      rcases hc with rfl|rfl
      · exact hW (.inl (.inl i))
      · exact hW (.inl (.inr i))
    rcases signedIndex x with rfl | ⟨i,rfl|rfl⟩
    · simp [edgeVec]
    · exact hp i
    · have he : edgeVec R c (-posIx i) = -edgeVec R c (posIx i) := by
        simp [edgeVec, sub_eq_add_neg]
      rw [he]
      exact W.neg_mem (hp i)
  have hsingle (k : ℕ) : Pi.single (k:Fin n) (1:R) ∈ W := by
    induction k with
    | zero => rw [Nat.cast_zero]; exact hW (.inr ())
    | succ k ih =>
      have h1 := hbalance 0 (Or.inl rfl) (k:Fin n)
      have h2 := hbalance (secondCenter n) (Or.inr rfl) (secondCenter n + (k:Fin n))
      have he : secondCenter n + (secondCenter n + (k:Fin n)) = ((k+1:ℕ):Fin n) := by
        rw [← add_assoc, twiceCenter hn, Nat.cast_succ, add_comm]
      rw [edgeVec, zero_add, zero_sub] at h1
      rw [edgeVec, he, show secondCenter n - (secondCenter n + (k:Fin n)) = -(k:Fin n) by abel] at h2
      have h := W.add_mem h2 (W.sub_mem ih h1)
      simpa only [sub_sub_cancel, sub_add_cancel] using h
  rw [← (Pi.basisFun R (Fin n)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  have h := hsingle i.val
  rw [Fin.cast_val_eq_self] at h
  exact h

theorem oddBasisExists (R : Type) [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n] (hn : Odd n) :
    ∃ B : Module.Basis (FullIx n) R (Fin n → R), ⇑B = oddColumns R n := by
  have hc : Fintype.card (FullIx n) = Module.finrank R (Fin n → R) := by
    obtain ⟨m,hm⟩ := hn
    simp only [FullIx,HalfIx,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,
      Module.finrank_pi]
    omega
  exact ⟨_,coe_basisOfTopLeSpanOfCardEqFinrank _ (oddSpans R hn) hc⟩

def cyclicMatrix {R : Type} [CommRing R] {n : ℕ} [NeZero n] (b : Fin n → R) :
    Matrix (Fin n) (Fin n) R := Matrix.of (fun i j => b (i-j))

def smallBlock {R : Type} [CommRing R] {n : ℕ} [NeZero n] (b : Fin n → R) :
    Matrix (HalfIx n) (HalfIx n) R :=
  Matrix.of (fun j i => b (posIx j - posIx i) - b (posIx j + posIx i))

theorem oddImage {R : Type} [CommRing R] {n : ℕ} [NeZero n] (hn : Odd n)
    (b : Fin n → R) (hb : ∀ x, b (-x) = b x) (c : Fin n) (i : HalfIx n) :
    (cyclicMatrix b).toLin' (edgeVec R c (posIx i)) =
      ∑ j : HalfIx n, smallBlock b j i • edgeVec R c (posIx j) := by
  have he (x : Fin n) :
      (cyclicMatrix b).toLin' (edgeVec R c (posIx i)) (c+x) =
        b (x - posIx i) - b (x + posIx i) := by
    rw [Matrix.toLin'_apply, edgeVec, mulVec_sub, mulVec_single_one, mulVec_single_one,
      Pi.sub_apply, Matrix.col_apply, Matrix.col_apply]
    simp only [cyclicMatrix, Matrix.of_apply]
    rw [show c+x-(c+posIx i) = x-posIx i by abel,
      show c+x-(c-posIx i) = x+posIx i by abel]
  have hs (x : Fin n) (j : HalfIx n) :
      edgeVec R c (posIx j) (c+x) =
        (if x = posIx j then 1 else 0) - (if x = -posIx j then 1 else 0) := by
    simp [edgeVec, Pi.single_apply, sub_eq_add_neg]
  funext y
  obtain ⟨x,rfl⟩ := show ∃ x : Fin n, y = c + x from ⟨y-c, by abel⟩
  rw [he, Finset.sum_apply]
  simp only [Pi.smul_apply, hs, smul_eq_mul]
  rcases signedIndex x with rfl|⟨j,rfl|rfl⟩
  · simp [hb, posNonzero, Ne.symm (posNonzero _)]
  · simp only [posInject.eq_iff, ite_eq_right (posSeparated hn _ _), sub_zero, mul_ite,
      mul_zero, mul_one, sum_ite_eq, ite_eq_left (mem_univ _)]
    rfl
  · have hne (k : HalfIx n) : -posIx j ≠ posIx k := (posSeparated hn _ _).symm
    rw [show -posIx j - posIx i = -(posIx j + posIx i) by abel,
      show -posIx j + posIx i = -(posIx j - posIx i) by abel, hb, hb]
    simp only [ite_eq_right (hne _), neg_inj, posInject.eq_iff, zero_sub, mul_neg, mul_ite,
      mul_zero, mul_one, sum_neg_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
    rw [smallBlock, Matrix.of_apply, neg_sub]

theorem sumCoordinate {R : Type} [CommRing R] {n : ℕ} [NeZero n]
    (B : Module.Basis (FullIx n) R (Fin n → R)) (hB : ⇑B = oddColumns R n)
    (x : Fin n → R) : B.repr x (.inr ()) = ∑ i, x i := by
  have hs (t : FullIx n) : (∑ i, B t i) = if t = .inr () then 1 else 0 := by
    rw [hB]
    rcases t with (i|i)|⟨⟩ <;>
      simp [oddColumns,edgeVec, Pi.single_apply, sum_sub_distrib]
  have he := congrArg (fun v : Fin n → R => ∑ i, v i) (B.sum_repr x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [sum_comm] at he
  simp only [← mul_sum, hs, mul_ite, mul_one, mul_zero, sum_ite_eq',
    ite_eq_left (mem_univ _)] at he
  exact he

theorem blockCoordinates {R : Type} [CommRing R] {n : ℕ} [NeZero n] (hn : Odd n)
    (b : Fin n → R) (hb : ∀ x, b (-x) = b x)
    (B : Module.Basis (FullIx n) R (Fin n → R)) (c : Fin n) (f : HalfIx n → FullIx n)
    (hf : ∀ i : HalfIx n, B (f i) = edgeVec R c (posIx i)) (u : FullIx n) (i : HalfIx n) :
    LinearMap.toMatrix B B (cyclicMatrix b).toLin' u (f i) =
      ∑ j : HalfIx n, if f j = u then smallBlock b j i else 0 := by
  rw [LinearMap.toMatrix_apply, hf i, oddImage hn b hb]
  simp_rw [← hf, map_sum, map_smul, B.repr_self]
  rw [Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro j _
  simp [Finsupp.single_apply]

theorem oddDeterminant {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    (hn : Odd n) (b : Fin n → R) (hb : ∀ x, b (-x) = b x) :
    (cyclicMatrix b).det = (∑ i, b i) * (smallBlock b).det ^ 2 := by
  obtain ⟨B,hB⟩ := oddBasisExists R hn
  let M := LinearMap.toMatrix B B (cyclicMatrix b).toLin'
  have hL (u : FullIx n) (i : HalfIx n) :
      M u (.inl (.inl i)) = ∑ j : HalfIx n, if Sum.inl (Sum.inl j) = u then smallBlock b j i else 0 :=
    blockCoordinates hn b hb B 0 (fun k => .inl (.inl k)) (fun _ => by rw [hB]; rfl) u i
  have hR (u : FullIx n) (i : HalfIx n) :
      M u (.inl (.inr i)) = ∑ j : HalfIx n, if Sum.inl (Sum.inr j) = u then smallBlock b j i else 0 :=
    blockCoordinates hn b hb B (secondCenter n) (fun k => .inl (.inr k)) (fun _ => by rw [hB]; rfl) u i
  have h11 : M.toBlocks₁₁ = fromBlocks (smallBlock b) 0 0 (smallBlock b) := by
    ext i j
    change M (.inl i) (.inl j) = _
    cases i <;> cases j <;> simp [hL,hR]
  have h21 : M.toBlocks₂₁ = 0 := by
    ext i j
    change M (.inr i) (.inl j) = 0
    cases j <;> simp [hL,hR]
  have h22 : M.toBlocks₂₂.det = ∑ i, b i := by
    rw [det_unique]
    change LinearMap.toMatrix B B (cyclicMatrix b).toLin' (.inr ()) (.inr ()) = _
    rw [LinearMap.toMatrix_apply, sumCoordinate B hB, hB]
    simp [oddColumns, toLin'_apply, Function.swap, cyclicMatrix]
  have hM : M.det = (cyclicMatrix b).det := by
    unfold M
    rw [LinearMap.det_toMatrix, LinearMap.det_toLin']
  rw [← hM]
  conv_lhs => rw [← fromBlocks_toBlocks M, h11, h21, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₂₁, h22]
  ring

noncomputable def keSet (K : Type) [Field K] [Fintype K] (k : ℕ) : Finset K :=
  (univ.filter (fun y : K => y ≠ 0)).image (fun y => y ^ k)

noncomputable def kePts (K : Type) [Field K] [Fintype K] (k : ℕ) (a : K) : ℤ :=
  (Fintype.card K : ℤ) + 1 - (1 + (Nat.card {p : K × K // p.2 ^ 2 = p.1 ^ k + a} : ℤ))

theorem keCyc (K : Type) [Field K] [Fintype K] (k n : ℕ) [NeZero n]
    (e : Fin n ≃ keSet K k) :
    ∃ x : Fin n ≃ keSet K k, (x 0).val = 1 ∧
      ∀ i j, (x (i+j)).val = (x i).val * (x j).val := by
  let H : Subgroup Kˣ := (powMonoidHom (α := Kˣ) k).range
  let f : H → keSet K k := fun u => ⟨(u.val : K), by
    obtain ⟨y, hy⟩ := u.property
    refine mem_image.mpr ⟨(y : K), mem_filter.mpr ⟨mem_univ _, y.ne_zero⟩, ?_⟩
    change y ^ k = u.val at hy
    rw [← hy]
    rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      exact Subtype.ext (Units.ext (congrArg Subtype.val h))
    · intro y
      obtain ⟨z, hz, hzy⟩ := mem_image.mp y.property
      let a : Kˣ := Units.mk0 z (mem_filter.mp hz).2
      refine ⟨⟨a ^ k, ⟨a, rfl⟩⟩, Subtype.ext ?_⟩
      change ((a ^ k : Kˣ) : K) = y.val
      exact hzy
  let g : H ≃ keSet K k := Equiv.ofBijective f hf
  let _ : IsAddCyclic (Fin n) := (ZMod.finEquiv n).toAddEquiv.isAddCyclic.mpr inferInstance
  let φ : Multiplicative (Fin n) ≃* H :=
    mulEquivOfCyclicCardEq (Nat.card_congr (Multiplicative.toAdd.trans (e.trans g.symm)))
  refine ⟨Multiplicative.ofAdd.trans (φ.toEquiv.trans g), ?_, ?_⟩
  · change ((φ 1).val : K) = 1
    rw [map_one]
    rfl
  · intro i j
    change ((φ (Multiplicative.ofAdd i * Multiplicative.ofAdd j)).val : K) = _
    rw [map_mul]
    rfl

theorem kePow (K : Type) [Field K] [Fintype K] (k n : ℕ) (hk : 0 < k)
    (hn : n*k = Fintype.card K - 1)
    (e : Fin n ≃ keSet K k) (F : K → ℤ) :
    (∑ y : K, F (y^k)) = F 0 + (k:ℤ) * ∑ i : Fin n, F (e i).val := by
  let S := univ.filter (fun y : K => y ≠ 0)
  let m := (S.filter fun y => y ^ k = 1).card
  have hs : S = univ.erase 0 := by ext y; simp [S]
  have hc : (keSet K k).card = n := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr e).symm
  have hf : ∀ z ∈ keSet K k, (S.filter fun y => y ^ k = z).card = m := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hx0 : x ≠ 0 := (mem_filter.mp hx).2
    symm
    refine Finset.card_equiv (Equiv.mulRight₀ x hx0) fun y => ?_
    simp [S, mul_pow, hx0, mul_eq_right₀ (pow_ne_zero k hx0)]
  have hp : 0 < n := by
    rw [← hc]
    exact card_pos.mpr ⟨1 ^ k, mem_image_of_mem (fun x : K => x ^ k) (by simp)⟩
  have hm : m = k := by
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      n * m = ∑ _z ∈ keSet K k, m := by rw [sum_const, smul_eq_mul, hc]
      _ = S.card := by
        rw [← sum_congr rfl hf]
        exact (card_eq_sum_card_image (fun y : K => y ^ k) S).symm
      _ = n * k := by rw [hs, card_erase_of_mem (mem_univ _), card_univ, hn]
  have he : (∑ i : Fin n, F (e i).val) = ∑ z ∈ keSet K k, F z := by
    rw [← sum_coe_sort (keSet K k) F]
    exact Fintype.sum_equiv e (fun i => F (e i).val) (fun z => F z.val) (fun _ => rfl)
  have hi : ∀ y ∈ S, y^k ∈ keSet K k :=
    fun y hy => mem_image_of_mem (fun x : K => x ^ k) hy
  rw [← add_sum_erase _ _ (mem_univ 0), zero_pow hk.ne', ← hs, he,
    ← sum_fiberwise_of_maps_to' hi F, Finset.mul_sum]
  refine congrArg (F 0 + ·) (sum_congr rfl fun z hz => ?_)
  rw [sum_const, nsmul_eq_mul, hf z hz, hm]

theorem kePtsSum (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : Odd (Fintype.card K)) (k : ℕ) (a : K) :
    kePts K k a = - ∑ y : K, quadraticChar K (y^k + a) := by
  have hc : ringChar K ≠ 2 := fun he =>
    Nat.not_even_iff_odd.mpr hq (Nat.even_iff.mpr (FiniteField.even_card_of_char_two he))
  have hs (b : K) : (∑ z : K, if z^2 = b then (1:ℤ) else 0) = quadraticChar K b + 1 := by
    rw [sum_boole]
    simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hc b
  have hpts : (Nat.card {p : K × K // p.2 ^ 2 = p.1 ^ k + a} : ℤ) =
      (∑ y : K, quadraticChar K (y^k + a)) + Fintype.card K := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole, Fintype.sum_prod_type]
    simp only [hs, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  unfold kePts
  rw [hpts]
  ring

noncomputable def keMinus (K : Type) [Field K] [Fintype K] (k : ℕ) : ℤ :=
  (Fintype.card K : ℤ) + 1 - (1 + (Nat.card {p : K × K // p.2 ^ 2 = p.1 ^ k - 1} : ℤ))

noncomputable def keMatrix {K : Type} [Field K] [Fintype K] {k n : ℕ}
    (e : Fin n ≃ keSet K k) (t : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => t + quadraticChar K ((e i).val + (e j).val) +
    quadraticChar K ((e i).val - (e j).val)

noncomputable def keRow {K : Type} [Field K] [Fintype K] {k n : ℕ}
    (x : Fin n ≃ keSet K k) (t : ℤ) (i : Fin n) : ℤ :=
  t + quadraticChar K ((x i).val + 1) + quadraticChar K ((x i).val - 1)

theorem keOdd {q k n : ℕ} (hq : 1 ≤ q) (hk : 0 < k) (hn : n*k = q-1)
    (hq4 : q % 4 = 1) (hqk : q % (2*k) ≠ 1) : Odd n ∧ Even k := by
  have ho : Odd n := by
    by_contra hh
    obtain ⟨m,hm⟩ := Nat.not_odd_iff_even.mp hh
    apply hqk
    have he : q = 1 + (2*k)*m := by rw [hm,add_mul] at hn; nlinarith [Nat.sub_add_cancel hq]
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have he : Even (n*k) := by rw [hn,Nat.even_iff];omega
  exact ⟨ho,(Nat.even_mul.mp he).resolve_left (Nat.not_even_iff_odd.mpr ho)⟩

theorem keAdjust {K : Type} [Field K] [Fintype K] {k n : ℕ} [NeZero n]
    (hk : Even k) (x : Fin n ≃ keSet K k)
    (hm : ∀ i j, (x (i+j)).val = (x i).val * (x j).val)
    (t : ℤ) :
    keMatrix x t = cyclicMatrix (keRow x t) := by
  ext i j
  change t + quadraticChar K ((x i).val + (x j).val) + quadraticChar K ((x i).val - (x j).val) =
    t + quadraticChar K ((x (i-j)).val + 1) + quadraticChar K ((x (i-j)).val - 1)
  have hz : quadraticChar K (x j).val = 1 := by
    have hp := (x j).property
    obtain ⟨y,hy,hye⟩ := mem_image.mp hp
    rw [← hye]
    exact (quadraticChar_one_iff_isSquare (pow_ne_zero _ (mem_filter.mp hy).2)).mpr (hk.isSquare_pow _)
  have hi : (x i).val = (x (i-j)).val * (x j).val := by rw [← hm, sub_add_cancel]
  rw [hi,← add_one_mul,← sub_one_mul,map_mul,map_mul,hz,mul_one,mul_one]

theorem keSymm {K : Type} [Field K] [Fintype K] {k n : ℕ} [NeZero n]
    (hk : Even k) (hq : Fintype.card K % 4 = 1) (x : Fin n ≃ keSet K k)
    (hm : ∀ i j, (x (i+j)).val = (x i).val * (x j).val) (t : ℤ) (i : Fin n) :
    keRow x t (-i) = keRow x t i := by
  have hz : quadraticChar K (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (by simp)).mpr (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  have he : keMatrix x t 0 i = keMatrix x t i 0 := by
    simp only [keMatrix,of_apply]
    rw [add_comm (x 0).val,← neg_sub (x i).val,← neg_one_mul,map_mul,hz,one_mul]
  rwa [keAdjust hk x hm,cyclicMatrix,of_apply,of_apply,zero_sub,sub_zero] at he

theorem keSum {K : Type} [Field K] [Fintype K] {k n : ℕ}
    (hk : 0 < k) (hn : n*k = Fintype.card K - 1) (hq : Fintype.card K % 4 = 1)
    (ho : Odd (Fintype.card K)) (x : Fin n ≃ keSet K k) (t : ℤ) :
    ((∑ i, keRow x t i : ℤ) : ℚ) =
      ((Fintype.card K - 1 : ℕ) : ℚ) / (k:ℚ) * t -
        ((kePts K k 1 : ℚ) + keMinus K k + 2) / k := by
  have hz : quadraticChar K (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (by simp)).mpr (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  have hplus := kePow K k n hk hn x (fun y => quadraticChar K (y+1))
  have hminus := kePow K k n hk hn x (fun y => quadraticChar K (y+ -1))
  simp only [zero_add, map_one] at hplus
  simp only [← sub_eq_add_neg,zero_sub,hz] at hminus
  have he : keMinus K k = kePts K k (-1) := by simp [keMinus,kePts,sub_eq_add_neg]
  rw [he, kePtsSum K ho, kePtsSum K ho]
  simp only [← sub_eq_add_neg, hplus, hminus, keRow, sum_add_distrib, sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul, ← hn]
  push_cast
  field_simp
  ring

theorem keFormula {K : Type} [Field K] [Fintype K] {k n : ℕ} [NeZero n]
    (hk : 0 < k) (hn : n*k = Fintype.card K - 1) (hq : Fintype.card K % 4 = 1)
    (ho : Odd (Fintype.card K)) (he : Even k) (hodd : Odd n)
    (e : Fin n ≃ keSet K k) :
    ∃ u : ℤ, ∀ t : ℤ, ((keMatrix e t).det : ℚ) =
      (((Fintype.card K - 1 : ℕ) : ℚ) / (k:ℚ) * t -
        ((kePts K k 1 : ℚ) + keMinus K k + 2) / k) * (u:ℚ)^2 := by
  obtain ⟨x,_,hm⟩ := keCyc K k n e
  refine ⟨(smallBlock (keRow x 0)).det,fun t => ?_⟩
  have hadj : keMatrix e t = reindex (x.trans e.symm) (x.trans e.symm) (keMatrix x t) := by
    ext i j
    simp [keMatrix,reindex_apply]
  have hu : smallBlock (keRow x t) = smallBlock (keRow x 0) := by
    ext i j
    simp only [smallBlock,of_apply,keRow]
    ring
  rw [hadj,det_reindex_self,keAdjust he x hm,oddDeterminant hodd _ (keSymm he hq x hm _),hu,
    Int.cast_mul,Int.cast_pow,keSum hk hn hq ho x t]

-- [NOTE] L181-204. Arbitrary input orderings are handled by simultaneous reindexing. The two reduced blocks are independent of the additive parameter.
-- [REPAIR] L327-328. The frozen statement tests every integer t with one integer u chosen first. This is equivalent to the polynomial identity since a rational polynomial vanishing at all integers is zero.
theorem prove_claim_3 : claim_3 := by
  intro K _ _ k ho hk hd hq hqk e
  let n := (Fintype.card K-1)/k
  have hn : n*k = Fintype.card K - 1 := Nat.div_mul_cancel hd
  obtain ⟨hodd,he⟩ := keOdd (Fintype.card_pos (α := K)) hk hn hq hqk
  have : NeZero n := ⟨by rw [Nat.odd_iff] at hodd; omega⟩
  obtain ⟨u,hu⟩ := keFormula hk hn hq ho he hodd e
  refine ⟨u,fun t => ?_⟩
  refine Eq.trans ?_ (hu t)
  apply congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => (M.det:ℚ))
  ext i j
  let f (y : K) := if y = 0 then (0:ℤ) else if IsSquare y then 1 else -1
  have hf (y : K) : f y = quadraticChar K y := by
    unfold f
    by_cases hy : y = 0
    · simp [hy]
    rw [ite_eq_right hy]
    by_cases hs : IsSquare y
    · rw [ite_eq_left hs,(quadraticChar_one_iff_isSquare hy).mpr hs]
    · rw [ite_eq_right hs,quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  change t + f ((e i).val + (e j).val) + f ((e i).val - (e j).val) = _
  rw [hf,hf]
  rfl

end Sub.S11058
