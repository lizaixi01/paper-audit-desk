import Mathlib
import Audit.A3111

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8039

open Audit.A3111

open Finset Matrix Polynomial

variable {n m : ℕ} {N : GM n m}

private lemma spec_poly {A : GM n n} {x : Fin n → ℝ} (h : spectrumN A x) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (x i)) := by
  apply Polynomial.funext
  intro t
  have hs : Matrix.scalar (Fin n) t = t • (1 : GM n n) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [eval_charpoly, hs, h.2]
  simp [eval_prod]

private lemma spec_roots {A : GM n n} {x : Fin n → ℝ} (h : spectrumN A x) :
    A.charpoly.roots = ↑(List.ofFn x) := by
  rw [spec_poly h, ← Fin.univ_val_map]
  have hm := Polynomial.roots_multiset_prod_X_sub_C (univ.val.map x)
  rw [Multiset.map_map] at hm
  exact hm

private lemma spec_unique {A B : GM n n} {x y : Fin n → ℝ}
    (hx : spectrumN A x) (hy : spectrumN B y) (he : A.charpoly = B.charpoly) : x = y := by
  have hp : (List.ofFn x).Perm (List.ofFn y) := by
    rw [← Multiset.coe_eq_coe, ← spec_roots hx, ← spec_roots hy, he]
  apply List.ofFn_inj.mp
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    (List.sortedLE_iff_pairwise.mp hx.1.sortedLE_ofFn)
    (List.sortedLE_iff_pairwise.mp hy.1.sortedLE_ofFn) hp

private lemma link_of_adj (h : SimpleN N) (i j : Fin n) (ha : adjN N i j ≠ 0) :
    linkedN N i j := by
  have hij : i ≠ j := by rintro rfl; simp [adjN] at ha
  refine ⟨hij, ?_⟩
  by_contra! hn
  apply ha
  simp only [adjN, Matrix.of_apply, ite_eq_right hij]
  refine sum_eq_zero fun k _ => ?_
  obtain ⟨a,b,_,he⟩ := h.1 k
  have hx := hn k
  rw [he, he] at hx ⊢
  split_ifs at hx ⊢ <;> simp_all

private lemma twist_poly (h : SimpleN N) (ht : twoN N) :
    (lN N).charpoly = (qN N).charpoly := by
  obtain ⟨c, hc, hlink⟩ := ht
  let D := Matrix.diagonal c
  have hd : D * D = 1 := by
    rw [show D = Matrix.diagonal c from rfl, diagonal_mul_diagonal]
    have hsq : (fun i => c i * c i) = (fun _ : Fin n => (1 : ℝ)) := by
      funext i
      rcases hc i with hi|hi <;> simp [hi]
    rw [hsq, diagonal_one]
  have hD : D * lN N = qN N * D := by
    ext i j
    dsimp [D]
    rw [diagonal_mul, mul_diagonal]
    rcases eq_or_ne i j with rfl|hne
    · simp [qN, lN, adjN, mul_comm]
    rcases eq_or_ne (adjN N i j) 0 with hz|hz
    · simp [qN, lN, degN, hne, hz]
    have hc' := hlink i j (link_of_adj h i j hz)
    simp only [qN, lN, degN, Matrix.add_apply, Matrix.sub_apply, diagonal_apply, ite_eq_right hne]
    rw [show c j = - c i by linarith]
    ring
  have he := Matrix.charpoly_mul_comm D (D * lN N)
  rw [← Matrix.mul_assoc, hd, Matrix.one_mul, hD, Matrix.mul_assoc, hd, Matrix.mul_one] at he
  exact he

private lemma row_adj (h : SimpleN N) (i : Fin n) :
    ∑ j, adjN N i j = ∑ k, N i k := by
  let v := fun _ : Fin n => (1 : ℝ)
  have hv : N.transpose.mulVec v = fun _ => (2 : ℝ) := by
    funext k
    obtain ⟨a,b,hab,he⟩ := h.1 k
    rw [edgeSumN hab he]
    norm_num [v]
  have hh : (degN N + adjN N).mulVec v = N.mulVec (fun _ => (2 : ℝ)) := by
    rw [← hv, mulVec_mulVec]
    exact congrArg (fun A : GM n n => A.mulVec v) (qprod h)
  rw [Matrix.add_mulVec] at hh
  have hh' := congrFun hh i
  rw [Pi.add_apply, degN, mulVec_diagonal] at hh'
  simp only [v, Matrix.mulVec, dotProduct, mul_one,
    ← sum_mul] at hh'
  linarith

private lemma in_lap_kernel (h : SimpleN N) (v : Fin n → ℝ)
    (hlink : ∀ i j, linkedN N i j → v i = v j) :
    (lN N).mulVec v = 0 := by
  funext i
  rw [lN, Matrix.sub_mulVec, Pi.sub_apply, degN, mulVec_diagonal, ← row_adj h,
    sum_mul, Pi.zero_apply, sub_eq_zero]
  refine sum_congr rfl fun j _ => ?_
  change adjN N i j * v i = adjN N i j * v j
  rcases eq_or_ne (adjN N i j) 0 with hz|hz
  · rw [hz, zero_mul, zero_mul]
  rw [hlink i j (link_of_adj h i j hz)]

private lemma lap_herm (N : GM n m) : (lN N).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, IsSymm]
  ext i j
  rcases eq_or_ne i j with rfl|hne
  · rfl
  simp [lN, degN, adjN, hne, hne.symm, mul_comm]

private lemma plus_herm (N : GM n m) : (qN N).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, IsSymm]
  ext i j
  rcases eq_or_ne i j with rfl|hne
  · rfl
  simp [qN, degN, adjN, hne, hne.symm, mul_comm]

private lemma nullity_eq (h : (lN N).charpoly = (qN N).charpoly) :
    Module.finrank ℝ (LinearMap.ker (qN N).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker (lN N).mulVecLin) := by
  have he := ((lap_herm N).eigenvalues_eq_eigenvalues_iff (plus_herm N)).mpr h
  have hr : (lN N).rank = (qN N).rank := by
    rw [(lap_herm N).rank_eq_card_non_zero_eigs, (plus_herm N).rank_eq_card_non_zero_eigs, he]
  have hL := LinearMap.finrank_range_add_finrank_ker (lN N).mulVecLin
  have hQ := LinearMap.finrank_range_add_finrank_ker (qN N).mulVecLin
  change (lN N).rank + _ = _ at hL
  change (qN N).rank + _ = _ at hQ
  omega

private noncomputable def active (v : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter (fun i => v i ≠ 0)

private lemma pick_support (K : Submodule ℝ (Fin n → ℝ)) :
    ∃ v : K, ∀ w : K, (active w.val).card ≤ (active v.val).card := by
  classical
  let F : Finset (Finset (Fin n)) := univ.filter (fun S => ∃ v : K, active v.val = S)
  have hm (v : K) : active v.val ∈ F :=
    mem_filter.mpr ⟨mem_univ _, v, rfl⟩
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image Finset.card ⟨_, hm 0⟩
  obtain ⟨v, rfl⟩ := (mem_filter.mp hS).2
  exact ⟨v, fun w => hmax _ (hm w)⟩

private lemma twist_inj {K : Submodule ℝ (Fin n → ℝ)} (v : K)
    (hv : ∀ w : K, (active w.val).card ≤ (active v.val).card)
    (w : K) (hw : v.val * w.val = 0) : w = 0 := by
  have hz (i : Fin n) : v.val i = 0 ∨ w.val i = 0 := mul_eq_zero.mp (congrFun hw i)
  have hsub : active v.val ⊆ active (v+w).val := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by simp [Or.resolve_left (hz i) hne, hne]⟩
  have heq := eq_of_subset_of_card_le hsub (hv (v+w))
  apply Subtype.ext
  funext i
  change w.val i = 0
  by_contra hn
  have hi : i ∈ active (v+w).val :=
    mem_filter.mpr ⟨mem_univ _, by simp [Or.resolve_right (hz i) hn, hn]⟩
  rw [← heq] at hi
  exact (mem_filter.mp hi).2 ((hz i).resolve_right hn)

private lemma bip_of_poly (h : SimpleN N) (he : (lN N).charpoly = (qN N).charpoly) :
    twoN N := by
  let K := LinearMap.ker (qN N).mulVecLin
  let L := LinearMap.ker (lN N).mulVecLin
  obtain ⟨v, hv⟩ := pick_support K
  have hm (w : K) : v.val * w.val ∈ L := by
    apply in_lap_kernel h
    intro i j hij
    have h1 := (kernelN h v.val).mp v.property i j hij
    have h2 := (kernelN h w.val).mp w.property i j hij
    simp only [Pi.mul_apply, show v.val i = -v.val j by linarith,
      show w.val i = -w.val j by linarith, neg_mul_neg]
  let φ : K →ₗ[ℝ] L := {
    toFun := fun w => ⟨v.val * w.val, hm w⟩
    map_add' := by intro x y; apply Subtype.ext; exact mul_add _ _ _
    map_smul' := by
      intro t x
      apply Subtype.ext
      funext i
      change v.val i * (t * x.val i) = t * (v.val i * x.val i)
      ring
  }
  have hi : Function.Injective φ := by
    intro w u hw
    have h0 : v.val * (w-u).val = 0 := congrArg Subtype.val (show φ (w-u) = 0 by
      rw [map_sub, hw, sub_self])
    exact sub_eq_zero.mp (twist_inj v hv (w-u) h0)
  have hs : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (nullity_eq he)).mp hi
  let one : L := ⟨fun _ => 1, in_lap_kernel h _ (fun _ _ _ => rfl)⟩
  obtain ⟨u, hu⟩ := hs one
  have hn (i : Fin n) : v.val i ≠ 0 := by
    have hi' : v.val i * u.val i = 1 := congrArg (fun w : L => w.val i) hu
    exact left_ne_zero_of_mul_eq_one hi'
  refine ⟨fun i => if 0 < v.val i then 1 else -1, ?_, ?_⟩
  · intro i
    dsimp
    split <;> simp
  · intro i j hij
    have h1 := (kernelN h v.val).mp v.property i j hij
    dsimp
    rcases lt_or_gt_of_ne (hn i) with hlt|hlt
    · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left (by linarith : 0 < v.val j)]
      ring
    rw [ite_eq_left hlt, ite_eq_right (by linarith : ¬ 0 < v.val j)]
    ring

theorem prove_claim_1 : Audit.A3111.claim_1 := by
  intro n m _ M h x y hx hy
  constructor
  · exact fun hc => spec_unique hx hy (twist_poly h hc)
  · rintro rfl
    exact bip_of_poly h ((spec_poly hx).trans (spec_poly hy).symm)

private abbrev ZM (r s : ℕ) := Matrix (Fin r) (Fin s) ℤ

private def oriented (N : GM n m) (B : ZM n m) : Prop :=
  ∀ j, ∃ a b : Fin n, a ≠ b ∧
    (∀ i, N i j = if i = a ∨ i = b then 1 else 0) ∧
    ∀ i, B i j = (if i = a then 1 else 0) - (if i = b then 1 else 0)

private lemma orientation (h : SimpleN N) : ∃ B, oriented N B := by
  choose a b hab hn using h.1
  exact ⟨Matrix.of (fun i j => (if i = a j then 1 else 0) - (if i = b j then 1 else 0)),
    fun j => ⟨a j, b j, hab j, hn j, fun i => rfl⟩⟩

private noncomputable def castInc (B : ZM n m) : GM n m :=
  B.map (Int.castRingHom ℝ)

private lemma lap_factor {B : ZM n m} (h : oriented N B) :
    lN N = castInc B * (castInc B).transpose := by
  ext i k
  rw [lN, degN, adjN, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.mul_apply]
  rcases eq_or_ne i k with rfl|hne
  · rw [ite_eq_left rfl, ite_eq_left rfl, sub_zero]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨a,b,hab,hn,hb⟩ := h j
    change N i j = (B i j : ℝ) * (B i j : ℝ)
    rw [hn, hb]
    by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp_all
  rw [ite_eq_right hne, ite_eq_right hne, zero_sub, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨a,b,hab,hn,hb⟩ := h j
  change -(N i j * N k j) = (B i j : ℝ) * (B k j : ℝ)
  rw [hn, hn, hb, hb]
  by_cases h1 : i = a <;> by_cases h2 : i = b <;>
    by_cases h3 : k = a <;> by_cases h4 : k = b <;> simp_all

private def removeRow (B : ZM (n+1) m) (i : Fin (n+1)) : ZM n m :=
  B.submatrix i.succAbove id

private def point (i u : Fin (n+1)) : Fin n → ℤ :=
  fun x => if i.succAbove x = u then 1 else 0

private lemma edge_col {M : GM (n+1) m} {B : ZM (n+1) m} (h : oriented M B)
    (i u v : Fin (n+1)) (huv : linkedN M u v) :
    point i v - point i u ∈ LinearMap.range (removeRow B i).mulVecLin := by
  obtain ⟨hne,j,hu,hv⟩ := huv
  obtain ⟨a,b,hab,hn,hb⟩ := h j
  have hu' : u = a ∨ u = b := by by_contra hh; simp [hn,hh] at hu
  have hv' : v = a ∨ v = b := by by_contra hh; simp [hn,hh] at hv
  have hh : point i a - point i b ∈ LinearMap.range (removeRow B i).mulVecLin := by
    refine ⟨Pi.single j 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single]
    funext x
    simp [removeRow, point, hb]
  rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl
  · contradiction
  · simpa only [neg_sub] using (LinearMap.range (removeRow B i).mulVecLin).neg_mem hh
  · exact hh
  · contradiction

private lemma det_integral_tree {M : GM (n+1) n} {B : ZM (n+1) n} (h : oriented M B)
    (i : Fin (n+1)) (hc : connN M) : IsUnit (removeRow B i).det := by
  let D := removeRow B i
  let P := LinearMap.range D.mulVecLin
  have hr (v : Fin (n+1)) : point i v ∈ P := by
    refine hc (fun v => point i v ∈ P) ?_ i ?_ v
    · intro x y hxy hx
      exact (sub_add_cancel (point i y) (point i x)) ▸
        P.add_mem (edge_col h i x y hxy) hx
    have h0 : point i i = 0 := by
      funext j
      simp [point, Fin.succAbove_ne]
    rw [h0]
    exact P.zero_mem
  have hr' (y : Fin n) : ∃ v, D.mulVec v = point i (i.succAbove y) := hr (i.succAbove y)
  choose z hz using hr'
  let E : ZM n n := Matrix.of (fun x y => z y x)
  have hinv : D * E = 1 := by
    ext x y
    rw [Matrix.one_apply]
    change D.mulVec (z y) x = _
    rw [hz, point]
    simp [Fin.succAbove_right_injective.eq_iff]
  exact IsUnit.of_mul_eq_one E.det (by rw [← Matrix.det_mul, show removeRow B i = D from rfl,
    hinv, Matrix.det_one])

private lemma conn_of_det {M : GM (n+1) n} {B : ZM (n+1) n} (h : oriented M B)
    (i : Fin (n+1)) (hd : (dropN (castInc B) i).det ≠ 0) : connN M := by
  classical
  intro P hp u hu v
  let f (x : Fin (n+1)) : ℝ := (if P x then 1 else 0) - (if P i then 1 else 0)
  have hi : f i = 0 := sub_self _
  have hf : (castInc B).transpose.mulVec f = 0 := by
    funext j
    obtain ⟨a,b,hab,hn,hb⟩ := h j
    have he : P a ↔ P b := ⟨hp a b ⟨hab,j,by simp [hn],by simp [hn]⟩,
      hp b a ⟨hab.symm,j,by simp [hn],by simp [hn]⟩⟩
    have heq : f a = f b := by simp [f, he]
    change (∑ x, (B x j : ℝ) * f x) = 0
    simp only [hb, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
      sum_sub_distrib, ite_mul, one_mul, zero_mul]
    simp [heq]
  let D := dropN (castInc B) i
  have hD : IsUnit D.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact hd
  have hf' : D.transpose.mulVec (f ∘ i.succAbove) = 0 := by
    funext j
    have hh := congrFun hf j
    change (∑ x, castInc B x j * f x) = 0 at hh
    rw [Fin.sum_univ_succAbove _ i, hi, mul_zero, zero_add] at hh
    exact hh
  have hzero := Matrix.mulVec_injective_of_isUnit hD (hf'.trans (Matrix.mulVec_zero _).symm)
  have hall (x : Fin (n+1)) : f x = 0 := by
    cases x using Fin.succAboveCases i with
    | x => exact hi
    | p j => exact congrFun hzero j
  have huu := hall u
  have hvv := hall v
  by_contra hv
  simp [f, hu, hv] at huu hvv
  split_ifs at huu hvv
  norm_num at *

private lemma orient_det {M : GM (n+1) n} {B : ZM (n+1) n} (h : oriented M B)
    (i : Fin (n+1)) [Decidable (connN M)] :
    (dropN (castInc B) i).det ^ 2 = if connN M then 1 else 0 := by
  split
  · rename_i hc
    have hh : (dropN (castInc B) i).det =
        (Int.castRingHom ℝ) (removeRow B i).det := ((Int.castRingHom ℝ).map_det _).symm
    rcases Int.isUnit_iff.mp (det_integral_tree h i hc) with h1|h1 <;> simp [hh, h1]
  · rename_i hnc
    have hz := not_not.mp (mt (conn_of_det h i) hnc)
    rw [hz]
    norm_num

private lemma all_minors {M : GM (n+1) m} (h : SimpleN M) (i : Fin (n+1)) :
    (minorN (lN M) i).det = (spanCountN M : ℝ) := by
  classical
  obtain ⟨B, hb⟩ := orientation h
  have he : minorN (lN M) i = dropN (castInc B) i * (dropN (castInc B) i).transpose := by
    rw [lap_factor hb]
    rfl
  rw [he, squaresN]
  let S := univ.filter (fun P : Picks m n => connN (pickN M P))
  calc
    _ = ∑ P : Picks m n, if connN (pickN M P) then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun P _ => ?_
      let c : Fin n → Fin m := fun j => (P.val.orderIsoOfFin P.property j).val
      have hor : oriented (pickN M P) (B.submatrix id c) := fun j => hb (c j)
      exact orient_det hor i
    _ = (S.card : ℝ) := by rw [← sum_filter]; simp [S]
    _ = _ := by
      have hs : S = (Set.finite_univ (α := Picks m n) |>.subset
          (Set.subset_univ {P : Picks m n | connN (pickN M P)})).toFinset := by
        ext
        simp [S]
      rw [spanCountN, Set.ncard_eq_toFinset_card, hs]

private lemma principal_value {M : GM (n+1) m} (h : SimpleN M)
    (S : Finset (Fin (n+1))) (hS : S.card = n) :
    ((lN M).submatrix (Subtype.val : S → Fin (n+1)) Subtype.val).det =
      (spanCountN M : ℝ) := by
  have hs : Sᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, hS]; omega
  obtain ⟨i, hi⟩ := card_eq_one.mp hs
  have hm (x : Fin n) : i.succAbove x ∈ S := by
    have hh : i.succAbove x ∉ Sᶜ := by rw [hi]; simp [Fin.succAbove_ne]
    simpa using hh
  let f : Fin n → S := fun x => ⟨i.succAbove x, hm x⟩
  have hb : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨fun x y hxy => Fin.succAbove_right_injective (p := i) (congrArg Subtype.val hxy), ?_⟩
    simp [hS]
  let e := Equiv.ofBijective f hb
  rw [← Matrix.det_submatrix_equiv_self e]
  exact all_minors h i

private lemma counting_coeff {M : GM (n+1) m} (h : SimpleN M) :
    (lN M).charpoly.coeff 1 = (-1 : ℝ) ^ n * ((n+1 : ℝ) * spanCountN M) := by
  have hh := (lN M).charpoly_coeff_eq_sum_minors n (by simp)
  rw [Fintype.card_fin, Nat.add_sub_cancel_left] at hh
  rw [hh]
  congr 1
  calc
    _ = ∑ _S ∈ powersetCard n (univ : Finset (Fin (n+1))), (spanCountN M : ℝ) :=
      sum_congr rfl fun S hS => principal_value h S (mem_powersetCard.mp hS).2
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin,
        Nat.choose_symm_of_eq_add (show n+1 = n+1 from rfl)]
      simp

private lemma eig_coeff {M : GM (n+1) (n+1)} {x : Fin (n+1) → ℝ}
    (h : spectrumN M x) (hx : x 0 = 0) :
    M.charpoly.coeff 1 = (-1 : ℝ) ^ n * ∏ i : Fin n, x i.succ := by
  rw [spec_poly h, Fin.prod_univ_succ, hx, map_zero, sub_zero, Polynomial.coeff_X_mul _ 0,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
    ← neg_one_mul (x _), prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem prove_claim_3 : Audit.A3111.claim_3 := by
  intro n m M h x hx hz i
  have hs := mul_left_cancel₀ (by positivity : (-1 : ℝ)^n ≠ 0)
    ((counting_coeff h).symm.trans (eig_coeff hx hz))
  refine ⟨(all_minors h i).symm, ?_⟩
  rw [all_minors h i, eq_div_iff (by positivity : (n+1 : ℝ) ≠ 0), mul_comm]
  exact hs

end Sub.S8039
