import Mathlib
import Audit.A3528

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8071

open Audit.A3528

open Classical Finset Matrix

variable {n d : ℕ} {X : SimpleGraph (Fin n)} {b c : ℕ → ℕ}
  {E : Fin (d+1) → Matrix (Fin n) (Fin n) ℂ} {lam : Fin (d+1) → ℝ}
  {P Q : Matrix (Fin (d+1)) (Fin (d+1)) ℝ}

private def outside_positive (X : SimpleGraph (Fin n)) (k : ℕ)
    (B : Matrix (Fin n) (Fin n) ℂ) :=
  (∀ i j, k < X.dist i j → B i j = 0) ∧
  (∀ i j, X.dist i j = k → 0 < (B i j).re)

private lemma propagate (hc : X.Connected) {k : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hb : outside_positive X k B) (a : ℂ) :
    outside_positive X (k+1) (X.adjMatrix ℂ * B - a • B) := by
  have hdist (i z j : Fin n) (hiz : X.Adj i z) : X.dist i j ≤ 1 + X.dist z j := by
    simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hiz] using dist_triangle_of_connected hc i z j
  have he (i z j : Fin n) : X.adjMatrix ℂ i z * B z j = if X.Adj i z then B z j else 0 := by
    by_cases h : X.Adj i z <;> simp [SimpleGraph.adjMatrix_apply, h]
  constructor
  · intro i j h
    rw [Matrix.sub_apply, Matrix.smul_apply, hb.1 _ _ (by omega : k < X.dist i j), smul_zero,
      sub_zero, Matrix.mul_apply]
    refine sum_eq_zero fun z _ => ?_
    rw [he]
    split
    · rename_i hz
      exact hb.1 _ _ (by have := hdist i z j hz; omega)
    rfl
  intro i j h
  rw [Matrix.sub_apply, Matrix.smul_apply, hb.1 _ _ (by omega : k < X.dist i j), smul_zero,
    sub_zero, Matrix.mul_apply, Complex.re_sum]
  apply sum_pos'
  · intro z _
    rw [he]
    split
    · rename_i hz
      have hh := hdist i z j hz
      rcases eq_or_lt_of_le (show k ≤ X.dist z j by omega) with hz'|hz'
      · exact (hb.2 z j hz'.symm).le
      rw [hb.1 _ _ hz']; norm_num
    norm_num
  obtain ⟨z,hz,hz'⟩ := exists_step_closer hc (by omega) h
  exact ⟨z,mem_univ _,by rw [he,ite_eq_left hz]; exact hb.2 z j (by omega)⟩

private noncomputable def interProd (E : Fin (d+1) → Matrix (Fin n) (Fin n) ℂ)
    (lam : Fin (d+1) → ℝ) (S : Finset (Fin (d+1))) :=
  ∑ j, ((↑(∏ k ∈ S, (lam j - lam k)) : ℂ)) • E j

private lemma multiply_proj
    (hid : ∀ j, E j * E j = E j) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (z : Fin (d+1) → ℂ) (j : Fin (d+1)) :
    (∑ k, z k • E k) * E j = z j • E j := by
  rw [Finset.sum_mul, sum_eq_single j]
  · rw [Matrix.smul_mul, hid]
  · intro k _ hne
    rw [Matrix.smul_mul, ho _ _ hne, smul_zero]
  simp

private lemma prod_support (hc : X.Connected)
    (hid : ∀ j, E j * E j = E j) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (hs : ∑ j, E j = 1) (ha : X.adjMatrix ℂ = ∑ j, (lam j : ℂ) • E j)
    (S : Finset (Fin (d+1))) : outside_positive X S.card (interProd E lam S) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : interProd E lam ∅ = 1 := by simp [interProd,hs]
    rw [he,card_empty]
    constructor
    · intro i j h
      exact Matrix.one_apply_ne (fun he' => by subst j; simp at h)
    intro i j h
    rw [(dist_eq_zero_iff_of_connected hc).mp h, Matrix.one_apply_eq]
    norm_num
  | @insert i S hi ih =>
    have hn : interProd E lam (insert i S) =
        X.adjMatrix ℂ * interProd E lam S - (lam i : ℂ) • interProd E lam S := by
      rw [interProd, interProd, Finset.mul_sum, Finset.smul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, ha, multiply_proj hid ho, smul_smul, smul_smul,
        ← sub_smul, prod_insert hi]
      congr 1
      push_cast
      ring
    rw [hn, card_insert_of_notMem hi]
    exact propagate hc ih _

private lemma factor_sign (hl : StrictAnti lam) (j : Fin (d+1)) :
    ∃ a : ℝ, 0 < a ∧ (∏ k ∈ univ.erase j, (lam j - lam k)) = (-1:ℝ)^j.val * a := by
  refine ⟨∏ k ∈ univ.erase j, |lam j - lam k|, ?_, ?_⟩
  · exact prod_pos fun k hk =>
      abs_pos.mpr (sub_ne_zero.mpr (hl.injective.ne (mem_erase.mp hk).1.symm))
  have hs : ((univ.erase j).filter (fun k => k < j)).card = j.val := by
    calc
      _ = (range j.val).card := by
        refine card_bij (fun k _ => k.val) ?_ ?_ ?_
        · exact fun k hk => mem_range.mpr (mem_filter.mp hk).2
        · exact fun _ _ _ _ h => Fin.ext h
        intro k hk
        have ht := mem_range.mp hk
        let i : Fin (d+1) := ⟨k,ht.trans j.isLt⟩
        have hij : i < j := ht
        exact ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨hij.ne,mem_univ _⟩,hij⟩,rfl⟩
      _ = _ := card_range _
  have he : (-1 : ℝ)^j.val =
      ∏ k ∈ univ.erase j, (if k < j then (-1:ℝ) else 1) := by
    rw [←prod_filter, prod_const, hs]
  rw [he, ←prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with h|h
  · rw [ite_eq_left h, abs_of_neg (sub_neg.mpr (hl h))]
    ring
  rw [ite_eq_right (not_lt.mpr h.le), abs_of_pos (sub_pos.mpr (hl h)), one_mul]

private lemma single_out (E : Fin (d+1) → Matrix (Fin n) (Fin n) ℂ)
    (lam : Fin (d+1) → ℝ) (j : Fin (d+1)) :
    interProd E lam (univ.erase j) =
      ((↑(∏ k ∈ univ.erase j, (lam j - lam k)) : ℂ)) • E j := by
  rw [interProd, sum_eq_single j]
  · intro k _ h
    rw [prod_eq_zero (mem_erase.mpr ⟨h,mem_univ k⟩) (sub_self _), Complex.ofReal_zero, zero_smul]
  simp

private lemma antipode_map (h : IsDistanceRegular X d b c)
    (ha : IsAntipodalSizeTwo X d) :
    ∃ f : Fin n → Fin n, (∀ x, f x ≠ x) ∧ Function.Involutive f ∧
    ∀ x y, X.dist x y = d ↔ y = f x := by
  choose f hf hu using ha
  have hd : d ≠ 0 := by
    obtain ⟨u,v,he⟩ := h.2.1.2
    intro hd
    exact (hf u).1 ((dist_eq_zero_iff_of_connected h.1).mp ((hf u).2.trans hd)).symm
  refine ⟨f,fun x => (hf x).1,?_,?_⟩
  · intro x
    exact (hu (f x) x ⟨(hf x).1.symm, by rw [SimpleGraph.dist_comm]; exact (hf x).2⟩).symm
  · intro x y
    constructor
    · intro he
      exact hu x y ⟨fun hxy => hd (by subst y; simpa using he.symm),he⟩
    · rintro rfl
      exact (hf x).2

private lemma antipode_mul {f : Fin n → Fin n} (hf : ∀ x y, X.dist x y = d ↔ y = f x)
    (B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    (distMatrix X d * B) x y = B (f x) y := by
  simp [Matrix.mul_apply, distMatrix, hf]

private lemma idempotent_diag
    (hs : IsSchemeIdempotents (fun k : Fin (d+1) => distMatrix X k.val) E P Q)
    (j : Fin (d+1)) : ∃ i, 0 < (E j i i).re := by
  obtain ⟨_,hid,_,_,hne,_,he⟩ := hs
  have hh (x y : Fin n) : E j y x = starRingEnd ℂ (E j x y) := by
    rw [he j]
    simp [Matrix.smul_apply, Matrix.sum_apply, distMatrix, show X.dist x y = X.dist y x from SimpleGraph.dist_comm, map_sum, apply_ite]
  obtain ⟨u,v,hv⟩ : ∃ u v, E j u v ≠ 0 := by
    by_contra! h
    exact hne j (Matrix.ext fun i k => h i k)
  refine ⟨u, ?_⟩
  have hdiag := congrArg (fun T : Matrix (Fin n) (Fin n) ℂ => (T u u).re) (hid j)
  change ((E j * E j) u u).re = (E j u u).re at hdiag
  rw [← hdiag, Matrix.mul_apply, Complex.re_sum]
  have hsq (z : Fin n) : (E j u z * E j z u).re = Complex.normSq (E j u z) := by
    rw [hh u z, Complex.mul_conj, Complex.ofReal_re]
  simp_rw [hsq]
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨v,mem_univ _,Complex.normSq_pos.mpr hv⟩

theorem prove_claim_14 : Audit.A3528.claim_14 := by
  intro n d X b c E P Q lam hd ha hs hl hA j
  obtain ⟨f,_,hf,hmap⟩ := antipode_map hd ha
  obtain ⟨u,hu⟩ := idempotent_diag hs j
  obtain ⟨_,hid,ho,hsum,_,hp,_⟩ := hs
  let a := P j (Fin.last d)
  have he : distMatrix X d * E j = (a:ℂ) • E j := by
    have ht : distMatrix X d = ∑ k, (P k (Fin.last d) : ℂ) • E k := hp (Fin.last d)
    rw [ht, multiply_proj hid ho]
  have hm (x y : Fin n) : (E j (f x) y).re = a * (E j x y).re := by
    rw [← antipode_mul hmap (E j) x y, he, Matrix.smul_apply, smul_eq_mul]
    simp
  have ha2 : a * a = 1 := by
    have hh := hm (f u) u
    rw [hf, hm] at hh
    apply mul_right_cancel₀ hu.ne'
    rw [mul_assoc, one_mul, ← hh]
  have hh := (prod_support hd.1 hid ho hsum hA (univ.erase j)).2
  rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    single_out] at hh
  have hdist : X.dist (f u) u = d := by rw [SimpleGraph.dist_comm]; exact (hmap _ _).mpr rfl
  have he' := hh _ _ hdist
  obtain ⟨z,hz,hprod⟩ := factor_sign hl j
  rw [hprod, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, hm] at he'
  have hsign : a = (-1:ℝ)^j.val := by
    have hchoice : a = 1 ∨ a = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using ha2)
    rcases hchoice with h|h <;> rcases neg_one_pow_eq_or ℝ j.val with h'|h' <;>
      rw [h,h'] at he' ⊢ <;> norm_num at he' ⊢ <;> nlinarith [mul_pos hz hu]
  rw [he, hsign]
  push_cast
  rfl

private lemma adjacent_in_scheme (hd : 1 ≤ d) (h : IsDistanceRegular X d b c) :
    BelongsToScheme X (fun i : Fin (d+1) => distMatrix X i.val) := by
  let k : Fin (d+1) := ⟨1, by omega⟩
  refine ⟨drg_dist_scheme X b c h, fun i => if i = k then 1 else 0, ?_⟩
  rw [sum_eq_single k]
  · ext x y
    simp [k, distMatrix, SimpleGraph.adjMatrix_apply, SimpleGraph.dist_eq_one_iff_adj]
  · intro i _ hi
    simp [hi]
  simp

private lemma transfer_closure {t : ℝ} (h : IsDistanceRegular X d b c) (hp : HasPSTAt X t) :
    IsAntipodalSizeTwo X d ∧
      ∃ z : ℂ, transitionMatrix X t = z • distMatrix X d := by
  have hd : 1 ≤ d := by
    obtain ⟨u,v,huv,_⟩ := hp
    have h0 := mt (dist_eq_zero_iff_of_connected h.1 (u := u) (v := v)).mp huv
    have := h.2.1.1 u v
    omega
  obtain ⟨T,z,_,hu,_,hs⟩ := prove_claim_2 n d X _ t (adjacent_in_scheme hd h) hp
  obtain ⟨hh,ht⟩ := hs b c h
  refine ⟨?_,z,by rw [hu,ht]⟩
  intro u
  obtain ⟨v,hv,hunique⟩ := hh u
  refine ⟨v,⟨?_,hv⟩,fun y hy => hunique y hy.2⟩
  intro he
  subst v
  rw [SimpleGraph.dist_self] at hv
  omega

private lemma mix_value (X : SimpleGraph (Fin n)) (t : ℝ) (x y : Fin n) :
    mixingMatrix X t x y = (Complex.normSq (transitionMatrix X t x y) : ℂ) :=
  Complex.mul_conj _

private lemma mix_sum (X : SimpleGraph (Fin n)) (t : ℝ) (y : Fin n) :
    (∑ x, mixingMatrix X t x y) = 1 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M y y)
    (transitionMatrix_unitary X t).1
  change ((transitionMatrix X t)ᴴ * transitionMatrix X t) y y = (1 : Matrix (Fin n) (Fin n) ℂ) y y at h
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h
  exact mul_comm _ _

private lemma mix_at_transfer {t : ℝ} (h : IsDistanceRegular X d b c) (hp : HasPSTAt X t) :
    mixingMatrix X t = distMatrix X d := by
  obtain ⟨ha,z,hz⟩ := transfer_closure h hp
  obtain ⟨f,_,_,hm⟩ := antipode_map h ha
  have hu (x y : Fin n) : mixingMatrix X t x y = if x = f y then z * starRingEnd ℂ z else 0 := by
    rw [mixingMatrix, Matrix.of_apply, hz, Matrix.smul_apply, distMatrix, Matrix.of_apply,
      show X.dist x y = X.dist y x from SimpleGraph.dist_comm]
    simp only [hm]
    split <;> simp
  ext x y
  have hn := mix_sum X t y
  simp only [hu, sum_ite_eq', mem_univ, ite_true] at hn
  rw [hu, hn, distMatrix, Matrix.of_apply, SimpleGraph.dist_comm]
  simp only [hm]

private lemma mix_reflect {t : ℝ} (h2 : mixingMatrix X t * mixingMatrix X t = 1)
    (hn : mixingMatrix X t ≠ 1) : HasPSTAt X t := by
  let U := transitionMatrix X t
  let M := mixingMatrix X t
  obtain ⟨i,j,hij,hij'⟩ : ∃ i j, i ≠ j ∧ M i j ≠ 0 := by
    by_contra! ho
    apply hn
    ext i j
    rcases eq_or_ne i j with rfl|hne
    · rw [Matrix.one_apply_eq, ← mix_sum X t i, sum_eq_single i]
      · intro j _ hj
        exact ho j i hj
      simp
    rw [Matrix.one_apply_ne hne]
    exact ho _ _ hne
  have hval : ∀ x y, M x y = (Complex.normSq (U x y) : ℂ) := mix_value X t
  have hsym (x y : Fin n) : U x y = U y x := congrArg
    (fun A : Matrix (Fin n) (Fin n) ℂ => A y x) (transitionMatrix_unitary X t).2
  have hcol (k : Fin n) (hk : k ≠ i) : U k j = 0 := by
    have hs : (∑ x, M i x * M x k) = 0 := by
      change (mixingMatrix X t * mixingMatrix X t) i k = 0
      rw [h2, Matrix.one_apply_ne hk.symm]
    have hr : ∑ x, Complex.normSq (U i x) * Complex.normSq (U x k) = 0 := by
      apply Complex.ofReal_injective
      push_cast
      simpa only [hval] using hs
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun x _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))).mp
      hr j (mem_univ _)
    have hpos : Complex.normSq (U i j) ≠ 0 := fun h => hij' (by rw [hval,h]; simp)
    rw [hsym]
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos)
  refine ⟨j,i,hij.symm,U i j,?_⟩
  funext k
  rw [Matrix.mulVec_single, Pi.smul_apply, Pi.smul_apply, Pi.single_apply]
  rcases eq_or_ne k i with rfl|hk
  · simp [U]
  · simp [hk, U, show transitionMatrix X t k j = 0 from hcol k hk]

private lemma scalar_unique {B : Matrix (Fin n) (Fin n) ℂ} (hb : B ≠ 0) {u v : ℂ}
    (he : u • B = v • B) : u = v := by
  have hz : (u-v) • B = 0 := by rw [sub_smul, he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hb)

theorem prove_claim_18 : Audit.A3528.claim_18 := by
  intro n d X b c E P Q lam t hd h hs hl hA
  let μ (l : Fin (d+1)) :=
    ∑ k : Fin (d+1), ((n : ℂ)^2)⁻¹ *
      (∑ j, Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)) * (Q k j : ℂ)) *
      (∑ j, starRingEnd ℂ (Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ))) * (Q k j : ℂ)) *
      (P l k : ℂ)
  let M := mixingMatrix X t
  have hspect (l : Fin (d+1)) : M * E l = μ l • E l :=
    prove_claim_17 n d X b c E P Q lam t h hs hA l
  have hne := hs.2.2.2.2.1
  change HasPSTAt X t ↔ ∀ l : Fin (d+1), (-1:ℂ)^l.val = μ l
  constructor
  · intro hp l
    have he : M = distMatrix X d := mix_at_transfer h hp
    have ht := prove_claim_14 n d X b c E P Q lam h (transfer_closure h hp).1 hs hl hA l
    exact scalar_unique (hne l) (by rw [← hspect, he, ht])
  intro hf
  have hstep (l : Fin (d+1)) : M * E l = ((-1:ℂ)^l.val) • E l := by
    rw [hspect, hf]
  have hsq : M * M = 1 := by
    have hsum := hs.2.2.2.1
    calc
      M * M = (M * M) * ∑ l, E l := by rw [hsum, Matrix.mul_one]
      _ = ∑ l, E l := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [Matrix.mul_assoc, hstep, Matrix.mul_smul, hstep, smul_smul, ← mul_pow]
        simp
      _ = 1 := hsum
  apply mix_reflect hsq
  intro hid
  let i : Fin (d+1) := ⟨1,by omega⟩
  have he := hstep i
  rw [show M = 1 from hid, Matrix.one_mul, show i.val = 1 from rfl, pow_one] at he
  have hz : (1:ℂ) = -1 := scalar_unique (hne i) (by rw [one_smul]; exact he)
  norm_num at hz

private lemma build_scheme
    {A : Fin (d+1) → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsAssociationScheme A) (hself : ∀ j, (E j).IsHermitian)
    (hid : ∀ j, E j * E j = E j) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (hs : ∑ j, E j = 1) (hne : ∀ j, E j ≠ 0)
    (hmem : ∀ j, ∃ g : Fin (d+1) → ℂ, E j = ∑ k, g k • A k) (hn : 0 < n) :
    ∃ P Q, IsSchemeIdempotents A E P Q := by
  choose g hg using hmem
  let R (j k : Fin (d+1)) := (g j k).re
  have hR (j) : E j = ∑ k, (R j k : ℂ) • A k := by
    ext x y
    obtain ⟨k,hk,huniq⟩ := scheme_disjoint_support hA x y
    have hm (f : Fin (d+1) → ℂ) : (∑ l, f l • A l) x y = f k := by
      rw [Matrix.sum_apply, sum_eq_single k]
      · rw [Matrix.smul_apply, hk, smul_eq_mul, mul_one]
      · intro l _ hl
        have hz : A l x y = 0 := (hA.1 l x y).resolve_right (fun hh => hl (huniq l hh))
        rw [Matrix.smul_apply, hz, smul_zero]
      simp
    have hsym : E j y x = E j x y := by
      rw [hg,Matrix.sum_apply,Matrix.sum_apply]
      refine sum_congr rfl fun l _ => ?_
      have he : A l y x = A l x y :=
        congrArg (fun T : Matrix (Fin n) (Fin n) ℂ => T x y) (hA.2.2.1 l)
      rw [Matrix.smul_apply, Matrix.smul_apply, he]
    have he : starRingEnd ℂ (E j x y) = E j x y := by
      change star (E j x y) = _
      exact (hself j).apply y x |>.trans hsym
    rw [hg, hm, hm]
    rw [hg, hm] at he
    exact (Complex.conj_eq_iff_re.mp he).symm
  let F : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin (d+1) → ℝ) := {
    toFun := fun f k => ∑ j, f j * R j k
    map_add' := by intro f g; ext k; simp [add_mul, sum_add_distrib]
    map_smul' := by intro t f; ext k; simp [mul_assoc, Finset.mul_sum]
  }
  have change_basis (z : Fin (d+1) → ℝ) :
      ∑ j, (z j : ℂ) • E j = ∑ k, ((F z k : ℝ) : ℂ) • A k := by
    calc
      _ = ∑ j, ∑ k, ((z j:ℂ) * R j k) • A k := by
        refine sum_congr rfl fun j _ => ?_
        rw [hR, Finset.smul_sum]
        exact sum_congr rfl fun k _ => smul_smul _ _ _
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        change _ = (((∑ j, z j * R j k : ℝ) : ℂ)) • A k
        rw [Complex.ofReal_sum, Finset.sum_smul]
        simp only [Complex.ofReal_mul]
  have hinj : Function.Injective F := by
    intro x y he
    have hxy : (∑ j, (x j:ℂ) • E j) = ∑ j, (y j:ℂ) • E j := by
      rw [change_basis, change_basis, he]
    funext j
    apply Complex.ofReal_injective
    apply scalar_unique (hne j)
    exact (multiply_proj hid ho (fun i => (x i:ℂ)) j).symm.trans
      ((congrArg (· * E j) hxy).trans (multiply_proj hid ho _ j))
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose p hp using fun i => hsurj (Pi.single i 1)
  let P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := Matrix.of fun j k => p k j
  let Q : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := Matrix.of fun k j => (n:ℝ) * R j k
  refine ⟨P,Q,hA,hid,ho,hs,hne,?_,?_⟩
  · intro i
    change A i = ∑ j, (p i j : ℂ) • E j
    rw [change_basis, hp, sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    simp
  intro j
  rw [hR, Finset.smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  simp [Q, show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne']

private lemma distance_basis (hd : 1 ≤ d) (h : IsDistanceRegular X d b c)
    (hl : StrictAnti lam)
    (he : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) μ ↔
        ∃ k : Fin (d+1), μ = (lam k : ℂ)) :
    ∃ E P Q, IsSchemeIdempotents (fun i : Fin (d+1) => distMatrix X i.val) E P Q ∧
      X.adjMatrix ℂ = ∑ j, (lam j : ℂ) • E j := by
  let A := X.adjMatrix ℂ
  have ha : A.IsHermitian := by
    ext x y
    simp [A,SimpleGraph.adjMatrix_apply,SimpleGraph.adj_comm]
  let z (i : Fin n) : ℂ := ha.eigenvalues i
  let w (j : Fin (d+1)) : ℂ := lam j
  have hw : Function.Injective w := fun i j hh => hl.injective (Complex.ofReal_injective hh)
  have hspec (μ : ℂ) : (∃ i, z i = μ) ↔ ∃ j, μ = w j := by
    have hh := he μ
    change Module.End.HasEigenvalue (Matrix.toLin' A) μ ↔ _ at hh
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      Matrix.mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots A.charpoly_monic.ne_zero,
      ha.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hh
    simpa only [mem_val, mem_univ, true_and, z, w, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] using hh
  choose idx hidx using fun i => (hspec (z i)).mp ⟨i,rfl⟩
  have honto : Function.Surjective idx := by
    intro j
    obtain ⟨i,hi⟩ := (hspec (w j)).mpr ⟨j,rfl⟩
    exact ⟨i,hw ((hidx i).symm.trans hi)⟩
  let D (j : Fin (d+1)) : Matrix (Fin n) (Fin n) ℂ :=
    diagonal (fun i => if idx i = j then 1 else 0)
  let U := ha.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  let E (j : Fin (d+1)) := T (D j)
  have hsum : ∑ j, D j = 1 := by
    ext i k
    by_cases he' : i = k <;> simp [D, Matrix.sum_apply, Matrix.one_apply, he']
  have hz : A = T (diagonal z) := ha.spectral_theorem
  have hdiag : diagonal z = ∑ j, w j • D j := by
    ext i k
    rcases eq_or_ne i k with rfl|hne
    · rw [Matrix.sum_apply, sum_eq_single (idx i)]
      · simp [D,hidx]
      · intro j _ hj
        simp [D, Ne.symm hj]
      simp
    simp [D, Matrix.sum_apply, hne]
  have hA : A = ∑ j, w j • E j := by
    rw [hz,hdiag,map_sum]
    exact sum_congr rfl fun j _ => map_smul T (w j) (D j)
  have hh (j) : (E j).IsHermitian := by
    have hs : star (D j) = D j := by
      ext i k
      by_cases he' : i = k <;> simp [D, he', Ne.symm]
    change star (T (D j)) = T (D j)
    rw [← map_star,hs]
  have hid (j) : E j * E j = E j := by
    change T (D j) * T (D j) = T (D j)
    rw [← map_mul]
    apply congrArg T
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  have ho (j k) (hne : j ≠ k) : E j * E k = 0 := by
    change T (D j) * T (D k) = 0
    rw [← map_mul, ← map_zero T]
    apply congrArg T
    unfold D
    rw [diagonal_mul_diagonal]
    ext i l
    simp [Matrix.diagonal_apply]
    intro _ h1 h2
    exact hne (h2.symm.trans h1)
  have hne (j) : E j ≠ 0 := by
    obtain ⟨i,hi⟩ := honto j
    intro hh'
    have ht : D j = 0 := T.injective (hh'.trans (map_zero T).symm)
    have hz' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) ht
    simp [D,hi] at hz'
  have hs : ∑ j, E j = 1 := by
    change ∑ j, T (D j) = 1
    rw [←map_sum, hsum, map_one]
  have hp := adjacent_in_scheme hd h
  have hmem (j) : ∃ g : Fin (d+1) → ℂ,
      E j = ∑ k, g k • distMatrix X k.val := by
    let p := Lagrange.basis univ w j
    have hv (i : Fin n) : p.eval (z i) = if idx i = j then 1 else 0 := by
      rw [hidx]
      split
      · rename_i he'
        rw [he']
        exact Lagrange.eval_basis_self hw.injOn (mem_univ _)
      rename_i he'
      exact Lagrange.eval_basis_of_ne (Ne.symm he') (mem_univ _)
    have he' : Polynomial.aeval A p = E j := by
      rw [hz]
      dsimp only [E,T]
      rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply,
        aeval_conj_diagonal _ _ _ U.property.2 U.property.1 p]
      simp only [hv,D]
    rw [← he']
    exact scheme_aeval_mem hp.1 hp.2 p
  have hn : 0 < n := by obtain ⟨u,v,_⟩ := h.2.1.2; exact Nat.zero_lt_of_lt u.isLt
  obtain ⟨P,Q,hdata⟩ := build_scheme hp.1 hh hid ho hs hne hmem hn
  exact ⟨E,P,Q,hdata,hA⟩

private lemma fixed_iff_even (h : IsDistanceRegular X d b c)
    (ha : IsAntipodalSizeTwo X d)
    (hs : IsSchemeIdempotents (fun k : Fin (d+1) => distMatrix X k.val) E P Q)
    (hl : StrictAnti lam) (hA : X.adjMatrix ℂ = ∑ j, (lam j : ℂ) • E j) (j : Fin (d+1)) :
    distMatrix X d * E j = E j ↔ Even j.val := by
  rw [prove_claim_14 n d X b c E P Q lam h ha hs hl hA j]
  constructor
  · intro he
    have ht := scalar_unique (hs.2.2.2.2.1 j) (he.trans (one_smul ℂ (E j)).symm)
    by_contra hodd
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at ht
    norm_num at ht
  intro h'
  rw [h'.neg_one_pow, one_smul]

private lemma antipode_permutation (h : IsDistanceRegular X d b c)
    (ha : IsAntipodalSizeTwo X d) : IsFixedPointFreeInvolutionMatrix (distMatrix X d) := by
  obtain ⟨f,hf,hi,hm⟩ := antipode_map h ha
  refine ⟨⟨f,f,hi,hi⟩,hf,hi,?_⟩
  intro u v
  change distMatrix X d u v = if f u = v then 1 else 0
  simp [distMatrix, hm, eq_comm]

private lemma pair_transfer (h : IsDistanceRegular X d b c)
    (ha : IsAntipodalSizeTwo X d) {t : ℝ}
    (hp : ∃ z : ℂ, transitionMatrix X t = z • distMatrix X d) :
    ∃ u v, X.dist u v = d ∧ HasPSTBetweenAt X u v t := by
  obtain ⟨z,hz⟩ := hp
  obtain ⟨u,_,_⟩ := h.2.1.2
  obtain ⟨v,⟨hv,hd⟩,_⟩ := ha u
  obtain ⟨f,_,_,hf⟩ := antipode_map h ha
  have he := (hf u v).mp hd
  refine ⟨u,v,hd,hv.symm,z,?_⟩
  change (transitionMatrix X t) *ᵥ Pi.single u 1 = _
  funext i
  rw [Matrix.mulVec_single, Pi.smul_apply, Pi.smul_apply, Matrix.col_apply, hz,
    Matrix.smul_apply, distMatrix, Matrix.of_apply, SimpleGraph.dist_comm, Pi.single_apply]
  simp [hf,he]

theorem prove_claim_9 : Audit.A3528.claim_9 := by
  intro n d X b c lam t h hl he
  have hd (ha : IsAntipodalSizeTwo X d) : 1 ≤ d := by
    obtain ⟨u,_,_⟩ := h.2.1.2
    obtain ⟨v,⟨hne,hdist⟩,_⟩ := ha u
    have hpos := mt (dist_eq_zero_iff_of_connected h.1 (u := u) (v := v)).mp hne.symm
    omega
  constructor
  · intro hp
    obtain ⟨ha,hp'⟩ := transfer_closure h hp
    obtain ⟨E,P,Q,hs,hA⟩ := distance_basis (hd ha) h hl he
    obtain ⟨u,v,huv,hpair⟩ := pair_transfer h ha hp'
    obtain ⟨k,hk,_,lamZ,hZ,hpos,hneg,ht⟩ :=
      (prove_claim_13 n d X _ E P Q lam u v t hs hl hA).mp hpair
    have hkd : k.val = d := by
      change distMatrix X k.val u v = 1 at hk
      by_contra hh
      simp [distMatrix,huv,Ne.symm hh] at hk
    refine ⟨ha,lamZ,hZ,fun j hj => hpos j ?_,fun j hj => hneg j ?_,ht⟩
    · rw [hkd]
      exact (fixed_iff_even h ha hs hl hA j).mpr hj
    · rw [hkd]
      exact mt (fixed_iff_even h ha hs hl hA j).mp (Nat.not_even_iff_odd.mpr hj)
  rintro ⟨ha,lamZ,hZ,hpos,hneg,ht⟩
  obtain ⟨E,P,Q,hs,hA⟩ := distance_basis (hd ha) h hl he
  obtain ⟨u,_,_⟩ := h.2.1.2
  obtain ⟨v,⟨_,huv⟩,_⟩ := ha u
  have hp : HasPSTBetweenAt X u v t := by
    apply (prove_claim_13 n d X _ E P Q lam u v t hs hl hA).mpr
    refine ⟨Fin.last d, ?_, antipode_permutation h ha, lamZ,hZ,fun j hj => hpos j ?_,
      fun j hj => hneg j ?_,ht⟩
    · simp [distMatrix,huv]
    · exact (fixed_iff_even h ha hs hl hA j).mp hj
    · exact Nat.not_even_iff_odd.mp (mt (fixed_iff_even h ha hs hl hA j).mpr hj)
  exact ⟨u,v,hp⟩

end Sub.S8071
