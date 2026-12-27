import Mathlib
import Audit.A7770

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10361

open MeasureTheory Finset Filter Audit.A7770
open scoped Classical

-- Shifting each third coordinate by 0,...,K creates more than 4(5n+1) M₂ points.
theorem count7770 (n H L : ℕ) (B D : ℝ)
    (hn : 1 ≤ n) (hp : 1 ≤ H) (hb : 0 < B)
    (h : (n:ℝ) / B * H ≤ D * L) :
    (5*n+1)*4*H < L * (⌊32*D*B⌋₊ + 1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (H:ℝ) := by exact_mod_cast hp
  have h' : (n:ℝ)*H ≤ D*L*B := by
    rw [div_mul_eq_mul_div] at h
    exact (div_le_iff₀ hb).mp h
  suffices (5*(n:ℝ)+1)*4*H < (L:ℝ) * ((⌊32*D*B⌋₊:ℝ) + 1) by
    exact_mod_cast this
  calc
    _ < 32*n*(H:ℝ) := mul_lt_mul_of_pos_right (by linarith) hp'
    _ ≤ (L:ℝ) * (32*D*B) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)

theorem small_scale7770 (N : ℕ → ℕ) (v : ∀ m, Speeds (N m)) (B : ℕ → ℝ)
    (S : setup3 N v) (T : scale3 N B) (C ε : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ m in atTop, 0 < B m ∧ C * B m ≤ ε * Real.log (N m) ∧ C * B m ≤ (N m:ℝ) := by
  obtain ⟨b,hb,bl⟩ := T.1
  have hlog : Tendsto (fun m => Real.log (N m)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp S.1)
  have hll : Tendsto (fun m => Real.log (Real.log (N m))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have ho := (T.2.trans_isLittleO S.2.1).bound
    (show 0 < min ε 1 / C by positivity)
  filter_upwards [bl, ho, hlog.eventually (eventually_ge_atTop 0),
    hll.eventually (eventually_ge_atTop 1), S.1.eventually (eventually_ge_atTop 1)]
    with m hbm ho' hl hll' hn
  have hB := hb.trans_le hbm
  have h2 := one_le_pow₀ hll' (n := 2)
  have hl' : 0 ≤ Real.log (N m) := hl
  simp only [Real.norm_eq_abs, abs_of_pos hB, abs_of_nonneg (div_nonneg hl' (sq_nonneg _))] at ho'
  have hcb : C * B m ≤ min ε 1 * Real.log (N m) := by
    rw [mul_comm, ← le_div_iff₀ hc]
    refine ho'.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_self hl' h2) (by positivity)) hc.le
  refine ⟨hB, hcb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hl'), hcb.trans ?_⟩
  have hn' : 0 < (N m : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ 1 * Real.log (N m) := mul_le_mul_of_nonneg_right (min_le_right _ _) hl'
    _ ≤ (N m:ℝ) := by linarith [Real.log_le_sub_one_of_pos hn']


noncomputable def zeros7770 {r : ℕ} (w : Speeds r) (R : ℝ) : Finset (Speeds r) :=
  (coeffBox (fun _ => R)).filter fun a => dotZ w a = 0

theorem in_box7770 {r : ℕ} {w : Speeds r} {R : ℝ} {x : Speeds r}
    (h : x ∈ zeros7770 w R) (i : Fin r) : -⌊R⌋ ≤ x i ∧ x i ≤ ⌊R⌋ :=
  mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp h).1 i)

theorem equation7770 {u v w : ℤ} {R : ℝ} {x : Speeds 3}
    (h : x ∈ zeros7770 ![u,v,w] R) : x 0*u + x 1*v + x 2*w = 0 := by
  simpa [dotZ, Fin.sum_univ_succ, add_assoc] using (mem_filter.mp h).2

def bucket7770 (x : Speeds 3 × ℕ) : ℤ × Bool × Bool :=
  (x.1 2 + x.2, decide (0 ≤ x.1 0), decide (0 ≤ x.1 1))

theorem signed_diff7770 (R x y : ℤ) (hx : -R ≤ x ∧ x ≤ R) (hy : -R ≤ y ∧ y ≤ R)
    (same : decide (0 ≤ x) = decide (0 ≤ y)) : -R ≤ x-y ∧ x-y ≤ R := by
  simp only [decide_eq_decide] at same
  omega

-- A bucket7770 with more than M₂ entries cannot have constant third coordinate.
theorem varied7770 (u v w : ℤ) (R : ℝ) (F : Finset (Speeds 3 × ℕ))
    (h : ∀ x ∈ F, x.1 ∈ zeros7770 ![u,v,w] R)
    (same : ∀ x ∈ F, ∀ y ∈ F, bucket7770 x = bucket7770 y)
    (size : (zeros7770 ![u,v] R).card < F.card) :
    ∃ x ∈ F, ∃ y ∈ F, x.1 2 < y.1 2 := by
  obtain ⟨a,ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt size)
  by_contra! no
  have const (x : Speeds 3 × ℕ) (hx : x ∈ F) : x.1 2 = a.1 2 :=
    le_antisymm (no a ha x hx) (no x hx a ha)
  let g := fun x : Speeds 3 × ℕ => ![x.1 0 - a.1 0, x.1 1 - a.1 1]
  apply size.not_ge
  refine card_le_card_of_injOn g ?_ ?_
  · intro x hx
    have signs := congrArg Prod.snd (same x hx a ha)
    have s0 := congrArg Prod.fst signs
    have s1 := congrArg Prod.snd signs
    apply mem_filter.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      apply mem_Icc.mpr
      fin_cases i
      · exact signed_diff7770 _ _ _ (in_box7770 (h x hx) 0) (in_box7770 (h a ha) 0) s0
      · exact signed_diff7770 _ _ _ (in_box7770 (h x hx) 1) (in_box7770 (h a ha) 1) s1
    · simp [dotZ, Fin.sum_univ_succ, g]
      have e := equation7770 (h x hx)
      rw [const x hx] at e
      linear_combination e - equation7770 (h a ha)
  · intro x hx y hy he
    have e0 : x.1 0 = y.1 0 := sub_left_inj.mp (congrFun he 0)
    have e1 : x.1 1 = y.1 1 := sub_left_inj.mp (congrFun he 1)
    have e2 := (const x hx).trans (const y hy).symm
    have eq : x.1 2 + x.2 = y.1 2 + y.2 := congrArg Prod.fst (same x hx y hy)
    apply Prod.ext
    · funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
    · omega


theorem close_pair7770 (u v w : ℤ) (n K : ℕ) (R : ℝ)
    (hk : K ≤ n) (hr : R ≤ 2 * n)
    (size : (5*n+1)*4*(zeros7770 ![u,v] R).card < (zeros7770 ![u,v,w] R).card * (K+1)) :
    ∃ x ∈ zeros7770 ![u,v,w] R, ∃ y ∈ zeros7770 ![u,v,w] R,
      0 < y 2 - x 2 ∧ y 2 - x 2 ≤ (K:ℤ) := by
  let S := zeros7770 ![u,v,w] R ×ˢ range (K+1)
  let T := Icc (-2*(n:ℤ)) (3*n) ×ˢ (univ : Finset (Bool × Bool))
  have hr' : ⌊R⌋ ≤ 2 * (n:ℤ) := by exact_mod_cast (Int.floor_le R).trans hr
  have maps : ∀ x ∈ S, bucket7770 x ∈ T := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    have a := in_box7770 h1 2
    have b := mem_range.mp h2
    refine mem_product.mpr ⟨mem_Icc.mpr ?_,mem_univ _⟩
    change -2*(n:ℤ) ≤ x.1 2 + x.2 ∧ x.1 2 + x.2 ≤ 3*n
    omega
  have hT : T.card = (5*n+1)*4 := by
    have hz : (Icc (-2*(n:ℤ)) (3*n)).card = 5*n+1 := by rw [Int.card_Icc]; omega
    unfold T
    rw [card_product, hz]
    simp
  have big : T.card * (zeros7770 ![u,v] R).card < S.card := by
    unfold S
    rw [hT, card_product, card_range]
    exact size
  obtain ⟨c,_,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps big
  let F := S.filter (fun x => bucket7770 x = c)
  have hF (x) (hx : x ∈ F) : x.1 ∈ zeros7770 ![u,v,w] R ∧ x.2 ≤ K :=
    (mem_product.mp (mem_filter.mp hx).1).imp_right fun h2 => Nat.le_of_lt_succ (mem_range.mp h2)
  have same (x) (hx : x ∈ F) (y) (hy : y ∈ F) : bucket7770 x = bucket7770 y :=
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  obtain ⟨x,hx,y,hy,hlt⟩ := varied7770 u v w R F (fun x hx => (hF x hx).1) same hc
  refine ⟨x.1,(hF x hx).1,y.1,(hF y hy).1,sub_pos.mpr hlt,?_⟩
  have eq : x.1 2 + x.2 = y.1 2 + y.2 := congrArg Prod.fst (same x hx y hy)
  have := (hF x hx).2
  omega


-- Every short integer triple with nonzero last component determines at most
-- one speed index. Count the entire cube, including nonprimitive triples.
theorem except11 (N : ℕ → ℕ) (v : ∀ m, Speeds (N m)) (B : ℕ → ℝ)
    (S : setup3 N v) (T : scale3 N B) (D ε : ℝ) (hd : 0 < D) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ i j : Fin (N m), ∃ E : Finset (Fin (N m)),
      (E.card:ℝ) ≤ (N m:ℝ) ^ (3/4 + ε) ∧ ∀ k,
        (∃ z : Fin 3 → ℤ, z 2 ≠ 0 ∧ z 0 * v m i + z 1 * v m j + z 2 * v m k = 0 ∧
          ∀ l, |(z l:ℝ)| ≤ 8*D*B m) → k ∈ E := by
  filter_upwards [S.2.2.2, small_scale7770 N v B S T (16*D) (1/4)
    (by positivity) (by norm_num)] with m hm hb
  intro i j
  let P := fun k (z : Fin 3 → ℤ) => z 2 ≠ 0 ∧
    z 0 * v m i + z 1 * v m j + z 2 * v m k = 0 ∧ ∀ l, |(z l:ℝ)| ≤ 8*D*B m
  let E := univ.filter fun k => ∃ z, P k z
  refine ⟨E, ?_, fun k h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  let t := ⌊8*D*B m⌋
  let A := Icc (-t) t
  let Z : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => A
  have ex : ∀ k ∈ E, ∃ z, P k z := fun k h => (mem_filter.mp h).2
  choose! f hf using ex
  have count : E.card ≤ Z.card := by
    apply card_le_card_of_injOn f
    · intro k hk
      apply Fintype.mem_piFinset.mpr
      intro l
      have h : |f k l| ≤ t := Int.le_floor.mpr (by
        rw [Int.cast_abs]
        exact (hf k hk).2.2 l)
      exact mem_Icc.mpr (abs_le.mp h)
    · intro k hk r hr hkr
      have a := (hf k hk).2.1
      have b := (hf r hr).2.1
      rw [hkr] at a
      exact hm.2.1.2 (mul_left_cancel₀ (hf r hr).1 (add_left_cancel (a.trans b.symm)))
  have hn : 1 ≤ (N m:ℝ) := by exact_mod_cast hm.1
  have hn' : 0 < (N m:ℝ) := by linarith
  have ht : 0 ≤ t := Int.floor_nonneg.mpr (by have := hb.1; positivity)
  have size : (A.card:ℝ) ≤ (N m:ℝ) ^ (1/4:ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos hn' (1/4:ℝ))
    rw [Real.log_rpow hn'] at h
    have ha : (A.card : ℤ) = t + 1 - -t := by
      rw [show A = Icc (-t) t from rfl, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have hr : (A.card:ℝ) = (t:ℝ) + 1 - -(t:ℝ) := by exact_mod_cast ha
    have hfloor : (t:ℝ) ≤ 8*D*B m := Int.floor_le _
    linarith [hb.2.1]
  have hcard : Z.card = A.card ^ 3 := by
    unfold Z
    rw [Fintype.card_piFinset]
    simp
  calc
    _ ≤ (Z.card:ℝ) := by exact_mod_cast count
    _ = (A.card:ℝ) ^ 3 := by exact_mod_cast hcard
    _ ≤ ((N m:ℝ) ^ (1/4:ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) size _
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hn'.le]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)

-- Translate a short integer interval by each separated point.
theorem sepCount11 {α : Type} (s : Finset α) (f : α → ℤ) (R L : ℤ)
    (hR : 0 ≤ R) (hL : 0 < L) (bnd : ∀ x ∈ s, |f x| ≤ R)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → L ≤ |f x - f y|) :
    (s.card:ℤ)*L ≤ 2*R + L := by
  have h : (s ×ˢ Ico 0 L).card ≤ (Ico (-R) (R+L)).card := by
    apply card_le_card_of_injOn (fun z : α × ℤ => f z.1 + z.2)
    · rintro ⟨x,i⟩ hx
      obtain ⟨hx,hi⟩ := mem_product.mp hx
      have hi' := mem_Ico.mp hi
      have hh := abs_le.mp (bnd x hx)
      apply mem_Ico.mpr
      dsimp at *
      omega
    · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy hxy
      obtain ⟨hx,hi⟩ := mem_product.mp hx
      obtain ⟨hy,hj⟩ := mem_product.mp hy
      have hi' := mem_Ico.mp hi
      have hj' := mem_Ico.mp hj
      dsimp at *
      by_cases e : x = y
      · subst y
        exact Prod.ext rfl (add_left_cancel hxy)
      · have q := sep x hx y hy e
        exact False.elim (not_lt_of_ge q (abs_lt.mpr (by omega)))
  rw [card_product, Int.card_Ico, Int.card_Ico, sub_zero] at h
  have hc := Int.ofNat_le.mpr h
  rw [Int.natCast_mul, Int.toNat_of_nonneg hL.le,
    Int.toNat_of_nonneg (by omega : 0 ≤ R+L - -R)] at hc
  omega

theorem fibres11 {α : Type} (s : Finset α) (d f : α → ℤ) (R L : ℤ)
    (hR : 0 ≤ R) (hL : 0 < L) (bnd : ∀ x ∈ s, |f x| ≤ R)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d x = d y → L ≤ |f x - f y|) :
    (s.card:ℤ)*L ≤ ((s.image d).card:ℤ)*(2*R + L) := by
  have he := card_eq_sum_card_fiberwise (s := s) (t := s.image d) (f := d)
    (fun x hx => mem_image_of_mem d hx)
  rw [he, Nat.cast_sum, sum_mul]
  calc
    _ ≤ ∑ _a ∈ s.image d, (2*R + L) := by
      refine sum_le_sum fun a _ => sepCount11 _ f R L hR hL ?_ ?_
      · exact fun x hx => bnd x (mem_filter.mp hx).1
      · exact fun x hx y hy ne => sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
          ne ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem near11 (F : Finset (Fin 3 → ℤ)) (big : 1 < F.card) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ r, 0 < |a r - b r| ∧ (∀ i, |a i - b i| ≤ |a r - b r|) ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ i, |a r - b r| ≤ |x i - y i| := by
  let D := fun q : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
    univ.sup' univ_nonempty (fun i => |q.1 i - q.2 i|)
  have ne : F.offDiag.Nonempty := by
    obtain ⟨a,ha,b,hb,h⟩ := one_lt_card.mp big
    exact ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,h⟩⟩
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := exists_min_image _ D ne
  obtain ⟨ha,hb,neab⟩ := mem_offDiag.mp hab
  obtain ⟨r,_,hr⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |a i - b i|)
  change D (a,b) = |a r - b r| at hr
  have hmax : ∀ i, |a i - b i| ≤ |a r - b r| := by
    intro i
    rw [← hr]
    exact le_sup' (fun i => |a i - b i|) (mem_univ i)
  refine ⟨a,ha,b,hb,r,?_,hmax,?_⟩
  · by_contra! nh
    apply neab
    funext i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hmax i).trans nh))
  · intro x hx y hy nexy
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |x i - y i|)
    exact ⟨i,hr.symm.le.trans ((hmin (x,y) (mem_offDiag.mpr ⟨hx,hy,nexy⟩)).trans hi.le)⟩

theorem col11 {x y : Fin 3 → ℤ} {u v w : ℤ} (hw : w ≠ 0)
    (hx : x 0*u + x 1*v + x 2*w = 0)
    (hy : y 0*u + y 1*v + y 2*w = 0)
    (h : x 0*y 1 - x 1*y 0 = 0) (i j : Fin 3) :
    x i*y j = x j*y i := by
  have e : x 0*y 2 = x 2*y 0 := by
    apply mul_left_cancel₀ hw
    linear_combination x 0 * hy - y 0 * hx - v * h
  have f : x 1*y 2 = x 2*y 1 := by
    apply mul_left_cancel₀ hw
    linear_combination x 1 * hy - y 1 * hx + u * h
  have g := sub_eq_zero.mp h
  fin_cases i <;> fin_cases j <;> first | rfl | exact e | exact f | exact g | exact e.symm | exact f.symm | exact g.symm

-- Nonzero integral determinants allow a second independent count.
theorem spread11 {α : Type} (s : Finset α) (d : α → ℤ) (p n L : ℤ)
    (hp : p ≠ 0) (hn : 0 < n) (hL : 0 < L)
    (dv : ∀ x ∈ s, p ∣ d x) (bnd : ∀ x ∈ s, |d x| ≤ 4*n*L)
    (ne : ∃ x ∈ s, d x ≠ 0)
    (fib : (s.card:ℤ)*L ≤ ((s.image d).card:ℤ)*(8*n)) :
    (s.card:ℤ)*|p| ≤ 96*n^2 := by
  obtain ⟨x,hx,h⟩ := ne
  have pL : |p| ≤ 4*n*L :=
    (Int.le_of_dvd (abs_pos.mpr h) ((abs_dvd_abs _ _).mpr (dv x hx))).trans (bnd x hx)
  have dcount : ((s.image d).card:ℤ)*|p| ≤ 2*(4*n*L) + |p| := by
    apply sepCount11 (s.image d) id _ _ (by positivity) (abs_pos.mpr hp)
    · intro a ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      exact bnd y hy
    · intro a ha b hb hab
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      exact Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hab))
        ((abs_dvd_abs _ _).mpr (dvd_sub (dv y hy) (dv z hz)))
  apply le_of_mul_le_mul_right _ hL
  calc
    _ = (s.card:ℤ)*L*|p| := by ring
    _ ≤ ((s.image d).card:ℤ)*(8*n)*|p| := mul_le_mul_of_nonneg_right fib (abs_nonneg _)
    _ = ((s.image d).card:ℤ)*|p| * (8*n) := by ring
    _ ≤ (2*(4*n*L) + 4*n*L)*(8*n) := mul_le_mul_of_nonneg_right
      (dcount.trans (add_le_add_right pL _)) (by positivity)
    _ = _ := by ring

-- A shortest nonzero difference z supplies a coordinate r with maximal gap L.
-- Points with equal determinants lie along z, so r still separates them by L.
theorem packing11 {n : ℕ} (hn : 0 < n) (F : Finset (Fin 3 → ℤ)) (big : 1 < F.card)
    (bound : ∀ x ∈ F, ∀ i, |x i| ≤ 2*(n:ℤ)) (p : ℤ) (hp : p ≠ 0)
    (div : ∀ x ∈ F, ∀ y ∈ F, p ∣ x 0*y 1 - x 1*y 0) (u v w : ℤ) (hw : w ≠ 0)
    (plane : ∀ x ∈ F, x 0*u + x 1*v + x 2*w = 0) (nz : ∃ x ∈ F, x 2 ≠ 0) :
    (F.card:ℝ)*|(p:ℝ)| ≤ 96*(n:ℝ)^2 ∨
      ∃ z : Fin 3 → ℤ, z 2 ≠ 0 ∧ z 0*u + z 1*v + z 2*w = 0 ∧
        ∀ i, (F.card:ℝ)*|(z i:ℝ)| ≤ 8*n := by
  obtain ⟨a,ha,b,hb,r,hr,hmax,hmin⟩ := near11 F big
  let z := a-b
  let L := |z r|
  let d := fun x : Fin 3 → ℤ => z 0*x 1 - z 1*x 0
  have hL : 0 < L := hr
  have mx : ∀ i, |z i| ≤ L := hmax
  have top : L ≤ 4*(n:ℤ) := by
    change |a r - b r| ≤ _
    exact (abs_sub _ _).trans ((add_le_add (bound a ha r) (bound b hb r)).trans (by omega))
  have sub : ∀ x ∈ F, ∀ y ∈ F,
      (x-y) 0*u + (x-y) 1*v + (x-y) 2*w = 0 := by
    intro x hx y hy
    simp only [Pi.sub_apply]
    linear_combination plane x hx - plane y hy
  have hz : z 0*u + z 1*v + z 2*w = 0 := sub a ha b hb
  have sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → d x = d y → L ≤ |x r - y r| := by
    intro x hx y hy ne e
    have det : z 0*(x-y) 1 - z 1*(x-y) 0 = 0 := by
      change z 0*x 1 - z 1*x 0 = z 0*y 1 - z 1*y 0 at e
      simp only [Pi.sub_apply]
      linear_combination e
    obtain ⟨i,hi⟩ := hmin x hx y hy ne
    have h := col11 hw hz (sub x hx y hy) det r i
    simp only [Pi.sub_apply] at h
    apply le_of_mul_le_mul_left _ hL
    calc
      _ ≤ L * |x i-y i| := mul_le_mul_of_nonneg_left hi hL.le
      _ = |z i| * |x r-y r| := by
        change |z r| * _ = _
        rw [← abs_mul, h, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mx i) (abs_nonneg _)

  by_cases ne : ∃ x ∈ F, d x ≠ 0
  · left
    have fib : (F.card:ℤ)*L ≤ ((F.image d).card:ℤ)*(8*n) := by
      apply (fibres11 F d (fun x => x r) (2*n) L (by positivity) hL
        (fun x hx => bound x hx r) sep).trans
      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have dv : ∀ x ∈ F, p ∣ d x := by
      intro x hx
      have e : d x = (a 0*x 1 - a 1*x 0) - (b 0*x 1 - b 1*x 0) := by
        simp only [d,z,Pi.sub_apply]
        ring
      rw [e]
      exact dvd_sub (div a ha x hx) (div b hb x hx)
    have bnd : ∀ x ∈ F, |d x| ≤ 4*(n:ℤ)*L := by
      intro x hx
      apply (abs_sub (z 0*x 1) (z 1*x 0)).trans
      rw [abs_mul, abs_mul]
      calc
        _ ≤ L * (2*(n:ℤ)) + L * (2*(n:ℤ)) := add_le_add
          (mul_le_mul (mx 0) (bound x hx 1) (abs_nonneg _) hL.le)
          (mul_le_mul (mx 1) (bound x hx 0) (abs_nonneg _) hL.le)
        _ = _ := by ring
    have h := spread11 F d p n L hp (by exact_mod_cast hn) hL dv bnd ne fib
    exact_mod_cast h
  · push Not at ne
    right
    refine ⟨z,?_,hz,?_⟩
    · obtain ⟨x,hx,h⟩ := nz
      have he := col11 hw hz (plane x hx) (ne x hx) r 2
      intro bad
      rw [bad,zero_mul] at he
      exact mul_ne_zero (abs_pos.mp hL) h he
    · have cnt := sepCount11 F (fun x => x r) (2*n) L (by positivity) hL
        (fun x hx => bound x hx r)
        (fun x hx y hy h => sep x hx y hy h ((ne x hx).trans (ne y hy).symm))
      intro i
      have h : (F.card:ℤ) * |z i| ≤ 8*n :=
        (mul_le_mul_of_nonneg_left (mx i) (by positivity : 0 ≤ (F.card:ℤ))).trans
          (cnt.trans (by omega))
      exact_mod_cast h


-- Reduce a positive-denominator relation, without losing the bound.
theorem reduce11 {v w a b : ℤ} (ha : 0 < a) (h : a*v = b*w) :
    ∃ q p : ℤ, 1 ≤ q ∧ IsCoprime p q ∧ q ≤ a ∧ q*v = p*w := by
  obtain ⟨g,p,q,hg,hop,hb,haq⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right b ha.ne')
  have hg' : 0 < (g:ℤ) := by exact_mod_cast hg
  rw [haq] at ha
  have hq := pos_of_mul_pos_left ha hg'.le
  refine ⟨q, p, by omega, Int.isCoprime_iff_gcd_eq_one.mpr hop, ?_, ?_⟩
  · rw [haq]
    nlinarith
  · apply mul_right_cancel₀ hg'.ne'
    rw [haq,hb] at h
    linear_combination h

-- Every projected area is divisible by the reduced numerator.
theorem area11 {v₀ u w v a p : ℤ} (h0 : v₀ ≠ 0) (c : IsCoprime u w)
    (cop : IsCoprime p a) (rel : a*v = p*v₀)
    (x y : Fin 3 → ℤ)
    (hx : x 0*(u*v₀) + x 1*(w*v₀) + x 2*v = 0)
    (hy : y 0*(u*v₀) + y 1*(w*v₀) + y 2*v = 0) :
    p ∣ x 0*y 1 - x 1*y 0 := by
  have h (z : Fin 3 → ℤ) (hz : z 0*(u*v₀) + z 1*(w*v₀) + z 2*v = 0) :
      p ∣ z 0*u + z 1*w := by
    apply cop.dvd_of_dvd_mul_left
    refine ⟨-z 2, ?_⟩
    apply mul_right_cancel₀ h0
    linear_combination a*hz - z 2*rel
  obtain ⟨r,hr⟩ := h x hx
  obtain ⟨s,hs⟩ := h y hy
  obtain ⟨i,j,hij⟩ := c
  refine ⟨i*(r*y 1 - x 1*s) + j*(x 0*s - r*y 0), ?_⟩
  linear_combination (i*y 1 - j*y 0)*hr + (j*x 0 - i*x 1)*hs -
    (x 0*y 1 - x 1*y 0)*hij


-- [REPAIR] SAFE_GENERALIZATION L437-467: allow any i,j and scale 1 ≪ B ≪ A without prior selection or abundance of k. The proof is uniform for all k satisfying (3.12), so includes the parameters of the paper.
-- [REPAIR] Proof only. Instead of relying on the estimate O(A) in L506 we use the box bound 1/δ_n ≤ 2n, then count by projected area and shortest differences. No change to the conclusion in L511-523.
theorem prove_claim_11 : Audit.A7770.claim_11 := by
  intro N v B i j D S T hd
  have hc : 0 < 32*D := by positivity
  refine ⟨96*D, by positivity, ?_⟩
  intro ε he
  filter_upwards [small_scale7770 N v B S T _ ε hc he,
    S.2.2.2, except11 N v B S T D ε hd he] with m h hn' hexc
  intro v₀ u w h0 cop hi hj
  obtain ⟨E,ec,ex⟩ := hexc (i m) (j m)
  refine ⟨E,ec,?_⟩
  intro k kne hk
  obtain ⟨hb,_,cap⟩ := h
  have hn := hn'.1
  have hv := hn'.2.1.1 k
  have npos : 0 < (N m:ℝ) := by exact_mod_cast hn
  have hlo := prove_claim_1 (N m) hn
  have pos : 0 < gap (N m) := lt_of_lt_of_le (by positivity) hlo
  let R := 1 / gap (N m)
  have hr : R ≤ 2 * N m := by
    exact (div_le_iff₀ pos).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hlo)
  let K := ⌊32*D*B m⌋₊
  have hK : (K:ℝ) ≤ 32*D*B m := Nat.floor_le (by positivity)
  have hKn : K ≤ N m := by exact_mod_cast hK.trans cap
  have hp := multAtLeastOne ![v m (i m),v m (j m)] (fun _ => R)
    (fun _ => one_div_pos.mpr pos)
  have hsize := count7770 (N m) _ _ (B m) D hn hp hb hk.1
  obtain ⟨x,hx,y,hy,lt,le⟩ := close_pair7770
    (v m (i m)) (v m (j m)) (v m k) (N m) K R hKn hr hsize
  have bound : ((y 2 - x 2 : ℤ):ℝ) ≤ 32*D*B m :=
    le_trans (by exact_mod_cast le : ((y 2 - x 2 : ℤ):ℝ) ≤ (K:ℝ)) hK
  have rel : (y 2 - x 2)*v m k = ((x 0 - y 0)*u + (x 1 - y 1)*w)*v₀ := by
    have a := equation7770 hy
    have b := equation7770 hx
    rw [hi,hj] at a b
    linear_combination a - b
  obtain ⟨a,p,ha,capr,le',rel'⟩ := reduce11 lt rel
  have hp' : p ≠ 0 := by
    intro e
    rw [e, zero_mul] at rel'
    exact mul_ne_zero (by omega) hv rel'
  refine ⟨a,p,ha,capr,?_,?_,rel'⟩
  · have b : (a:ℝ) ≤ 32*D*B m := le_trans (by exact_mod_cast le') bound
    nlinarith [mul_pos hd hb]
  let F := zeros7770 ![v m (i m),v m (j m),v m k] R
  have mass : (N m:ℝ) ≤ D * (F.card:ℝ) * B m := by
    let H := multZero ![v m (i m),v m (j m)] (fun _ => R)
    have hH : 1 ≤ (H:ℝ) := by exact_mod_cast hp
    have low : (N m:ℝ) / B m * H ≤ D * F.card := hk.1
    rw [div_mul_eq_mul_div] at low
    exact (le_mul_of_one_le_right npos.le hH).trans ((div_le_iff₀ hb).mp low)
  have big : 1 < F.card := by
    apply one_lt_card.mpr
    exact ⟨x,hx,y,hy,fun e => by rw [e,sub_self] at lt; exact lt_irrefl _ lt⟩
  have nz : ∃ z ∈ F, z 2 ≠ 0 := by
    by_cases e : x 2 = 0
    · exact ⟨y,hy,by omega⟩
    · exact ⟨x,hx,e⟩
  have box (z) (hz : z ∈ F) (l) : |z l| ≤ 2*(N m:ℤ) := by
    have hr' : ⌊R⌋ ≤ 2 * (N m:ℤ) := by exact_mod_cast (Int.floor_le R).trans hr
    exact (abs_le.mpr (in_box7770 hz l)).trans hr'
  have plane (z) (hz : z ∈ F) := equation7770 hz
  have div (z) (hz : z ∈ F) (t) (ht : t ∈ F) : p ∣ z 0*t 1 - z 1*t 0 := by
    apply area11 h0 cop capr rel'
    · rw [← hi,← hj]; exact plane z hz
    · rw [← hi,← hj]; exact plane t ht
  rcases packing11 hn F big box p hp' div _ _ _ hv plane nz with ar | ⟨z,z2,eq,bnd⟩
  · apply le_of_mul_le_mul_left _ npos
    calc
      _ ≤ D * (F.card:ℝ) * B m * |(p:ℝ)| :=
        mul_le_mul_of_nonneg_right mass (abs_nonneg _)
      _ = D * B m * (F.card * |(p:ℝ)|) := by ring
      _ ≤ D * B m * (96*(N m:ℝ)^2) := mul_le_mul_of_nonneg_left ar (by positivity)
      _ = _ := by ring
  · exfalso
    refine kne (ex k ⟨z,z2,eq,?_⟩)
    intro l
    apply le_of_mul_le_mul_left _ npos
    calc
      _ ≤ D * (F.card:ℝ) * B m * |(z l:ℝ)| :=
        mul_le_mul_of_nonneg_right mass (abs_nonneg _)
      _ = D * B m * (F.card * |(z l:ℝ)|) := by ring
      _ ≤ D * B m * (8*N m) := mul_le_mul_of_nonneg_left (bnd l) (by positivity)
      _ = _ := by ring

end Sub.S10361
