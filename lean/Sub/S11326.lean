import Mathlib
import Audit.A4421

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11326

open Filter Finset Audit.A4421
open scoped Topology Classical


-- Tilt
-- Families are of size N throughout the small-degree part of the paper.
-- The proof works with the non-strict degree bound, without fixing the
-- exact maximum. It uses no bound on the sum of the degrees in D.

def blocked {V : Type} [DecidableEq V] (E : Finset (Finset V)) (A : Finset V) :=
  E.filter (fun e => e ⊆ A)

noncomputable def edgeWeight {ι : Type} (p : ℝ) (E S : Finset ι) : ℝ :=
  p^S.card * (1-p)^(E.card - S.card)

lemma total_weight {ι : Type} [DecidableEq ι] (E : Finset ι) (p : ℝ) :
    ∑ S ∈ E.powerset, edgeWeight p E S = 1 := by
  have eq := Finset.prod_add (fun _ : ι => p) (fun _ => 1-p) E
  rw [show (∏ _i ∈ E, (p+(1-p)))=(1:ℝ) by simp] at eq
  refine Eq.trans ?_ eq.symm
  refine sum_congr rfl ?_
  intro S hS
  rw [prod_const,prod_const,card_sdiff_of_subset (mem_powerset.mp hS)]
  rfl

lemma weight_nonneg {ι : Type} {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (E S : Finset ι) :
    0 ≤ edgeWeight p E S :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _)

lemma independent_weight {n : ℕ} (E : Finset (Finset (Finset (Fin n))))
    (A : Finset (Finset (Fin n))) (p : ℝ) :
    ∑ S ∈ E.powerset, (if indepIn A S then edgeWeight p E S else 0) =
      (1-p)^(blocked E A).card := by
  classical
  let F := blocked E A
  have sub : F ⊆ E := filter_subset _ _
  have eq : E.powerset.filter (indepIn A) = (E \ F).powerset := by
    ext S
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · rintro ⟨h,k⟩ e he
      exact mem_sdiff.mpr ⟨h he, fun j => k e he (mem_filter.mp j).2⟩
    · intro h
      refine ⟨fun e he => (mem_sdiff.mp (h he)).1,?_⟩
      intro e he g
      exact (mem_sdiff.mp (h he)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (h he)).1,g⟩)
  rw [← sum_filter,eq]
  calc
    _ = ∑ S ∈ (E \ F).powerset, edgeWeight p (E \ F) S * (1-p)^F.card := by
      apply sum_congr rfl
      intro S hS
      have h := card_le_card (mem_powerset.mp hS)
      have k := card_le_card sub
      rw [card_sdiff_of_subset sub] at h
      unfold edgeWeight
      rw [mul_assoc,← pow_add,card_sdiff_of_subset sub,show E.card-F.card-S.card+F.card=E.card-S.card by omega]
    _ = _ := by rw [← sum_mul,total_weight,one_mul]

lemma sum_stars {n : ℕ} (A : Finset (Finset (Fin n))) (D : Finset (Fin n)) :
    ∑ x ∈ D, (starDeg A x:ℝ) = ∑ s ∈ A, ((s ∩ D).card:ℝ) := by
  unfold starDeg
  simp_rw [← sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_boole]
  congr 2
  ext x
  simp [and_comm]

lemma adj_stars {n r : ℕ} {A : Finset (Finset (Fin n))}
    (sub : A ⊆ kneserVerts n r) :
    ∑ x, (starDeg A x:ℝ) = (r:ℝ)*A.card := by
  rw [sum_stars]
  calc
    _ = ∑ _s ∈ A, (r:ℝ) := by
      refine sum_congr rfl fun s hs => ?_
      rw [inter_univ,(mem_powersetCard.mp (sub hs)).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

lemma coverage_pairs {n r : ℕ} {A : Finset (Finset (Fin n))}
    (sub : A ⊆ kneserVerts n r) :
    A.card.choose 2 ≤ (blocked (kneserEdges n r) A).card +
      ∑ x, (starDeg A x).choose 2 := by
  let P (x : Fin n) := (A.filter (fun s => x ∈ s)).powersetCard 2
  have cover : A.powersetCard 2 ⊆ blocked (kneserEdges n r) A ∪ univ.biUnion P := by
    intro e he
    obtain ⟨ea,card⟩ := mem_powersetCard.mp he
    obtain ⟨s,t,ne,rfl⟩ := card_eq_two.mp card
    by_cases dis : Disjoint s t
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ea.trans sub,card⟩,
        s,by simp,t,by simp,ne,dis⟩,ea⟩
    obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp dis
    apply mem_union_right
    refine mem_biUnion.mpr ⟨x,mem_univ _,mem_powersetCard.mpr ⟨?_,card⟩⟩
    intro z hz
    refine mem_filter.mpr ⟨ea hz,?_⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact hx
    · rwa [mem_singleton.mp hz]
  have h := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  simpa only [P,card_powersetCard,starDeg] using h

lemma edge_lower {n r : ℕ} {A : Finset (Finset (Fin n))}
    (sub : A ⊆ kneserVerts n r) (hr : 2 ≤ r) :
    (A.card:ℝ)^2 ≤ 2*(blocked (kneserEdges n r) A).card + ∑ x, (starDeg A x:ℝ)^2 := by
  have h : (A.card.choose 2:ℝ) ≤ ((blocked (kneserEdges n r) A).card:ℝ) +
      ∑ x, ((starDeg A x).choose 2:ℝ) := by exact_mod_cast coverage_pairs sub
  have pair (k : ℕ) : (k.choose 2:ℝ) = ((k:ℝ)^2-k)/2 := by rw [Nat.cast_choose_two];ring
  simp_rw [pair] at h
  rw [← Finset.sum_div,sum_sub_distrib,adj_stars sub] at h
  have ge : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1≤r)
  linarith only [h,mul_le_mul_of_nonneg_right ge (Nat.cast_nonneg A.card)]

noncomputable def symWeight {n : ℕ} (f : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ kneserVerts n k, ∏ i ∈ s, f i

lemma counted_once {n : ℕ} (k : ℕ) (f : Fin n → ℝ) (x : Fin n) :
    ∑ s ∈ kneserVerts n (k+1) with x ∈ s, ∏ i ∈ s, f i =
      ∑ t ∈ kneserVerts n k with x ∉ t, f x * ∏ i ∈ t, f i := by
  refine sum_bij' (fun s _ => s.erase x) (fun t _ => insert x t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h,hx⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,notMem_erase _ _⟩
    rw [card_erase_of_mem hx,(mem_powersetCard.mp h).2]
    rfl
  · intro s hs
    obtain ⟨h,hx⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_insert_self _ _⟩
    rw [card_insert_of_notMem hx,(mem_powersetCard.mp h).2]
  · exact fun s hs => insert_erase (mem_filter.mp hs).2
  · exact fun s hs => erase_insert (mem_filter.mp hs).2
  · exact fun s hs => (mul_prod_erase s f (mem_filter.mp hs).2).symm

lemma sym_step {n : ℕ} (f : Fin n → ℝ) (hf : ∀ x, 0 ≤ f x) (k : ℕ) :
    ((k:ℝ)+1)*symWeight f (k+1) ≤ (∑ x, f x)*symWeight f k := by
  calc
    _ = ∑ s ∈ kneserVerts n (k+1), ∑ x : Fin n, if x ∈ s then ∏ i ∈ s, f i else 0 := by
      unfold symWeight
      rw [mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [← sum_filter,show univ.filter (fun x => x ∈ s)=s by ext;simp,
        sum_const,nsmul_eq_mul,(mem_powersetCard.mp hs).2,Nat.cast_add,Nat.cast_one]
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro x _
      rw [← sum_filter,counted_once,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hf _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun j _ => hf j

lemma sym_bound {n r : ℕ} (f : Fin n → ℝ) (hf : ∀ x, 0 ≤ f x)
    (rn : r ≤ n) {R : ℝ} (rp : 0 ≤ R) (hs : ∑ x, f x ≤ ((n:ℝ)-r)*R) :
    ∀ k : ℕ, k ≤ r → symWeight f k ≤ n.choose k * R^k := by
  intro k
  induction k with
  | zero => intro; simp [symWeight,kneserVerts]
  | succ k ih =>
    intro hkr
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<k+1)
    have kr : k ≤ r := by omega
    have z : (n.choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*((n:ℝ)-k) := by
      rw [← Nat.cast_sub (kr.trans rn)]
      exact_mod_cast Nat.choose_succ_right_eq n k
    have u : ∑ x, f x ≤ ((n:ℝ)-k)*R :=
      hs.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast kr) _) rp)
    refine (sym_step f hf k).trans ?_
    calc
      _ ≤ (((n:ℝ)-k)*R) * (n.choose k * R^k) :=
        mul_le_mul u (ih kr) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hf _)
          ((sum_nonneg fun _ _ => hf _).trans u)
      _ = _ := by
        rw [pow_succ]
        linear_combination -R^(k+1)*z

lemma middle_choose (n k : ℕ) (kp : 1 ≤ k) (kn : k < n) : n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases k with _|j
    · omega
    by_cases h : j=0
    · subst j; simp
    rw [Nat.choose_succ_succ']
    have g := ih j (by omega) (by omega)
    have t : 0 < n.choose (j+1) := Nat.choose_pos (by omega)
    omega

lemma exp_room {x : ℝ} (hx : 20000 ≤ x) : 4*x^4 ≤ Real.exp (x/2) := by
  have h := Real.pow_div_factorial_le_exp (x/2) (by linarith) 5
  norm_num [Nat.factorial] at h
  linarith only [h,mul_le_mul_of_nonneg_right hx (by positivity : 0≤x^4),
    show 0≤x^4 by positivity]

lemma room_quadratic {x : ℝ} (hx : 20000 ≤ x) : 5*x^2+1 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x (by linarith) 3
  norm_num [Nat.factorial] at h
  have one : 1 ≤ x^2 := one_le_pow₀ (by linarith)
  linarith only [h,one,mul_le_mul_of_nonneg_right hx (by positivity : 0≤x^2)]

noncomputable def logGap (n r : ℕ) : ℝ := Real.log n - Real.log r

lemma gap_large {n r : ℕ} (hr : 2 ≤ r) (rs : (r:ℝ) ≤ Real.log n)
    (big : 20000 ≤ Real.log n) :
    100 ≤ logGap n r ∧ logGap n r ≤ Real.log n := by
  have rp : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have pos : (0:ℝ) < r := by linarith
  have small := Real.log_le_sub_one_of_pos (by positivity : 0<(r:ℝ)/2)
  rw [Real.log_div pos.ne' (by norm_num)] at small
  unfold logGap
  exact ⟨by linarith only [rs,big,small,Real.log_two_lt_d9],sub_le_self _ (Real.log_nonneg rp)⟩

lemma star_large {n r : ℕ} (hr : 2 ≤ r) (rs : (r:ℝ) ≤ Real.log n)
    (hn : 2 ≤ n) (big : 20000 ≤ Real.log n) :
    r < n ∧ 5*(Real.log n)^2 ≤ (bigN n r:ℝ) := by
  have room := room_quadratic big
  rw [Real.exp_log (by positivity)] at room
  have rn : r < n := by
    have t : (r:ℝ)<n := by nlinarith only [room,rs,big]
    exact_mod_cast t
  have h : n - 1 ≤ bigN n r := middle_choose (n-1) (r-1) (by omega) (by omega)
  have k : (n:ℝ)-1 ≤ (bigN n r:ℝ) := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1≤n)]
    exact_mod_cast h
  exact ⟨rn,by linarith only [k,room]⟩

lemma density_bounds {n r : ℕ} {ε : ℝ} (he : 0 < ε) (hu : ε < 1/2)
    (hr : 2 ≤ r) (rs : (r:ℝ) ≤ Real.log n)
    (hn : 2 ≤ n) (big : 20000 ≤ Real.log n) :
    0 < (bigN n r:ℝ) ∧ 0 ≤ (1+ε)*pcFun n r ∧ (1+ε)*pcFun n r ≤ 1 ∧
      3*logGap n r ≤ ((1+ε)*pcFun n r) * bigN n r := by
  have N := (star_large hr rs hn big).2
  have q := (gap_large hr rs big).1
  have kp : 0 < Real.log n := by linarith only [big]
  have rp : (2:ℝ) ≤ r := by exact_mod_cast hr
  have Np : 0 < (bigN n r:ℝ) := lt_of_lt_of_le (by positivity) N
  have u := Real.log_nonneg (by linarith only [rp] : 1 ≤ (r:ℝ))
  let t := ((r:ℝ)+1)*Real.log n - r*Real.log r
  have lower : 3*logGap n r ≤ t := by
    have a := mul_le_mul_of_nonneg_right rp (by linarith only [q] : 0≤logGap n r)
    unfold logGap at a ⊢
    unfold t
    linarith only [a,u]
  have tp : 0 ≤ t := by linarith only [q,lower]
  have upper : t ≤ 2*(Real.log n)^2 := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right rs kp.le,mul_nonneg (Nat.cast_nonneg r) u,
      mul_le_mul_of_nonneg_right (by linarith only [big] : 1≤Real.log n) kp.le]
  have eq : (1+ε)*pcFun n r * bigN n r = (1+ε)*t := by
    change (1+ε)*(t/(bigN n r:ℝ)) * bigN n r = _
    rw [mul_assoc,div_mul_cancel₀ _ Np.ne']
  have a : 3*logGap n r ≤ (1+ε)*pcFun n r * bigN n r := by
    rw [eq]
    linarith only [lower,mul_nonneg he.le tp]
  refine ⟨Np,nonneg_of_mul_nonneg_left (by linarith only [a,q]) Np,?_,a⟩
  apply le_of_mul_le_mul_right _ Np
  rw [eq]
  linarith only [N,upper,mul_le_mul_of_nonneg_right hu.le tp,sq_nonneg (Real.log n)]

lemma heavy_rule {n r : ℕ} {A : Finset (Finset (Fin n))}
    (sz : A.card = bigN n r) (Np : 0 < (bigN n r:ℝ))
    (big : 20000 ≤ Real.log n) (x : Fin n) :
    x ∈ DA n r A ↔ (A.card:ℝ) ≤ starDeg A x * (Real.log n)^2 := by
  unfold DA
  have lp : 0 < Real.log n := by linarith only [big]
  rw [mem_filter, and_iff_right (mem_univ _)]
  change (Real.log n) ^ (-2:ℝ) ≤ _ ↔ _
  rw [Real.rpow_neg lp.le,Real.rpow_two,sz,
    ← one_div,div_le_div_iff₀ (by positivity) Np,one_mul]

lemma few_heavy {n r : ℕ} {A : Finset (Finset (Fin n))}
    (sub : A ⊆ kneserVerts n r) (sz : A.card = bigN n r)
    (rs : (r:ℝ) ≤ Real.log n) (Np : 0 < (bigN n r:ℝ))
    (big : 20000 ≤ Real.log n) : ((DA n r A).card:ℝ) ≤ (Real.log n)^3 := by
  have p : 0 < (A.card:ℝ) := sz.symm ▸ Np
  apply le_of_mul_le_mul_right _ p
  calc
    _ = ∑ _x ∈ DA n r A, (A.card:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ DA n r A, (starDeg A x:ℝ)*(Real.log n)^2 :=
      sum_le_sum fun x hx => (heavy_rule sz Np big x).mp hx
    _ ≤ (∑ x, (starDeg A x:ℝ))*(Real.log n)^2 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      rw [adj_stars sub]
      linarith only [mul_le_mul_of_nonneg_right rs (mul_nonneg p.le (sq_nonneg (Real.log n)))]

lemma square_limit {n r : ℕ} {A : Finset (Finset (Fin n))}
    (sub : A ⊆ kneserVerts n r) (sz : A.card = bigN n r)
    (rs : (r:ℝ) ≤ Real.log n) (Np : 0 < (bigN n r:ℝ))
    (big : 20000 ≤ Real.log n) (cap : ∀ x, (starDeg A x:ℝ) ≤ (A.card:ℝ)/3) :
    ∑ x, (starDeg A x:ℝ)^2 ≤
      (A.card:ℝ)/3 * (∑ x ∈ DA n r A, (starDeg A x:ℝ)) + (A.card:ℝ)^2/100 := by
  let T := Real.log n
  have tp : 0 < T := by unfold T;linarith only [big]
  let u := (A.card:ℝ)/T^2
  have up : 0 ≤ u := by unfold u; positivity
  have v : u * (r*A.card:ℝ) ≤ (A.card:ℝ)^2/100 := by
    have tr : (r:ℝ)*100 ≤ T^2 := by unfold T; nlinarith only [rs,big]
    unfold u
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left tr (sq_nonneg (A.card:ℝ))]
  calc
    _ ≤ ∑ x, ((if x ∈ DA n r A then (A.card:ℝ)/3 * starDeg A x else 0) + u*starDeg A x) := by
      refine sum_le_sum fun x _ => ?_
      have nn := Nat.cast_nonneg (α:=ℝ) (starDeg A x)
      split
      next hx => linarith only [mul_le_mul_of_nonneg_right (cap x) nn,mul_nonneg up nn]
      next hx =>
        rw [zero_add,sq]
        apply mul_le_mul_of_nonneg_right _ nn
        exact (le_div_iff₀ (by positivity : 0<T^2)).mpr (not_le.mp (mt (heavy_rule sz Np big x).mpr hx)).le
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_mem,univ_inter,← mul_sum,← mul_sum,adj_stars sub]
      exact add_le_add le_rfl v

lemma reserve {T r d y : ℝ} (big : 20000 ≤ T) (rp : 2 ≤ r)
    (rs : r ≤ T) (dp : 0 ≤ d) (dd : d ≤ T^3) (hy : y ≤ T) :
    Real.exp T + d*Real.exp (y/2) ≤ (Real.exp T - r)*Real.exp (1/r) := by
  let E := Real.exp (T/2)
  have tp : 1 ≤ T := by linarith only [big]
  have ep : 1 ≤ E := Real.one_le_exp (by linarith only [big])
  have tr : r ≤ T^2 := rs.trans (le_self_pow₀ tp (by norm_num))
  have half : r*r+r ≤ 2*T^4 := by
    have eq : T^2 ≤ T^4 := pow_le_pow_right₀ tp (by norm_num)
    linarith only [mul_self_le_mul_self (by linarith only [rp]) rs,tr,eq]
  have mult : r*d ≤ T^4 := by
    simpa only [show T^4=T*T^3 by ring] using
      mul_le_mul rs dd dp (zero_le_one.trans tp)
  have h : r*d*Real.exp (y/2) ≤ T^4*E :=
    mul_le_mul mult (Real.exp_le_exp.mpr (by linarith only [hy])) (Real.exp_pos _).le (by positivity)
  have ex : E*E = Real.exp T := by unfold E;rw [← Real.exp_add,add_halves]
  have lo : r*r+r+r*d*Real.exp (y/2) ≤ Real.exp T := by
    have w : 4*T^4 ≤ E := exp_room big
    linarith only [half,h,mul_le_mul_of_nonneg_right w (zero_le_one.trans ep),
      mul_le_mul_of_nonneg_left ep (by positivity : 0 ≤ T^4),ex,show 0≤T^4 by positivity]
  have hi : 0 ≤ Real.exp T - r := by
    linarith only [room_quadratic big,tr,sq_nonneg T]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/r)) hi)
  apply le_of_mul_le_mul_right _ (by linarith only [rp] : 0<r)
  rw [mul_assoc (Real.exp T-r),add_mul (1/r),one_div,inv_mul_cancel₀ (by linarith only [rp] : r≠0)]
  linarith only [lo]

noncomputable def tiltPoint {n : ℕ} (D : Finset (Fin n)) (L : ℝ) (i : Fin n) : ℝ :=
  Real.exp (if i ∈ D then L/2 else 0)

noncomputable def tiltSet {n : ℕ} (D : Finset (Fin n)) (L : ℝ) (s : Finset (Fin n)) : ℝ :=
  Real.exp (-L) * ∏ i ∈ s, tiltPoint D L i

lemma tilt_as_exp {n : ℕ} (D : Finset (Fin n)) (L : ℝ) (s : Finset (Fin n)) :
    tiltSet D L s = Real.exp (-L + (L/2)*(s ∩ D).card) := by
  unfold tiltSet tiltPoint
  rw [← Real.exp_sum,← Real.exp_add, sum_ite_mem, sum_const,nsmul_eq_mul,mul_comm]

lemma tilt_sum {n r : ℕ} (D : Finset (Fin n))
    (hr : 2 ≤ r) (rs : (r:ℝ) ≤ Real.log n)
    (hn : 2 ≤ n) (big : 20000 ≤ Real.log n) (dd : (D.card:ℝ) ≤ (Real.log n)^3) :
    ∑ s ∈ kneserVerts n r, tiltSet D (logGap n r) s ≤ 3 * bigN n r := by
  let L := logGap n r
  have np : 0 < (n:ℝ) := by positivity
  have rp : (2:ℝ) ≤ r := by exact_mod_cast hr
  have pr : 0 < (r:ℝ) := by positivity
  have m : ∑ i, tiltPoint D L i ≤ ((n:ℝ)-r)*Real.exp (1/(r:ℝ)) := by
    have h := reserve big rp rs (Nat.cast_nonneg _) dd (gap_large hr rs big).2
    rw [Real.exp_log np] at h
    refine le_trans ?_ h
    calc
      _ ≤ ∑ i : Fin n, (1 + if i ∈ D then Real.exp (L/2) else 0) := by
        apply sum_le_sum
        intro i _
        unfold tiltPoint
        split
        · exact le_add_of_nonneg_left zero_le_one
        · simp
      _ = _ := by
        rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,nsmul_eq_mul,
          nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one]
  have rn := (star_large hr rs hn big).1
  have total := sym_bound (tiltPoint D L) (fun i => (Real.exp_pos _).le)
    rn.le (Real.exp_pos _).le m r le_rfl
  have logid : Real.exp (-L) = r/(n:ℝ) := by
    unfold L logGap
    rw [neg_sub,Real.exp_sub,Real.exp_log pr,Real.exp_log np]
  have link : (n.choose r:ℝ)*r = n*(bigN n r:ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n-1) (r-1)
    rw [Nat.sub_add_cancel (by omega : 1≤n),Nat.sub_add_cancel (by omega : 1≤r)] at h
    exact_mod_cast h.symm
  unfold tiltSet
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left total (Real.exp_pos _).le).trans ?_
  rw [logid, ← Real.exp_nat_mul,mul_one_div,div_self pr.ne',← mul_assoc,
    show (r:ℝ)/n*(n.choose r) = bigN n r by
      rw [div_mul_eq_mul_div,mul_comm (r:ℝ),link,mul_div_cancel_left₀ _ np.ne']]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) (Nat.cast_nonneg _)

lemma local_exponent {p L M N k : ℝ} (np : 0<N) (lp : 0≤L) (kp : 0≤k)
    (h : 3*L ≤ p*N) (bound : N^2 ≤ 2*k + (N/3*M + N^2/100)) :
    -p*k ≤ -(2/5)*L*N + (-L*N + L/2*M) := by
  apply le_of_mul_le_mul_right _ np
  linarith only [mul_le_mul_of_nonneg_right h kp, mul_le_mul_of_nonneg_left bound lp,
    mul_nonneg lp (sq_nonneg N)]

lemma tilt_product {n : ℕ} (D : Finset (Fin n)) (L : ℝ) (A : Finset (Finset (Fin n))) :
    ∏ s ∈ A, tiltSet D L s = Real.exp (-L*A.card + L/2*(∑ x ∈ D, (starDeg A x:ℝ))) := by
  simp_rw [tilt_as_exp]
  rw [← Real.exp_sum, sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum, sum_stars,mul_comm (A.card:ℝ)]

lemma family_cost {n r : ℕ} {A : Finset (Finset (Fin n))} {ε : ℝ}
    (hr : 2 ≤ r) (rs : (r:ℝ) ≤ Real.log n)
    (hn : 2 ≤ n) (big : 20000 ≤ Real.log n) (he : 0 < ε) (hu : ε < 1/2)
    (sub : A ⊆ kneserVerts n r) (sz : A.card = bigN n r)
    (cap : ∀ x, (starDeg A x:ℝ) ≤ (1-ε/2)*bigN n r/((r:ℝ)+1)) :
    (1-(1+ε)*pcFun n r)^(blocked (kneserEdges n r) A).card ≤
      Real.exp (-(2/5)*logGap n r*bigN n r) *
        ∏ s ∈ A, tiltSet (DA n r A) (logGap n r) s := by
  obtain ⟨np,_,up,low⟩ := density_bounds he hu hr rs hn big
  have third (x : Fin n) : (starDeg A x:ℝ) ≤ (A.card:ℝ)/3 := by
    rw [sz]
    refine (cap x).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have g : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [mul_le_mul_of_nonneg_left g np.le,mul_nonneg he.le np.le]
  have u := (edge_lower sub hr).trans (add_le_add le_rfl (square_limit sub sz rs np big third))
  rw [sz] at u
  have lp := (gap_large hr rs big).1
  let p := (1+ε)*pcFun n r
  let k := (blocked (kneserEdges n r) A).card
  have b : 1-p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr up) b k).trans ?_
  rw [← Real.exp_nat_mul,tilt_product,sz,← Real.exp_add,Real.exp_le_exp,mul_comm (k:ℝ)]
  exact local_exponent np (by linarith only [lp]) (Nat.cast_nonneg k) low u

lemma powerset_tilt {ι : Type} [DecidableEq ι] (V : Finset ι)
    (w : ι → ℝ) (hp : ∀ i, 0 ≤ w i) :
    (∑ A ∈ V.powerset, ∏ i ∈ A, w i) ≤ Real.exp (∑ i ∈ V, w i) := by
  rw [Real.exp_sum]
  have eq := Finset.prod_add w (fun _ => 1) V
  simp only [prod_const_one,mul_one] at eq
  rw [← eq]
  exact Finset.prod_le_prod₀ (fun i _ => add_nonneg (hp i) zero_le_one) (fun i _ => Real.add_one_le_exp _)


-- Probability
/- Finite probability space of independently retained edges. -/
noncomputable def mass {ι : Type} (E : Finset ι) (p : ℝ) (P : Finset ι → Prop) : ℝ :=
  ∑ S ∈ E.powerset, if P S then edgeWeight p E S else 0

lemma mass_nonneg {ι : Type} {E : Finset ι} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (P : Finset ι → Prop) : 0 ≤ mass E p P := by
  apply sum_nonneg
  intro S _
  split
  · exact weight_nonneg hp.1 hp.2 _ _
  · exact le_rfl

lemma mass_le_one {ι : Type} {E : Finset ι} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (P : Finset ι → Prop) : mass E p P ≤ 1 := by
  rw [← total_weight E p]
  apply sum_le_sum
  intro S _
  split
  · exact le_rfl
  · exact weight_nonneg hp.1 hp.2 _ _

lemma mass_fail {ι : Type} [DecidableEq ι] {E : Finset ι} {p : ℝ}
    (P : Finset ι → Prop) : mass E p (fun S => ¬ P S) = 1 - mass E p P := by
  rw [eq_sub_iff_add_eq, ← total_weight E p, mass, mass, ← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases h : P S <;> simp [h]

lemma mass_le {ι : Type} {E : Finset ι} {p : ℝ} {P Q : Finset ι → Prop}
    (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ S, S ⊆ E → P S → Q S) : mass E p P ≤ mass E p Q := by
  apply sum_le_sum
  intro S hs
  have n := weight_nonneg hp.1 hp.2 E S
  by_cases k : P S
  · simp [k,h S (mem_powerset.mp hs) k]
  · simp [k]
    split <;> simp [n]

lemma mass_or {ι : Type} {E : Finset ι} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (P Q : Finset ι → Prop) :
    mass E p (fun S => P S ∨ Q S) ≤ mass E p P + mass E p Q := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S _
  have n := weight_nonneg hp.1 hp.2 E S
  by_cases f : P S <;> by_cases g : Q S <;> simp [f,g,n]

lemma mass_cover {ι κ : Type} {E : Finset ι} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (I : Finset κ) (P : Finset ι → Prop) (Q : κ → Finset ι → Prop)
    (cover : ∀ S, S ⊆ E → P S → ∃ i ∈ I, Q i S) :
    mass E p P ≤ ∑ i ∈ I, mass E p (Q i) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro S hS
  have wp := weight_nonneg hp.1 hp.2 E S
  have z (i : κ) (_ : i ∈ I) : 0 ≤ if Q i S then edgeWeight p E S else 0 := by
    split <;> simp [wp]
  split
  next h =>
    obtain ⟨i,hi,good⟩ := cover S (mem_powerset.mp hS) h
    simpa only [ite_eq_left good] using single_le_sum z hi
  next => exact sum_nonneg z

lemma mass_miss {ι : Type} [DecidableEq ι] {E F : Finset ι} (p : ℝ) (h : F ⊆ E) :
    mass E p (fun S => Disjoint S F) = (1-p)^F.card := by
  have eq : E.powerset.filter (fun S => Disjoint S F) = (E \ F).powerset := by
    ext S
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · rintro ⟨s,k⟩ e he
      exact mem_sdiff.mpr ⟨s he, disjoint_left.mp k he⟩
    · intro s
      exact ⟨fun e he => (mem_sdiff.mp (s he)).1,
        disjoint_left.mpr fun _ he => (mem_sdiff.mp (s he)).2⟩
  have unify : mass E p (fun S => Disjoint S F) =
      ∑ S ∈ E.powerset with Disjoint S F, edgeWeight p E S := by
    rw [mass,sum_filter]
    exact sum_congr rfl fun S _ => by by_cases e : Disjoint S F <;> simp [e]
  rw [unify]
  rw [eq]
  calc
    _ = ∑ S ∈ (E \ F).powerset, edgeWeight p (E \ F) S * (1-p)^F.card := by
      apply sum_congr rfl
      intro S hS
      have u := card_le_card (mem_powerset.mp hS)
      have k := card_le_card h
      rw [card_sdiff_of_subset h] at u
      unfold edgeWeight
      rw [mul_assoc,← pow_add,card_sdiff_of_subset h,show E.card-F.card-S.card+F.card=E.card-S.card by omega]
    _ = _ := by rw [← sum_mul,total_weight,one_mul]

lemma mass_joint_miss {ι : Type} [DecidableEq ι] {E F G : Finset ι} (p : ℝ)
    (f : F ⊆ E) (g : G ⊆ E) :
    mass E p (fun S => Disjoint S F ∧ Disjoint S G) = (1-p)^(F ∪ G).card := by
  simp_rw [← Finset.disjoint_union_right]
  exact mass_miss p (union_subset f g)

lemma mass_indep {n : ℕ} (E : Finset (Finset (Finset (Fin n))))
    (A : Finset (Finset (Fin n))) (p : ℝ) :
    mass E p (indepIn A) = (1-p)^(blocked E A).card := by
  exact independent_weight E A p

lemma mass_weighted_cover {ι κ : Type} {E : Finset ι} {p b : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (I : Finset κ) (P : Finset ι → Prop)
    (Q : κ → Finset ι → Prop) (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cover : ∀ S, S ⊆ E → P S → b ≤ ∑ i ∈ I, if Q i S then w i else 0) :
    b * mass E p P ≤ ∑ i ∈ I, w i * mass E p (Q i) := by
  unfold mass
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro S hS
  have wp := weight_nonneg hp.1 hp.2 E S
  split
  next h =>
    have u := mul_le_mul_of_nonneg_right (cover S (mem_powerset.mp hS) h) wp
    rw [sum_mul] at u
    simpa only [ite_mul,mul_ite,mul_zero,zero_mul] using u
  next =>
    rw [mul_zero]
    apply sum_nonneg
    intro i _
    exact mul_nonneg (hw i) (by split <;> simp [wp])

lemma sum_subset_powers {ι : Type} [DecidableEq ι] (I : Finset ι) (z : ℝ) :
    ∑ J ∈ I.powerset, z^J.card = (1+z)^I.card := by
  have eq := Finset.prod_add (fun _ : ι => z) (fun _ => 1) I
  simp only [prod_const_one,mul_one,prod_const,add_comm z] at eq
  exact eq.symm

lemma exp_absence {p b : ℝ} (pu : p ≤ 1) (pb : b ≤ p) (k : ℕ) :
    (1-p)^k ≤ Real.exp (-b*k) := by
  have h : 1-p ≤ Real.exp (-b) := by linarith only [pb,Real.add_one_le_exp (-b)]
  have f := pow_le_pow_left₀ (sub_nonneg.mpr pu) h k
  rwa [← Real.exp_nat_mul,mul_comm (k:ℝ)] at f


-- Moment
/-- Second moment bound for the event that none of a finite family occurs. -/
lemma avoidance_bound {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {E : Finset ι} {p μ K : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (I : Finset κ) (P : κ → Finset ι → Prop) (B : Finset ι → Prop)
    (hμ : μ = ∑ i ∈ I, mass E p (P i)) (hm : 0 < μ)
    (hex : ∀ S, S ⊆ E → B S → ∀ i ∈ I, ¬ P i S)
    (hk : 0 ≤ K)
    (corr : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      mass E p (fun S => P i S ∧ P j S) ≤ K * mass E p (P i) * mass E p (P j)) :
    mass E p B ≤ 1/μ + (K-1) := by
  let w := edgeWeight p E
  let X (S : Finset ι) := ∑ i ∈ I, if P i S then (1:ℝ) else 0
  let q (i : κ) := mass E p (P i)
  have z (i : κ) : 0 ≤ q i := mass_nonneg hp _
  have t : ∑ S ∈ E.powerset, w S = 1 := total_weight E p
  have mean : ∑ S ∈ E.powerset, w S * X S = μ := by
    unfold X
    simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm,hμ]
    rfl
  have m2 : ∑ S ∈ E.powerset, w S * (X S)^2 ≤ μ + K*μ*μ := by
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, mass E p (fun S => P i S ∧ P j S) := by
        unfold X mass
        simp_rw [pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        refine sum_congr rfl fun S _ => ?_
        by_cases a : P i S <;> by_cases b : P j S <;> simp [a,b,w]
      _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((if i = j then q i else 0) + K*q i*q j) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        by_cases s : i = j
        · subst j
          simp only [and_self,ite_true]
          exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hk (z i)) (z i))
        rw [ite_eq_right s,zero_add]
        exact corr i hi j hj s
      _ = _ := by
        have sumq : ∑ i ∈ I, q i = μ := hμ.symm
        simp_rw [sum_add_distrib, ← mul_sum, sumq]
        rw [← sum_mul, ← mul_sum, sumq]
        congr 1
        calc
          _ = ∑ i ∈ I, q i := sum_congr rfl fun i hi => by simp [hi]
          _ = μ := sumq
  have v : mass E p B * μ^2 ≤ μ + (K-1)*μ^2 := by
    calc
      _ ≤ ∑ S ∈ E.powerset, w S * (X S - μ)^2 := by
        rw [mass,sum_mul]
        apply sum_le_sum
        intro S hs
        split
        next b =>
          have e : X S = 0 := sum_eq_zero fun i hi => ite_eq_right (hex S (mem_powerset.mp hs) b i hi)
          rw [e,zero_sub,neg_sq]
        next =>
          rw [zero_mul]
          exact mul_nonneg (weight_nonneg hp.1 hp.2 E S) (sq_nonneg _)
      _ = (∑ S ∈ E.powerset, w S * X S^2) -
          2*μ*(∑ S ∈ E.powerset, w S * X S) + μ^2*(∑ S ∈ E.powerset, w S) := by
        rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun S _ => by ring
      _ ≤ _ := by rw [mean,t]; linarith only [m2]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < μ^2)
  refine v.trans_eq ?_
  field_simp

lemma overlap_bound {ι : Type} [DecidableEq ι] {E F G : Finset ι} {p K : ℝ}
    (hp : p ≤ 1) (f : F ⊆ E) (g : G ⊆ E) (loss : 1 ≤ K*(1-p)^(F ∩ G).card) :
    mass E p (fun S => Disjoint S F ∧ Disjoint S G) ≤
      K * mass E p (fun S => Disjoint S F) * mass E p (fun S => Disjoint S G) := by
  rw [mass_joint_miss p f g,mass_miss p f,mass_miss p g,
    mul_assoc,← pow_add,← card_union_add_card_inter,pow_add]
  calc
    _ = 1*(1-p)^(F ∪ G).card := (one_mul _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right loss (pow_nonneg (sub_nonneg.mpr hp) _)).trans_eq (by ring)


-- Stars
/- The n canonical stars and their one-vertex extensions. -/
def kStar {n : ℕ} (r : ℕ) (x : Fin n) : Finset (Finset (Fin n)) :=
  (kneserVerts n r).filter fun s => x ∈ s

def commonSize (n r : ℕ) : ℕ := (n-2).choose (r-2)

def extraEdges {n : ℕ} (r : ℕ) (x : Fin n) (b : Finset (Fin n)) :=
  blocked (kneserEdges n r) (insert b (kStar r x))

lemma star_subset {n r : ℕ} {x : Fin n} : kStar r x ⊆ kneserVerts n r :=
  filter_subset _ _

lemma star_size {n r : ℕ} (hr : 2 ≤ r) (x : Fin n) :
    (kStar r x).card = bigN n r := by
  have h := card_filter_powersetCard_subset {x} (univ : Finset (Fin n)) r
    (subset_univ _) (by simp; omega)
  simpa [kStar,bigN,kneserVerts] using h

lemma two_stars {n r : ℕ} (hr : 2 ≤ r) {x y : Fin n} (ne : x ≠ y) :
    (kStar r x ∩ kStar r y).card = commonSize n r := by
  have cnt : ({x,y} : Finset (Fin n)).card = 2 := by simp [ne]
  have h := card_filter_powersetCard_subset {x,y} (univ : Finset (Fin n)) r
    (subset_univ _) (by rwa [cnt])
  have eq : kStar r x ∩ kStar r y =
      (univ.powersetCard r).filter (fun s : Finset (Fin n) => ({x,y} : Finset _) ⊆ s) := by
    ext s
    simp [kStar,kneserVerts,insert_subset_iff]
    tauto
  rw [eq,h,cnt,card_univ,Fintype.card_fin]
  rfl

lemma edge_witness {n r : ℕ} {e : Finset (Finset (Fin n))} (h : e ∈ kneserEdges n r) :
    ∃ s t : Finset (Fin n), s ≠ t ∧ Disjoint s t ∧ e = {s,t} := by
  obtain ⟨u,s,hs,t,ht,ne,dis⟩ := mem_filter.mp h
  have sub : ({s,t} : Finset _) ⊆ e := by simp [insert_subset_iff,hs,ht]
  exact ⟨s,t,ne,dis,(eq_of_subset_of_card_le sub (by
    rw [(mem_powersetCard.mp u).2]; simp [ne])).symm⟩

lemma star_free {n r : ℕ} {S : Finset (Finset (Finset (Fin n)))}
    (hS : S ⊆ kneserEdges n r) (x : Fin n) : indepIn (kStar r x) S := by
  intro e he subs
  obtain ⟨s,t,_,d,rfl⟩ := edge_witness (hS he)
  exact disjoint_left.mp d (mem_filter.mp (subs (by simp : s ∈ ({s,t} : Finset _)))).2
    (mem_filter.mp (subs (by simp : t ∈ ({s,t} : Finset _)))).2

lemma extra_pair {n r : ℕ} {x : Fin n} {b : Finset (Fin n)}
    {e : Finset (Finset (Fin n))} (h : e ∈ extraEdges r x b) :
    ∃ t ∈ kStar r x, t ≠ b ∧ e = {b,t} := by
  obtain ⟨he,sub⟩ := mem_filter.mp h
  obtain ⟨s,t,ne,d,rfl⟩ := edge_witness he
  have hs : s ∈ insert b (kStar r x) := sub (by simp)
  have ht : t ∈ insert b (kStar r x) := sub (by simp)
  rcases mem_insert.mp hs with e|s1 <;> rcases mem_insert.mp ht with f|t1
  · exact (ne (e.trans f.symm)).elim
  · subst s
    exact ⟨t,t1,ne.symm,rfl⟩
  · subst t
    exact ⟨s,s1,ne,Finset.pair_comm _ _⟩
  · exact (disjoint_left.mp d (mem_filter.mp s1).2 (mem_filter.mp t1).2).elim

lemma extra_size {n r : ℕ} (hr : 2 ≤ r) (x : Fin n) (b : Finset (Fin n)) :
    (extraEdges r x b).card ≤ bigN n r := by
  have sub : extraEdges r x b ⊆ (kStar r x).image (fun s => ({b,s} : Finset _)) := by
    intro e he
    obtain ⟨t,ht,_,rfl⟩ := extra_pair he
    exact mem_image_of_mem _ ht
  exact (card_le_card sub).trans (card_image_le.trans_eq (star_size hr x))

lemma extra_inter {n r : ℕ} (hr : 2 ≤ r) (rn : r ≤ n)
    {x y : Fin n} {b c : Finset (Fin n)} (ne : (x,b) ≠ (y,c)) :
    (extraEdges r x b ∩ extraEdges r y c).card ≤ commonSize n r := by
  by_cases eq : b = c
  · subst c
    have xy : x ≠ y := fun h => ne (by rw [h])
    have sub : extraEdges r x b ∩ extraEdges r y b ⊆
        (kStar r x ∩ kStar r y).image (fun s => ({b,s} : Finset _)) := by
      intro e he
      obtain ⟨hx,hy⟩ := mem_inter.mp he
      obtain ⟨s,hs,ns,rfl⟩ := extra_pair hx
      obtain ⟨t,ht,_,e⟩ := extra_pair hy
      have st : s ∈ ({b,t} : Finset _) := e ▸ (by simp : s ∈ ({b,s} : Finset _))
      have f : s = t := by simpa [ns] using st
      subst t
      exact mem_image_of_mem _ (mem_inter.mpr ⟨hs,ht⟩)
    exact (card_le_card sub).trans (card_image_le.trans_eq (two_stars hr xy))
  have sub : extraEdges r x b ∩ extraEdges r y c ⊆ {{b,c}} := by
    intro e he
    obtain ⟨hx,hy⟩ := mem_inter.mp he
    obtain ⟨s,_,_,rfl⟩ := extra_pair hx
    obtain ⟨t,_,_,e⟩ := extra_pair hy
    have cs : c ∈ ({b,s} : Finset _) := by rw [e]; simp
    have f : c = s := by simpa [Ne.symm eq] using cs
    rw [f]
    exact mem_singleton_self _
  refine (card_le_card sub).trans ?_
  rw [card_singleton]
  exact Nat.choose_pos (by omega : r-2 ≤ n-2)

lemma extend_free {n r : ℕ} {x : Fin n} {b : Finset (Fin n)}
    {S : Finset (Finset (Finset (Fin n)))} (hS : S ⊆ kneserEdges n r)
    (g : Disjoint S (extraEdges r x b)) : indepIn (insert b (kStar r x)) S :=
  fun _ h sub => disjoint_left.mp g h (mem_filter.mpr ⟨hS h,sub⟩)

lemma alpha_large {n r : ℕ} {A : Finset (Finset (Fin n))}
    {S : Finset (Finset (Finset (Fin n)))} (sub : A ⊆ kneserVerts n r)
    (ind : indepIn A S) : A.card ≤ kneserAlpha n r S := by
  unfold kneserAlpha
  have e := le_sup (s:=(kneserVerts n r).powerset)
    (f:=fun B => if indepIn B S then B.card else 0) (mem_powerset.mpr sub)
  simpa only [ite_eq_left ind] using e

lemma extension_large {n r : ℕ} (hr : 2 ≤ r) {x : Fin n} {b : Finset (Fin n)}
    {S : Finset (Finset (Finset (Fin n)))} (hS : S ⊆ kneserEdges n r)
    (hb : b ∈ kneserVerts n r \ kStar r x)
    (g : Disjoint S (extraEdges r x b)) : bigN n r < kneserAlpha n r S := by
  obtain ⟨v,w⟩ := mem_sdiff.mp hb
  have h := alpha_large (insert_subset_iff.mpr ⟨v,star_subset⟩) (extend_free hS g)
  rw [card_insert_of_notMem w,star_size hr x] at h
  exact h


-- Regime
noncomputable def thresholdLog (n r : ℕ) : ℝ := Real.log n + r * logGap n r

/-- Quantitative hypotheses used below. They hold eventually for every fixed d > 0
small enough, as soon as r is little-oh of the cube root of n. -/
structure Regime (n r : ℕ) (d : ℝ) : Prop where
  hr : 2 ≤ r
  rn : 2*r ≤ n
  hd : 0 < d
  hu : d ≤ 1/16
  lg : 20000 ≤ Real.log n
  gap : Real.log n ≤ 2*logGap n r
  slack : 16 ≤ d^2 * logGap n r
  root : 32*(max (r:ℝ) (Real.log n))^3 ≤ d*n

lemma regime_early {n r : ℕ} {d : ℝ} (hr : 2 ≤ r) (hd : 0 < d) (hu : d ≤ 1/16)
    (lg : 20000 ≤ Real.log n) (sl : 32 ≤ d^2 * Real.log n)
    (root : 32*(max (r:ℝ) (Real.log n))^3 ≤ d*n) : Regime n r d := by
  have rp : (2:ℝ) ≤ r := by exact_mod_cast hr
  have cube : 32*(r:ℝ)^3 ≤ d*n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 3)
      (by norm_num : (0:ℝ)≤32)).trans root
  have sq : (r:ℝ)^2 ≤ n := by
    linarith only [mul_le_mul_of_nonneg_right rp (sq_nonneg (r:ℝ)),cube,
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n),sq_nonneg (r:ℝ)]
  have rn : 2*r ≤ n := by
    have u : 2*(r:ℝ) ≤ n := by linarith only [sq,mul_le_mul_of_nonneg_right rp (Nat.cast_nonneg r)]
    exact_mod_cast u
  have gap : Real.log n ≤ 2 * logGap n r := by
    have h := Real.log_le_log (by positivity) sq
    rw [Real.log_pow] at h
    norm_num at h
    unfold logGap
    linarith only [h]
  exact ⟨hr,rn,hd,hu,lg,gap,by
    linarith only [sl,mul_le_mul_of_nonneg_left gap (sq_nonneg d)],root⟩

lemma regime_eventually {r : ℕ → ℕ} {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/16)
    (hr : ∀ᶠ n in atTop, 2 ≤ r n)
    (little : Asymptotics.IsLittleO atTop (fun n => (r n:ℝ)) (fun n => (n:ℝ) ^ (1/3:ℝ))) :
    ∀ᶠ n in atTop, Regime n (r n) d := by
  have lg : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small : Asymptotics.IsLittleO atTop (fun n : ℕ => Real.log (n:ℝ))
      (fun n => (n:ℝ) ^ (1/3:ℝ)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp_tendsto tendsto_natCast_atTop_atTop
  have c : 0 < d/32 := by positivity
  filter_upwards [hr,lg.eventually (eventually_ge_atTop 20000),
    lg.eventually (eventually_ge_atTop (32/d^2)),little.bound c,small.bound c] with n h k b e f
  apply regime_early h hd hu k ((div_le_iff₀ (by positivity : 0<d^2)).mp b |>.trans_eq (mul_comm _ _))
  have np : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have kp : 0 ≤ Real.log n := by linarith only [k]
  have rp : 0 ≤ (r n:ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg rp,Real.norm_of_nonneg (Real.rpow_nonneg np _)] at e
  rw [Real.norm_of_nonneg kp,Real.norm_of_nonneg (Real.rpow_nonneg np _)] at f
  have u := pow_le_pow_left₀ (rp.trans (le_max_left _ _)) (max_le e f) 3
  have eq : ((n:ℝ)^(1/3:ℝ))^3 = (n:ℝ) := by
    rw [← Real.rpow_mul_natCast np]
    norm_num
  rw [mul_pow,eq] at u
  have v : (d/32)^3 ≤ d/32 := pow_le_of_le_one (by positivity) (by linarith only [hu]) (by norm_num)
  linarith only [u,mul_le_mul_of_nonneg_right v np]

lemma Regime.hn {n r : ℕ} {d : ℝ} (h : Regime n r d) : 2 ≤ n := by
  have := h.hr
  have := h.rn
  omega

lemma Regime.nr {n r : ℕ} {d : ℝ} (h : Regime n r d) : r < n := by
  have := h.hr
  have := h.rn
  omega

lemma Regime.rp {n r : ℕ} {d : ℝ} (h : Regime n r d) : (2:ℝ) ≤ r := by
  exact_mod_cast h.hr

lemma Regime.large {n r : ℕ} {d : ℝ} (h : Regime n r d) : 100 ≤ logGap n r := by
  linarith only [h.gap,h.lg]

lemma Regime.lp {n r : ℕ} {d : ℝ} (h : Regime n r d) : 0 < logGap n r := by
  linarith only [h.large]

lemma Regime.ln {n r : ℕ} {d : ℝ} (h : Regime n r d) : logGap n r ≤ Real.log n :=
  sub_le_self _ (Real.log_nonneg (by linarith only [h.rp] : (1:ℝ)≤r))

lemma Regime.starSize {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    (n:ℝ) ≤ 2*(bigN n r:ℝ) := by
  have := h.hr
  have := h.nr
  have a : n-1 ≤ bigN n r := middle_choose (n-1) (r-1) (by omega) (by omega)
  exact_mod_cast (by omega : n ≤ 2*bigN n r)

lemma Regime.np {n r : ℕ} {d : ℝ} (h : Regime n r d) : (0:ℝ)<n := by
  have := h.hn
  positivity

lemma Regime.sp {n r : ℕ} {d : ℝ} (h : Regime n r d) : (0:ℝ)<bigN n r := by
  linarith only [h.np,h.starSize]

lemma Regime.ts {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    ((r:ℝ)+1)*logGap n r ≤ thresholdLog n r := by
  unfold thresholdLog
  linarith only [h.ln]

lemma Regime.tl {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    logGap n r ≤ thresholdLog n r := by
  linarith only [h.ts,mul_nonneg (Nat.cast_nonneg r) h.lp.le]

lemma Regime.tp {n r : ℕ} {d : ℝ} (h : Regime n r d) : 0 < thresholdLog n r :=
  h.lp.trans_le h.tl

lemma Regime.link {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    pcFun n r * bigN n r = thresholdLog n r := by
  have eq : pcFun n r = thresholdLog n r / (bigN n r:ℝ) := by
    unfold pcFun thresholdLog logGap bigN
    ring
  rw [eq,div_mul_cancel₀ _ h.sp.ne']

lemma Regime.pp {n r : ℕ} {d : ℝ} (h : Regime n r d) : 0 < pcFun n r :=
  pos_of_mul_pos_left (h.tp.trans_eq h.link.symm) h.sp.le

lemma Regime.cheap {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    1 + d ≤ d * Real.exp (d*logGap n r) := by
  have lo := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*logGap n r)) h.hd.le
  linarith only [lo,h.slack]

lemma Regime.pay {n r : ℕ} {d : ℝ} (h : Regime n r d) : Real.exp (-d*logGap n r) ≤ d := by
  rw [neg_mul,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith only [h.cheap,h.hd]

lemma Regime.cost {n r : ℕ} {d : ℝ} (h : Regime n r d) : 1 ≤ d*logGap n r := by
  have low : d^2 ≤ d := by nlinarith only [h.hd,h.hu]
  linarith only [mul_le_mul_of_nonneg_right low h.lp.le,h.slack]


-- Numbers
lemma Regime.scale {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    thresholdLog n r ≤ d * bigN n r ∧
    2 * thresholdLog n r * commonSize n r ≤ d * bigN n r ∧
    ((r:ℝ)+1) * (r * (commonSize n r:ℝ)) ≤ d * bigN n r := by
  let m := max (r:ℝ) (Real.log n)
  have rm : (r:ℝ) ≤ m := le_max_left _ _
  have lm : Real.log n ≤ m := le_max_right _ _
  have mp : 1 ≤ m := by linarith only [h.rp,rm]
  have root : 32*m^3 ≤ d*n := h.root
  have t : thresholdLog n r ≤ 2*m^2 := by
    have g := mul_le_mul rm (h.ln.trans lm) h.lp.le (by linarith only [mp] : 0 ≤ m)
    unfold thresholdLog
    linarith only [g,lm,mul_le_mul_of_nonneg_right mp (by linarith only [mp] : 0 ≤ m)]
  have tr : (r:ℝ)+1 ≤ 2*m := by linarith only [mp,rm]
  have k : 4*m^2 ≤ d * bigN n r := by
    linarith only [root,mul_le_mul_of_nonneg_left h.starSize h.hd.le,
      mul_le_mul_of_nonneg_right mp (sq_nonneg m),sq_nonneg m]
  have sz : (n:ℝ) - 1 ≥ (n:ℝ)/2 := by
    have z : (2:ℝ) ≤ n := by exact_mod_cast h.hn
    linarith only [z]
  have cc : ((n:ℝ)-1) * commonSize n r = ((r:ℝ)-1) * bigN n r := by
    have g := congrArg (Nat.cast (R:=ℝ)) (aux_absorb13 n r h.hr h.nr.le)
    have hn := h.hn
    have hr := h.hr
    simp only [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one] at g
    exact g
  have nc : (n:ℝ) * commonSize n r ≤ 2 * m * bigN n r := by
    linarith only [cc,mul_le_mul_of_nonneg_right sz (Nat.cast_nonneg (commonSize n r)),
      mul_le_mul_of_nonneg_right rm h.sp.le,h.sp]
  have kc : 4*m^2*commonSize n r ≤ d * bigN n r := by
    apply le_of_mul_le_mul_left _ h.np
    linarith only [mul_le_mul_of_nonneg_left nc (sq_nonneg m),
      mul_le_mul_of_nonneg_right root h.sp.le,mul_nonneg h.hd.le (mul_nonneg h.np.le h.sp.le)]
  have l : ((r:ℝ)+1)*r ≤ 2*m^2 := by
    linarith only [mul_le_mul tr rm (Nat.cast_nonneg r) (by linarith only [mp] : 0 ≤ 2*m)]
  have c := Nat.cast_nonneg (α:=ℝ) (commonSize n r)
  exact ⟨by linarith only [t,k,sq_nonneg m],
    by linarith only [mul_le_mul_of_nonneg_right t c,kc],
    by linarith only [mul_le_mul_of_nonneg_right l c,kc,mul_nonneg (sq_nonneg m) c]⟩

lemma Regime.vertexScale {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    ((kneserVerts n r).card:ℝ) * Real.exp (-logGap n r) = bigN n r := by
  have hr := h.hr
  have hn := h.hn
  have rp : (0:ℝ)<r := by positivity
  have link : (n.choose r:ℝ)*r = n*(bigN n r:ℝ) := by
    have u := Nat.add_one_mul_choose_eq (n-1) (r-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel (by omega : 1 ≤ r)] at u
    exact_mod_cast u.symm
  unfold kneserVerts logGap
  rw [card_powersetCard,card_univ,Fintype.card_fin,neg_sub,Real.exp_sub,Real.exp_log rp,
    Real.exp_log h.np,← mul_div_assoc,link,mul_div_cancel_left₀ _ h.np.ne']

lemma Regime.vertexUpper {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    ((kneserVerts n r).card:ℝ) ≤ Real.exp ((r:ℝ)*(logGap n r+1)) := by
  let z := Real.exp (-logGap n r)
  have zp : 0 < z := Real.exp_pos _
  have f := powerset_tilt (univ : Finset (Fin n)) (fun _ => z) (fun _ => zp.le)
  have rz : (n:ℝ)*z = r := by
    have hr := h.hr
    unfold z logGap
    rw [neg_sub,Real.exp_sub,Real.exp_log (by positivity : (0:ℝ)<r),Real.exp_log h.np,
      mul_div_cancel₀ _ h.np.ne']
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,rz] at f
  have ub : ((kneserVerts n r).card:ℝ)*z^r ≤ Real.exp r := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ f
    have sub : kneserVerts n r ⊆ (univ : Finset (Fin n)).powerset :=
      fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => prod_nonneg fun _ _ => zp.le))
    exact sum_le_sum fun s hs => by rw [prod_const,(mem_powersetCard.mp hs).2]
  apply le_of_mul_le_mul_right _ (pow_pos zp r)
  refine ub.trans_eq ?_
  unfold z
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

lemma Regime.vertexLower {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    Real.exp ((r:ℝ)*(logGap n r-1)) ≤ ((kneserVerts n r).card:ℝ) := by
  have hr := h.hr
  have hrp : (0:ℝ) < r := by positivity
  have rn := h.rn
  have k : (n:ℝ) ≤ 2*((n+1-r:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 2*(n+1-r))
  have e : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have u : Real.exp (logGap n r-1) ≤ ((n+1-r:ℕ):ℝ)/r := by
    unfold logGap
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log h.np,Real.exp_log hrp,
      div_le_iff₀ (Real.exp_pos _),div_mul_eq_mul_div,div_le_div_iff_of_pos_right hrp]
    linarith only [k,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (n+1-r))]
  rw [Real.exp_nat_mul,kneserVerts,card_powersetCard,card_univ,Fintype.card_fin]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le u r).trans ?_
  rw [div_pow]
  have f : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) f).trans (Nat.pow_le_choose r n)

lemma Regime.manyOutsiders {n r : ℕ} {d : ℝ} (h : Regime n r d) (x : Fin n) :
    Real.exp ((r:ℝ)*(logGap n r-1)-1) ≤ ((kneserVerts n r \ kStar r x).card:ℝ) := by
  have hsub := card_le_card (star_subset (r:=r) (x:=x))
  have hh : 2*(bigN n r:ℝ) ≤ ((kneserVerts n r).card:ℝ) := by
    rw [← h.vertexScale,Real.exp_neg]
    have p : 2 ≤ Real.exp (logGap n r) := by
      linarith only [Real.add_one_le_exp (logGap n r),h.large]
    rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (kneserVerts n r).card)]
  rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _),card_sdiff_of_subset star_subset,
    Nat.cast_sub hsub,star_size h.hr]
  have nn : 0 ≤ ((kneserVerts n r).card:ℝ) - bigN n r := by linarith only [hh,h.sp]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) nn,hh,h.vertexLower]


-- Lower
/- Lower side of the threshold. For each center, try adjoining each outsider.
Two distinct extensions forbid at most C(n-2,r-2) common edges. -/
lemma no_edge_lower {p : ℝ} (hp : 0 ≤ p) (pu : p ≤ 1/2) (k : ℕ) :
    Real.exp (-(p+p^2)*k) ≤ (1-p)^k := by
  have h := aux_log_ge (-p) (by rw [abs_neg,abs_of_nonneg hp];exact pu)
  have z : Real.exp (-(p+p^2)) ≤ 1-p := by
    rw [← Real.le_log_iff_exp_le (by linarith : 0 < 1-p)]
    simp only [← sub_eq_add_neg,neg_sq] at h
    linarith only [h]
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le z _

lemma Regime.lowerControl {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : 0 ≤ p) (pu : p ≤ (1-8*d) * pcFun n r) :
    p ≤ 1/2 ∧ (p+p^2) * bigN n r ≤ (1-7*d) * thresholdLog n r ∧
    (p+p^2) * commonSize n r ≤ d := by
  have gap : p * bigN n r ≤ (1-8*d)*thresholdLog n r := by
    simpa only [mul_assoc,h.link] using mul_le_mul_of_nonneg_right pu h.sp.le
  have pN : p * bigN n r ≤ thresholdLog n r := by
    linarith only [gap,mul_nonneg h.hd.le h.tp.le]
  have pd : p ≤ d := le_of_mul_le_mul_right (pN.trans h.scale.1) h.sp
  have u : p ≤ 1/2 := by linarith only [pd,h.hu]
  refine ⟨u,?_,?_⟩
  · linarith only [gap,mul_le_mul_of_nonneg_left pN hp,mul_le_mul_of_nonneg_right pd h.tp.le]
  · apply le_of_mul_le_mul_right _ h.sp
    have c : 0 ≤ (commonSize n r:ℝ) := Nat.cast_nonneg _
    have ub : (p+p^2)*bigN n r ≤ 2*thresholdLog n r := by
      linarith only [pN,mul_le_mul_of_nonneg_left pN hp,
        mul_le_mul_of_nonneg_right u h.tp.le,h.tp]
    linarith only [mul_le_mul_of_nonneg_right ub c,h.scale.2.1]

lemma Regime.overlapSmall {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : 0 ≤ p) (pu : p ≤ (1-8*d)*pcFun n r) {k : ℕ} (hk : k ≤ commonSize n r) :
    1 ≤ Real.exp d * (1-p)^k := by
  have u := h.lowerControl hp pu
  have z : (p+p^2)*k ≤ d :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (k:ℝ)≤commonSize n r)
      (by positivity : 0 ≤ p+p^2)).trans u.2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (no_edge_lower hp u.1 k) (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.one_le_exp (by linarith only [z])

lemma Regime.extendLikely {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : 0 ≤ p) (pu : p ≤ (1-8*d)*pcFun n r) (x : Fin n) (b : Finset (Fin n)) :
    Real.exp (-(1-7*d)*thresholdLog n r) ≤
      mass (kneserEdges n r) p (fun S => Disjoint S (extraEdges r x b)) := by
  rw [mass_miss p (show extraEdges r x b ⊆ kneserEdges n r from filter_subset _ _)]
  have u := h.lowerControl hp pu
  refine le_trans ?_ (no_edge_lower hp u.1 _)
  have k : ((extraEdges r x b).card:ℝ) ≤ bigN n r := by exact_mod_cast extra_size h.hr x b
  rw [Real.exp_le_exp]
  linarith only [u.2.1,mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ p+p^2)]

def trials (n r : ℕ) := (univ : Finset (Fin n)).sigma
  (fun x => kneserVerts n r \ kStar r x)

lemma Regime.trialVolume {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    Real.exp (thresholdLog n r - (r:ℝ) - 1) ≤ ((trials n r).card:ℝ) := by
  rw [trials,card_sigma,Nat.cast_sum]
  calc
    _ = ∑ _x : Fin n, Real.exp ((r:ℝ)*(logGap n r-1)-1) := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      conv_rhs => lhs; rw [← Real.exp_log h.np]
      rw [← Real.exp_add,thresholdLog]
      congr 1
      ring
    _ ≤ _ := sum_le_sum fun x _ => h.manyOutsiders x

lemma Regime.growth {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    (r:ℝ)+1 ≤ d * thresholdLog n r := by
  have k : 0 ≤ (r:ℝ)+1 := by positivity
  linarith only [mul_le_mul_of_nonneg_left h.ts h.hd.le,mul_le_mul_of_nonneg_right h.cost k]

lemma Regime.trialMean {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : 0 ≤ p) (pu : p ≤ (1-8*d)*pcFun n r) :
    Real.exp (d*logGap n r) ≤
      ∑ i ∈ trials n r, mass (kneserEdges n r) p (fun S => Disjoint S (extraEdges r i.1 i.2)) := by
  refine le_trans ?_ (sum_le_sum (s:=trials n r) (fun i _ => h.extendLikely hp pu i.1 i.2))
  rw [sum_const,nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.trialVolume (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [h.growth,mul_le_mul_of_nonneg_left h.tl h.hd.le,mul_nonneg h.hd.le h.tp.le]

lemma lower_probability {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (pu : p ≤ (1-8*d)*pcFun n r) :
    probAlphaEq n r p (bigN n r) ≤ 3*d := by
  let P (i : (Σ _ : Fin n, Finset (Fin n))) (S : Finset (Finset (Finset (Fin n)))) :=
    Disjoint S (extraEdges r i.1 i.2)
  let B (S : Finset (Finset (Finset (Fin n)))) := kneserAlpha n r S = bigN n r
  let μ := ∑ i ∈ trials n r, mass (kneserEdges n r) p (P i)
  have bound : Real.exp (d*logGap n r) ≤ μ := h.trialMean hp.1 pu
  have hm := (Real.exp_pos _).trans_le bound
  have ex : ∀ S, S ⊆ kneserEdges n r → B S → ∀ i ∈ trials n r, ¬ P i S := by
    intro S sub eq i hi hiP
    have k := extension_large h.hr sub (mem_sigma.mp hi).2 hiP
    exact k.ne' eq
  have cor : ∀ i ∈ trials n r, ∀ j ∈ trials n r, i ≠ j →
      mass (kneserEdges n r) p (fun S => P i S ∧ P j S) ≤
      Real.exp d * mass (kneserEdges n r) p (P i) * mass (kneserEdges n r) p (P j) := by
    intro i _ j _ ne
    have u : (i.1,i.2) ≠ (j.1,j.2) := by
      intro e
      apply ne
      cases i
      cases j
      simp only [Prod.mk.injEq] at e
      rw [e.1,e.2]
    exact overlap_bound hp.2 (filter_subset _ _) (filter_subset _ _)
      (h.overlapSmall hp.1 pu (extra_inter h.hr h.nr.le u))
  have av := avoidance_bound hp (trials n r) P B rfl hm ex (Real.exp_pos _).le cor
  have inc : Real.exp d ≤ 1+2*d := by
    have u := Real.add_one_le_exp (-d)
    have hp' : 0 < 1+2*d := by linarith only [h.hd]
    have z : 0 ≤ d*(1-2*d) := mul_nonneg h.hd.le (by linarith only [h.hu])
    rw [Real.exp_neg] at u
    apply le_of_mul_le_mul_right _ (inv_pos.mpr (Real.exp_pos d))
    rw [mul_inv_cancel₀ (Real.exp_pos d).ne']
    linarith only [mul_le_mul_of_nonneg_left u hp'.le,z]
  have inv : 1/μ ≤ d := by
    refine (one_div_le_one_div_of_le (Real.exp_pos _) bound).trans ?_
    rw [one_div,← Real.exp_neg,← neg_mul]
    exact h.pay
  have eq : probAlphaEq n r p (bigN n r) = mass (kneserEdges n r) p B := by
    unfold probAlphaEq mass B edgeWeight
    apply sum_congr rfl
    intro S _
    by_cases e : kneserAlpha n r S = bigN n r <;> simp [e]
  rw [eq]
  linarith only [av,inc,inv]


-- Cross
/- Cross-edges between a star with holes T and an outside family B. -/
def relevant {n : ℕ} (r : ℕ) (d : ℝ) (x : Fin n) (B : Finset (Finset (Fin n))) : Prop :=
  B ⊆ kneserVerts n r \ kStar r x ∧ B.Nonempty ∧
    (1-d)*(bigN n r:ℝ)/((r:ℝ)+1) ≤ (bigN n r:ℝ) - B.card

def breach {n : ℕ} (r : ℕ) (x : Fin n) (B : Finset (Finset (Fin n)))
    (S : Finset (Finset (Finset (Fin n)))) : Prop :=
  ∃ T ⊆ kStar r x, T.card ≤ B.card ∧ indepIn ((kStar r x \ T) ∪ B) S

def partners {n : ℕ} (r : ℕ) (x : Fin n) (T : Finset (Finset (Fin n)))
    (b : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (kStar r x \ T).filter fun s => Disjoint b s

lemma partners_lower {n r : ℕ} (hr : 2 ≤ r) {x : Fin n} {b : Finset (Fin n)}
    (hb : b ∈ kneserVerts n r \ kStar r x) (T : Finset (Finset (Fin n))) :
    bigN n r ≤ (partners r x T b).card + T.card + r * commonSize n r := by
  obtain ⟨v,w⟩ := mem_sdiff.mp hb
  have nb : x ∉ b := fun h => w (mem_filter.mpr ⟨v,h⟩)
  let F (y : Fin n) := kStar r x ∩ kStar r y
  have sub : kStar r x ⊆ (partners r x T b ∪ T) ∪ b.biUnion F := by
    intro s hs
    by_cases ht : s ∈ T
    · exact mem_union_left _ (mem_union_right _ ht)
    by_cases hd : Disjoint b s
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,ht⟩,hd⟩))
    obtain ⟨y,hy,hsy⟩ := not_disjoint_iff.mp hd
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr
      ⟨hs,mem_filter.mpr ⟨star_subset hs,hsy⟩⟩⟩)
  have cnt : (b.biUnion F).card ≤ r * commonSize n r := by
    refine card_biUnion_le.trans_eq ?_
    calc
      _ = ∑ _y ∈ b, commonSize n r := sum_congr rfl fun y hy =>
        two_stars (x:=x) (y:=y) hr (fun e => nb (e.symm ▸ hy))
      _ = _ := by rw [sum_const,smul_eq_mul,(mem_powersetCard.mp v).2]
  rw [← star_size hr x]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) cnt))

lemma pair_injective {α : Type} [DecidableEq α] {b s t : α}
    (e : ({b,s} : Finset α) = {b,t}) : s = t := by
  have e1 : s ∈ ({b,t} : Finset α) := by rw [← e]; simp
  have e2 : t ∈ ({b,s} : Finset α) := by rw [e]; simp
  simp only [mem_insert,mem_singleton] at e1 e2
  rcases e1 with h|h <;> rcases e2 with k|k <;> grind

lemma cross_count {n r : ℕ} (hr : 2 ≤ r) {x : Fin n} {B : Finset (Finset (Fin n))}
    (hb : B ⊆ kneserVerts n r \ kStar r x) (T : Finset (Finset (Fin n))) :
    B.card * bigN n r ≤ (blocked (kneserEdges n r) ((kStar r x \ T) ∪ B)).card +
      B.card * (T.card + r * commonSize n r) := by
  let F (b : Finset (Fin n)) := (partners r x T b).image (fun s => ({b,s} : Finset _))
  have sz (b : Finset (Fin n)) : (F b).card = (partners r x T b).card :=
    card_image_of_injOn (fun _ _ _ _ h => pair_injective h)
  have dis : (B : Set (Finset (Fin n))).PairwiseDisjoint F := by
    intro b _ c hc ne
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    obtain ⟨t,_,ht⟩ := mem_image.mp he'
    have cs : c ∈ ({b,s} : Finset _) := by rw [← ht]; simp
    have eq : c = s := by simpa [Ne.symm ne] using cs
    subst c
    exact (mem_sdiff.mp (hb hc)).2 (mem_sdiff.mp (mem_filter.mp hs).1).1
  have sub : B.biUnion F ⊆ blocked (kneserEdges n r) ((kStar r x \ T) ∪ B) := by
    intro e he
    obtain ⟨b,v,j⟩ := mem_biUnion.mp he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp j
    obtain ⟨u,d⟩ := mem_filter.mp hs
    obtain ⟨k,w⟩ := mem_sdiff.mp (hb v)
    have st := (mem_sdiff.mp u).1
    have ne : b ≠ s := by rintro rfl; exact w st
    have f : ({b,s} : Finset _) ⊆ kneserVerts n r := by
      simp [insert_subset_iff,k,star_subset st]
    have g : ({b,s} : Finset _) ⊆ ((kStar r x \ T) ∪ B) := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_union_right _ v,mem_union_left _ u⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨f,by simp [ne]⟩,
      b,by simp,s,by simp,ne,d⟩,g⟩
  have u := card_le_card sub
  rw [card_biUnion dis] at u
  calc
    _ = ∑ _b ∈ B, bigN n r := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ b ∈ B, ((F b).card + (T.card + r * commonSize n r)) := by
      refine sum_le_sum fun b v => ?_
      rw [sz,← Nat.add_assoc]
      exact partners_lower hr (hb v) T
    _ ≤ _ := by rw [sum_add_distrib,sum_const,smul_eq_mul]; exact Nat.add_le_add_right u _

noncomputable def usable (n r : ℕ) : ℝ :=
  (bigN n r:ℝ) - r*(commonSize n r:ℝ)

lemma cross_probability {n r : ℕ} (hr : 2 ≤ r) {x : Fin n} {B : Finset (Finset (Fin n))}
    (hb : B ⊆ kneserVerts n r \ kStar r x) {p b : ℝ} (pu : p ≤ 1) (pb : b ≤ p) (bp : 0 ≤ b)
    (T : Finset (Finset (Fin n))) :
    mass (kneserEdges n r) p (indepIn ((kStar r x \ T) ∪ B)) ≤
      Real.exp (-b*B.card*(usable n r - T.card)) := by
  rw [mass_indep]
  refine (exp_absence pu pb _).trans ?_
  rw [Real.exp_le_exp]
  have u : (B.card:ℝ) * bigN n r ≤ ((blocked (kneserEdges n r) ((kStar r x \ T) ∪ B)).card:ℝ) +
      B.card * ((T.card:ℝ) + r * (commonSize n r:ℝ)) := by exact_mod_cast cross_count hr hb T
  unfold usable
  linarith only [mul_le_mul_of_nonneg_left u bp]

lemma Regime.usableLower {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    (1-d) * (bigN n r:ℝ) ≤ usable n r := by
  unfold usable
  linarith only [h.scale.2.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r)
    (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg (commonSize n r)))]

lemma Regime.usableMany {n r : ℕ} {d : ℝ} (h : Regime n r d) {x : Fin n}
    {B : Finset (Finset (Fin n))} (hb : relevant r d x B) :
    (1-2*d)*(bigN n r:ℝ) ≤ ((r:ℝ)+1)*(usable n r-B.card) := by
  have v := (div_le_iff₀ (by positivity : 0 < (r:ℝ)+1)).mp hb.2.2
  unfold usable
  linarith only [v,h.scale.2.2]


-- Holes
/- For a fixed outside family B, give a hole set T weight z^|T|. A feasible
family contributes for every superset of any of its feasible hole sets. -/
lemma supersets_weight {ι : Type} [DecidableEq ι] (I : Finset ι)
    (Q : Finset ι → Prop) (up : ∀ J K, J ⊆ K → Q J → Q K)
    {i : ℕ} (cover : ∃ J ⊆ I, J.card ≤ i ∧ Q J) {z : ℝ} (hz : 0 < z) :
    (z/(1+z))^i * (1+z)^I.card ≤ ∑ K ∈ I.powerset, if Q K then z^K.card else 0 := by
  obtain ⟨J,s,hj,hq⟩ := cover
  have c : z/(1+z) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have inj : Set.InjOn (fun A => A ∪ J) (↑(I \ J).powerset : Set (Finset ι)) := by
    intro A hA B hB e
    have a := disjoint_of_subset_left (mem_powerset.mp hA) disjoint_sdiff_self_left
    have b := disjoint_of_subset_left (mem_powerset.mp hB) disjoint_sdiff_self_left
    exact (union_sdiff_cancel_right a).symm.trans
      ((congrArg (fun M => M \ J) e).trans (union_sdiff_cancel_right b))
  have sub : (I \ J).powerset.image (fun A => A ∪ J) ⊆ I.powerset := by
    intro K hK
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hK
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp ha).trans sdiff_subset) s)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (f:=fun K => if Q K then z^K.card else 0) (fun K _ _ => by split <;> positivity))
  rw [sum_image inj]
  calc
    _ ≤ (z/(1+z))^J.card * (1+z)^I.card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) c hj) (by positivity)
    _ = z^J.card * (1+z)^(I \ J).card := by
      rw [div_pow,card_sdiff_of_subset s,div_mul_eq_mul_div,div_eq_iff (by positivity),
        mul_assoc,← pow_add,Nat.sub_add_cancel (card_le_card s)]
    _ = _ := by
      rw [← sum_subset_powers,mul_sum]
      refine sum_congr rfl fun A ha => ?_
      have a := disjoint_of_subset_left (mem_powerset.mp ha) disjoint_sdiff_self_left
      rw [ite_eq_left (up J _ subset_union_right hq),card_union_of_disjoint a,
        pow_add,mul_comm]

lemma hole_cost {n r : ℕ} (hr : 2 ≤ r) {x : Fin n} {B : Finset (Finset (Fin n))}
    (hb : B ⊆ kneserVerts n r \ kStar r x) {p b z d : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (pb : b ≤ p) (bp : 0 ≤ b) (hz : 0 < z) (eq : z * Real.exp (b * B.card) = d) :
    (z/(1+z))^B.card * (1+z)^(bigN n r) * mass (kneserEdges n r) p (breach r x B) ≤
      Real.exp (-b*B.card*usable n r) * (1+d)^(bigN n r) := by
  let I := kStar r x
  let Q (T : Finset (Finset (Fin n))) := indepIn ((I \ T) ∪ B)
  have up (S : Finset (Finset (Finset (Fin n)))) :
      ∀ J K, J ⊆ K → Q J S → Q K S := by
    intro J K h k e he sub
    exact k e he (sub.trans (union_subset_union (sdiff_subset_sdiff_right I h) Subset.rfl))
  have cover (S : Finset (Finset (Finset (Fin n)))) (_ : S ⊆ kneserEdges n r)
      (u : breach r x B S) :
      (z/(1+z))^B.card * (1+z)^(bigN n r) ≤
      ∑ T ∈ I.powerset, if Q T S then z^T.card else 0 := by
    rw [← star_size hr x]
    exact supersets_weight I (fun T => Q T S) (up S) u hz
  refine (mass_weighted_cover hp I.powerset (breach r x B) Q (fun T => z^T.card)
    (fun _ => by positivity) cover).trans ?_
  rw [← star_size hr x,← sum_subset_powers,mul_sum]
  apply sum_le_sum
  intro T _
  refine (mul_le_mul_of_nonneg_left (cross_probability hr hb hp.2 pb bp T)
    (pow_nonneg hz.le _)).trans_eq ?_
  rw [← eq,mul_pow,← Real.exp_nat_mul,
    show -b*(B.card:ℝ)*(usable n r-T.card) =
      -b*B.card*usable n r+T.card*(b*B.card) by ring,Real.exp_add]
  ring

lemma sum_factor {z d u : ℝ} (hd : 0 < d) (hu : 0 ≤ u) (e : z = d*Real.exp (-u)) :
    1+d ≤ (1+z) * Real.exp (d*u) := by
  have z0 : 0 ≤ z := by rw [e]; positivity
  have z1 : d*(1-u) ≤ z := by
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hd.le
    linarith only [Real.add_one_le_exp (-u)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*u)) (by positivity))
  linarith only [z1,mul_nonneg z0 (mul_nonneg hd.le hu)]

lemma breach_cost {n r : ℕ} {d : ℝ} (h : Regime n r d) {x : Fin n}
    {B : Finset (Finset (Fin n))} (hb : relevant r d x B) {p b : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (pb : b ≤ p) (bp : 0 ≤ b) :
    mass (kneserEdges n r) p (breach r x B) ≤
      Real.exp ((-b*usable n r + d*b*bigN n r + b*B.card + d*logGap n r) * B.card) := by
  let i := B.card
  let z := d * Real.exp (-(b*i))
  have hd := h.hd
  have zp : 0 < z := by unfold z; positivity
  have uz : z ≤ d := by
    exact mul_le_of_le_one_right hd.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have ze : z * Real.exp (b*B.card) = d := by
    unfold z i
    rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have low := hole_cost h.hr hb.1 hp pb bp zp ze
  have e : 1+d ≤ (1+z) * Real.exp (d*(b*B.card)) :=
    sum_factor h.hd (by positivity) rfl
  have first := (low.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) e (bigN n r)) (Real.exp_pos _).le))
  rw [mul_pow,← Real.exp_nat_mul] at first
  have fac : 1 ≤ z/(1+z) * Real.exp (b*B.card+d*logGap n r) := by
    rw [Real.exp_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_assoc,ze,one_mul]
    linarith only [uz,h.cheap]
  have ge := one_le_pow₀ (n:=B.card) fac
  rw [mul_pow,← Real.exp_nat_mul] at ge
  have zc : 0 < (1+z)^(bigN n r) := by positivity
  have a : (z/(1+z))^B.card * mass (kneserEdges n r) p (breach r x B) ≤
      Real.exp (-b*B.card*usable n r + bigN n r*(d*(b*B.card))) := by
    apply le_of_mul_le_mul_right _ zc
    rw [Real.exp_add]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using first
  calc
    _ = 1 * mass (kneserEdges n r) p (breach r x B) := by rw [one_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right ge (mass_nonneg hp _)).trans (by
      rw [mul_right_comm]
      refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring)


-- Large
/- An outside family of i elements forces enough absent cross edges. For i near
zero it is essential to count all admissible supersets of the holes at once. -/
lemma power_set_upper {ι : Type} (V : Finset ι) :
    (V.powerset.card:ℝ) ≤ Real.exp V.card := by
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_one (V.card:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _

lemma nonempty_tail {ι : Type} [DecidableEq ι] {V : Finset ι}
    {I : Finset (Finset ι)} (h : ∀ B ∈ I, B ⊆ V ∧ B.Nonempty)
    {q : ℝ} (qp : 0 ≤ q) (low : (V.card:ℝ)*q ≤ 1) :
    ∑ B ∈ I, q^B.card ≤ (V.card:ℝ)*q*Real.exp 1 := by
  have ne : ∅ ∉ I := by
    intro he
    exact not_nonempty_empty (h ∅ he).2
  have sub : insert ∅ I ⊆ V.powerset := by
    intro B hb
    rcases mem_insert.mp hb with rfl|hi
    · exact mem_powerset.mpr (empty_subset _)
    · exact mem_powerset.mpr (h B hi).1
  have upper := sum_le_sum_of_subset_of_nonneg sub (f:=fun B => q^B.card)
    (fun B _ _ => by positivity)
  rw [sum_insert ne,card_empty,pow_zero,sum_subset_powers] at upper
  have e : (1+q)^V.card ≤ Real.exp ((V.card:ℝ)*q) := by
    rw [Real.exp_nat_mul,add_comm]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  let t := (V.card:ℝ)*q
  have v := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at v
  have u := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr low)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) V.card) qp)
  unfold t at v
  linarith only [v,u,e,upper]

lemma Regime.nearExponent {n r : ℕ} {d b i : ℝ} (h : Regime n r d)
    (bb : b * bigN n r = (1+8*d)*thresholdLog n r) (bp : 0 ≤ b)
    (small : i ≤ d*bigN n r) :
    -b * usable n r + d*b*bigN n r + b*i + d*logGap n r ≤
      -thresholdLog n r - r - 1 - d*logGap n r := by
  have loss : 24*d^2 ≤ 2*d := by
    linarith only [mul_le_mul_of_nonneg_left h.hu h.hd.le,h.hd]
  linarith only [mul_le_mul_of_nonneg_left h.usableLower bp,
    mul_le_mul_of_nonneg_left small bp,bb,congrArg (fun t : ℝ => d*t) bb,
    mul_le_mul_of_nonneg_right loss h.tp.le,h.growth,mul_le_mul_of_nonneg_left h.tl h.hd.le]

lemma Regime.middleExponent {n r : ℕ} {d b : ℝ} (h : Regime n r d)
    (bb : b * bigN n r = (1+8*d)*thresholdLog n r) (bp : 0 ≤ b)
    {x : Fin n} {B : Finset (Finset (Fin n))} (hb : relevant r d x B) :
    (1+4*d)*logGap n r ≤ b*(usable n r-B.card) := by
  have f : 0 ≤ (1-2*d)*(1+8*d) :=
    mul_nonneg (by linarith only [h.hu]) (by linarith only [h.hd])
  have m : 1+4*d ≤ (1-2*d)*(1+8*d) := by
    linarith only [mul_le_mul_of_nonneg_left h.hu h.hd.le,h.hd]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℝ)+1)
  have u := mul_le_mul_of_nonneg_left (h.usableMany hb) bp
  have k := mul_le_mul_of_nonneg_right m
    (mul_nonneg (by positivity : (0:ℝ) ≤ r+1) h.lp.le)
  linarith only [u,mul_le_mul_of_nonneg_left h.ts f,k,congrArg (fun t : ℝ => (1-2*d)*t) bb]

lemma near_sum {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (pb : (1+8*d)*pcFun n r ≤ p) (x : Fin n)
    (I : Finset (Finset (Finset (Fin n))))
    (good : ∀ B ∈ I, relevant r d x B ∧ (B.card:ℝ) ≤ d*bigN n r) :
    ∑ B ∈ I, mass (kneserEdges n r) p (breach r x B) ≤
      Real.exp (-Real.log n - d*logGap n r) := by
  let q := Real.exp (-thresholdLog n r - r - 1 - d*logGap n r)
  let b := (1+8*d)*pcFun n r
  have bp : 0 ≤ b := mul_nonneg (by linarith only [h.hd]) h.pp.le
  have bb : b*bigN n r = (1+8*d)*thresholdLog n r := by unfold b;rw [mul_assoc,h.link]
  have cap : ((kneserVerts n r).card:ℝ)*q ≤ Real.exp (-Real.log n - d*logGap n r - 1) := by
    refine (mul_le_mul_of_nonneg_right h.vertexUpper (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,thresholdLog]
    congr 1
    ring
  have u : ((kneserVerts n r).card:ℝ)*q ≤ 1 :=
    cap.trans (Real.exp_le_one_iff.mpr (by linarith only [h.lg,h.cost]))
  have cv : ∀ B ∈ I, B ⊆ kneserVerts n r ∧ B.Nonempty := fun B hb =>
    ⟨(good B hb).1.1.trans sdiff_subset,(good B hb).1.2.1⟩
  calc
    _ ≤ ∑ B ∈ I, q^B.card := by
      apply sum_le_sum
      intro B hB
      obtain ⟨hb,sm⟩ := good B hB
      refine (breach_cost h hb hp pb bp).trans ?_
      unfold q
      rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm (B.card:ℝ)]
      exact mul_le_mul_of_nonneg_right (h.nearExponent bb bp sm) (Nat.cast_nonneg _)
    _ ≤ _ := (nonempty_tail cv (Real.exp_pos _).le u).trans
      ((mul_le_mul_of_nonneg_right cap (Real.exp_pos _).le).trans_eq (by
        rw [← Real.exp_add,sub_add_cancel]))

lemma middle_cost {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (pb : (1+8*d)*pcFun n r ≤ p) {x : Fin n}
    {B : Finset (Finset (Fin n))} (hb : relevant r d x B)
    (large : d*bigN n r ≤ (B.card:ℝ)) :
    mass (kneserEdges n r) p (breach r x B) ≤
      Real.exp ((bigN n r:ℝ)-4*d^2*logGap n r*bigN n r) *
      Real.exp (-logGap n r)^B.card := by
  let b := (1+8*d)*pcFun n r
  let I := (kStar r x).powerset.filter fun T => T.card ≤ B.card
  let Q (T : Finset (Finset (Fin n))) := indepIn ((kStar r x \ T) ∪ B)
  have bp : 0 ≤ b := mul_nonneg (by linarith only [h.hd]) h.pp.le
  have bb : b*bigN n r = (1+8*d)*thresholdLog n r := by unfold b;rw [mul_assoc,h.link]
  have cover (S : Finset (Finset (Finset (Fin n)))) (_ : S ⊆ kneserEdges n r)
      (j : breach r x B S) : ∃ T ∈ I, Q T S := by
    obtain ⟨T,sub,sz,hi⟩ := j
    exact ⟨T,mem_filter.mpr ⟨mem_powerset.mpr sub,sz⟩,hi⟩
  refine (mass_cover hp I (breach r x B) Q cover).trans ?_
  calc
    _ ≤ ∑ _T ∈ I, Real.exp (-((1+4*d)*logGap n r)*B.card) := by
      apply sum_le_sum
      intro T hT
      refine (cross_probability h.hr hb.1 hp.2 pb bp T).trans ?_
      rw [Real.exp_le_exp]
      have lower : (1+4*d)*logGap n r ≤ b*(usable n r - T.card) := by
        have t : (T.card:ℝ) ≤ B.card := by exact_mod_cast (mem_filter.mp hT).2
        exact (h.middleExponent bb bp hb).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left t _) bp)
      linarith only [mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg B.card)]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have m : (I.card:ℝ) ≤ Real.exp (bigN n r) := by
        rw [← star_size h.hr x]
        refine le_trans ?_ (power_set_upper _)
        exact_mod_cast card_le_card (filter_subset _ _)
      refine (mul_le_mul_of_nonneg_right m (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left large (mul_nonneg h.hd.le h.lp.le)]

lemma Regime.absorb {n r : ℕ} {d : ℝ} (h : Regime n r d) :
    Real.log n ≤ 2*(bigN n r:ℝ) ∧ d*logGap n r ≤ bigN n r := by
  have v : d ≤ 1 := by linarith only [h.hu]
  exact ⟨by linarith only [h.starSize,Real.log_le_sub_one_of_pos h.np],
    by linarith only [mul_le_mul_of_nonneg_right v h.lp.le,h.tl,h.scale.1,
      mul_le_mul_of_nonneg_right v h.sp.le]⟩

lemma middle_sum {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (pb : (1+8*d)*pcFun n r ≤ p) (x : Fin n)
    (I : Finset (Finset (Finset (Fin n))))
    (good : ∀ B ∈ I, relevant r d x B ∧ d*bigN n r ≤ (B.card:ℝ)) :
    ∑ B ∈ I, mass (kneserEdges n r) p (breach r x B) ≤
      Real.exp (-Real.log n - d*logGap n r) := by
  let q := Real.exp (-logGap n r)
  have bound : ∑ B ∈ I, q^B.card ≤ Real.exp (bigN n r) := by
    have sub : I ⊆ (kneserVerts n r).powerset := fun B hB =>
      mem_powerset.mpr ((good B hB).1.1.trans sdiff_subset)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun B _ _ => pow_nonneg (Real.exp_pos _).le _)).trans ?_
    rw [sum_subset_powers]
    have t : (1+q)^(kneserVerts n r).card ≤ Real.exp (((kneserVerts n r).card:ℝ)*q) := by
      rw [Real.exp_nat_mul,add_comm]
      exact pow_le_pow_left₀ (add_nonneg (Real.exp_pos _).le zero_le_one) (Real.add_one_le_exp _) _
    simpa only [q,h.vertexScale] using t
  refine (sum_le_sum (s:=I) (fun B hB => middle_cost h hp pb (good B hB).1 (good B hB).2)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h.slack h.sp.le,h.absorb.1,h.absorb.2,h.sp]


-- Small
/- Small maximum degree. When r is small, keep only the set of the large
coordinates in the exponential weight. There are at most 2^n choices, which
is harmless because N is at least n−1. -/
def capped {n : ℕ} (r : ℕ) (d : ℝ) (A : Finset (Finset (Fin n))) : Prop :=
  A.card = bigN n r ∧ ∀ x, (starDeg A x:ℝ) ≤ (1-d)*bigN n r/((r:ℝ)+1)

noncomputable def marked {n : ℕ} (r : ℕ) (A : Finset (Finset (Fin n))) : Finset (Fin n) :=
  if (r:ℝ) ≤ Real.log n then DA n r A else ∅

lemma Regime.denseCount {n r : ℕ} {d : ℝ} (h : Regime n r d)
    {A : Finset (Finset (Fin n))} (sub : A ⊆ kneserVerts n r)
    (cc : capped r d A) :
    d*(bigN n r:ℝ)^2 ≤ 2*(blocked (kneserEdges n r) A).card := by
  have cap (x : Fin n) : (starDeg A x:ℝ)*r ≤ (1-d)*bigN n r := by
    have b := (le_div_iff₀ (by positivity : 0 < (r:ℝ)+1)).mp (cc.2 x)
    linarith only [b,Nat.cast_nonneg (α:=ℝ) (starDeg A x)]
  have sq : (∑ x, (starDeg A x:ℝ)^2) * r ≤ (1-d)*bigN n r * ((r:ℝ)*A.card) := by
    rw [← adj_stars sub,sum_mul,mul_sum]
    refine sum_le_sum fun x _ => ?_
    linarith only [mul_le_mul_of_nonneg_right (cap x) (Nat.cast_nonneg (starDeg A x))]
  have z := edge_lower sub h.hr
  rw [cc.1] at sq z
  apply le_of_mul_le_mul_right _ (by linarith only [h.rp] : 0 < (r:ℝ))
  linarith only [sq,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg r)]

lemma small_cost {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (pb : (1+8*d)*pcFun n r ≤ p)
    {A : Finset (Finset (Fin n))} (sub : A ⊆ kneserVerts n r) (cc : capped r d A) :
    mass (kneserEdges n r) p (indepIn A) ≤
      Real.exp (-(2/5)*logGap n r*bigN n r) *
        ∏ s ∈ A, tiltSet (marked r A) (logGap n r) s := by
  rw [mass_indep]
  have u : (1+2*d)*pcFun n r ≤ p := by linarith only [pb,mul_nonneg h.hd.le h.pp.le]
  by_cases rs : (r:ℝ) ≤ Real.log n
  · rw [marked,ite_eq_left rs]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hp.2) (sub_le_sub_left u _) _).trans ?_
    exact family_cost h.hr rs h.hn h.lg (by linarith only [h.hd] : 0<2*d)
      (by linarith only [h.hu]) sub cc.1 (by rw [show (2*d)/2=d by ring]; exact cc.2)
  have td : 4*logGap n r ≤ d*(p*bigN n r) := by
    have c : pcFun n r ≤ p := by linarith only [u,mul_nonneg h.hd.le h.pp.le]
    have l : ((r:ℝ)+1)*logGap n r ≤ p*bigN n r :=
      h.ts.trans (h.link.symm.trans_le (mul_le_mul_of_nonneg_right c h.sp.le))
    have a : 4 ≤ d*((r:ℝ)+1) := by
      have v : d^2 ≤ d := by nlinarith only [h.hd,h.hu]
      linarith only [h.slack,mul_le_mul_of_nonneg_right v h.lp.le,
        mul_le_mul_of_nonneg_left (h.ln.trans (not_le.mp rs).le) h.hd.le,h.hd]
    linarith only [mul_le_mul_of_nonneg_right a h.lp.le,mul_le_mul_of_nonneg_left l h.hd.le]
  refine (exp_absence hp.2 le_rfl _).trans ?_
  rw [marked,ite_eq_right rs,tilt_product,sum_empty,cc.1,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (h.denseCount sub cc) hp.1,
    mul_le_mul_of_nonneg_right td h.sp.le,mul_nonneg h.lp.le h.sp.le]

lemma marked_cost {n r : ℕ} {d : ℝ} (h : Regime n r d) {A : Finset (Finset (Fin n))}
    (sub : A ⊆ kneserVerts n r) (cc : capped r d A) :
    ∑ s ∈ kneserVerts n r, tiltSet (marked r A) (logGap n r) s ≤ 3 * bigN n r := by
  by_cases rs : (r:ℝ) ≤ Real.log n
  · rw [marked,ite_eq_left rs]
    exact tilt_sum (DA n r A) h.hr rs h.hn h.lg (few_heavy sub cc.1 rs h.sp h.lg)
  rw [marked,ite_eq_right rs]
  simp only [tilt_as_exp,inter_empty,card_empty,Nat.cast_zero,mul_zero,add_zero,
    sum_const,nsmul_eq_mul,h.vertexScale]
  linarith only [h.sp]

def smallEvent (n r : ℕ) (d : ℝ) (S : Finset (Finset (Finset (Fin n)))) : Prop :=
  ∃ A ⊆ kneserVerts n r, capped r d A ∧ indepIn A S

lemma small_sum {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (pb : (1+8*d)*pcFun n r ≤ p) :
    mass (kneserEdges n r) p (smallEvent n r d) ≤ d := by
  let E := kneserEdges n r
  let V := kneserVerts n r
  let F (D : Finset (Fin n)) := V.powerset.filter fun A => capped r d A ∧ marked r A = D
  let Q (D : Finset (Fin n)) (S : Finset (Finset (Finset (Fin n)))) := ∃ A ∈ F D, indepIn A S
  let I := (univ : Finset (Fin n)).powerset
  let c := Real.exp (-(2/5)*logGap n r*bigN n r)
  have cp : 0 < c := Real.exp_pos _
  have cv (S : Finset (Finset (Finset (Fin n)))) (_ : S ⊆ E) (j : smallEvent n r d S) :
      ∃ D ∈ I, Q D S := by
    obtain ⟨A,sub,cc,u⟩ := j
    exact ⟨marked r A,mem_powerset.mpr (subset_univ _),A,
      mem_filter.mpr ⟨mem_powerset.mpr sub,cc,rfl⟩,u⟩
  have bound (D : Finset (Fin n)) :
      mass E p (Q D) ≤ c * Real.exp (3*bigN n r) := by
    refine (mass_cover hp (F D) (Q D) indepIn (fun _ _ j => j)).trans ?_
    rcases eq_empty_or_nonempty (F D) with z|⟨W,w⟩
    · rw [z,sum_empty]
      positivity
    have ready := mem_filter.mp w
    have cost := marked_cost h (mem_powerset.mp ready.1) ready.2.1
    rw [ready.2.2] at cost
    let a := tiltSet D (logGap n r)
    have ap (s : Finset (Fin n)) : 0 ≤ a s := by
      unfold a
      rw [tilt_as_exp]
      positivity
    calc
      _ ≤ ∑ A ∈ F D, c*(∏ s ∈ A, a s) := by
        refine sum_le_sum fun A ha => ?_
        obtain ⟨f,cc,e⟩ := mem_filter.mp ha
        have g := small_cost h hp pb (mem_powerset.mp f) cc
        rw [e] at g
        exact g
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ cp.le
        refine (sum_le_sum_of_subset_of_nonneg (show F D ⊆ V.powerset from filter_subset _ _)
          (fun _ _ _ => prod_nonneg fun s _ => ap s)).trans ?_
        exact (powerset_tilt _ _ ap).trans (Real.exp_le_exp.mpr cost)
  refine (mass_cover hp I (smallEvent n r d) Q cv).trans
    ((sum_le_sum (s:=I) (fun D _ => bound D)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine le_trans ?_ h.pay
  refine (mul_le_mul_of_nonneg_right (power_set_upper _)
    (mul_nonneg cp.le (Real.exp_pos _).le)).trans ?_
  unfold c
  rw [card_univ,Fintype.card_fin,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h.starSize,h.absorb.2,mul_le_mul_of_nonneg_right h.large h.sp.le,h.sp]


-- Classify
/- Verification of the exhaustive cases. -/
def crowded (n r : ℕ) (d : ℝ) (S : Finset (Finset (Finset (Fin n)))) : Prop :=
  ∃ x : Fin n, ∃ B, relevant r d x B ∧ breach r x B S

def success (n r : ℕ) (S : Finset (Finset (Finset (Fin n)))) : Prop :=
  kneserAlpha n r S = bigN n r ∧
  ∀ A ∈ (kneserVerts n r).powerset, indepIn A S → A.card = bigN n r → isStarFam n r A

lemma one_star_bad {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (pb : (1+8*d)*pcFun n r ≤ p) (x : Fin n) :
    mass (kneserEdges n r) p (fun S => ∃ B, relevant r d x B ∧ breach r x B S) ≤
      2*Real.exp (-Real.log n - d*logGap n r) := by
  let V := (kneserVerts n r).powerset
  let Q := breach r x
  let A := V.filter fun B => relevant r d x B ∧ (B.card:ℝ) ≤ d*bigN n r
  let C := V.filter fun B => relevant r d x B ∧ d*bigN n r ≤ (B.card:ℝ)
  let event (I : Finset (Finset (Finset (Fin n)))) (S : Finset (Finset (Finset (Fin n)))) :=
    ∃ B ∈ I, Q B S
  have bound (I : Finset (Finset (Finset (Fin n)))) :
      mass (kneserEdges n r) p (event I) ≤ ∑ B ∈ I, mass (kneserEdges n r) p (Q B) :=
    mass_cover hp I (event I) Q (fun _ _ e => e)
  refine le_trans ?_ ((mass_or (E:=kneserEdges n r) hp (event A) (event C)).trans ?_)
  · apply mass_le hp
    rintro S _ ⟨B,rel,u⟩
    have m : B ∈ V := mem_powerset.mpr (rel.1.trans sdiff_subset)
    rcases le_total (B.card:ℝ) (d*bigN n r) with small|large
    · exact Or.inl ⟨B,mem_filter.mpr ⟨m,rel,small⟩,u⟩
    · exact Or.inr ⟨B,mem_filter.mpr ⟨m,rel,large⟩,u⟩
  · rw [two_mul]
    exact add_le_add ((bound A).trans (near_sum h hp pb x A (fun _ a => (mem_filter.mp a).2)))
      ((bound C).trans (middle_sum h hp pb x C (fun _ c => (mem_filter.mp c).2)))

lemma crowded_bound {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (pb : (1+8*d)*pcFun n r ≤ p) :
    mass (kneserEdges n r) p (crowded n r d) ≤ 2*d := by
  let Q (x : Fin n) (S : Finset (Finset (Finset (Fin n)))) :=
    ∃ B, relevant r d x B ∧ breach r x B S
  refine (mass_cover hp univ (crowded n r d) Q (by
    rintro S _ ⟨x,u⟩
    exact ⟨x,mem_univ _,u⟩)).trans ?_
  refine (sum_le_sum (s:=univ) (fun x _ => one_star_bad h hp pb x)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_left_comm,
    sub_eq_add_neg,Real.exp_add,← mul_assoc (n:ℝ),Real.exp_neg,Real.exp_log h.np,
    mul_inv_cancel₀ h.np.ne',one_mul,← neg_mul]
  exact mul_le_mul_of_nonneg_left h.pay (by norm_num)

lemma star_at_size {n r : ℕ} {d : ℝ} (h : Regime n r d)
    {S : Finset (Finset (Finset (Fin n)))} (small : ¬smallEvent n r d S)
    (big : ¬crowded n r d S) {A : Finset (Finset (Fin n))}
    (sub : A ⊆ kneserVerts n r) (ind : indepIn A S) (sz : A.card = bigN n r) :
    isStarFam n r A := by
  have notcap : ¬ ∀ x, (starDeg A x:ℝ) ≤ (1-d)*bigN n r/((r:ℝ)+1) :=
    fun j => small ⟨A,sub,⟨sz,j⟩,ind⟩
  obtain ⟨x,hx⟩ := not_forall.mp notcap
  let F := kStar r x
  let B := A \ F
  let T := F \ A
  have f : F.card = bigN n r := star_size h.hr x
  have eq : (A ∩ F).card = starDeg A x := by
    unfold starDeg
    congr 1
    ext t
    simp only [F,kStar,mem_inter,mem_filter]
    exact ⟨fun z => ⟨z.1,z.2.2⟩, fun z => ⟨z.1,sub z.1,z.2⟩⟩
  have b : B.card + starDeg A x = bigN n r := by
    rw [← eq,← sz]
    exact card_sdiff_add_card_inter _ _
  have t : T.card + starDeg A x = bigN n r := by
    rw [← eq,inter_comm,← f]
    exact card_sdiff_add_card_inter _ _
  by_cases yes : B.Nonempty
  · exfalso
    apply big
    have rel : relevant r d x B := by
      refine ⟨sdiff_subset_sdiff_left F sub,yes,?_⟩
      have k : (B.card:ℝ)+starDeg A x = bigN n r := by exact_mod_cast b
      linarith only [k,not_le.mp hx]
    refine ⟨x,B,rel,T,sdiff_subset,by omega,?_⟩
    have contained : (F \ T) ∪ B ⊆ A := by
      apply union_subset _ sdiff_subset
      intro s hs
      obtain ⟨u,v⟩ := mem_sdiff.mp hs
      by_contra no
      exact v (mem_sdiff.mpr ⟨u,no⟩)
    exact fun e he z => ind e he (z.trans contained)
  · have inc : A ⊆ F := by
      intro s hs
      by_contra v
      exact yes ⟨s,mem_sdiff.mpr ⟨hs,v⟩⟩
    exact ⟨x,eq_of_subset_of_card_le inc (f.trans sz.symm).le⟩

lemma full_star {n r : ℕ} {d : ℝ} (h : Regime n r d)
    {S : Finset (Finset (Finset (Fin n)))} (small : ¬smallEvent n r d S)
    (big : ¬crowded n r d S) {A : Finset (Finset (Fin n))}
    (sub : A ⊆ kneserVerts n r) (ind : indepIn A S) (sz : bigN n r ≤ A.card) :
    A.card ≤ bigN n r := by
  obtain ⟨J,inj,j⟩ := exists_subset_card_eq sz
  have indJ : indepIn J S := fun e he k => ind e he (k.trans inj)
  obtain ⟨x,eq⟩ := star_at_size h small big (inj.trans sub) indJ j
  change J = kStar r x at eq
  have inc : kStar r x ⊆ A := eq ▸ inj
  have rev : A ⊆ kStar r x := by
    intro b vb
    by_contra out
    apply big
    have rel : relevant r d x {b} := by
      refine ⟨singleton_subset_iff.mpr (mem_sdiff.mpr ⟨sub vb,out⟩),singleton_nonempty _,?_⟩
      rw [card_singleton,Nat.cast_one,div_le_iff₀ (by positivity : 0 < (r:ℝ)+1)]
      have k : 2 ≤ (bigN n r:ℝ) := by
        linarith only [h.scale.1,h.large,h.tl,mul_le_mul_of_nonneg_right h.hu h.sp.le]
      linarith only [k,mul_le_mul_of_nonneg_right h.rp (by linarith only [k] : 0 ≤ (bigN n r:ℝ)-1),
        mul_nonneg h.hd.le h.sp.le]
    refine ⟨x,{b},rel,∅,empty_subset _,Nat.zero_le _,?_⟩
    have u : kStar r x \ ∅ ∪ {b} ⊆ A :=
      union_subset (sdiff_subset.trans inc) (singleton_subset_iff.mpr vb)
    exact fun e he f => ind e he (f.trans u)
  exact (card_le_card rev).trans_eq (star_size h.hr x)

lemma no_bad_success {n r : ℕ} {d : ℝ} (h : Regime n r d)
    {S : Finset (Finset (Finset (Fin n)))} (sub : S ⊆ kneserEdges n r)
    (small : ¬smallEvent n r d S) (big : ¬crowded n r d S) : success n r S := by
  refine ⟨le_antisymm ?_ ?_,fun A hA i z => star_at_size h small big (mem_powerset.mp hA) i z⟩
  · unfold kneserAlpha
    apply Finset.sup_le
    intro A hA
    split
    next i =>
      rcases le_total A.card (bigN n r) with l|r'
      · exact l
      exact full_star h small big (mem_powerset.mp hA) i r'
    next => exact Nat.zero_le _
  · let x : Fin n := ⟨0,by have := h.hn;omega⟩
    exact (star_size h.hr x).symm.trans_le (alpha_large star_subset (star_free sub x))

lemma upper_probability {n r : ℕ} {d p : ℝ} (h : Regime n r d)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (pb : (1+8*d)*pcFun n r ≤ p) :
    1-3*d ≤ probAllStars n r p (bigN n r) ∧
      probAllStars n r p (bigN n r) ≤ probAlphaEq n r p (bigN n r) ∧
      probAlphaEq n r p (bigN n r) ≤ 1 := by
  have z : mass (kneserEdges n r) p (fun S => ¬success n r S) ≤ 3*d := by
    refine le_trans ?_ ((mass_or (E:=kneserEdges n r) hp (smallEvent n r d) (crowded n r d)).trans ?_)
    · apply mass_le hp
      intro S sub bad
      by_cases small : smallEvent n r d S
      · exact Or.inl small
      exact Or.inr (by by_contra big; exact bad (no_bad_success h sub small big))
    · linarith only [small_sum h hp pb,crowded_bound h hp pb]
  rw [mass_fail] at z
  have eq : probAlphaEq n r p (bigN n r) =
      mass (kneserEdges n r) p (fun S => kneserAlpha n r S = bigN n r) := by
    unfold probAlphaEq mass edgeWeight
    apply sum_congr rfl
    intro S _
    by_cases e : kneserAlpha n r S = bigN n r <;> simp [e]
  have eql : probAllStars n r p (bigN n r) = mass (kneserEdges n r) p (success n r) := by
    unfold probAllStars mass edgeWeight success
    apply sum_congr rfl
    intro S _
    by_cases e : success n r S <;> unfold success at e <;> simp [e]
  rw [eq,eql]
  exact ⟨by linarith only [z],mass_le hp (fun _ _ g => g.1),mass_le_one hp _⟩


-- Final
lemma margin_choice {ε η : ℝ} (he : 0 < ε) (hh : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧ 8*d ≤ ε ∧ 3*d < η := by
  refine ⟨min (1/16) (min (ε/8) (η/4)),by positivity,min_le_left _ _,?_,?_⟩
  · linarith only [(min_le_right (1/16:ℝ) (min (ε/8) (η/4))).trans (min_le_left _ _)]
  · linarith only [hh,(min_le_right (1/16:ℝ) (min (ε/8) (η/4))).trans (min_le_right _ _)]

lemma prob_alpha_positive {n r : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ probAlphaEq n r p (bigN n r) := by
  apply sum_nonneg
  intro S _
  split
  · exact weight_nonneg hp.1 hp.2 (kneserEdges n r) S
  · exact le_rfl

-- The paper's Theorem 1.2. Both threshold comparisons below include equality.
-- On the upper side we estimate the stronger joint event directly, with no
-- conditioning on the value of the independence number. All estimates are
-- proved for the finite independent-edge distribution of the frozen claim.
theorem prove_claim_1 : Audit.A4421.claim_1 := by
  intro ε r p he hr little hp
  have upper (cond : ∀ᶠ n in atTop, (1+ε)*pcFun n (r n) ≤ p n) {η : ℝ} (hh : 0 < η) :
      ∀ᶠ n in atTop,
        dist (probAlphaEq n (r n) (p n) (bigN n (r n))) 1 < η ∧
        dist (probAllStars n (r n) (p n) (bigN n (r n))) 1 < η := by
    obtain ⟨d,hd,hu,u,z⟩ := margin_choice he hh
    filter_upwards [cond,regime_eventually hd hu hr little] with n q h
    have v : (1+8*d)*pcFun n (r n) ≤ p n := by
      linarith only [q,mul_le_mul_of_nonneg_right u h.pp.le]
    obtain ⟨f,g,j⟩ := upper_probability h (hp n) v
    rw [Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
    exact ⟨⟨by linarith only [z,f,g],by linarith only [hh,j]⟩,
      ⟨by linarith only [z,f],by linarith only [hh,j,g]⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro cond
    exact Metric.tendsto_nhds.mpr fun _ hh => (upper cond hh).mono (fun _ k => k.1)
  · intro cond
    apply Metric.tendsto_nhds.mpr
    intro η hh
    obtain ⟨d,hd,hu,u,z⟩ := margin_choice he hh
    filter_upwards [cond,regime_eventually hd hu hr little] with n q h
    have v : p n ≤ (1-8*d)*pcFun n (r n) := by
      linarith only [q,mul_le_mul_of_nonneg_right u h.pp.le]
    change dist (probAlphaEq n (r n) (p n) (bigN n (r n))) 0 < η
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (prob_alpha_positive (hp n))]
    exact (lower_probability h (hp n) v).trans_lt z
  · intro cond
    exact Metric.tendsto_nhds.mpr fun _ hh => (upper cond hh).mono (fun _ k => k.2)

end Sub.S11326
