import Mathlib
import Audit.A7503

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10937

open Filter Finset Audit.A7503
open scoped Topology Classical

-- Families are of size N throughout the small-degree part of the paper.
-- The proof works with the non-strict degree bound, without fixing the
-- exact maximum. It uses no bound on the sum of the degrees in D.
-- We then specialize to the frozen count at one deficit i.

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

lemma final_exponent {n r : ℕ} {δ : ℝ} (hr : 2 ≤ r)
    (hn : 2 ≤ n) (gap : 100 ≤ logGap n r) (hd : 0 ≤ δ) :
    Real.exp (-(2/5)*logGap n r*bigN n r) * Real.exp (3*bigN n r) ≤
      ((r:ℝ)/n)^((3/10-δ)*(bigN n r:ℝ)) := by
  have nn : (0:ℝ)<n := by positivity
  have rp : (0:ℝ)<r := by positivity
  rw [← Real.exp_add,Real.rpow_def_of_pos (by positivity),Real.log_div rp.ne' nn.ne',
    show Real.log r - Real.log n = -logGap n r by unfold logGap;ring,Real.exp_le_exp]
  have np := Nat.cast_nonneg (α:=ℝ) (bigN n r)
  have lp : 0 ≤ logGap n r := by linarith only [gap]
  linarith only [np,mul_le_mul_of_nonneg_right gap np,mul_nonneg hd (mul_nonneg lp np)]

lemma exchange_events {n : ℕ} (V : Finset (Finset (Fin n)))
    (E : Finset (Finset (Finset (Fin n)))) (p : ℝ)
    (P : Finset (Finset (Fin n)) → Prop) [DecidablePred P] :
    ∑ S ∈ E.powerset, edgeWeight p E S *
      ((V.powerset.filter (fun A => indepIn A S ∧ P A)).card:ℝ) =
      ∑ A ∈ V.powerset.filter P, (1-p)^(blocked E A).card := by
  calc
    _ = ∑ S ∈ E.powerset, ∑ A ∈ V.powerset.filter P,
        if indepIn A S then edgeWeight p E S else 0 := by
      apply sum_congr rfl
      intro S _
      rw [show V.powerset.filter (fun A => indepIn A S ∧ P A) =
          (V.powerset.filter P).filter (fun A => indepIn A S) by
            ext; simp [and_assoc,and_comm,and_left_comm],
        ← sum_boole,mul_sum]
      simp only [mul_ite,mul_one,mul_zero]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun A _ => independent_weight E A p

lemma expected_upper {n r : ℕ} {ε δ : ℝ} (hr : 2 ≤ r) (rs : (r:ℝ) ≤ Real.log n)
    (hn : 2 ≤ n) (big : 20000 ≤ Real.log n) (he : 0 < ε) (hu : ε < 1/2)
    (hd : 0 ≤ δ) (D : Finset (Fin n)) (P : Finset (Finset (Fin n)) → Prop)
    [DecidablePred P]
    (good : ∀ A, P A → A.card = bigN n r ∧
      (∀ x, (starDeg A x:ℝ) ≤ (1-ε/2)*bigN n r/((r:ℝ)+1)) ∧ DA n r A = D) :
    ∑ S ∈ (kneserEdges n r).powerset,
      edgeWeight ((1+ε)*pcFun n r) (kneserEdges n r) S *
        (((kneserVerts n r).powerset.filter (fun A => indepIn A S ∧ P A)).card:ℝ) ≤
      ((r:ℝ)/n)^((3/10-δ)*(bigN n r:ℝ)) := by
  rw [exchange_events]
  let Fs := (kneserVerts n r).powerset.filter P
  rcases eq_empty_or_nonempty Fs with empty|⟨W,w⟩
  · unfold Fs at empty
    rw [empty,sum_empty]
    positivity
  obtain ⟨sw,pw⟩ := mem_filter.mp w
  have np := (density_bounds he hu hr rs hn big).1
  have sizeD : (D.card:ℝ) ≤ (Real.log n)^3 := by
    rw [← (good W pw).2.2]
    exact few_heavy (mem_powerset.mp sw) (good W pw).1 rs np big
  let c := Real.exp (-(2/5)*logGap n r*bigN n r)
  let wgt := tiltSet D (logGap n r)
  have wp (s : Finset (Fin n)) : 0 ≤ wgt s := by
    unfold wgt
    rw [tilt_as_exp]
    positivity
  refine le_trans ?_ (final_exponent hr hn (gap_large hr rs big).1 hd)
  calc
    _ ≤ ∑ A ∈ Fs, c*(∏ s ∈ A, wgt s) := by
      apply sum_le_sum
      intro A hA
      obtain ⟨sub,v⟩ := mem_filter.mp hA
      obtain ⟨sz,cap,eq⟩ := good A v
      have h := family_cost hr rs hn big he hu (mem_powerset.mp sub) sz cap
      rw [eq] at h
      exact h
    _ ≤ c * Real.exp (3*bigN n r) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset P (kneserVerts n r).powerset)
        (fun A _ _ => prod_nonneg fun s _ => wp s)).trans ?_
      exact (powerset_tilt _ _ wp).trans (Real.exp_le_exp.mpr (tilt_sum D hr rs hn big sizeD))

lemma printed_upper {n r : ℕ} {ε : ℝ} (hr : 2 ≤ r) (rs : (r:ℝ) ≤ Real.log n)
    (hn : 2 ≤ n) (big : 20000 ≤ Real.log n) (he : 0 < ε) (hu : ε < 1/2)
    (D : Finset (Fin n)) (d : Fin n → ℕ) :
    ∑ S ∈ (kneserEdges n r).powerset,
      edgeWeight ((1+ε)*pcFun n r) (kneserEdges n r) S *
        (((kneserVerts n r).powerset.filter (fun A =>
          indepIn A S ∧ A.card = bigN n r ∧
          (∀ x, (starDeg A x:ℝ) ≤ (1-ε/2)*bigN n r/((r:ℝ)+1)) ∧
          DA n r A = D ∧ ∀ x ∈ D, starDeg A x = d x)).card:ℝ) ≤
      ((r:ℝ)/n)^((3/10:ℝ)*(bigN n r:ℝ)) := by
  let P (A : Finset (Finset (Fin n))) := A.card = bigN n r ∧
    (∀ x, (starDeg A x:ℝ) ≤ (1-ε/2)*bigN n r/((r:ℝ)+1)) ∧
    DA n r A = D ∧ ∀ x ∈ D, starDeg A x = d x
  have h := expected_upper hr rs hn big he hu (δ:=0) le_rfl D P
    (fun _ w => ⟨w.1,w.2.1,w.2.2.1⟩)
  rw [sub_zero] at h
  exact h

-- [NOTE] The printed lemma allows every maximum up to its stated bound.
-- expected_upper applies without specifying the deficit or any degrees
-- inside D, and with a non-strict maximum. The frozen instance below has
-- additional filters, and the paper's downstream uses are subfamilies.
theorem prove_claim_1 : Audit.A7503.claim_1 := by
  intro ε he hu rseq hs δ hd
  have lg : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs,lg.eventually (eventually_ge_atTop 20000)] with n h big
  obtain ⟨hr,rs,hn⟩ := h
  intro A _ _ _ _ i _ _ _
  let r := rseq n
  let P (B : Finset (Finset (Fin n))) :=
    B.card = bigN n r ∧ maxDegFam B = bigN n r-i ∧
    (∀ x, (starDeg B x:ℝ) < (1-ε/2)*bigN n r/((r:ℝ)+1)) ∧
    DA n r B = DA n r A ∧ (∀ x ∈ DA n r A, starDeg B x = starDeg A x)
  have g := expected_upper hr rs hn big he hu hd.le (DA n r A) P
    (fun _ w => ⟨w.1, fun x => (w.2.2.1 x).le,w.2.2.2.1⟩)
  exact g

end Sub.S10937
