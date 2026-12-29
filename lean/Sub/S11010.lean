import Mathlib
import Audit.A3491

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11010

open Audit.A3491
open Finset
open scoped Classical BigOperators
noncomputable def rtLow (q m : ℕ) : Finset (Fin m → Fin q) :=
  univ.filter (fun t => 3 * (∑ i, (t i).val) ≤ m * (q-1))
def rtZero {F ι : Type} [Field F] [Fintype ι] {m : ℕ} (q : ℕ)
    (x : ι → Fin m → F) (w : ι → F) : Prop :=
  ∀ t ∈ rtLow q m, ∑ a, w a * ∏ i, (x a i)^(t i).val = 0
theorem rrPick {F ι : Type} [Field F] [Fintype ι] {m q : ℕ}
    (x : ι → Fin m → F) :
    ∃ (u : ι → F) (S : Finset ι), rtZero q x u ∧ S.card ≤ (rtLow q m).card ∧
      ∀ a ∉ S, u a = 1 := by
  let p (a : ι) (t : ↥(rtLow q m)) := ∏ i, (x a i)^(t.val i).val
  obtain ⟨b,_,_,hs,hb⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty F p) (Set.empty_subset Set.univ)
  have hm : (∑ a, p a) ∈ Submodule.span F (p '' (b.toFinset : Set ι)) := by
    rw [Set.coe_toFinset]
    exact Submodule.sum_mem _ fun a _ => hs (Set.mem_image_of_mem p (Set.mem_univ a))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F).mp hm
  let u (a : ι) := 1 - if a ∈ b.toFinset then c a else 0
  refine ⟨u,b.toFinset,?_,?_,fun a ha => by simp only [u,ite_eq_right ha,sub_zero]⟩
  · have hu : ∑ a, u a • p a = 0 := by
      simp only [u,sub_smul,one_smul,ite_smul,zero_smul,sum_sub_distrib,
        sum_ite_mem,univ_inter,hc,sub_self]
    intro t ht
    have hh := congrFun hu ⟨t,ht⟩
    rw [Finset.sum_apply] at hh
    exact hh
  · have le := LinearIndependent.fintype_card_le_finrank hb
    rw [Set.toFinset_card]
    simpa only [Module.finrank_pi,Fintype.card_coe] using le

noncomputable def rrMom {F ι : Type} [Field F] [Fintype ι] {m : ℕ}
    (q : ℕ) (y : ι → Fin m → F) : (ι → F) →ₗ[F] (↥(rtLow q m) → F) where
  toFun v t := ∑ a, v a * ∏ i, (y a i)^(t.val i).val
  map_add' v w := by ext; simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c v := by ext; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,RingHom.id_apply]

theorem rrZero {F ι : Type} [Field F] [Fintype ι] {m q : ℕ}
    {y : ι → Fin m → F} {v : ι → F} (h : v ∈ (rrMom q y).ker) :
    rtZero q y v := fun t ht => congrFun (LinearMap.mem_ker.mp h) ⟨t,ht⟩

theorem rrDim {F ι : Type} [Field F] [Fintype ι] {m : ℕ} (q : ℕ)
    (y : ι → Fin m → F) :
    Fintype.card ι ≤ (rtLow q m).card + Module.finrank F (rrMom q y).ker := by
  have h := (rrMom q y).finrank_range_add_finrank_ker
  have b := (rrMom q y).range.finrank_le
  rw [Module.finrank_pi] at h b
  rw [Fintype.card_coe] at b
  omega

theorem rtRank {F ι : Type} [Field F] [Fintype ι] {m q : ℕ}
    (x y z : ι → Fin m → F) (h : 3 * (rtLow q m).card < Fintype.card ι) :
    ∃ u v w : ι → F, rtZero q x u ∧ rtZero q y v ∧ rtZero q z w ∧ ∑ a, u a * v a * w a ≠ 0 := by
  obtain ⟨u,S,hu,hS,hone⟩ := rrPick (q := q) x
  let V := (rrMom q y).ker
  let W := (rrMom q z).ker
  let e := dotProductEquiv F ι
  by_contra! bad
  let r := e.toLinearMap.comp (LinearMap.mulLeft F u)
  have hperp : ∀ v ∈ V, r v ∈ W.dualAnnihilator := by
    intro v hv
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro w hw
    exact bad u v w hu (rrZero hv) (rrZero hw)
  let pr : (ι → F) →ₗ[F] (↥S → F) := LinearMap.pi fun a => LinearMap.proj a.val
  let J := (r.restrict hperp).prod (pr.domRestrict V)
  have inj : Function.Injective J := by
    intro v v' hv
    have he : u * v.val = u * v'.val :=
      e.injective (congrArg Subtype.val (congrArg Prod.fst hv))
    apply Subtype.ext
    funext a
    by_cases ha : a ∈ S
    · exact congrFun (congrArg Prod.snd hv) ⟨a,ha⟩
    · simpa only [Pi.mul_apply,hone a ha,one_mul] using congrFun he a
  have : Module.Free F ↥W.dualAnnihilator := Module.Free.of_divisionRing F ↥W.dualAnnihilator
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe] at le
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_pi] at eq
  have hy : Fintype.card ι ≤ (rtLow q m).card + Module.finrank F V := rrDim q y
  have hz : Fintype.card ι ≤ (rtLow q m).card + Module.finrank F W := rrDim q z
  omega

noncomputable def rsW {q : ℕ} (k : Fin q) : ℝ := (q:ℝ)-1-2*k.val

theorem rsNeg {q : ℕ} (k : Fin q) : rsW k.rev = -rsW k := by
  unfold rsW
  rw [Fin.val_rev,Nat.cast_sub (by omega : k.val+1 ≤ q),Nat.cast_add,Nat.cast_one]
  ring

theorem rsCross (q m : ℕ) (i j : Fin m) (h : j ≠ i) :
    (∑ t : Fin m → Fin q, rsW (t i)*rsW (t j)) = 0 := by
  let f (t : Fin m → Fin q) (k : Fin m) := if k = i then (t k).rev else t k
  have hf : Function.Involutive f := by
    intro t
    funext k
    by_cases hk : k = i <;> simp [f,hk]
  let e : Equiv.Perm (Fin m → Fin q) := ⟨f,f,hf,hf⟩
  have he := Equiv.sum_comp e (fun t => rsW (t i)*rsW (t j))
  change (∑ t, rsW (f t i)*rsW (f t j)) = _ at he
  simp only [f,h,↓reduceIte,rsNeg,neg_mul,sum_neg_distrib] at he
  linarith only [he]

theorem rsBound (q m : ℕ) :
    (∑ t : Fin m → Fin q, (∑ i, rsW (t i))^2) ≤
      m*((q:ℝ)^m*((q:ℝ)-1)^2) := by
  have row (i : Fin m) :
      (∑ t : Fin m → Fin q, rsW (t i)*rsW (t i)) ≤ (q:ℝ)^m*((q:ℝ)-1)^2 := by
    calc
      _ ≤ ∑ _t : Fin m → Fin q, ((q:ℝ)-1)^2 := by
        refine sum_le_sum fun t _ => ?_
        have h : ((t i).val:ℝ)+1 ≤ q := by exact_mod_cast (t i).isLt
        have hp : 0 ≤ ((t i).val:ℝ) := by positivity
        rw [← sq]
        unfold rsW
        exact sq_le_sq' (by linarith only [h]) (by linarith only [hp])
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  calc
    _ = ∑ i : Fin m, ∑ t : Fin m → Fin q, rsW (t i)*rsW (t i) := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_eq_single i (fun j _ h => rsCross q m j i (Ne.symm h)) (by simp)
    _ ≤ ∑ _i : Fin m, (q:ℝ)^m*((q:ℝ)-1)^2 := sum_le_sum fun i _ => row i
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem rtSmall (q : ℕ) (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧
    ∀ m : ℕ, 0 < m → 3 * ((rtLow q m).card:ℝ) * m ≤ C * (q:ℝ)^m := by
  refine ⟨27,by norm_num,?_⟩
  intro m hm
  have hq' : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < q))
  have low (t : Fin m → Fin q) (ht : t ∈ rtLow q m) :
      (m*((q:ℝ)-1)/3)^2 ≤ (∑ i, rsW (t i))^2 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (mem_filter.mp ht).2
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at h
    simp only [rsW,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) _
  have hmass : ((rtLow q m).card:ℝ)*(m*((q:ℝ)-1)/3)^2 ≤ m*((q:ℝ)^m*((q:ℝ)-1)^2) := by
    calc
      _ = ∑ _t ∈ rtLow q m, (m*((q:ℝ)-1)/3)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ t ∈ rtLow q m, (∑ i, rsW (t i))^2 := sum_le_sum low
      _ ≤ ∑ t : Fin m → Fin q, (∑ i, rsW (t i))^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := rsBound q m
  apply le_of_mul_le_mul_left _ (by positivity : 0 < m*((q:ℝ)-1)^2)
  calc
    _ = 27 * (((rtLow q m).card:ℝ)*(m*((q:ℝ)-1)/3)^2) := by ring
    _ ≤ 27 * (m*((q:ℝ)^m*((q:ℝ)-1)^2)) := mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ = _ := by ring

theorem rdLower {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) (n : ℕ) :
    ∃ r : Fin q, r.val ≤ n ∧ ∀ a : F, a^r.val = a^n := by
  have hq' : 1 < q := by rw [← hq]; exact Fintype.one_lt_card
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < q
    · exact ⟨⟨n,hn⟩,le_rfl,fun _ => rfl⟩
    obtain ⟨r,hr,hpow⟩ := ih (n-q+1) (by omega)
    refine ⟨r,by omega,fun a => ?_⟩
    calc
      a^r.val = a^(n-q+1) := hpow a
      _ = a^(n-q) * a^q := by rw [pow_succ, ← hq, FiniteField.pow_card]
      _ = a^n := by rw [← pow_add, Nat.sub_add_cancel (le_of_not_gt hn)]

theorem rdZero {F ι : Type} [Field F] [Fintype F] [Fintype ι] {m q : ℕ}
    (hq : Fintype.card F = q) {x : ι → Fin m → F} {u : ι → F} (hu : rtZero q x u)
    (t : Fin m → ℕ) (ht : 3 * (∑ i, t i) ≤ m * (q-1)) :
    ∑ a, u a * ∏ i, (x a i)^(t i) = 0 := by
  choose r hr he using fun i => rdLower hq (t i)
  have hl : r ∈ rtLow q m := mem_filter.mpr ⟨mem_univ _,
    (Nat.mul_le_mul_left 3 (sum_le_sum (fun i _ => hr i))).trans ht⟩
  simpa only [he] using hu r hl

def rdNext {m : ℕ} (t : Fin m → ℕ) (i j : Fin m) := t j + if j = i then 1 else 0

theorem rdSize {m : ℕ} (t : Fin m → ℕ) (i : Fin m) :
    ∑ j, rdNext t i j = (∑ j, t j) + 1 := by
  simp [rdNext,sum_add_distrib]

theorem rdProd {F : Type} [Field F] {m : ℕ} (t : Fin m → ℕ) (i : Fin m)
    (x : Fin m → F) : ∏ j, x j ^ rdNext t i j = (∏ j, x j ^ t j) * x i := by
  have he (j : Fin m) : x j ^ (if j = i then 1 else 0 : ℕ) = if j = i then x j else 1 := by
    by_cases h : j = i <;> simp [h]
  simp only [rdNext,pow_add,he,prod_mul_distrib]
  simp

theorem rtDelta {F ι : Type} [Field F] [Fintype F] [Fintype ι] {m q : ℕ}
    (hq : Fintype.card F = q) (x y z : ι → Fin m → F)
    {u v w : ι → F} (hu : rtZero q x u) (hv : rtZero q y v) (hw : rtZero q z w) :
    (∑ a, ∑ b, ∑ c, if x a + y b + z c = 0 then u a * v b * w c else 0) = 0 := by
  let G (s : Finset (Fin m)) (a b c : ι) :=
    ∏ i ∈ s, (1 - (x a i + y b i + z c i)^(q-1))
  let D (s : Finset (Fin m)) (I J K : Fin m → ℕ) :=
    ∑ a, ∑ b, ∑ c,
      (u a * ∏ j, x a j ^ I j) * (v b * ∏ j, y b j ^ J j) * (w c * ∏ j, z c j ^ K j) * G s a b c
  have aux (s : Finset (Fin m)) (I J K : Fin m → ℕ)
      (hb : s.card * (q-1) + (∑ j, I j) + (∑ j, J j) + (∑ j, K j) ≤ m * (q-1)) :
      D s I J K = 0 := by
    induction s using Finset.induction_on generalizing I J K with
    | empty =>
      simp only [D,G,prod_empty,mul_one,← Finset.mul_sum,← Finset.sum_mul]
      have hlo : 3 * (∑ j, I j) ≤ m * (q-1) ∨ 3 * (∑ j, J j) ≤ m * (q-1) ∨
          3 * (∑ j, K j) ≤ m * (q-1) := by omega
      rcases hlo with h | h | h
      · simp only [rdZero hq hu I h, zero_mul]
      · simp only [rdZero hq hv J h, mul_zero, zero_mul]
      · simp only [rdZero hq hw K h, mul_zero]
    | insert i s hi ih =>
      let R (r : ℕ) (A B C : Fin m → ℕ) :=
        ∑ a, ∑ b, ∑ c,
          (u a * ∏ j, x a j ^ A j) * (v b * ∏ j, y b j ^ B j) * (w c * ∏ j, z c j ^ C j) *
            G s a b c * (x a i + y b i + z c i)^r
      have hr (r : ℕ) (A B C : Fin m → ℕ)
          (h : s.card * (q-1) + (∑ j, A j) + (∑ j, B j) + (∑ j, C j) + r ≤ m * (q-1)) :
          R r A B C = 0 := by
        induction r generalizing A B C with
        | zero =>
          simpa only [R,pow_zero,mul_one,D] using ih A B C (by omega)
        | succ r hr =>
          have hstep : R (r+1) A B C = R r (rdNext A i) B C +
              R r A (rdNext B i) C + R r A B (rdNext C i) := by
            simp only [R, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
            rw [rdProd, rdProd, rdProd, pow_succ]
            ring
          rw [hstep, hr (rdNext A i) B C (by rw [rdSize]; omega),
            hr A (rdNext B i) C (by rw [rdSize]; omega), hr A B (rdNext C i) (by rw [rdSize]; omega)]
          simp
      have he : D (insert i s) I J K = D s I J K - R (q-1) I J K := by
        simp only [D,R,G,← sum_sub_distrib]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
        rw [prod_insert hi]
        ring
      rw [card_insert_of_notMem hi, Nat.add_mul, one_mul] at hb
      rw [he, ih I J K (by omega), hr (q-1) I J K (by omega), sub_zero]

  have start := aux univ 0 0 0 (by simp)
  refine Eq.trans ?_ start
  unfold D
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [Pi.zero_apply,pow_zero,prod_const_one,mul_one]
  by_cases h : x a + y b + z c = 0
  · have hg : G univ a b c = 1 := by
      apply prod_eq_one
      intro i _
      have hz : x a i + y b i + z c i = 0 := congrFun h i
      have hq' : 1 < q := by rw [← hq]; exact Fintype.one_lt_card
      rw [hz,zero_pow (by omega : q-1 ≠ 0),sub_zero]
    rw [ite_eq_left h,hg,mul_one]
  · have hg : G univ a b c = 0 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ i)
      have hn : x a i + y b i + z c i ≠ 0 := hi
      rw [← hq,FiniteField.pow_card_sub_one_eq_one _ hn,sub_self]
    rw [ite_eq_right h,hg,mul_zero]

theorem rtBound {F ι : Type} [Field F] [Fintype F] [Fintype ι] {m : ℕ}
    (x y z : ι → Fin m → F)
    (hd : ∀ a b c, x a + y b + z c = 0 ↔ a = b ∧ b = c) :
    Fintype.card ι ≤ 3 * (rtLow (Fintype.card F) m).card := by
  by_contra! h
  obtain ⟨u,v,w,hu,hv,hw,hne⟩ := rtRank x y z h
  have e := rtDelta rfl x y z hu hv hw
  apply hne
  refine Eq.trans ?_ e
  symm
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp [hd]
  · intro b _ hb
    simp [hd,Ne.symm hb]

theorem rtPoly {F : Type} [Field F] [Fintype F] (c₁ c₂ c₃ : Polynomial F)
    (hs : c₁ + c₂ + c₃ = 0) {n : ℕ} (hn : 1 ≤ n) (A : Finset (Polynomial F))
    (ha : ∀ f ∈ A, f = 0 ∨ f.natDegree < n)
    (ht : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, c₁*a+c₂*b+c₃*c=0 → a=b ∧ b=c) :
    A.card ≤ 3 * (rtLow (Fintype.card F) (n + (c₁.natDegree+c₂.natDegree+c₃.natDegree))).card := by
  let d := c₁.natDegree+c₂.natDegree+c₃.natDegree
  let x (r : Polynomial F) (a : ↥A) (i : Fin (n+d)) := (r*a.val).coeff i.val
  have hl (a : ↥A) : a.val.natDegree < n := by
    rcases ha a a.property with h|h
    · simpa [h] using (show 0 < n from hn)
    exact h
  rw [← Fintype.card_coe]
  apply rtBound (x c₁) (x c₂) (x c₃)
  intro a b c
  constructor
  · intro e
    have eq : c₁*a.val+c₂*b.val+c₃*c.val=0 := by
      ext i
      rw [Polynomial.coeff_zero]
      by_cases h : i < n+d
      · simpa [x,Polynomial.coeff_add] using congrFun e ⟨i,h⟩
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have u := Polynomial.natDegree_mul_le (p := c₁) (q := a.val)
      have v := Polynomial.natDegree_mul_le (p := c₂) (q := b.val)
      have w := Polynomial.natDegree_mul_le (p := c₃) (q := c.val)
      have := hl a
      have := hl b
      have := hl c
      have := Polynomial.natDegree_add_le (c₁*a.val) (c₂*b.val)
      have := Polynomial.natDegree_add_le (c₁*a.val+c₂*b.val) (c₃*c.val)
      dsimp [d] at h
      omega
    obtain ⟨h1,h2⟩ := ht a a.property b b.property c c.property eq
    exact ⟨Subtype.ext h1,Subtype.ext h2⟩
  · rintro ⟨rfl,rfl⟩
    funext i
    simp [x,← Polynomial.coeff_add,← add_mul,hs]

theorem rtPower {F : Type} [Field F] [Fintype F] (c₁ c₂ c₃ : Polynomial F)
    (hs : c₁ + c₂ + c₃ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ A : Finset (Polynomial F),
      (∀ f ∈ A, f = 0 ∨ f.natDegree < n) →
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, c₁*a+c₂*b+c₃*c=0 → a=b ∧ b=c) →
      (A.card:ℝ) * n ≤ C * (Fintype.card F:ℝ)^n := by
  let d := c₁.natDegree+c₂.natDegree+c₃.natDegree
  obtain ⟨C,hC,h⟩ := rtSmall (Fintype.card F) (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
  refine ⟨C * (Fintype.card F:ℝ)^d,by positivity,?_⟩
  intro n hn A ha ht
  have hm := rtPoly c₁ c₂ c₃ hs hn A ha ht
  calc
    _ ≤ 3 * ((rtLow (Fintype.card F) (n+d)).card:ℝ) * ((n+d:ℕ):ℝ) :=
      mul_le_mul (by exact_mod_cast hm) (by exact_mod_cast Nat.le_add_right n d) (by positivity) (by positivity)
    _ ≤ _ := (h (n+d) (by omega)).trans (by rw [pow_add]; exact le_of_eq (by ring))

theorem prove_claim_20 : claim_20 := by
  intro F _ _ c₁ c₂ c₃ _ _ _ hs
  obtain ⟨C,hC,h⟩ := rtPower c₁ c₂ c₃ hs
  refine ⟨C,3,hC,by decide,?_⟩
  intro n hn A ha ht
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (n:ℝ) := (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith))
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0:ℝ) < n)]
  exact (h n (by omega) A ha ht).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hC.le (one_le_pow₀ hlog)) (by positivity))

theorem rrSpace {F : Type} [Field F] [Fintype F] (p : Polynomial F) (hp : Irreducible p)
    {n : ℕ} (hd : p.natDegree = n) [Fintype (Polynomial F ⧸ Ideal.span {p})] :
    Fintype.card (Polynomial F ⧸ Ideal.span {p}) = Fintype.card F ^ n ∧
      ∀ m : ℕ, m ≤ n → ∃ B : Finset (Polynomial F), B.card = Fintype.card F ^ m ∧
        (∀ b ∈ B, b = 0 ∨ b.natDegree < m) ∧
        Set.InjOn (Ideal.Quotient.mk (Ideal.span {p})) ↑B := by
  constructor
  · rw [Module.card_eq_pow_finrank (K := F), finrank_quotient_span_eq_natDegree, hd]
  intro m hm
  let e := (Polynomial.degreeLTEquiv F m).toEquiv
  let g : (Fin m → F) → Polynomial F := fun v => (e.symm v).val
  have hg : Function.Injective g := fun _ _ h => e.symm.injective (Subtype.ext h)
  have hlt (b) (hb : b ∈ univ.image g) : b.degree < ↑m := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    exact Polynomial.mem_degreeLT.mp (e.symm v).property
  refine ⟨univ.image g,?_,?_,?_⟩
  · rw [card_image_of_injective _ hg,card_univ,Fintype.card_fun,Fintype.card_fin]
  · intro b hb
    exact or_iff_not_imp_left.mpr fun h =>
      (Polynomial.natDegree_lt_iff_degree_lt h).mpr (hlt b hb)
  · intro b hb c hc he
    by_contra h
    have hdv : p ∣ b - c := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    have hlow := Polynomial.degree_le_of_dvd hdv (sub_ne_zero.mpr h)
    rw [Polynomial.degree_eq_natDegree hp.ne_zero,hd] at hlow
    have hu := (Polynomial.degree_sub_le b c).trans_lt (max_lt (hlt b hb) (hlt c hc))
    exact hu.not_ge ((show (m : WithBot ℕ) ≤ ↑n by exact_mod_cast hm).trans hlow)

noncomputable def rqaT {α K : Type} [Field K]
    (f : α → K) (B : Finset α) (S : Finset K) (p : K × K) : Finset α :=
  B.filter fun b => p.1 + p.2 * f b ∈ S

theorem rqaTotal {α K : Type} [Field K] [Fintype K]
    (f : α → K) (B : Finset α) (S : Finset K) :
    ∑ p, ((rqaT f B S p).card:ℝ) = (B.card:ℝ) * (Fintype.card K * (S.card:ℝ)) := by
  have count (u : K) : (∑ x, if x + u ∈ S then 1 else 0 : ℕ) = S.card := by
    refine (Equiv.sum_comp (Equiv.addRight u) (fun x => if x ∈ S then 1 else 0)).trans ?_
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rw [← Nat.cast_sum]
  simp only [rqaT,card_filter]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type_right,count,sum_const,nsmul_eq_mul,Nat.cast_id,
    card_univ,Nat.cast_mul]

theorem rqaMany {α K : Type} [Field K] [Fintype K]
    (f : α → K) (B : Finset α) (S : Finset K) (P : K × K → Prop) [DecidablePred P] (hne : B.Nonempty)
    (h : ∀ p, ¬ P p → 2 * ((rqaT f B S p).card:ℝ) * Fintype.card K ≤ S.card * (B.card:ℝ)) :
    (S.card:ℝ) * Fintype.card K / 2 ≤ ((univ.filter P).card:ℝ) := by
  have hp (p : K × K) :
      2 * ((rqaT f B S p).card:ℝ) * Fintype.card K ≤ S.card * (B.card:ℝ) +
        if P p then 2 * (B.card:ℝ) * Fintype.card K else 0 := by
    split_ifs with he
    · apply le_add_of_nonneg_of_le (by positivity)
      gcongr
      unfold rqaT
      exact filter_subset (fun b => p.1 + p.2 * f b ∈ S) B
    · rw [add_zero]
      exact h p he
  have sum := sum_le_sum (s := univ) fun p _ => hp p
  rw [← sum_mul,← mul_sum,rqaTotal,sum_add_distrib,← sum_filter] at sum
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul] at sum
  have hpos : 0 < (B.card:ℝ) * Fintype.card K :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr hne)) (Nat.cast_pos.mpr Fintype.card_pos)
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  linarith only [sum]

theorem rqaUnique {K : Type} [Field K] {x y : K × K} {a b : K}
    (h : a ≠ b) (ha : x.1 + x.2*a = y.1 + y.2*a) (hb : x.1 + x.2*b = y.1 + y.2*b) :
    x = y := by
  have he : x.2 = y.2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    linear_combination ha - hb
  rw [he] at ha
  exact Prod.ext (add_right_cancel ha) he

noncomputable def rqaU {K : Type} [Field K] (e f g : K) (S : Finset K) :=
  (S ×ˢ S ×ˢ S).filter fun v => e*v.1 + f*v.2.1 + g*v.2.2 = 0

theorem rqaCount {K : Type} [Field K] (e f g : K) (S : Finset K) :
    ((rqaU e f g S).card:ℝ) = upsilonCount e f g S := by
  simp only [rqaU,card_filter,sum_product,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,upsilonCount]

theorem rrAff {F K : Type} [Field F] [Field K] [Fintype K] (π : Polynomial F →+* K)
    (c₁ c₂ c₃ : Polynomial F) (hs : c₁ + c₂ + c₃ = 0)
    (B : Finset (Polynomial F)) (hb : Set.InjOn π ↑B) (S : Finset K)
    (h : ∀ T ⊆ B, (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, c₁*a+c₂*b+c₃*c=0 → a=b ∧ b=c) →
      2 * (T.card:ℝ) * Fintype.card K ≤ S.card * (B.card:ℝ)) (hne : B.Nonempty) :
    (S.card:ℝ) * Fintype.card K / 2 ≤
      upsilonCount (π c₁) (π c₂) (π c₃) S * (B.card:ℝ)^3 := by
  let T := rqaT π B S
  let P (p : K × K) := ∃ a ∈ T p, ∃ b ∈ T p, ∃ c ∈ T p,
    c₁*a+c₂*b+c₃*c = 0 ∧ ¬(a=b ∧ b=c)
  let G := univ.filter P
  have lower : (S.card:ℝ) * Fintype.card K / 2 ≤ (G.card:ℝ) := by
    refine rqaMany π B S P hne fun p hp => h (T p) (filter_subset _ _) ?_
    exact fun a ha b hb c hc he => Classical.byContradiction fun ne => hp ⟨a,ha,b,hb,c,hc,he,ne⟩
  have good : ∀ p ∈ G, ∃ a ∈ T p, ∃ b ∈ T p, ∃ c ∈ T p,
      c₁*a+c₂*b+c₃*c = 0 ∧ ¬(a=b ∧ b=c) := fun _ hp => (mem_filter.mp hp).2
  choose! a ha b hb' c hc he hdiff using good
  let g (p : K × K) (t : Polynomial F) := p.1 + p.2 * π t
  let j (p : K × K) := ((g p (a p),g p (b p),g p (c p)),a p,b p,c p)
  have mem (p : K × K) (t : Polynomial F) : t ∈ T p ↔ t ∈ B ∧ g p t ∈ S := mem_filter
  have bound : G.card ≤ ((rqaU (π c₁) (π c₂) (π c₃) S) ×ˢ B ×ˢ B ×ˢ B).card := by
    refine card_le_card_of_injOn j ?_ ?_
    · intro p hp
      obtain ⟨ha₁,ha₂⟩ := (mem p _).mp (ha p hp)
      obtain ⟨hb₁,hb₂⟩ := (mem p _).mp (hb' p hp)
      obtain ⟨hc₁,hc₂⟩ := (mem p _).mp (hc p hp)
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha₂,mem_product.mpr ⟨hb₂,hc₂⟩⟩,?_⟩,
        mem_product.mpr ⟨ha₁,mem_product.mpr ⟨hb₁,hc₁⟩⟩⟩
      have h1 := congrArg π hs
      have h2 := congrArg π (he p hp)
      simp only [map_add,map_mul,map_zero] at h1 h2
      dsimp only [j,g]
      linear_combination p.1 * h1 + p.2 * h2
    · intro p hp r _ eq
      simp only [j,Prod.mk.injEq] at eq
      obtain ⟨⟨hae,hbe,hce⟩,ea,eb,ec⟩ := eq
      rw [← ea] at hae
      rw [← eb] at hbe
      rw [← ec] at hce
      have h1 := (mem p _).mp (ha p hp)
      have h2 := (mem p _).mp (hb' p hp)
      have h3 := (mem p _).mp (hc p hp)
      by_cases hab : a p = b p
      · exact rqaUnique (fun e => hdiff p hp ⟨hab,hb h2.1 h3.1 e⟩) hbe hce
      · exact rqaUnique (fun e => hab (hb h1.1 h2.1 e)) hae hbe
  apply lower.trans
  have real := Nat.cast_le (α := ℝ) |>.mpr bound
  simp only [card_product,Nat.cast_mul,rqaCount] at real
  convert real using 1
  ring

theorem rqcCeil {x α : ℝ} (hx : 0 < x) (ha : 0 < α) (ha1 : α ≤ 1) :
    1 ≤ ⌈x/α⌉₊ ∧ x ≤ α*⌈x/α⌉₊ ∧ α*⌈x/α⌉₊ ≤ x+1 := by
  have hm : 0 < ⌈x/α⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hl := (div_le_iff₀ ha).mp (Nat.le_ceil (x/α))
  have hu := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ x/α)).le ha.le
  rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at hu
  exact ⟨hm, by rwa [mul_comm], by linarith only [hu, ha1]⟩

theorem rrChoose (C q : ℝ) (hc : 0 < C) (hq : 2 ≤ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (a : ℝ), 1 ≤ n → 1 ≤ a → a ≤ q^n →
      let α := a / q^n
      let L := q ^ (-K * (calL α)^2 * α⁻¹) * (q^n)^2
      L ≤ a ∨ ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ 2*C ≤ α*m ∧ L * (q^m)^3 ≤ a*q^n / 2 := by
  let K := 6*C+6
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro n a _ ha haq α L
  have hq1 : 1 ≤ q := by linarith only [hq]
  have hq0 : 0 < q := by linarith only [hq]
  have ha0 : 0 < a := by linarith only [ha]
  have hα : 0 < α := by unfold α; positivity
  have hα1 : α ≤ 1 := (div_le_one (by positivity : 0 < q^n)).mpr haq
  let m := ⌈2*C/α⌉₊
  let l := ⌈2/α⌉₊
  obtain ⟨hm, hml, hmu⟩ := rqcCeil (show 0 < 2*C by positivity) hα hα1
  have hlu := (rqcCeil (show (0:ℝ) < 2 by norm_num) hα hα1).2.2
  have hl2 : (l:ℝ) ≤ (2:ℝ)^l := by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
  have h2 : 2/α ≤ q^l :=
    (Nat.le_ceil (2/α)).trans (hl2.trans (pow_le_pow_left₀ (by norm_num) hq l))
  have hcal : 1 ≤ calL α := by
    unfold calL
    have hlog := Real.log_nonneg ((one_le_div hα).mpr hα1)
    linarith only [hlog, Int.le_ceil (Real.log (1 / α))]
  let M := K * (calL α)^2 * α⁻¹
  have hexp : ((m * 3 + l : ℕ) : ℝ) ≤ M := by
    unfold M
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hα).mpr
    refine le_trans ?_ (le_mul_of_one_le_right hK.le (one_le_pow₀ hcal))
    push_cast
    unfold K m l
    linarith only [hmu, hlu]
  have hb : (q^m)^3 * (2/α) ≤ q^M := calc
    _ ≤ (q^m)^3 * q^l := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = q^(m*3+l) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hq1 hexp
  have hd : q ^ (-K * (calL α)^2 * α⁻¹) * (q^m)^3 ≤ α / 2 := by
    rw [neg_mul, neg_mul, Real.rpow_neg hq0.le]
    apply (inv_mul_le_iff₀ (by positivity : 0 < q^M)).mpr
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    apply (div_le_iff₀ hα).mp
    rw [mul_div_assoc]
    exact hb
  have hL : L * (q^m)^3 ≤ a*q^n / 2 := calc
    _ = q ^ (-K * (calL α)^2 * α⁻¹) * (q^m)^3 * (q^n)^2 := by unfold L; rw [mul_right_comm]
    _ ≤ α/2*(q^n)^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = a*q^n/2 := by
      unfold α
      have hqn : q^n ≠ 0 := by positivity
      field_simp
  by_cases hmn : m ≤ n
  · exact Or.inr ⟨m, hm, hmn, hml, hL⟩
  left
  apply le_of_mul_le_mul_right _ (by positivity : 0 < q^n)
  have hp : q^n ≤ (q^m)^3 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hq1 (by omega : n ≤ m*3)
  exact (mul_le_mul_of_nonneg_left hp (by unfold L; positivity : 0 ≤ L)).trans
    (hL.trans (div_le_self (by positivity) (by norm_num)))

theorem rrtDiag {K : Type} [CommRing K] (r s t : K) (h : r+s+t=0) (S : Finset K) :
    (S.card:ℝ) ≤ upsilonCount r s t S := by
  calc
    _ = ∑ _i ∈ S, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      refine le_trans ?_ (single_le_sum (f := fun y => ∑ z ∈ S,
        if r*x+s*y+t*z=0 then (1:ℝ) else 0) ?_ hx)
      · refine le_trans ?_ (single_le_sum (f := fun z =>
          if r*x+s*x+t*z=0 then (1:ℝ) else 0) ?_ hx)
        · simp [← add_mul,h]
        · intro i _
          split <;> norm_num
      · intro i _
        apply sum_nonneg
        intro j _
        split <;> norm_num

-- [REPAIR] L116, L488–489: nonempty S is the implicit positive-density domain of calL and the reciprocal. For the empty set the limiting lower bound is zero.
theorem prove_claim_19 : claim_19 := by
  intro q _ _ F _ _ hq c₁ c₂ c₃ _ _ _ hs
  subst q
  have hq' : (2:ℝ) ≤ Fintype.card F := by
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
  obtain ⟨C,hc,h⟩ := rtPower c₁ c₂ c₃ hs
  obtain ⟨K,hk,hh⟩ := rrChoose C _ hc hq'
  refine ⟨K,1,hk,?_⟩
  intro n hn _ p hp hd
  let I : Ideal (Polynomial F) := Ideal.span {p}
  let _ : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  let _ : Field (Polynomial F ⧸ I) := Ideal.Quotient.field I
  let π := Ideal.Quotient.mk I
  dsimp only
  intro inst S hS
  obtain ⟨hcard,hspace⟩ := rrSpace p hp hd (n := n)
  have ce : (Fintype.card (Polynomial F ⧸ I):ℝ) = (Fintype.card F:ℝ)^n := by exact_mod_cast hcard
  have h₁ : 1 ≤ (S.card:ℝ) := by exact_mod_cast (show 1 ≤ S.card from card_pos.mpr hS)
  have h₂ : (S.card:ℝ) ≤ (Fintype.card F:ℝ)^n := by rw [← ce]; exact_mod_cast card_le_univ S
  rcases hh n S.card hn h₁ h₂ with he | ⟨m,hm,hmn,hmc,hle⟩
  · exact he.trans (rrtDiag (π c₁) (π c₂) (π c₃) (by rw [← map_add,← map_add,hs,map_zero]) S)
  obtain ⟨B,hB,hb,hinj⟩ := hspace m hmn
  have hne : B.Nonempty := card_pos.mp (hB.symm ▸ (by positivity : 0 < Fintype.card F ^ m))
  have bound := rrAff π c₁ c₂ c₃ hs B hinj S (by
    intro T hT hfree
    have ht := h m hm T (fun a ha => hb _ (hT ha)) hfree
    rw [ce,hB,Nat.cast_pow]
    have pm : 0 < (m:ℝ) := by exact_mod_cast hm
    have pq : 0 < (Fintype.card F:ℝ)^n := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ pq] at hmc
    apply le_of_mul_le_mul_right _ pm
    calc
      _ = 2 * ((T.card:ℝ) * m) * (Fintype.card F:ℝ)^n := by ring
      _ ≤ 2 * (C * (Fintype.card F:ℝ)^m) * (Fintype.card F:ℝ)^n := by gcongr
      _ = (2*C*(Fintype.card F:ℝ)^n)*(Fintype.card F:ℝ)^m := by ring
      _ ≤ (S.card * (m:ℝ))*(Fintype.card F:ℝ)^m := by gcongr
      _ = _ := by ring) hne
  rw [ce,hB,Nat.cast_pow] at bound
  exact le_of_mul_le_mul_right (hle.trans bound) (by positivity)

end Sub.S11010
