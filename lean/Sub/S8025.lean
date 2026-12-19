import Mathlib
import Audit.A6003

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8025

open Audit.A6003

variable {p m k : ℕ}

theorem powerZero [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Finite V]
    [Module (ZMod p) V] (T : Module.End (ZMod p) V) (h : T^(p^k) = 1)
    (hc : Nat.card V ≤ p^m) : (T-1)^m = 0 := by
  nontriviality V
  let _ : CharP (Module.End (ZMod p) V) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (Module.End (ZMod p) V)).injective p
  have hzero : (T-1)^(p^k) = 0 := by
    rw [sub_pow_char_pow_of_commute p k (Commute.one_right T),h,one_pow,sub_self]
  have hdim : Module.finrank (ZMod p) V ≤ m := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_eq_fintype_card,
      ZMod.card,Nat.pow_le_pow_iff_right hp.out.one_lt] at hc
    exact hc
  apply LinearMap.ker_eq_top.mp
  rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le hdim]
  apply top_unique
  have he := Module.End.ker_pow_le_ker_pow_finrank (T-1) (p^k)
  rwa [hzero,LinearMap.ker_zero] at he

theorem intertwinePow {G V : Type} [AddCommGroup G] [AddCommGroup V]
    [hp : Fact p.Prime] [Module (ZMod p) V]
    (M : G →+ G) (T : Module.End (ZMod p) V) (q : G →+ V)
    (h : ∀ x, q (M x) = T (q x)) (n : ℕ) (x : G) :
    q (endoPowB M n x) = (T^n) (q x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [endoPowB,AddMonoidHom.comp_apply,h,ih,pow_succ']
    rfl

theorem projectedPower {G V : Type} [AddCommGroup G] [AddCommGroup V] [Finite V]
    [hp : Fact p.Prime] [Module (ZMod p) V]
    (M : G →+ G) (T : Module.End (ZMod p) V) (q : G →+ V) (hq : Function.Surjective q)
    (ht : ∀ x, q (M x) = T (q x)) (h : endoPowB M (p^k) = AddMonoidHom.id G)
    (hc : Nat.card V ≤ p^m) (x : G) : q (endoPowB (M-AddMonoidHom.id G) m x) = 0 := by
  have hT : T^(p^k) = 1 := by
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := hq z
    rw [← intertwinePow M T q ht,h]
    rfl
  have hsub (y : G) : q ((M - AddMonoidHom.id G) y) = (T-1) (q y) := by
    rw [AddMonoidHom.sub_apply,map_sub,ht]
    rfl
  rw [intertwinePow _ _ q hsub,powerZero T hT hc]
  rfl

-- Work modulo p on an arbitrary finite abelian group, measuring its
-- rank by the size of its subgroup killed by p.
theorem imageInMultiples {G : Type} [AddCommGroup G] [Finite G] [hp : Fact p.Prime]
    (M : G →+ G) (h : endoPowB M (p^k) = AddMonoidHom.id G)
    (hc : Nat.card (p • AddMonoidHom.id G).ker ≤ p^m) (x : G) :
    ∃ y : G, p • y = endoPowB (M - AddMonoidHom.id G) m x := by
  let S := p • AddMonoidHom.id G
  let H := S.range
  let q := QuotientAddGroup.mk' H
  have hs (y : G) : p • y ∈ H := ⟨y,rfl⟩
  let _ : Module (ZMod p) (G ⧸ H) := QuotientAddGroup.zmodModule (H:=H) (n:=p) hs
  have hm : H ≤ AddSubgroup.comap M H := by
    rintro z ⟨y,rfl⟩
    change M (p • y) ∈ H
    rw [map_nsmul]
    exact hs _
  let T : Module.End (ZMod p) (G ⧸ H) := (QuotientAddGroup.map H H M hm).toZModLinearMap p
  have hV : Nat.card (G ⧸ H) ≤ p^m := by
    have hcard : Nat.card (G ⧸ H) = Nat.card S.ker := by
      apply Nat.mul_right_cancel (show 0 < Nat.card H from Nat.card_pos)
      rw [← H.card_eq_card_quotient_mul_card_addSubgroup]
      exact (AddSubgroup.card_ker_mul_card_range S).symm
    exact hcard.trans_le hc
  change (endoPowB (M - AddMonoidHom.id G) m x) ∈ H
  apply (QuotientAddGroup.eq_zero_iff _).mp
  apply projectedPower M T q _ _ h hV
  · exact QuotientAddGroup.mk'_surjective H
  · intro y
    rfl

-- For any subgroup H of the given product, H[p] has at most p^m
-- elements. Encode a coordinate z killed by p as p * z.val / modulus.
theorem torsionCard [hp : Fact p.Prime] (α : Fin m → ℕ)
    (H : AddSubgroup (∀ i : Fin m, ZMod (p^α i))) :
    Nat.card (p • AddMonoidHom.id H).ker ≤ p^m := by
  let K := (p • AddMonoidHom.id H).ker
  have hz (x : K) (i : Fin m) : p • x.val.val i = 0 := by
    have hx : p • x.val = (0:H) := x.property
    have h' := congrArg (fun y : H => y.val i) hx
    exact h'
  have hd (x : K) (i : Fin m) : p^α i ∣ p * (x.val.val i).val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul]
    exact hz x i
  let code (x : K) (i : Fin m) : Fin p :=
    ⟨p * (x.val.val i).val / p^α i,
      (Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _)).mpr
        (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hp.out.pos)⟩
  have hin : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have h := congrArg Fin.val (congrFun he i)
    change p*(x.val.val i).val / p^α i = p*(y.val.val i).val / p^α i at h
    have hm := congrArg (fun j => p^α i * j) h
    rw [Nat.mul_div_cancel' (hd x i),Nat.mul_div_cancel' (hd y i)] at hm
    exact ZMod.val_injective _ (Nat.mul_left_cancel hp.out.pos hm)
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective code hin

theorem transferPow {G V : Type} [AddCommGroup G] [AddCommGroup V]
    (M : V →+ V) (T : G →+ G) (q : G →+ V)
    (h : ∀ x, q (T x) = M (q x)) (n : ℕ) (x : G) :
    q (endoPowB T n x) = endoPowB M n (q x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [endoPowB,endoPowB,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,h,ih]

-- Applying the quotient argument to every subgroup killed by t ensures
-- that division by p preserves the order bound needed for each generator.
theorem divisibleWithOrder [hp : Fact p.Prime] (α : Fin m → ℕ)
    (M : (∀ i : Fin m, ZMod (p^α i)) →+ (∀ i : Fin m, ZMod (p^α i)))
    (h : endoPowB M (p^k) = AddMonoidHom.id _) (t : ℕ)
    (x : ∀ i : Fin m, ZMod (p^α i)) (hx : t • x = 0) :
    ∃ y, t • y = 0 ∧ p • y = endoPowB (M - AddMonoidHom.id _) m x := by
  let G := ∀ i : Fin m, ZMod (p^α i)
  let H : AddSubgroup G := (t • AddMonoidHom.id G).ker
  have hm (z : H) : (M.comp H.subtype) z ∈ H := by
    change t • M z.val = 0
    rw [← map_nsmul,show t • z.val = 0 from z.property,map_zero]
  let T := (M.comp H.subtype).codRestrict H hm
  have ht (z : H) : H.subtype (T z) = M (H.subtype z) := rfl
  have hT : endoPowB T (p^k) = AddMonoidHom.id H := by
    apply AddMonoidHom.ext
    intro z
    apply Subtype.ext
    change H.subtype (endoPowB T (p^k) z) = H.subtype z
    rw [transferPow M T H.subtype ht,h]
    rfl
  obtain ⟨w,hw⟩ := imageInMultiples T hT (torsionCard α H) (⟨x,hx⟩:H)
  refine ⟨w.val,w.property,?_⟩
  have he := congrArg H.subtype hw
  rw [map_nsmul,transferPow (M - AddMonoidHom.id _) _ H.subtype (by intro z; rfl)] at he
  exact he

theorem liftCyclic {G : Type} [AddCommGroup G] (t : ℕ) (y : G) (hy : t • y = 0) :
    ∃ f : ZMod t →+ G, f 1 = y := by
  let u : {f : ℤ →+ G // f t = 0} :=
    ⟨zmultiplesHom G y,by rw [zmultiplesHom_apply,natCast_zsmul,hy]⟩
  refine ⟨ZMod.lift t u,?_⟩
  simpa [u,zmultiplesHom_apply] using ZMod.lift_coe t u 1

theorem prove_claim_5 : Audit.A6003.claim_5 := by
  intro q hq r α _ _ M hM
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,hk,_⟩ := hM
  let G := ∀ i : Fin r, ZMod (q^α i)
  let e (i : Fin r) : G := Pi.single i 1
  let D : G →+ G := endoPowB (M.toAddMonoidHom - AddMonoidHom.id _) r
  have he (i : Fin r) : q^α i • e i = 0 := by
    unfold e
    rw [← Pi.single_smul,ZModModule.char_nsmul_eq_zero,Pi.single_zero]
  have hdiv (i : Fin r) : ∃ y : G, q^α i • y = 0 ∧ q • y = D (e i) :=
    divisibleWithOrder α M.toAddMonoidHom hk _ _ (he i)
  choose y hy hy' using hdiv
  choose L hL using fun i => liftCyclic _ (y i) (hy i)
  let N : G →+ G := AddMonoidHom.mk' (fun x : G => ∑ i, L i (x i))
    (by
      intro a b
      change (∑ i, L i (a i + b i)) = (∑ i, L i (a i)) + (∑ i, L i (b i))
      simp only [map_add,Finset.sum_add_distrib])
  have hN (i : Fin r) : N (e i) = y i := by
    change (∑ j, L j (e i j)) = _
    rw [Finset.sum_eq_single i]
    · unfold e; rw [Pi.single_eq_same,hL]
    · intro j _ hj
      unfold e; rw [Pi.single_eq_of_ne hj,map_zero]
    · simp
  have basisExp (x : G) : x = ∑ i, (x i).val • e i := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · unfold e; rw [Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]
    · intro j _ hj
      unfold e; rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hj),smul_zero]
    · simp
  refine ⟨N,?_⟩
  apply AddMonoidHom.ext
  intro x
  change D x = (q • N) x
  rw [basisExp x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul,map_nsmul,AddMonoidHom.nsmul_apply,hN,hy']

variable {B : Type} [AddCommGroup B]

def orderDrop (p m : ℕ) (D : Module.End ℤ B) : Prop :=
  ∀ q : ℕ, ∀ x, (q*p) • x = 0 → q • ((D^m) x) = 0

theorem afterKill (D : Module.End ℤ B) {q r s : ℕ} {x : B} (hrs : r ≤ s)
    (h : q • ((D^r) x) = 0) : q • ((D^s) x) = 0 := by
  rw [← Nat.sub_add_cancel hrs,pow_add,mul_apply_eq_comp,← map_nsmul,h,map_zero]

theorem eventualZero {D : Module.End ℤ B} (hd : orderDrop p m D)
    {x : B} (h : p^k • x = 0) : ∃ t : ℕ, (D^t) x = 0 := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero,one_smul] at h
    exact ⟨0,by rw [pow_zero,one_apply_eq_self,h]⟩
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨t,ht⟩ := ih (hd _ _ h)
    exact ⟨t+m,by rw [pow_add,mul_apply_eq_comp,ht]⟩

-- If q annihilates D^(t+1)(p*x), all the non-leading terms
-- of D^t applied to the p-th power formula vanish after scaling by q.
theorem powerLayer (hp : p.Prime) (hm : m+2 ≤ p) (T : Module.End ℤ B)
    (hd : orderDrop p m (T-1)) (q t : ℕ) (x : B)
    (hx : (q*p) • (((T-1)^(t+1)) x) = 0) :
    q • (((T-1)^t) (∑ i ∈ Finset.range p, (T^i) x)) = (q*p) • (((T-1)^t) x) := by
  let D := T-1
  have hbin : q • ((D^t) (∑ i ∈ Finset.Ico 2 p, p.choose i • ((D^(i-1)) x))) = 0 := by
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
    obtain ⟨j,hj⟩ := hp.dvd_choose_self (by omega : i ≠ 0) h₂
    rw [map_nsmul,← mul_apply_eq_comp,← pow_add,hj,smul_smul,
      show q*(p*j)=j*(q*p) by ring,← smul_smul,
      afterKill D (by omega : t+1 ≤ t+(i-1)) hx,smul_zero]
  have hlast : q • ((D^t) ((D^(p-1)) x)) = 0 := by
    have h₀ := hd q ((D^(t+1)) x) hx
    rw [← mul_apply_eq_comp,← pow_add] at h₀ ⊢
    exact afterKill D (by omega : m+(t+1) ≤ t+(p-1)) h₀
  rw [prove_claim_15 p hp B T x,map_add,map_add,smul_add,smul_add,hbin,hlast,
    add_zero,add_zero,map_nsmul,smul_smul]

theorem powerDetect (hp : p.Prime) (hm : m+2 ≤ p) (T : Module.End ℤ B)
    (hd : orderDrop p m (T-1)) (q : ℕ) (x : B) (hk : p^k • x = 0) :
    q • (∑ i ∈ Finset.range p, (T^i) x) = 0 ↔ (q*p) • x = 0 := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := eventualZero hd hk
    have peel (s : ℕ) (hs : (q*p) • (((T-1)^s) x) = 0) : (q*p) • x = 0 := by
      induction s with
      | zero => simpa only [pow_zero,one_apply_eq_self] using hs
      | succ s ih =>
        apply ih
        rw [← powerLayer hp hm T hd q s x hs,← map_nsmul,h,map_zero]
    exact peel t (by rw [ht,smul_zero])
  · intro h
    have h₁ : (q*p) • (((T-1)^(0+1:ℕ)) x) = 0 := by rw [← map_nsmul,h,map_zero]
    simpa only [pow_zero,one_apply_eq_self,h] using powerLayer hp hm T hd q 0 x h₁

variable {mul : B → B → B}

noncomputable abbrev circleGroup (h : isBraceMul mul) : Group B where
  one := 0
  mul := mul
  inv x := Classical.choose (h.2.2.2.1 x)
  one_mul := h.1
  mul_one := h.2.1
  mul_assoc := h.2.2.1
  inv_mul_cancel x := by
    let y := Classical.choose (h.2.2.2.1 x)
    have hy : mul x y = 0 := Classical.choose_spec (h.2.2.2.1 x)
    obtain ⟨z,hz⟩ := h.2.2.2.1 y
    have hx : x = z := by
      calc
        x = mul x 0 := (h.2.1 _).symm
        _ = mul x (mul y z) := by rw [hz]
        _ = mul (mul x y) z := (h.2.2.1 _ _ _).symm
        _ = z := by rw [hy,h.1]
    change mul y x = 0
    exact (congrArg (mul y) hx).trans hz

theorem circlePower (h : isBraceMul mul) (x : B) (t : ℕ) :
    let _ := circleGroup h
    mulPowB mul x t = x^t := by
  let _ := circleGroup h
  change mulPowB mul x t = x^t
  induction t with
  | zero => rw [pow_zero]; rfl
  | succ t ih => rw [mulPowB,pow_succ',ih]; rfl

theorem circleOrder [Finite B] (h : isBraceMul mul) (x : B) :
    let _ := circleGroup h
    mulOrderB mul x = orderOf x := by
  let _ := circleGroup h
  have he : mulPowB mul x (orderOf x) = 0 := (circlePower h _ _).trans (pow_orderOf_eq_one x)
  have hx : ∃ t, 0 < t ∧ mulPowB mul x t = 0 := ⟨orderOf x,orderOf_pos _,he⟩
  apply Nat.le_antisymm (mulOrderB_le mul x (orderOf_pos _) he)
  apply orderOf_le_of_pow_eq_one (mulOrderB_pos mul x hx)
  rw [← circlePower h x,mulOrderB,dite_eq_left hx]
  exact (@Nat.find_spec (fun t => 0 < t ∧ mulPowB mul x t = 0)
    (fun _ => Classical.propDecidable _) hx).2

def braceLambda (h : isBraceMul mul) (x : B) : Module.End ℤ B :=
  (AddMonoidHom.mk' (lamFunB mul x) (lam_add_aux h x)).toIntLinearMap

theorem lambdaPower (h : isBraceMul mul) (x y : B) (t : ℕ) :
    (braceLambda h x ^ t) y = lamFunB mul (mulPowB mul x t) y := by
  induction t with
  | zero => rw [pow_zero,one_apply_eq_self,mulPowB,lamFunB,h.1,sub_zero]
  | succ t ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,mulPowB,lam_mul_aux h]
    rfl

theorem circleExpansion (h : isBraceMul mul) (x : B) (t : ℕ) :
    mulPowB mul x t = ∑ i ∈ Finset.range t, (braceLambda h x ^ i) x := by
  induction t with
  | zero => simp [mulPowB]
  | succ t ih =>
    rw [Finset.sum_range_succ',mulPowB,ih]
    simp only [pow_succ',mul_apply_eq_comp,pow_zero,one_apply_eq_self,← map_sum]
    exact (sub_add_cancel _ x).symm

theorem totalOrder [hp : Fact p.Prime] (α : Fin m → ℕ)
    (e : B ≃+ (∀ i : Fin m, ZMod (p^α i))) : Nat.card B = p ^ ∑ i, α i := by
  rw [Nat.card_congr e.toEquiv,Nat.card_pi]
  simp only [Nat.card_eq_fintype_card,ZMod.card,Finset.prod_pow_eq_pow_sum]

theorem linearIterate (T : Module.End ℤ B) (t : ℕ) (x : B) :
    endoPowB T.toAddMonoidHom t x = (T^t) x := by
  induction t with
  | zero => rw [pow_zero]; rfl
  | succ t ih =>
    rw [endoPowB,AddMonoidHom.comp_apply,ih,pow_succ',mul_apply_eq_comp]
    rfl

theorem dropTransport [hp : Fact p.Prime] (α : Fin m → ℕ)
    (e : B ≃+ (∀ i : Fin m, ZMod (p^α i))) (T : Module.End ℤ B)
    (ht : ∀ x, (T^(p^k)) x = x) : orderDrop p m (T-1) := by
  let M := (e.toAddMonoidHom.comp T.toAddMonoidHom).comp e.symm.toAddMonoidHom
  have he (x : B) : e.toAddMonoidHom (T.toAddMonoidHom x) = M (e.toAddMonoidHom x) := by
    simp [M]
  have hM : endoPowB M (p^k) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change endoPowB M _ (e.toAddMonoidHom x) = e.toAddMonoidHom x
    rw [← transferPow _ _ e.toAddMonoidHom he,linearIterate,ht]
  have hs (x : B) : e.toAddMonoidHom ((T-1).toAddMonoidHom x) =
      (M-AddMonoidHom.id (∀ i : Fin m, ZMod (p^α i))) (e.toAddMonoidHom x) := by
    change e.toAddMonoidHom (T.toAddMonoidHom x - x) = _
    rw [map_sub,he,AddMonoidHom.sub_apply]
    rfl
  intro q x hx
  obtain ⟨y,hy,hy'⟩ := divisibleWithOrder α M hM (q*p) (e.toAddMonoidHom x)
    (by rw [← map_nsmul,hx,map_zero])
  rw [← transferPow _ _ e.toAddMonoidHom hs,linearIterate] at hy'
  apply e.injective
  change e.toAddMonoidHom _ = e.toAddMonoidHom 0
  rw [map_nsmul,map_zero,← hy',smul_smul,hy]

theorem equalOrders [Finite B] [hp : Fact p.Prime] (α : Fin m → ℕ)
    (e : B ≃+ (∀ i : Fin m, ZMod (p^α i))) (hm : m+2 ≤ p) (h : isBraceMul mul)
    (x : B) : mulOrderB mul x = addOrderOf x := by
  let _ := circleGroup h
  let r := ∑ i, α i
  have hs : Nat.card B = p^r := totalOrder α e
  have hd (z : B) : orderDrop p m (braceLambda h z - 1) := by
    apply dropTransport (k:=r) α e
    intro y
    rw [lambdaPower,← hs,circlePower h,pow_card_eq_one']
    change lamFunB mul 0 y = y
    rw [lamFunB,h.1,sub_zero]
  have he (j : ℕ) (z : B) : z^(p^j) = 1 ↔ p^j • z = 0 := by
    induction j generalizing z with
    | zero =>
      rw [pow_zero,pow_one,one_smul]
      rfl
    | succ j ih =>
      have hk : p^r • z = 0 := by rw [← hs]; exact card_nsmul_eq_zero'
      rw [pow_succ' p j,pow_mul,ih,← circlePower h,circleExpansion h,
        powerDetect hp.out hm _ (hd z) _ z hk,mul_comm p]
  rw [circleOrder h x]
  have hu := orderOf_dvd_natCard x
  have hv := addOrderOf_dvd_natCard x
  rw [hs,Nat.dvd_prime_pow hp.out] at hu hv
  obtain ⟨a,_,ha⟩ := hu
  obtain ⟨b,_,hb⟩ := hv
  apply Nat.dvd_antisymm
  · rw [hb,orderOf_dvd_iff_pow_eq_one,he,← addOrderOf_dvd_iff_nsmul_eq_zero,hb]
  · rw [ha,addOrderOf_dvd_iff_nsmul_eq_zero,← he,← orderOf_dvd_iff_pow_eq_one,ha]

-- An order-preserving bijection induces a bijection on homomorphisms
-- from each finite cyclic group and hence from each finite abelian group.
noncomputable def cyclicHom (G : Type) [AddCommGroup G] (d : ℕ) :
    {x : G // d • x = 0} ≃ (ZMod d →+ G) :=
  (Equiv.subtypeEquiv (zmultiplesHom G)
    (q:=fun f => f (d:ℤ) = 0) (fun x => by rw [zmultiplesHom_apply,natCast_zsmul])).trans
    (ZMod.lift d)

noncomputable def splitHom {ι : Type} [DecidableEq ι] {H : Type} [AddCommGroup H]
    (d : ι → ℕ) (e : H ≃+ DirectSum ι (fun i => ZMod (d i)))
    (G : Type) [AddCommGroup G] : (H →+ G) ≃ (∀ i, ZMod (d i) →+ G) where
  toFun f i := (f.comp e.symm.toAddMonoidHom).comp (DirectSum.of (fun i => ZMod (d i)) i)
  invFun w := (DirectSum.toAddMonoid w).comp e.toAddMonoidHom
  left_inv f := by
    let u := f.comp e.symm.toAddMonoidHom
    have he : DirectSum.toAddMonoid (fun i => u.comp (DirectSum.of (fun i => ZMod (d i)) i)) = u := by
      apply DirectSum.addHom_ext
      intro i x
      rw [DirectSum.toAddMonoid_of]
      rfl
    change (DirectSum.toAddMonoid (fun i => u.comp (DirectSum.of (fun i => ZMod (d i)) i))).comp
        e.toAddMonoidHom = f
    rw [he]
    ext x
    simp [u]
  right_inv w := by
    funext i
    apply AddMonoidHom.ext
    intro x
    simp [DirectSum.toAddMonoid_of]

theorem homCounts {U V : Type} [AddCommGroup U] [AddCommGroup V]
    (e : U ≃ V) (he : ∀ (d : ℕ) (x : U), d • x = 0 ↔ d • e x = 0)
    (H : Type) [AddCommGroup H] [Finite H] :
    Nat.card (H →+ U) = Nat.card (H →+ V) := by
  classical
  obtain ⟨ι,_,d,_,⟨E⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' H
  have h (i : ι) : (ZMod (d i) →+ U) ≃ (ZMod (d i) →+ V) :=
    (cyclicHom U _).symm.trans ((Equiv.subtypeEquiv e (he _)).trans (cyclicHom V _))
  exact Nat.card_congr ((splitHom d E U).trans ((Equiv.piCongrRight h).trans (splitHom d E V).symm))

noncomputable def byQuotient {H : Type} [AddCommGroup H] (K : AddSubgroup H)
    (G : Type) [AddCommGroup G] : ((H ⧸ K) →+ G) ≃ {f : H →+ G // K ≤ f.ker} where
  toFun f := ⟨f.comp (QuotientAddGroup.mk' K), by
    intro x hx
    change f (x : H ⧸ K) = 0
    rw [(QuotientAddGroup.eq_zero_iff _).mpr hx,map_zero]⟩
  invFun f := QuotientAddGroup.lift K f.val f.property
  left_inv f := by
    apply AddMonoidHom.ext
    intro z
    induction z using QuotientAddGroup.induction_on with
    | _ x => rfl
  right_inv f := Subtype.ext (QuotientAddGroup.lift_comp_mk' K f.val f.property)

-- Subtract the counts at strictly larger kernels in descending order.
theorem equalFibers {U V L : Type} [Finite U] [Finite V] [Finite L] [PartialOrder L]
    (f : U → L) (g : V → L)
    (h : ∀ K, Nat.card {x // K ≤ f x} = Nat.card {y // K ≤ g y}) (K : L) :
    Nat.card {x // f x = K} = Nat.card {y // g y = K} := by
  classical
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite L
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype] at h ⊢
  induction K using WellFoundedGT.induction with
  | ind K ih =>
    let S := Finset.univ.filter (fun j => K ≤ j)
    have hK : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
    have hs : (∑ j ∈ S, (Finset.univ.filter (fun x => f x = j)).card) =
        ∑ j ∈ S, (Finset.univ.filter (fun y => g y = j)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter _ _ f,
        Finset.sum_card_fiberwise_eq_card_filter _ _ g]
      simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using h K
    have hs' : (∑ j ∈ S.erase K, (Finset.univ.filter (fun x => f x = j)).card) =
        ∑ j ∈ S.erase K, (Finset.univ.filter (fun y => g y = j)).card := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      exact ih j (lt_of_le_of_ne (Finset.mem_filter.mp hj).2 hne.symm)
    rw [← Finset.add_sum_erase _ _ hK,← Finset.add_sum_erase _ (fun j =>
      (Finset.univ.filter (fun y => g y = j)).card) hK,hs'] at hs
    exact Nat.add_right_cancel hs

theorem sameTorsion {U V : Type} [AddCommGroup U] [AddCommGroup V] [Finite U] [Finite V]
    (e : U ≃ V) (he : ∀ (d : ℕ) (x : U), d • x = 0 ↔ d • e x = 0) :
    ∃ f : U →+ V, Function.Bijective f := by
  classical
  have hc (K : AddSubgroup U) :
      Nat.card {f : U →+ U // K ≤ f.ker} = Nat.card {g : U →+ V // K ≤ g.ker} := by
    rw [← Nat.card_congr (byQuotient K U),← Nat.card_congr (byQuotient K V)]
    exact homCounts e he _
  let _ : Finite (U →+ U) := Finite.of_injective (fun a : U →+ U => (a : U → U))
    DFunLike.coe_injective
  let _ : Finite (U →+ V) := Finite.of_injective (fun a : U →+ V => (a : U → V))
    DFunLike.coe_injective
  have hk := equalFibers (fun f : U →+ U => f.ker) (fun g : U →+ V => g.ker) hc ⊥
  have hi : Nonempty {f : U →+ U // f.ker = ⊥} :=
    ⟨AddMonoidHom.id U, (AddMonoidHom.id U).ker_eq_bot (fun _ _ h => h)⟩
  have ht : 0 < Nat.card {g : U →+ V // g.ker = ⊥} := by rw [← hk]; exact Nat.card_pos
  obtain ⟨⟨f,hf⟩⟩ := (Nat.card_pos_iff.mp ht).1
  have hin := f.ker_eq_bot_iff.mp hf
  refine ⟨f,hin,?_⟩
  intro y
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective (e.symm.injective.comp hin) (e.symm y)
  exact ⟨x,e.symm.injective hx⟩

theorem abelianCase [Finite B] (h : isBraceMul mul)
    (ho : ∀ x, mulOrderB mul x = addOrderOf x) (hc : ∀ a b, mul a b = mul b a) :
    ∃ f : B → B, Function.Bijective f ∧ ∀ a b, f (mul a b) = f a + f b := by
  let _ : CommGroup B := { circleGroup h with mul_comm := hc }
  let E : Additive B ≃ B := Additive.ofMul.symm
  have ht (d : ℕ) (x : Additive B) : d • x = 0 ↔ d • E x = 0 := by
    change (E x)^d = 1 ↔ d • E x = 0
    rw [← orderOf_dvd_iff_pow_eq_one,← addOrderOf_dvd_iff_nsmul_eq_zero,
      ← circleOrder h,ho]
  obtain ⟨f,hf⟩ := sameTorsion E ht
  refine ⟨f ∘ Additive.ofMul,hf.comp Additive.ofMul.bijective,?_⟩
  intro a b
  exact map_add f (Additive.ofMul a) (Additive.ofMul b)

theorem prove_claim_3 : Audit.A6003.claim_3 := by
  intro q hq r _ α _ _ G _ _ op h hG hr
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨e⟩ := hG
  have ho := equalOrders α e hr h
  exact ⟨ho,abelianCase h ho,fun _ _ _ => ho⟩

end Sub.S8025
