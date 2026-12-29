import Mathlib
import Audit.A8662

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10901

theorem primeD12 {ell N : ℕ} (hp : Nat.Prime ell) :
    ∃ q d : ℕ, Nat.Prime q ∧ N ≤ q ∧ q % 4 = 3 ∧ (d=1 ∨ d=2) ∧
      4 ∣ d*(q+1) ∧ ell ∣ d*(q+1)/4 + 1 := by
  by_cases special : ell = 5
  · subst ell
    obtain ⟨q,gt,p,h⟩ := Nat.forall_exists_prime_gt_and_modEq N
      (by decide : 20 ≠ 0) (by decide : Nat.Coprime 7 20)
    change q % 20 = 7 at h
    exact ⟨q,2,p,gt.le,by omega,Or.inr rfl,by omega,by omega⟩
  have hl : 5 ≤ 4*ell := by have := hp.two_le; omega
  have co : Nat.Coprime (4*ell-5) (4*ell) := by
    rw [Nat.coprime_self_sub_left hl,Nat.coprime_mul_iff_right]
    exact ⟨by decide, (Nat.coprime_primes hp (by decide)).mpr special |>.symm⟩
  obtain ⟨q,gt,p,h⟩ := Nat.forall_exists_prime_gt_and_modEq N (by omega) co
  have eq := h.add_right 5
  rw [Nat.sub_add_cancel hl] at eq
  have dv : 4*ell ∣ q+5 := Nat.modEq_zero_iff_dvd.mp
    (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  obtain ⟨k,hk⟩ := dv
  rw [mul_assoc] at hk
  exact ⟨q,1,p,gt.le,by omega,Or.inl rfl,by omega,k,by omega⟩

open Finset

-- Extend the fractional substitution at the pole b by the value 1.
theorem corrX12 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (odd : ringChar K ≠ 2) {a b : K} (ne : a ≠ b) :
    (∑ x : K, quadraticChar K (x-a) * quadraticChar K (x-b)) = -1 := by
  let e := (Equiv.subRight b).trans ((Equiv.inv K).trans
    ((Equiv.mulLeft₀ (b-a) (sub_ne_zero.mpr ne.symm)).trans (Equiv.addLeft (1:K))))
  have pt (x : K) : quadraticChar K (e x) =
      quadraticChar K (x-a) * quadraticChar K (x-b) + (if x=b then 1 else 0) := by
    change quadraticChar K (1+(b-a)*(x-b)⁻¹) = _
    by_cases t : x=b
    · simp [t]
    rw [ite_eq_right t,add_zero,←map_mul]
    have k := sub_ne_zero.mpr t
    have h : (1+(b-a)*(x-b)⁻¹)*(x-b)^2 = (x-a)*(x-b) := by
      field_simp
      ring
    rw [←h,map_mul,quadraticChar_sq_one' k,mul_one]
  have s := (Equiv.sum_comp e (quadraticChar K)).trans (quadraticChar_sum_zero odd)
  simp_rw [pt] at s
  rw [sum_add_distrib] at s
  simp only [sum_ite_eq',mem_univ,ite_true] at s
  linarith

noncomputable def entryX12 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (x a : K) : ℤ := quadraticChar K (x-a) - if x=a then 1 else 0

theorem pointX12 {K : Type} [Field K] [Fintype K] [DecidableEq K] (x a : K) :
    entryX12 x a = 1 ∨ entryX12 x a = -1 := by
  unfold entryX12
  by_cases t : x=a
  · simp [t]
  rw [ite_eq_right t,sub_zero]
  exact quadraticChar_dichotomy (sub_ne_zero.mpr t)

theorem colX12 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (odd : ringChar K ≠ 2) (a : K) : (∑ x, entryX12 x a) = -1 := by
  have s : (∑ x : K, quadraticChar K (x-a)) = 0 :=
    (Equiv.sum_comp (Equiv.subRight a) (quadraticChar K)).trans (quadraticChar_sum_zero odd)
  simp only [entryX12,sum_sub_distrib,s,sum_ite_eq',mem_univ,ite_true,zero_sub]

theorem pairX12 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (odd : ringChar K ≠ 2) (neg : quadraticChar K (-1) = -1)
    {a b : K} (ne : a ≠ b) : (∑ x, entryX12 x a * entryX12 x b) = -1 := by
  have anti : quadraticChar K (b-a) = -quadraticChar K (a-b) := by
    rw [show b-a=(-1)*(a-b) by ring,map_mul,neg,neg_one_mul]
  simp only [entryX12,sub_mul,mul_sub,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero,
    sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,corrX12 odd ne,anti]
  simp [ne.symm]

noncomputable def matrixX12 {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    Option K → Option K → ℤ
  | some x, some a => entryX12 x a
  | _, _ => 1

theorem columnsX12 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (odd : ringChar K ≠ 2) (neg : quadraticChar K (-1) = -1)
    (a b : Option K) (ne : a ≠ b) :
    (∑ x, matrixX12 x a * matrixX12 x b) = 0 := by
  rw [Fintype.sum_option]
  cases a with
  | none =>
    cases b with
    | none => exact (ne rfl).elim
    | some b => simp [matrixX12,colX12 odd]
  | some a =>
    cases b with
    | none => simp [matrixX12,colX12 odd]
    | some b =>
      have h : a ≠ b := fun eq => ne (congrArg some eq)
      simp [matrixX12,pairX12 odd neg h]

-- [REPAIR] PROOF_COMPLETION L461: the prime case q congruent to 3 modulo 4 suffices here.
theorem paleyX12 {q : ℕ} (hp : Nat.Prime q) (h : q % 4 = 3) :
    ∃ H : Fin (q+1) → Fin (q+1) → ℤ, (∀ i j, H i j=1 ∨ H i j= -1) ∧
      (∀ i j, i ≠ j → (∑ z, H z i * H z j) = 0) ∧ ∃ z, ∀ i, H i z = 1 := by
  let : Fact (Nat.Prime q) := ⟨hp⟩
  have odd : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  have neg : quadraticChar (ZMod q) (-1) = -1 := by
    rw [quadraticChar_neg_one odd,ZMod.card,ZMod.χ₄_nat_eq_if_mod_four]
    simp [show q%2 ≠ 0 by omega,h]
  let e : Fin (q+1) ≃ Option (ZMod q) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_option,ZMod.card])
  refine ⟨fun i j => matrixX12 (e i) (e j),?_,?_,?_⟩
  · intro i j
    dsimp only
    cases e i <;> cases e j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    exact pointX12 _ _
  · intro i j ne
    exact (Equiv.sum_comp e (fun x => matrixX12 x (e i) * matrixX12 x (e j))).trans
      (columnsX12 odd neg _ _ (e.injective.ne ne))
  refine ⟨e.symm none,fun i => ?_⟩
  simp only [e.apply_symm_apply]
  cases e i <;> rfl

open Finset

def designR12 (m : ℕ) : Prop :=
  ∃ H : Fin m → Fin m → ℤ, (∀ i j, H i j=1 ∨ H i j= -1) ∧
    (∀ i j, i ≠ j → (∑ z, H z i * H z j) = 0) ∧ ∃ z, ∀ i, H i z = 1

theorem doubleR12 {m : ℕ} (h : designR12 m) : designR12 (2*m) := by
  obtain ⟨H,bits,orth,j,one⟩ := h
  let e : Fin (2*m) ≃ Fin 2 × Fin m := finProdFinEquiv.symm
  let sign := fun (i k : Fin 2) => if i=1 ∧ k=1 then (-1:ℤ) else 1
  let B := fun (x y : Fin 2 × Fin m) => sign x.1 y.1 * H x.2 y.2
  refine ⟨fun x y => B (e x) (e y),?_,?_,e.symm (0,j),?_⟩
  · intro x y
    simp only [B,sign]
    rcases bits (e x).2 (e y).2 with h|h <;> rw [h] <;> split <;> norm_num
  · intro x y ne
    let p := fun z => B z (e x) * B z (e y)
    change (∑ z, p (e z)) = 0
    rw [Equiv.sum_comp e p, Fintype.sum_prod_type, Fin.sum_univ_two, ←sum_add_distrib]
    by_cases same : (e x).1 = (e y).1
    · have diff : (e x).2 ≠ (e y).2 := fun k => ne (e.injective (Prod.ext same k))
      have z : (∑ i, H i (e x).2 * H i (e y).2) = 0 := orth _ _ diff
      refine Eq.trans ?_ (show 2*(∑ i, H i (e x).2 * H i (e y).2)=0 by rw [z,mul_zero])
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [p,B,sign,same]
      split_ifs <;> ring
    apply sum_eq_zero
    intro i _
    have cancel : ∀ u v : Fin 2, u ≠ v →
        sign 0 u * sign 0 v + sign 1 u * sign 1 v = 0 := by unfold sign;decide
    simp only [p,B]
    linear_combination H i (e x).2 * H i (e y).2 * cancel _ _ same
  intro x
  simp [B,sign,one]

open Finset Audit.A8662
variable {m : ℕ}

def sideE12 (b : Bool) : ℤ := if b then 1 else -1

def colE12 (H : Fin m → Fin m → ℤ) (i : Fin m) (b : Bool) :=
  univ.filter fun t => H t i = sideE12 b

theorem halfE12 (H : Fin m → Fin m → ℤ)
    (bits : ∀ i j, H i j=1 ∨ H i j= -1) (i : Fin m) (b : Bool)
    (hi : ∑ t, H t i = 0) : (colE12 H i b).card = m/2 := by
  have h : 2*((colE12 H i b).card:ℤ) = m := by
    calc
      _ = ∑ t, (1 + sideE12 b * H t i) := by
        rw [colE12,natCast_card_filter,mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rcases bits t i with h|h <;> cases b <;> norm_num [sideE12,h]
      _ = _ := by rw [sum_add_distrib,←mul_sum,hi]; simp
  omega

theorem quarterE12 (H : Fin m → Fin m → ℤ)
    (bits : ∀ i j, H i j=1 ∨ H i j= -1) (i j : Fin m) (b c : Bool)
    (hi : ∑ t, H t i = 0) (hj : ∑ t, H t j = 0)
    (hij : (∑ t, H t i * H t j) = 0) :
    (colE12 H i b ∩ colE12 H j c).card = m/4 := by
  have e : colE12 H i b ∩ colE12 H j c =
      univ.filter (fun t => H t i = sideE12 b ∧ H t j = sideE12 c) := by
    ext t; simp [colE12]
  have h : 4*((colE12 H i b ∩ colE12 H j c).card:ℤ) = m := by
    calc
      _ = ∑ t, (1 + sideE12 b * H t i + sideE12 c * H t j +
            (sideE12 b * sideE12 c) * (H t i * H t j)) := by
        rw [e,natCast_card_filter,mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rcases bits t i with u|u <;> rcases bits t j with v|v <;>
          cases b <;> cases c <;> norm_num [u,v,sideE12]
      _ = _ := by
        simp only [sum_add_distrib,←mul_sum,hi,hj,hij,mul_zero,add_zero]
        simp
  omega

def extraE12 (s : Finset (Fin m)) : Finset (Fin (m+1)) :=
  insert 0 (s.map (Fin.succEmb m))

theorem cardExtraE12 (s : Finset (Fin m)) : (extraE12 s).card = s.card+1 := by
  have no : (0:Fin (m+1)) ∉ s.map (Fin.succEmb m) := by
    intro h
    obtain ⟨i,_,e⟩ := mem_map.mp h
    exact Fin.succ_ne_zero i e
  rw [extraE12,card_insert_of_notMem no,card_map]

theorem interExtraE12 (s t : Finset (Fin m)) :
    (extraE12 s ∩ extraE12 t).card = (s ∩ t).card+1 := by
  rw [extraE12,extraE12,←insert_inter_distrib,←map_inter]
  exact cardExtraE12 _

theorem oppositeE12 (H : Fin m → Fin m → ℤ) (i : Fin m)
    {b c : Bool} (h : b ≠ c) : colE12 H i b ∩ colE12 H i c = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨p,q⟩ := mem_inter.mp ht
  have e := (mem_filter.mp p).2.symm.trans (mem_filter.mp q).2
  cases b <;> cases c <;> first | exact h rfl | norm_num [sideE12] at e

-- Both signs of each nonconstant column receive one new common point.
theorem oddE12 {ell m : ℕ} (hp : Nat.Prime ell) (hm : 4 ≤ m)
    (four : 4 ∣ m) (divi : ell ∣ m/4+1)
    (H : Fin m → Fin m → ℤ) (bits : ∀ i j, H i j=1 ∨ H i j= -1)
    (orth : ∀ i j, i ≠ j → (∑ z, H z i * H z j) = 0)
    (z : Fin m) (ones : ∀ i, H i z=1) :
    ∃ A : Finset (Finset (Fin (m+1))),
      Audit.A8662.defectOdd ell (m+1) 1 A ∧ A.card=2*(m+1)-4 := by
  let U := (univ.erase z) ×ˢ (univ : Finset Bool)
  let F : Fin m × Bool → Finset (Fin (m+1)) :=
    fun p => extraE12 (colE12 H p.1 p.2)
  have zero (p) (hx : p ∈ U) : ∑ t, H t p.1 = 0 := by
    have ne := (mem_erase.mp (mem_product.mp hx).1).1
    simpa only [ones,mul_one] using orth _ z ne
  have sz (p) (hx : p ∈ U) : (F p).card = m/2+1 := by
    unfold F
    rw [cardExtraE12,halfE12 H bits _ _ (zero p hx)]
  have meet (p q) (hx : p ∈ U) (hy : q ∈ U) (ne : p.1 ≠ q.1) :
      (F p ∩ F q).card = m/4+1 := by
    unfold F
    rw [interExtraE12,quarterE12 H bits _ _ _ _ (zero p hx) (zero q hy) (orth _ _ ne)]
  have inject : Set.InjOn F ↑U := by
    intro p hx q hy e
    have big : (F p ∩ F q).card = m/2+1 := by rw [←e,inter_self,sz p hx]
    have eq : p.1 = q.1 := by
      by_contra ne
      have := meet p q hx hy ne
      omega
    refine Prod.ext eq ?_
    by_contra ne
    unfold F at big
    rw [interExtraE12,←eq,oppositeE12 _ _ ne,card_empty] at big
    omega
  refine ⟨U.image F,⟨?_,?_⟩,?_⟩
  · intro B hB
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hB
    rw [sz p hp']
    intro no
    have bad : ell ∣ m/2+1 := Nat.dvd_of_mod_eq_zero no
    have e : m/2+1+1 = 2*(m/4+1) := by omega
    have d : ell ∣ 1 := (Nat.dvd_add_iff_right bad).mpr
      (e.symm ▸ dvd_mul_of_dvd_right divi 2)
    exact hp.ne_one (Nat.dvd_one.mp d)
  · intro B hB
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hB
    have alone (C) (hc : C ∈ (U.image F).filter
        (fun C => C ≠ F p ∧ (F p ∩ C).card % ell ≠ 0)) :
        C = F (p.1,!p.2) := by
      obtain ⟨hc,ne,modn⟩ := mem_filter.mp hc
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
      have col : p.1 = q.1 := by
        by_contra nc
        rw [meet p q hp' hq nc] at modn
        exact modn (Nat.mod_eq_zero_of_dvd divi)
      have side : q.2 ≠ p.2 := fun h => ne (congrArg F (Prod.ext col.symm h))
      apply congrArg F
      refine Prod.ext col.symm ?_
      change q.2 = !p.2
      revert side
      cases p.2 <;> cases q.2 <;> decide
    exact card_le_one_iff.mpr fun {C D} hc hd => (alone C hc).trans (alone D hd).symm
  rw [card_image_iff.mpr inject]
  simp only [U,card_product,card_erase_of_mem (mem_univ z),card_univ,Fintype.card_fin,Fintype.card_bool]
  omega

-- [REPAIR] PROOF_COMPLETION L451-461: the construction uses a prime q congruent
-- to 3 modulo 4 and a Paley matrix, doubled for ell = 5. For every prescribed lower
-- bound N, this supplies the required order and divisibility without assuming
-- existence of general Hadamard matrices. The bound in the first sentence of
-- Theorem 6 is a separate statement. Here we prove its existence clause.
theorem prove_claim_12 : Audit.A8662.claim_12 := by
  intro ell N hp
  obtain ⟨q,d,p,large,mod4,which,m4,dv⟩ := primeD12 (N:=N) hp
  have base : designR12 (q+1) := paleyX12 p mod4
  have h : designR12 (d*(q+1)) := by
    rcases which with rfl|rfl
    · simpa only [one_mul] using base
    exact doubleR12 base
  obtain ⟨H,sign,orth,z,ones⟩ := h
  have bound : q+1 ≤ d*(q+1) := le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  exact ⟨d*(q+1)+1,by omega,oddE12 hp (by omega) m4 dv H sign orth z ones⟩

end Sub.S10901
