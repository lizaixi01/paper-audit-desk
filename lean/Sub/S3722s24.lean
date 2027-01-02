import Mathlib
import Audit.A3722
import Audit.A3722s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3722s24

open Polynomial Finset
open Audit.A3722 (bchDefiningSet bchCode minDistGe hasMinDist cycCoset s5_d1 s5_d2 s5_d3 s5_d4 s5_d5)
open Audit.A3722s24 (narrowConclusion nonNarrowConclusion bchParameters definingSet evalWord hammingWeight deltaAt bchDim mOf cyclotomicCoset nOf twoPowMOf bOf delta1 delta2 delta3 delta4 delta5)
private abbrev Z2:=ZMod 2
private abbrev AC2:=AlgebraicClosure Z2
private abbrev PR:=@IsPrimitiveRoot
private abbrev MD:=@minDistGe
private noncomputable abbrev BC2 (ξ:AC2) (q n d b:ℕ):=bchCode Z2 ξ q n d b
private noncomputable abbrev EV:=evalWord
private lemma cs {R ι:Type*} [Semiring R] (t:Finset ι) (f:ι→Polynomial R) (k:ℕ):(∑ i ∈ t,f i).coeff k=∑ i ∈ t,(f i).coeff k:=by induction t using cons_induction <;> simp[*]
private abbrev d1:=s5_d1
private abbrev d2:=s5_d2
private abbrev d3:=s5_d3
private abbrev d4:=s5_d4
private abbrev d5:=s5_d5
private lemma epm (n x k:ℕ) (hn:n % 2=1) :
  ∃ r<n,(x*2 ^ r) % n=(x*2 ^ k) % n:=by
 have hnp:0<n:=by omega
 have:NeZero n:=⟨hnp.ne'⟩
 have hcop:Nat.Coprime 2 n:=(Nat.prime_two.coprime_iff_not_dvd).2 (by omega)
 let u:(ZMod n)ˣ:=ZMod.unitOfCoprime 2 hcop
 have hop:0<orderOf u:=orderOf_pos u
 have hol:orderOf u≤n:=by
  calc orderOf u≤Fintype.card (ZMod n)ˣ:=orderOf_le_card_univ
   _≤Fintype.card (ZMod n):=Fintype.card_le_of_injective Units.val Units.val_injective
   _=n:=ZMod.card n
 refine ⟨k % orderOf u,lt_of_lt_of_le (Nat.mod_lt k hop) hol,?_⟩
 have hpow:(u:ZMod n) ^ (k % orderOf u)=(u:ZMod n) ^ k:=
  congrArg Units.val (pow_mod_orderOf u k)
 have hval:((x*2 ^ (k % orderOf u):ℕ):ZMod n)=((x*2 ^ k:ℕ):ZMod n):=by
  push_cast
  simpa[u,ZMod.coe_unitOfCoprime] using congrArg ((x:ZMod n)* ·) hpow
 exact (ZMod.natCast_eq_natCast_iff' _ _ n).1 hval
private lemma deq (n d b:ℕ) (hd:2≤d∨1≤b) :
  definingSet n d b=bchDefiningSet 2 n d b:=by
 ext y
 simp only[definingSet,cyclotomicCoset,bchDefiningSet,cycCoset,mem_biUnion,mem_Icc,mem_range,mem_image]
 constructor
 · rintro ⟨x,⟨hlo,hhi⟩,e,he,rfl⟩
   exact ⟨x-b,by omega,e,he,by rw[show b+(x-b)=x by omega]⟩
 · rintro ⟨j,hj,e,he,rfl⟩
   exact ⟨b+j,⟨by omega,by omega⟩,e,he,rfl⟩
private lemma dcs (n d b:ℕ) (hn:n % 2=1) {i:ℕ}
  (hi:i ∈ bchDefiningSet 2 n d b) :
  (i*2) % n ∈ bchDefiningSet 2 n d b:=by
 simp only[bchDefiningSet,cycCoset,mem_biUnion,mem_range,mem_image] at hi ⊢
 obtain ⟨j,hj,k,_,rfl⟩:=hi
 obtain ⟨r,hr,heq⟩:=epm n (b+j) (k+1) hn
 refine ⟨j,hj,r,hr,?_⟩
 rw[heq,pow_succ,← mul_assoc,Nat.mod_mul_mod]
private lemma dlt (n d b:ℕ) (hn:0<n) {i:ℕ}
  (hi:i ∈ bchDefiningSet 2 n d b):i<n:=by
 simp only[bchDefiningSet,cycCoset,mem_biUnion,mem_range,mem_image] at hi
 obtain ⟨_,_,_,_,rfl⟩:=hi
 exact Nat.mod_lt _ hn
private lemma dcl (n d b:ℕ) (hn:0<n) :
  (bchDefiningSet 2 n d b).card≤n:=by
 calc (bchDefiningSet 2 n d b).card
  ≤(range n).card:=card_le_card fun i hi =>
  mem_range.2 (dlt n d b hn hi)
  _=n:=card_range n
private lemma znm {n d:ℕ} (hn:n % 2=1) (hd:d≤n) :
  0 ∉ bchDefiningSet 2 n d 1:=by
 simp only[bchDefiningSet,cycCoset,mem_biUnion,mem_range,mem_image,not_exists,not_and]
 intro j hj k _ h0
 have hdvd:n ∣ (1+j)*2 ^ k:=Nat.dvd_of_mod_eq_zero h0
 have hcop:Nat.Coprime n (2 ^ k):=
  ((Nat.prime_two.coprime_iff_not_dvd).2 (by omega)).symm.pow_right k
 have hdvd1:n ∣ (1+j):=hcop.dvd_of_dvd_mul_right hdvd
 have hpos:0<1+j:=by omega
 have hlt:1+j<n:=by omega
 exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd1
private lemma ipm {E₁ E₂:Type} [Field E₁] [Field E₂]
  (φ:E₁ →+* E₂) {ξ:E₁} {n:ℕ} (hn:0<n) :
  PR (φ ξ) n↔PR ξ n:=by
 have hiff:∀ {E:Type} [Field E] (ζ:E),
   PR ζ n↔ζ ^ n=1∧∀ k,0<k→k<n→ζ ^ k ≠ 1:=by
  intro E _ ζ
  constructor
  · intro h;exact ⟨h.pow_eq_one,fun k hk hlt=>h.pow_ne_one_of_pos_of_lt hk.ne' hlt⟩
  · rintro ⟨hpow,hmin⟩
    refine (IsPrimitiveRoot.iff_def ζ n).2 ⟨hpow,fun l hl=>?_⟩
    by_contra hndvd
    have hpos:0<l % n:=Nat.pos_of_ne_zero (fun h=>hndvd (Nat.dvd_of_mod_eq_zero h))
    have hlt:l % n<n:=Nat.mod_lt l hn
    have hmod:ζ ^ (l % n)=1:=by
     have:ζ ^ l=(ζ ^ n) ^ (l / n)*ζ ^ (l % n):=by
      rw[← pow_mul,← pow_add,Nat.div_add_mod]
     rw[hl,hpow,one_pow,one_mul] at this
     exact this.symm
    exact hmin (l % n) hpos hlt hmod
 rw[hiff,hiff]
 constructor
 · rintro ⟨h1,h2⟩
   exact ⟨φ.injective (by simpa[map_pow,map_one] using h1),
   fun k hk hlt heq=>h2 k hk hlt (by simpa[map_pow,map_one] using congrArg φ heq)⟩
 · rintro ⟨h1,h2⟩
   exact ⟨by simpa[map_pow,map_one] using congrArg φ h1,
   fun k hk hlt heq=>h2 k hk hlt (φ.injective (by simpa[map_pow,map_one] using heq))⟩
private lemma epa {n:ℕ} (hn:n % 2=1) :
  ∃ ξ:AC2,PR ξ n:=by
 have hnp:0<n:=by omega
 have:NeZero n:=⟨hnp.ne'⟩
 have hcop:Nat.Coprime 2 n:=(Nat.prime_two.coprime_iff_not_dvd).2 (by omega)
 let u:(ZMod n)ˣ:=ZMod.unitOfCoprime 2 hcop
 let k:=orderOf u
 have hk:0<k:=orderOf_pos u
 classical
 have hdvd:n ∣ 2 ^ k-1:=by
  have h1:((2 ^ k:ℕ):ZMod n)=1:=by
   rw[Nat.cast_pow,Nat.cast_ofNat,show (2:ZMod n)=(u:ZMod n) from (ZMod.coe_unitOfCoprime 2 hcop).symm,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]
  have h2:(1:ℕ)≤2 ^ k:=Nat.one_le_pow _ _ (by omega)
  have h3:((2 ^ k-1:ℕ):ZMod n)=0:=by
   rw[Nat.cast_sub h2,h1];simp
  exact (ZMod.natCast_eq_zero_iff _ _).1 h3
 let E:=GaloisField 2 k
 have hCE:Nat.card E=2 ^ k:=GaloisField.card 2 k hk.ne'
 have:Finite E:=Nat.finite_of_card_ne_zero (by rw[hCE];positivity)
 letI:Fintype E:=Fintype.ofFinite E
 have hCU:Nat.card Eˣ=2 ^ k-1:=by
  rw[Nat.card_eq_fintype_card,Fintype.card_units,← Nat.card_eq_fintype_card,hCE]
 obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α:=Eˣ)
 have hgord:orderOf g=2 ^ k-1:=by
  rw[orderOf_eq_card_of_forall_mem_zpowers hg,hCU]
 have hpos:0<2 ^ k-1:=Nat.sub_pos_of_lt (Nat.one_lt_pow hk.ne' (by norm_num))
 have hq_ne:(2 ^ k-1) / n ≠ 0:=by
  intro h0;have:=Nat.div_mul_cancel hdvd;rw[h0,zero_mul] at this;omega
 have hpo:orderOf (g ^ ((2 ^ k-1) / n))=n:=by
  rw[orderOf_pow' g hq_ne,hgord,Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd),Nat.div_div_self hdvd hpos.ne']
 have hpE:PR ((g ^ ((2 ^ k-1) / n):Eˣ):E) n:=
  (IsPrimitiveRoot.coe_units_iff).2 ((IsPrimitiveRoot.iff_orderOf).2 hpo)
 let φ:E →ₐ[ZMod 2] AC2:=IsAlgClosed.lift (M:=AC2)
 exact ⟨φ ((g ^ ((2 ^ k-1) / n):Eˣ):E),(ipm φ.toRingHom hnp).2 hpE⟩
private lemma frb {n d b:ℕ} (hn:n % 2=1)
  (ξ:AC2) (hξ:PR ξ n) :
  Module.finrank Z2 (BC2 ξ 2 n d b) =
   n-(bchDefiningSet 2 n d b).card:=by
 classical
 have hnp:0<n:=by omega
 set S:Finset ℕ:=bchDefiningSet 2 n d b
 let ι:ZMod 2 →+* AC2:=algebraMap Z2 (AC2)
 let g:Polynomial (AC2):=∏ i ∈ S,(X-C (ξ ^ i))
 have hFb:∀ i ∈ S,(i*2) % n ∈ S:=fun _ hi=>dcs n d b hn hi
 have hFi:Set.InjOn (fun i=>(i*2) % n) (S:Set ℕ):=by
  intro i hi j hj hij
  have hilt:=dlt n d b hnp hi
  have hjlt:=dlt n d b hnp hj
  have hcop:Nat.Coprime 2 n:=(Nat.prime_two.coprime_iff_not_dvd).2 (by omega)
  have hmod:i*2 ≡ j*2 [MOD n]:=hij
  have hmod':i ≡ j [MOD n]:=Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
  exact hmod'.eq_of_lt_of_lt hilt hjlt
 have hFe:S.image (fun i=>(i*2) % n)=S:=
  eq_of_subset_of_card_le (image_subset_iff.2 hFb)
   (by rw[card_image_of_injOn hFi])
 have hpm:∀ i:ℕ,(ξ ^ i) ^ 2=ξ ^ ((i*2) % n):=by
  intro i
  rw[← pow_mul]
  have hdiv:=Nat.div_add_mod (i*2) n
  conv_lhs=>rw[← hdiv]
  rw[pow_add,pow_mul,hξ.pow_eq_one,one_pow,one_mul]
 let frob:AC2 →+* AC2:=
  frobenius (AC2) 2
 have hgf:g.map frob=g:=by
  have hmap:g.map frob=∏ i ∈ S,(X-C ((ξ ^ i) ^ 2)):=by
   simp only[g,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]
   exact prod_congr rfl fun i _=>by simp[frob,frobenius_def]
  rw[hmap]
  have hterm:∀ i ∈ S,X-C ((ξ ^ i) ^ 2)=X-C (ξ ^ ((i*2) % n)):=fun i _=>by
   rw[hpm i]
  rw[prod_congr rfl hterm]
  rw[← prod_image (f:=fun j=>X-C (ξ ^ j)) hFi,hFe]
 have hci:∀ k:ℕ,g.coeff k=0∨g.coeff k=1:=by
  intro k
  have hc:(g.coeff k) ^ 2=g.coeff k:=by
   have:=congrArg (fun p=>p.coeff k) hgf
   simpa[coeff_map,frob,frobenius_def] using this
  have hsub:g.coeff k*(g.coeff k-1)=0:=by linear_combination hc
  rcases mul_eq_zero.1 hsub with h0|h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)
 let g0:Polynomial Z2:=
  ∑ k ∈ range (g.natDegree+1),
   monomial k (if g.coeff k=0 then (0:ZMod 2) else 1)
 have hg0p:g0.map ι=g:=by
  ext k
  simp only[g0,coeff_map,cs,coeff_monomial]
  by_cases hk:k<g.natDegree+1
  · rw[sum_eq_single k]
    · rcases hci k with h0|h1
      · simp[h0]
      · rw[Finsupp.single_eq_same,if_neg (by rw[h1];exact one_ne_zero),map_one,h1]
    · intro j _ hjk;simp[hjk]
    · intro hn';exact absurd (mem_range.2 hk) hn'
  · rw[sum_eq_zero (fun j hj=>by
    have:=mem_range.1 hj;simp[show j ≠ k by omega]),map_zero]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
 have hgm:g.Monic:=monic_prod_of_monic _ _ fun _ _=>monic_X_sub_C _
 have hg0m:g0.Monic:=by
  have:g0.leadingCoeff=1:=by
   have hdeg:g0.natDegree=g.natDegree:=by
    rw[← hg0p,natDegree_map_eq_of_injective ι.injective]
   have hlc:ι g0.leadingCoeff=g.leadingCoeff:=by
    rw[← hg0p,leadingCoeff_map_of_injective ι.injective]
   exact ι.injective (by rw[hlc,hgm.leadingCoeff,map_one])
  exact this
 have hg_deg:g.natDegree=S.card:=by
  unfold g
  rw[natDegree_prod_of_monic _ _ fun _ _=>monic_X_sub_C _]
  simp only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
 have hg0d_:g0.natDegree=S.card:=by
  rw[← hg_deg,← hg0p,natDegree_map_eq_of_injective ι.injective]
 have hSl:S.card≤n:=dcl n d b hnp
 have hri:Set.InjOn (fun i:ℕ=>ξ ^ i) (S:Set ℕ):=by
  intro i hi j hj hij
  have hilt:=dlt n d b hnp hi
  have hjlt:=dlt n d b hnp hj
  exact hξ.pow_inj hilt hjlt hij
 have hgd:∀ p:Polynomial (AC2),
   g ∣ p↔∀ i ∈ S,p.eval (ξ ^ i)=0:=by
  intro p
  constructor
  · rintro ⟨q,rfl⟩ i hi
    simp only[eval_mul]
    have:g.eval (ξ ^ i)=0:=by
     simp only[g,eval_prod,eval_sub,eval_X,eval_C]
     exact prod_eq_zero hi (sub_self _)
    rw[this,zero_mul]
  · intro hp
    exact prod_dvd_of_coprime
     (fun i hi j hj hij=>by
      have hne:ξ ^ i ≠ ξ ^ j:=fun heq=>hij (hri hi hj heq)
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne)))
     (fun i hi=>dvd_iff_isRoot.2 (hp i hi))
 have hg0d:∀ p:Polynomial Z2,
   g0 ∣ p↔∀ i ∈ S,(p.map ι).eval (ξ ^ i)=0:=by
  intro p
  rw[← hgd (p.map ι),← hg0p]
  constructor
  · rintro ⟨q,rfl⟩;exact ⟨q.map ι,by simp[map_mul]⟩
  · intro hdvd
    have hmod0:(p %ₘ g0).map ι=0:=by
     have h1:(p.map ι) %ₘ (g0.map ι)=(p %ₘ g0).map ι:=
      (map_modByMonic ι hg0m).symm
     rw[← h1]
     exact (modByMonic_eq_zero_iff_dvd (hg0m.map ι)).2 hdvd
    have:p %ₘ g0=0:=map_injective ι ι.injective (by simpa using hmod0)
    exact (modByMonic_eq_zero_iff_dvd hg0m).1 this
 let C:=BC2 ξ 2 n d b
 have hmi:∀ c:Fin n→ZMod 2,
   c ∈ C↔g0 ∣ ∑ j:Fin n,monomial (j:ℕ) (c j):=by
  intro c
  rw[hg0d]
  change (∀ i ∈ S,∑ j:Fin n,ι (c j)*(ξ ^ i) ^ (j:ℕ)=0)↔_
  refine forall₂_congr fun i _=>?_
  simp[map_sum,eval_sum,eval_monomial,ι]
 let φ:(Fin (n-S.card)→ZMod 2) →ₗ[ZMod 2] C:=
  {
   toFun:=fun q =>
    ⟨fun j=>(g0*∑ k:Fin (n-S.card),monomial (k:ℕ) (q k)).coeff j.1,by
     rw[hmi]
     set P:=g0*∑ k:Fin (n-S.card),monomial (k:ℕ) (q k)
     have hPe:∑ j:Fin n,monomial (j:ℕ) (P.coeff j.1)=P:=by
      ext r
      simp only[cs,coeff_monomial]
      by_cases hr:r<n
      · rw[sum_eq_single ⟨r,hr⟩]
        · simp
        · intro j _ hj;simp[show j.1 ≠ r from fun h=>hj (Fin.ext h)]
        · intro hn';exact absurd (mem_univ _) hn'
      · rw[sum_eq_zero fun j _=>by simp[show j.1 ≠ r by omega]]
        by_cases hq0:(∑ k:Fin (n-S.card),monomial (k:ℕ) (q k))=0
        · simp[P,hq0]
        · have hdq:(∑ k:Fin (n-S.card),monomial (k:ℕ) (q k)).natDegree<n-S.card:=by
           refine (natDegree_sum_le _ _).trans_lt ?_
           by_cases hns:n-S.card=0
           · exfalso;apply hq0;apply sum_eq_zero;intro k _;exact absurd k.isLt (by omega)
           · refine (Finset.sup_le fun k _=>?_).trans_lt (show n-S.card-1<n-S.card by omega)
             exact (natDegree_monomial_le _).trans (by omega)
          have hdP:P.natDegree<n:=by
           calc P.natDegree
            ≤g0.natDegree+(∑ k:Fin (n-S.card),monomial (k:ℕ) (q k)).natDegree:=
             natDegree_mul_le
            _<S.card+(n-S.card):=by omega
            _=n:=by omega
          exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
     rw[hPe];exact dvd_mul_right g0 _⟩
   map_add':=fun x y=>by
    ext j;simp[coeff_add,mul_add,sum_add_distrib]
   map_smul':=fun a x=>by
    ext j
    have hs:(∑ k:Fin (n-S.card),monomial (k:ℕ) ((a • x) k)) =
      Polynomial.C a*∑ k:Fin (n-S.card),monomial (k:ℕ) (x k):=by
     rw[mul_sum];refine sum_congr rfl fun k _=>?_
     simp only[Pi.smul_apply,smul_eq_mul,← C_mul_X_pow_eq_monomial,map_mul,mul_assoc]
    change (g0*∑ k:Fin (n-S.card),monomial (k:ℕ) ((a • x) k)).coeff j.1 =
     a*(g0*∑ k:Fin (n-S.card),monomial (k:ℕ) (x k)).coeff j.1
    rw[hs,mul_left_comm,coeff_C_mul] }
 have hbij:Function.Bijective φ:=by
  constructor
  · intro x y hxy
    set qx:=∑ k:Fin (n-S.card),monomial (k:ℕ) (x k)
    set qy:=∑ k:Fin (n-S.card),monomial (k:ℕ) (y k)
    have hpoly:g0*qx=g0*qy:=by
     ext r
     by_cases hr:r<n
     · exact congrArg (fun v:C=>v.1 ⟨r,hr⟩) hxy
     · have hdeg:∀ (z:Fin (n-S.card)→ZMod 2),
        (g0*∑ k:Fin (n-S.card),monomial (k:ℕ) (z k)).coeff r=0:=fun z=>by
        set Q:=∑ k:Fin (n-S.card),monomial (k:ℕ) (z k)
        by_cases hQ:Q=0
        · simp[hQ]
        · apply coeff_eq_zero_of_natDegree_lt
          have hdQ:Q.natDegree<n-S.card:=by
           by_cases hns:n-S.card=0
           · exfalso;apply hQ;apply sum_eq_zero;intro k _;exact absurd k.isLt (by omega)
           · exact (natDegree_sum_le _ _).trans_lt ((Finset.sup_le fun k _=>(natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt k.isLt)).trans_lt (by omega))
          have:=natDegree_mul_le (p:=g0) (q:=Q)
          omega
       rw[hdeg x,hdeg y]
    have hqeq:qx=qy:=mul_left_cancel₀ hg0m.ne_zero hpoly
    funext k
    have hcoeff:=congrArg (fun p=>p.coeff k.1) hqeq
    simp only[qx,qy,cs,coeff_monomial,Finsupp.single_apply] at hcoeff
    have heval:∀ (z:Fin (n-S.card)→ZMod 2),
     (∑ j:Fin (n-S.card),if (j:ℕ)=k.1 then z j else 0)=z k:=fun z=>by
     rw[sum_eq_single k]
     · simp
     · intro j _ hjk;simp[show (j:ℕ) ≠ k.1 from fun h=>hjk (Fin.ext h)]
     · intro hn';exact absurd (mem_univ k) hn'
    simpa only[heval] using hcoeff
  · rintro ⟨c,hc⟩
    obtain ⟨Q,hQ⟩:=(hmi c).1 hc
    have hQd:∀ r:ℕ,n-S.card≤r→Q.coeff r=0:=by
     intro r hr
     by_contra hne
     have hQne:Q ≠ 0:=fun h=>hne (by simp[h])
     have hdQ:r≤Q.natDegree:=le_natDegree_of_ne_zero hne
     have hdP:(g0*Q).natDegree=g0.natDegree+Q.natDegree:=
      natDegree_mul hg0m.ne_zero hQne
     have hdlt:(∑ j:Fin n,monomial (j:ℕ) (c j)).natDegree<n:=by
      refine (natDegree_sum_le _ _).trans_lt ?_
      have hfin:(univ.fold max 0 (natDegree ∘ fun j:Fin n=>monomial (j:ℕ) (c j)))≤n-1:=by
       change (univ.sup fun j:Fin n=>(monomial (j:ℕ) (c j)).natDegree)≤n-1
       exact Finset.sup_le fun j _=>(natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt j.isLt)
      exact lt_of_le_of_lt hfin (Nat.sub_lt hnp Nat.one_pos)
     rw[hQ,hdP,hg0d_] at hdlt
     omega
    refine ⟨fun k=>Q.coeff k.1,?_⟩
    have hQe:∑ k:Fin (n-S.card),monomial (k:ℕ) (Q.coeff k.1)=Q:=by
     ext r
     simp only[cs,coeff_monomial]
     by_cases hr:r<n-S.card
     · rw[sum_eq_single ⟨r,hr⟩]
       · simp
       · intro k _ hk;simp[show k.1 ≠ r from fun h=>hk (Fin.ext h)]
       · intro hn';exact absurd (mem_univ _) hn'
     · rw[sum_eq_zero fun k _=>by simp[show k.1 ≠ r by omega],hQd r (by omega)]
    ext j
    change (g0*∑ k:Fin (n-S.card),monomial (k:ℕ) (Q.coeff k.1)).coeff j.1=c j
    rw[hQe,← hQ];simp only[cs,coeff_monomial,Finsupp.single_apply];rw[sum_eq_single j]
    · simp
    · intro k _ hkj;simp[show (k:ℕ)≠j.1 from fun h=>hkj (Fin.ext h)]
    · intro hn';exact absurd (mem_univ j) hn'
 have e:=LinearEquiv.ofBijective φ hbij
 rw[← e.finrank_eq,Module.finrank_pi_fintype]
 simp
private lemma mdIff {n d b dist:ℕ} (hd:2≤d∨1≤b)
  (ξ:AC2) :
  MD (BC2 ξ 2 n d b) dist ↔
   ∀ v:Fin n→ZMod 2,v ≠ 0 →
  (∀ j ∈ definingSet n d b,EV n v (ξ ^ j)=0) →
  dist≤hammingWeight n v:=by
 let C:=BC2 ξ 2 n d b
 have hmem:∀ v:Fin n→ZMod 2,
   v ∈ C↔∀ j ∈ definingSet n d b,EV n v (ξ ^ j)=0:=by
  intro v;rw[deq n d b hd];rfl
 constructor
 · intro h v hne hv
   have hw:hammingDist v 0=hammingWeight n v:=by
    unfold hammingDist hammingWeight;simp
   rw[← hw];exact h v ((hmem v).2 hv) 0 C.zero_mem hne
 · intro h x hx y hy hne
   have hd':hammingDist x y=hammingWeight n (x-y):=by
    unfold hammingDist hammingWeight;congr 1;ext i;simp[sub_eq_zero]
   rw[hd'];exact h (x-y) (sub_ne_zero.2 hne) ((hmem _).1 (C.sub_mem hx hy))
private lemma hmd1 {n d:ℕ} (hn:n % 2=1) (hd:d≤n)
  (ξ:AC2) (hξ:PR ξ n) :
  hasMinDist (BC2 ξ 2 n d 1) n ↔
   MD (BC2 ξ 2 n d 1) n:=by
 have hnp:0<n:=by omega
 refine ⟨fun h=>h.1,fun hge=>⟨hge,fun _=>1,?_,0,
  (BC2 ξ 2 n d 1).zero_mem,
  fun h0=>by have:=congrFun h0 ⟨0,hnp⟩;simp at this,
  by unfold hammingDist;simp⟩⟩
 intro i hi
 have hne1:ξ ^ i ≠ 1:=hξ.pow_ne_one_of_pos_of_lt
  (fun h0=>znm hn hd (h0 ▸ hi)) (dlt n d 1 hnp hi)
 have hsum:∑ j:Fin n,(ξ ^ i) ^ (j:ℕ)=0:=by
  rw[Fin.sum_univ_eq_sum_range (fun k=>(ξ ^ i) ^ k),geom_sum_eq hne1,← pow_mul,mul_comm,pow_mul,hξ.pow_eq_one,one_pow,sub_self,zero_div]
 simpa[map_one,one_mul] using hsum
private lemma ez2 (F:Type) [Field F] [Fintype F] (hcard:Fintype.card F=2) :
  Nonempty (F ≃+* ZMod 2):=by
 have hch:ringChar F=2:=by
  have hp:=(CharP.char_is_prime_or_zero F (ringChar F)).resolve_right
   (CharP.char_ne_zero_of_finite F (ringChar F))
  have:Fact (ringChar F).Prime:=⟨hp⟩
  obtain ⟨n,_,hc⟩:=FiniteField.card F (ringChar F)
  have hdvd:ringChar F ∣ 2:=by rw[← hcard,hc];exact dvd_pow_self _ n.pos.ne'
  have hpos:=Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle:=Nat.le_of_dvd (by norm_num) hdvd
  have hne1:ringChar F ≠ 1:=hp.ne_one
  omega
 have:CharP F 2:=hch ▸ ringChar.charP F
 let f:ZMod 2 →+* F:=ZMod.castHom (dvd_refl 2) F
 exact ⟨(RingEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
  ⟨f.injective,by simp[hcard]⟩)).symm⟩
private lemma bch_tr (F K:Type) [Field F] [Fintype F] [DecidableEq F]
  [Field K] [Fintype K] [Algebra F K] (ξ:K) {n d b:ℕ}
  (hcard:Fintype.card F=2) (hn:n % 2=1) (hd:2≤d∨1≤b) (hξ:PR ξ n) :
  ∃ (ζ:AC2),
   PR ζ n ∧
   (Module.finrank F (bchCode F ξ 2 n d b)=bchDim n d b) ∧
   (∀ dist,MD (bchCode F ξ 2 n d b) dist ↔
  MD (BC2 ζ 2 n d b) dist) ∧
   (∀ dist,hasMinDist (bchCode F ξ 2 n d b) dist ↔
  hasMinDist (BC2 ζ 2 n d b) dist):=by
 obtain ⟨eF⟩:=ez2 F hcard
 letI:Algebra Z2 K:=((algebraMap F K).comp eF.symm.toRingHom).toAlgebra
 have:FiniteDimensional Z2 K:=by infer_instance
 let φ:K →ₐ[ZMod 2] AC2:=IsAlgClosed.lift (M:=AC2)
 let ζ:=φ ξ
 have hnp:0<n:=by omega
 have hζ:PR ζ n:=(ipm φ.toRingHom hnp).2 hξ
 have hcm:∀ x:F,φ (algebraMap F K x)=algebraMap Z2 (AC2) (eF x):=by
  intro x
  have hx:algebraMap F K x=algebraMap Z2 K (eF x):=by
   change algebraMap F K x=algebraMap F K (eF.symm (eF x));simp
  rw[hx,φ.commutes]
 have hmem:∀ c:Fin n→F,
   c ∈ bchCode F ξ 2 n d b ↔
   (fun j=>eF (c j)) ∈ BC2 ζ 2 n d b:=fun c=>by
  change (∀ i ∈ bchDefiningSet 2 n d b,
  ∑ j:Fin n,algebraMap F K (c j)*(ξ ^ i) ^ (j:ℕ)=0) ↔
   (∀ i ∈ bchDefiningSet 2 n d b,
  ∑ j:Fin n,algebraMap Z2 (AC2) (eF (c j))*(ζ ^ i) ^ (j:ℕ)=0)
  refine forall₂_congr fun i _=>?_
  have heq:φ (∑ j:Fin n,algebraMap F K (c j)*(ξ ^ i) ^ (j:ℕ)) =
  ∑ j:Fin n,algebraMap Z2 (AC2) (eF (c j))*(ζ ^ i) ^ (j:ℕ):=by
   simp[map_sum,map_mul,map_pow,hcm,ζ]
  rw[← heq,map_eq_zero_iff φ φ.injective]
 have hhd:∀ (x y:Fin n→F),
   hammingDist (fun j=>eF (x j)) (fun j=>eF (y j))=hammingDist x y:=fun x y=>by
  unfold hammingDist;congr 1;ext j;simp[eF.injective.eq_iff]
 let:Fintype (bchCode F ξ 2 n d b):=Fintype.ofFinite _
 let:Fintype (BC2 ζ 2 n d b):=Fintype.ofFinite _
 let eqC:bchCode F ξ 2 n d b ≃ BC2 ζ 2 n d b:=
  {
   toFun:=fun v=>⟨fun j=>eF (v.1 j),(hmem v.1).1 v.2⟩
   invFun:=fun w=>⟨fun j=>eF.symm (w.1 j),(hmem _).2 (by simpa using w.2)⟩
   left_inv:=fun v=>by ext j;simp
   right_inv:=fun w=>by ext j;simp }
 have hdim:Module.finrank F (bchCode F ξ 2 n d b)=bchDim n d b:=by
  have hCC:Fintype.card (bchCode F ξ 2 n d b)=Fintype.card (BC2 ζ 2 n d b):=
   Fintype.card_congr eqC
  have hf:Module.finrank F (bchCode F ξ 2 n d b)=Module.finrank Z2 (BC2 ζ 2 n d b):=
   Nat.pow_right_injective (by norm_num:1<2) (by
    have h1:Fintype.card (bchCode F ξ 2 n d b)=Fintype.card F ^ Module.finrank F (bchCode F ξ 2 n d b):=
     Module.card_eq_pow_finrank
    have h2:Fintype.card (BC2 ζ 2 n d b)=Fintype.card Z2 ^ Module.finrank Z2 (BC2 ζ 2 n d b):=
     Module.card_eq_pow_finrank
    rw[hcard] at h1
    rw[show Fintype.card Z2=2 by simp] at h2
    rw[h1,h2] at hCC
    exact hCC)
  rw[hf,frb hn ζ hζ,bchDim,deq n d b hd]
 refine ⟨ζ,hζ,hdim,fun dist=>?_,fun dist=>?_⟩
 · constructor
   · intro h x hx y hy hne
     have:=h _ ((hmem _).2 (by simpa using hx)) _ ((hmem _).2 (by simpa using hy))
      (fun e=>hne (funext fun j=>eF.symm.injective (congrFun e j)))
     have hd1:=hhd (fun j=>eF.symm (x j)) (fun j=>eF.symm (y j))
     rw[← hd1] at this;simpa using this
   · intro h x hx y hy hne
     rw[← hhd x y]
     exact h _ ((hmem x).1 hx) _ ((hmem y).1 hy)
      (fun e=>hne (funext fun j=>eF.injective (congrFun e j)))
 · constructor
   · rintro ⟨hge,x,hx,y,hy,hne,hd'⟩
     refine ⟨?_,(fun j=>eF (x j)),(hmem x).1 hx,(fun j=>eF (y j)),(hmem y).1 hy,
      fun e=>hne (funext fun j=>eF.injective (congrFun e j)),by rw[hhd,hd']⟩
     intro u hu v hv huv
     have:=hge _ ((hmem _).2 (by simpa using hu)) _ ((hmem _).2 (by simpa using hv))
      (fun e=>huv (funext fun j=>eF.symm.injective (congrFun e j)))
     have hd1:=hhd (fun j=>eF.symm (u j)) (fun j=>eF.symm (v j))
     rw[← hd1] at this;simpa using this
   · rintro ⟨hge,x,hx,y,hy,hne,hd'⟩
     refine ⟨?_,(fun j=>eF.symm (x j)),(hmem _).2 (by simpa using hx),
      (fun j=>eF.symm (y j)),(hmem _).2 (by simpa using hy),
      fun e=>hne (funext fun j=>eF.symm.injective (congrFun e j)),?_⟩
     · intro u hu v hv huv
       rw[← hhd u v]
       exact hge _ ((hmem u).1 hu) _ ((hmem v).1 hv)
        (fun e=>huv (funext fun j=>eF.injective (congrFun e j)))
     · have hd1:hammingDist x y=hammingDist (fun j=>eF.symm (x j)) (fun j=>eF.symm (y j)):=by simpa using hhd (fun j=>eF.symm (x j)) (fun j=>eF.symm (y j))
       exact hd1.symm.trans hd'
private lemma de1 (t:ℕ):d1 t=delta1 t:=rfl
private lemma de2 (t:ℕ):d2 t=delta2 t:=by unfold d2 s5_d2 delta2;rw[show s5_d1 t=delta1 t from de1 t]
private lemma de3 (t:ℕ):d3 t=delta3 t:=by unfold d3 s5_d3 delta3;rw[show s5_d2 t=delta2 t from de2 t]
private lemma de4 (t:ℕ):d4 t=delta4 t:=by unfold d4 s5_d4 delta4;rw[show s5_d3 t=delta3 t from de3 t]
private lemma de5 (t:ℕ):d5 t=delta5 t:=by unfold d5 s5_d5 delta5;rw[show s5_d4 t=delta4 t from de4 t]
private lemma mb_le {t:ℕ} (ht:1≤t) :
  let m:=8*t+4
  let b:=2 ^ (4*t+3)+2 ^ (4*t+2)+2 ^ (4*t+1)
  m*b≤2 ^ m:=by
 intro m b
 have hb_:b≤7*2 ^ (4*t+1):=by
  simp only[b]
  have:2 ^ (4*t+3)=4*2 ^ (4*t+1):=by rw[show 4*t+3=(4*t+1)+2 by omega,pow_add];ring
  have:2 ^ (4*t+2)=2*2 ^ (4*t+1):=by rw[show 4*t+2=(4*t+1)+1 by omega,pow_add];ring
  omega
 have hkey:∀ u,1≤u→7*(8*u+4)≤2 ^ (4*u+3):=by
  intro u hu;induction u,hu using Nat.le_induction with
 |base=>norm_num
 |succ k hk ih =>
   have h16:2 ^ (4*(k+1)+3)=16*2 ^ (4*k+3):=by
    rw[show 4*(k+1)+3=(4*k+3)+4 by omega,pow_add];ring
   rw[h16];omega
 calc m*b≤(8*t+4)*(7*2 ^ (4*t+1)):=Nat.mul_le_mul_left _ hb_
  _=7*(8*t+4)*2 ^ (4*t+1):=by ring
  _≤2 ^ (4*t+3)*2 ^ (4*t+1):=Nat.mul_le_mul_right _ (hkey t ht)
  _=2^m:=by rw[← pow_add];exact (show 4*t+3+(4*t+1)=m by dsimp only[m];omega) ▸ rfl
private lemma odd_pow2_add1 (mm : ℕ) (hm : 0 < mm) : (2 ^ mm + 1) % 2 = 1:=by
 have : 2 ^ mm % 2 = 0:=Nat.dvd_iff_mod_eq_zero.1 (dvd_pow_self 2 hm.ne')
 omega
private lemma lb {t δ:ℕ} :
  let b:=2^(4*t+3)+2^(4*t+2)+2^(4*t+1)
  (δ≤2^(4*t+3)-5→δ≤b)∧(δ≤2^(4*t+3)+2^(4*t+1)-3→δ≤b)∧(δ≤2^(4*t+3)+2^(4*t+1)-5→δ≤b)∧(δ≤2^(4*t+3)+2^(4*t+2)-3→δ≤b)∧(δ≤b-3→δ≤b):=by
 intro b;have hp:2^(4*t+1)≤2^(4*t+2):=Nat.pow_le_pow_right (by norm_num) (by omega)
 have h1:2^(4*t+3)≤b:=le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
 have h2:2^(4*t+3)+2^(4*t+1)≤b:=le_trans (Nat.add_le_add_left hp _) (Nat.le_add_right _ _)
 have h3:2^(4*t+3)+2^(4*t+2)≤b:=Nat.le_add_right _ _
 exact ⟨fun h=>h.trans ((Nat.sub_le _ _).trans h1),fun h=>h.trans ((Nat.sub_le _ _).trans h2),fun h=>h.trans ((Nat.sub_le _ _).trans h2),fun h=>h.trans ((Nat.sub_le _ _).trans h3),fun h=>h.trans (Nat.sub_le _ _)⟩
private lemma cz1 {n m x k:ℕ} (h:m*x≤n):((n-m*x+k*m:ℕ):ℤ)=(n:ℤ)-(m:ℤ)*(x:ℤ)+(k:ℤ)*(m:ℤ):=by rw[Nat.cast_add,Nat.cast_sub h];push_cast;rfl
private lemma cz0 {m x k:ℕ} (h:m*x≤2^m):((2^m-m*x+k*m:ℕ):ℤ)=(2:ℤ)^m-(m:ℤ)*(x:ℤ)+(k:ℤ)*(m:ℤ):=by rw[Nat.cast_add,Nat.cast_sub h];push_cast;rfl
private lemma sol_mp:Audit.A3722.claim_24→Audit.A3722s24.claim_1:=by
 intro h t δ ht hodd
 let mm:=8*t+4
 let n:=2 ^ mm+1
 let b:=2 ^ (4*t+3)+2 ^ (4*t+2)+2 ^ (4*t+1)
 have hno:n % 2=1:=odd_pow2_add1 mm (by omega)
 have hmb:mm*b≤2 ^ mm:=mb_le ht
 obtain ⟨ξ0,hξ0⟩:=epa hno
 have F (ξ:AC2) (hξ:PR ξ n):=by
  have halg:IsAlgebraic Z2 ξ:=
   ⟨X ^ n-1,fun h0=>by
    have:=congrArg (eval 0) h0;simp[show n ≠ 0 by omega] at this,
   by simp[hξ.pow_eq_one]⟩
  let K:IntermediateField Z2 AC2:=IntermediateField.adjoin _ {ξ}
  have:FiniteDimensional Z2 K:=IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have:Finite K:=Module.finite_of_finite Z2
  let:Fintype K:=Fintype.ofFinite K
  let ξK:K:=⟨ξ,IntermediateField.mem_adjoin_simple_self _ _⟩
  have hξK:PR ξK n:=(ipm K.val.toRingHom (by omega)).1 hξ
  have hres:=h Z2 K ξK t δ (by simp) ht (Nat.odd_iff.2 hodd) hξK
  have hC_eq : ∀ d bd,bchCode Z2 ξK 2 n d bd = bchCode Z2 ξ 2 n d bd:=by
   intro d bd;ext c
   simp only[bchCode,Submodule.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,Set.mem_setOf_eq]
   refine forall₂_congr fun i _=>?_
   have heq:K.val (∑ j:Fin n,algebraMap Z2 K (c j)*(ξK^i)^(j:ℕ))=∑ j:Fin n,algebraMap Z2 AC2 (c j)*(ξ^i)^(j:ℕ):=by
    simp[map_sum,ξK]
   rw[← heq,map_eq_zero_iff K.val K.val.injective]
  dsimp only at hres
  rw[hC_eq δ 1,hC_eq (δ+1) 0] at hres
  exact hres
 have hd1_:∀ (ξ:AC2),PR ξ n →
   bchDim n δ 1=Module.finrank Z2 (BC2 ξ 2 n δ 1):=fun ξ hξ=>by
  rw[frb hno ξ hξ,bchDim,deq n δ 1 (Or.inr le_rfl)]
 have hd0_:∀ (ξ:AC2),PR ξ n →
   bchDim n (δ+1) 0=Module.finrank Z2 (BC2 ξ 2 n (δ+1) 0):=fun ξ hξ=>by
  rw[frb hno ξ hξ,bchDim,deq n (δ+1) 0 (Or.inl (by omega))]
 have hdo:2≤δ∨1≤(1:ℕ):=Or.inr le_rfl
 have f1 {k:ℕ} {dist:ℕ} (hk0:(Module.finrank Z2 (BC2 ξ0 2 n δ 1):ℤ)=(k:ℤ))
   (hd:∀ xi,PR xi n→MD (BC2 xi 2 n δ 1) dist) :
   bchDim n δ 1=k∧∀ xi,PR xi n→∀ v:Fin n→ZMod 2,v ≠ 0 →
    (∀ j ∈ definingSet n δ 1,EV n v (xi ^ j)=0)→dist≤hammingWeight n v:=
  ⟨by rw[hd1_ ξ0 hξ0];exact_mod_cast hk0,fun xi hxi=>(mdIff hdo xi).1 (hd xi hxi)⟩
 have f0 {k:ℕ} {dist:ℕ} (hk0:(Module.finrank Z2 (BC2 ξ0 2 n (δ+1) 0):ℤ)=(k:ℤ))
   (hd:∀ xi,PR xi n→MD (BC2 xi 2 n (δ+1) 0) dist) :
   bchDim n (δ+1) 0=k∧∀ xi,PR xi n→∀ v:Fin n→ZMod 2,v ≠ 0 →
    (∀ j ∈ definingSet n (δ+1) 0,EV n v (xi ^ j)=0)→dist≤hammingWeight n v:=
  ⟨by rw[hd0_ ξ0 hξ0];exact_mod_cast hk0,fun xi hxi=>(mdIff (Or.inl (by omega)) xi).1 (hd xi hxi)⟩
 have hb_:δ≤b→mm*δ≤2 ^ mm:=fun hdb=>(Nat.mul_le_mul_left mm hdb).trans hmb
 have hb1_:δ≤b→mm*δ≤n:=fun hdb=>(hb_ hdb).trans (Nat.le_succ _)
 have p0:=F ξ0 hξ0
 have e1:nOf t=n:=rfl;have e2:mOf t=mm:=rfl;have e3:twoPowMOf t=2^mm:=rfl;have e4:bOf t=b:=rfl
 constructor
 · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   · intro hc;exact f1 (by rw[e1,e2,cz1 (hb1_ (lb.1 hc.2))];exact (p0.1.1 hc).1) fun x hx=>((F x hx).1.1 hc).2
   · intro hc;exact f1 (by rw[e1,e2,cz1 (hb1_ (lb.2.1 hc.2))];exact (p0.1.2.1 hc).1) fun x hx=>((F x hx).1.2.1 hc).2
   · intro hc;exact f1 (by rw[e1,e2,cz1 (hb1_ (lb.2.2.2.1 hc.2))];exact (p0.1.2.2.1 hc).1) fun x hx=>((F x hx).1.2.2.1 hc).2
   · intro hc;exact f1 (by rw[e1,e2,cz1 (hb1_ (lb.2.2.2.2 hc.2))];exact (p0.1.2.2.2.1 hc).1) fun x hx=>((F x hx).1.2.2.2.1 hc).2
   · intro hc;exact f1 (by rw[e1,e2,e4,cz1 (hmb.trans (Nat.le_succ _))];exact (p0.1.2.2.2.2.1 hc).1) fun x hx=>((F x hx).1.2.2.2.2.1 hc).2
   · intro i hi1 hi4 hc;interval_cases i
     · have hc':d2 t+2≤δ∧δ≤d1 t:=by simpa[deltaAt,de1,de2] using hc
       exact f1 (by exact_mod_cast (p0.1.2.2.2.2.2.1 hc').1) fun x hx=>by simpa[deltaAt,de1] using ((F x hx).1.2.2.2.2.2.1 hc').2
     · have hc':d3 t+2≤δ∧δ≤d2 t:=by simpa[deltaAt,de2,de3] using hc
       exact f1 (by have q:=(p0.1.2.2.2.2.2.2.1 hc').1;dsimp[mOf,mm] at *;linarith) fun x hx=>by simpa[deltaAt,de2] using ((F x hx).1.2.2.2.2.2.2.1 hc').2
     · have hc':d4 t+2≤δ∧δ≤d3 t:=by simpa[deltaAt,de3,de4] using hc
       exact f1 (by have q:=(p0.1.2.2.2.2.2.2.2.1 hc').1;dsimp[mOf,mm] at *;linarith) fun x hx=>by simpa[deltaAt,de3] using ((F x hx).1.2.2.2.2.2.2.2.1 hc').2
     · have hc':d5 t+2≤δ∧δ≤d4 t:=by simpa[deltaAt,de4,de5] using hc
       exact f1 (by have q:=(p0.1.2.2.2.2.2.2.2.2.1 hc').1;dsimp[mOf,mm] at *;linarith) fun x hx=>by simpa[deltaAt,de4] using ((F x hx).1.2.2.2.2.2.2.2.2.1 hc').2
   · intro hc;rw[← de1] at hc
     exact f1 (by exact_mod_cast (p0.1.2.2.2.2.2.2.2.2.2 hc).1) fun x hx=>((F x hx).1.2.2.2.2.2.2.2.2.2 hc).2.1
 · refine ⟨?_,?_,?_,?_,?_,?_⟩
   · intro hc;exact f0 (by rw[e3,e2,cz0 (hb_ (lb.1 hc.2))];exact (p0.2.1 hc).1) fun x hx=>((F x hx).2.1 hc).2
   · intro hc;exact f0 (by rw[e3,e2,cz0 (hb_ (lb.2.2.1 hc.2))];exact (p0.2.2.1 hc).1) fun x hx=>((F x hx).2.2.1 hc).2
   · intro hc;exact f0 (by rw[e3,e2,cz0 (hb_ (lb.2.2.2.1 hc.2))];exact (p0.2.2.2.1 hc).1) fun x hx=>((F x hx).2.2.2.1 hc).2
   · intro hc;exact f0 (by rw[e3,e2,cz0 (hb_ (lb.2.2.2.2 hc.2))];exact (p0.2.2.2.2.1 hc).1) fun x hx=>((F x hx).2.2.2.2.1 hc).2
   · intro hc;exact f0 (by rw[e3,e2,e4,cz0 hmb];exact (p0.2.2.2.2.2.1 hc).1) fun x hx=>((F x hx).2.2.2.2.2.1 hc).2
   · intro i hi1 hi4 hc;interval_cases i
     · have hc':d2 t+2≤δ∧δ≤d1 t:=by simpa[deltaAt,de1,de2] using hc
       exact f0 (by exact_mod_cast (p0.2.2.2.2.2.2.1 hc').1) fun x hx=>by simpa[deltaAt,de1] using ((F x hx).2.2.2.2.2.2.1 hc').2
     · have hc':d3 t+2≤δ∧δ≤d2 t:=by simpa[deltaAt,de2,de3] using hc
       exact f0 (by have q:=(p0.2.2.2.2.2.2.2.1 hc').1;dsimp[mOf,mm] at *;linarith) fun x hx=>by simpa[deltaAt,de2] using ((F x hx).2.2.2.2.2.2.2.1 hc').2
     · have hc':d4 t+2≤δ∧δ≤d3 t:=by simpa[deltaAt,de3,de4] using hc
       exact f0 (by have q:=(p0.2.2.2.2.2.2.2.2.1 hc').1;dsimp[mOf,mm] at *;linarith) fun x hx=>by simpa[deltaAt,de3] using ((F x hx).2.2.2.2.2.2.2.2.1 hc').2
     · have hc':d5 t+2≤δ∧δ≤d4 t:=by simpa[deltaAt,de4,de5] using hc
       exact f0 (by have q:=(p0.2.2.2.2.2.2.2.2.2 hc').1;dsimp[mOf,mm] at *;linarith) fun x hx=>by simpa[deltaAt,de4] using ((F x hx).2.2.2.2.2.2.2.2.2 hc').2
private abbrev N2 (t:ℕ):=2^(8*t+4)+1
private lemma ckz (a b c:ℕ):((2*b*a+c:ℕ):ℤ)=(2*a:ℤ)*(b:ℤ)+(c:ℤ):=by push_cast;ring
private lemma g1_ {F:Type} [Field F] [Fintype F] [DecidableEq F] {n δ k dist:ℕ}
  {C1:Submodule F (Fin n→F)} {ζ1:AC2} (hζ1:PR ζ1 n)
  (hd1_:Module.finrank F C1=bchDim n δ 1) (hge1:∀ d,MD C1 d↔MD (BC2 ζ1 2 n δ 1) d)
  (hp:bchParameters n δ 1 k dist) {k':ℤ} (he:(k:ℤ)=k'):
  (Module.finrank F C1:ℤ)=k'∧MD C1 dist:=
 ⟨(congrArg (fun x:ℕ=>(x:ℤ)) (hd1_.trans hp.1)).trans he,(hge1 dist).2 ((mdIff (Or.inr le_rfl) ζ1).2 (hp.2 ζ1 hζ1))⟩
private lemma g0_ {F:Type} [Field F] [Fintype F] [DecidableEq F] {n δ k dist:ℕ}
  {C0:Submodule F (Fin n→F)} {ζ0:AC2} (hζ0:PR ζ0 n) (hδ1:1≤δ)
  (hd0_:Module.finrank F C0=bchDim n (δ+1) 0) (hge0:∀ d,MD C0 d↔MD (BC2 ζ0 2 n (δ+1) 0) d)
  (hp:bchParameters n (δ+1) 0 k dist) {k':ℤ} (he:(k:ℤ)=k'):
  (Module.finrank F C0:ℤ)=k'∧MD C0 dist:=
 ⟨(congrArg (fun x:ℕ=>(x:ℤ)) (hd0_.trans hp.1)).trans he,(hge0 dist).2 ((mdIff (Or.inl (by omega)) ζ0).2 (hp.2 ζ0 hζ0))⟩
private lemma mpr_n1 {F:Type} [Field F] [Fintype F] [DecidableEq F] {t δ:ℕ} {C1:Submodule F (Fin (N2 t)→F)}
 (ht:1≤t) {ζ1:AC2} (hζ1:PR ζ1 (N2 t)) (hd1_:Module.finrank F C1=bchDim (N2 t) δ 1)
 (hge1:∀ d,MD C1 d↔MD (BC2 ζ1 2 (N2 t) δ 1) d) (hnar:narrowConclusion t δ) :
 let mm:=8*t+4;let n:=N2 t;let b:=2^(4*t+3)+2^(4*t+2)+2^(4*t+1);let k1:ℤ:=(Module.finrank F C1:ℤ)
 (2^(4*t+2)+3≤δ∧δ≤2^(4*t+3)-5→k1=(n:ℤ)-(mm:ℤ)*(δ:ℤ)+3*(mm:ℤ)∧MD C1 δ)∧
 (2^(4*t+3)+5≤δ∧δ≤2^(4*t+3)+2^(4*t+1)-3→k1=(n:ℤ)-(mm:ℤ)*(δ:ℤ)+11*(mm:ℤ)∧MD C1 δ)∧
 (2^(4*t+3)+2^(4*t+1)+3≤δ∧δ≤2^(4*t+3)+2^(4*t+2)-3→k1=(n:ℤ)-(mm:ℤ)*(δ:ℤ)+15*(mm:ℤ)∧MD C1 δ)∧
 (2^(4*t+3)+2^(4*t+2)+5≤δ∧δ≤b-3→k1=(n:ℤ)-(mm:ℤ)*(δ:ℤ)+21*(mm:ℤ)∧MD C1 δ)∧
 (b-1≤δ∧δ≤b+3→k1=(n:ℤ)-(mm:ℤ)*(b:ℤ)+22*(mm:ℤ)∧MD C1 (b+3)):=by
 intro mm n b k1
 have hmb:mm*b≤2^mm:=mb_le ht
 have hb1 (h:δ≤b):mm*δ≤n:=((Nat.mul_le_mul_left mm h).trans hmb).trans (Nat.le_succ _)
 exact ⟨fun hc=>g1_ hζ1 hd1_ hge1 (hnar.1 hc) (cz1 (hb1 (lb.1 hc.2))),
  fun hc=>g1_ hζ1 hd1_ hge1 (hnar.2.1 hc) (cz1 (hb1 (lb.2.1 hc.2))),
  fun hc=>g1_ hζ1 hd1_ hge1 (hnar.2.2.1 hc) (cz1 (hb1 (lb.2.2.2.1 hc.2))),
  fun hc=>g1_ hζ1 hd1_ hge1 (hnar.2.2.2.1 hc) (cz1 (hb1 (lb.2.2.2.2 hc.2))),
  fun hc=>g1_ hζ1 hd1_ hge1 (hnar.2.2.2.2.1 hc) (cz1 (hmb.trans (Nat.le_succ _)))⟩
private lemma mpr_n2 {F:Type} [Field F] [Fintype F] [DecidableEq F] {t δ:ℕ} {C1:Submodule F (Fin (N2 t)→F)}
 (hno:N2 t%2=1) {ζ1:AC2} (hζ1:PR ζ1 (N2 t)) (hd1_:Module.finrank F C1=bchDim (N2 t) δ 1)
 (hge1:∀ d,MD C1 d↔MD (BC2 ζ1 2 (N2 t) δ 1) d)
 (hhas1:∀ d,hasMinDist C1 d↔hasMinDist (BC2 ζ1 2 (N2 t) δ 1) d) (hnar:narrowConclusion t δ) :
 let mm:=8*t+4;let n:=N2 t;let k1:ℤ:=(Module.finrank F C1:ℤ)
 (d2 t+2≤δ∧δ≤d1 t→k1=9∧MD C1 (d1 t))∧(d3 t+2≤δ∧δ≤d2 t→k1=2*(mm:ℤ)+9∧MD C1 (d2 t))∧
 (d4 t+2≤δ∧δ≤d3 t→k1=4*(mm:ℤ)+9∧MD C1 (d3 t))∧(d5 t+2≤δ∧δ≤d4 t→k1=6*(mm:ℤ)+9∧MD C1 (d4 t))∧
 (d1 t+2≤δ∧δ≤n→k1=1∧hasMinDist C1 n):=by
 intro mm n k1
 exact ⟨fun hc=>g1_ hζ1 hd1_ hge1 (by simpa[deltaAt,de1,nOf,N2] using hnar.2.2.2.2.2.1 1 le_rfl (by decide) (by simpa[deltaAt,de1,de2] using hc)) (by norm_num),
  fun hc=>g1_ hζ1 hd1_ hge1 (by simpa[deltaAt,de2,nOf,N2] using hnar.2.2.2.2.2.1 2 (by decide) (by decide) (by simpa[deltaAt,de2,de3] using hc)) (by simpa[mOf,mm] using ckz 1 mm 9),
  fun hc=>g1_ hζ1 hd1_ hge1 (by simpa[deltaAt,de3,nOf,N2] using hnar.2.2.2.2.2.1 3 (by decide) (by decide) (by simpa[deltaAt,de3,de4] using hc)) (by simpa[mOf,mm] using ckz 2 mm 9),
  fun hc=>g1_ hζ1 hd1_ hge1 (by simpa[deltaAt,de4,nOf,N2] using hnar.2.2.2.2.2.1 4 (by decide) le_rfl (by simpa[deltaAt,de4,de5] using hc)) (by simpa[mOf,mm] using ckz 3 mm 9),
  fun hc=>by
   rw[show d1 t=delta1 t from de1 t] at hc;obtain ⟨hk,hd⟩:=hnar.2.2.2.2.2.2 hc
   exact ⟨(congrArg (fun x:ℕ=>(x:ℤ)) (hd1_.trans hk)).trans (by norm_num),(hhas1 n).2 ((hmd1 hno hc.2 ζ1 hζ1).2 ((mdIff (Or.inr le_rfl) ζ1).2 (hd ζ1 hζ1)))⟩⟩
private lemma mpr_m1 {F:Type} [Field F] [Fintype F] [DecidableEq F] {t δ:ℕ} {C0:Submodule F (Fin (N2 t)→F)}
 (ht:1≤t) (hδ1:1≤δ) {ζ0:AC2} (hζ0:PR ζ0 (N2 t)) (hd0_:Module.finrank F C0=bchDim (N2 t) (δ+1) 0)
 (hge0:∀ d,MD C0 d↔MD (BC2 ζ0 2 (N2 t) (δ+1) 0) d) (hnon:nonNarrowConclusion t δ) :
 let mm:=8*t+4;let b:=2^(4*t+3)+2^(4*t+2)+2^(4*t+1);let k0:ℤ:=(Module.finrank F C0:ℤ)
 (2^(4*t+2)+3≤δ∧δ≤2^(4*t+3)-5→k0=(2:ℤ)^mm-(mm:ℤ)*(δ:ℤ)+3*(mm:ℤ)∧MD C0 (2*δ))∧
 (2^(4*t+3)+5≤δ∧δ≤2^(4*t+3)+2^(4*t+1)-5→k0=(2:ℤ)^mm-(mm:ℤ)*(δ:ℤ)+11*(mm:ℤ)∧MD C0 (2*δ))∧
 (2^(4*t+3)+2^(4*t+1)+3≤δ∧δ≤2^(4*t+3)+2^(4*t+2)-3→k0=(2:ℤ)^mm-(mm:ℤ)*(δ:ℤ)+15*(mm:ℤ)∧MD C0 (2*δ))∧
 (2^(4*t+3)+2^(4*t+2)+5≤δ∧δ≤b-3→k0=(2:ℤ)^mm-(mm:ℤ)*(δ:ℤ)+21*(mm:ℤ)∧MD C0 (2*δ))∧
 (b-1≤δ∧δ≤b+3→k0=(2:ℤ)^mm-(mm:ℤ)*(b:ℤ)+22*(mm:ℤ)∧MD C0 (2*(b+3))):=by
 intro mm b k0
 have hmb:mm*b≤2^mm:=mb_le ht
 have hb0 (h:δ≤b):mm*δ≤2^mm:=(Nat.mul_le_mul_left mm h).trans hmb
 exact ⟨fun hc=>g0_ hζ0 hδ1 hd0_ hge0 (hnon.1 hc) (cz0 (hb0 (lb.1 hc.2))),
  fun hc=>g0_ hζ0 hδ1 hd0_ hge0 (hnon.2.1 hc) (cz0 (hb0 (lb.2.2.1 hc.2))),
  fun hc=>g0_ hζ0 hδ1 hd0_ hge0 (hnon.2.2.1 hc) (cz0 (hb0 (lb.2.2.2.1 hc.2))),
  fun hc=>g0_ hζ0 hδ1 hd0_ hge0 (hnon.2.2.2.1 hc) (cz0 (hb0 (lb.2.2.2.2 hc.2))),
  fun hc=>g0_ hζ0 hδ1 hd0_ hge0 (hnon.2.2.2.2.1 hc) (cz0 hmb)⟩
private lemma mpr_m2 {F:Type} [Field F] [Fintype F] [DecidableEq F] {t δ:ℕ} {C0:Submodule F (Fin (N2 t)→F)}
 (hδ1:1≤δ) {ζ0:AC2} (hζ0:PR ζ0 (N2 t)) (hd0_:Module.finrank F C0=bchDim (N2 t) (δ+1) 0)
 (hge0:∀ d,MD C0 d↔MD (BC2 ζ0 2 (N2 t) (δ+1) 0) d) (hnon:nonNarrowConclusion t δ) :
 let mm:=8*t+4;let k0:ℤ:=(Module.finrank F C0:ℤ)
 (d2 t+2≤δ∧δ≤d1 t→k0=8∧MD C0 (2*d1 t))∧(d3 t+2≤δ∧δ≤d2 t→k0=2*(mm:ℤ)+8∧MD C0 (2*d2 t))∧
 (d4 t+2≤δ∧δ≤d3 t→k0=4*(mm:ℤ)+8∧MD C0 (2*d3 t))∧(d5 t+2≤δ∧δ≤d4 t→k0=6*(mm:ℤ)+8∧MD C0 (2*d4 t)):=by
 intro mm k0
 exact ⟨fun hc=>g0_ hζ0 hδ1 hd0_ hge0 (by simpa[deltaAt,de1,nOf,N2] using hnon.2.2.2.2.2 1 le_rfl (by decide) (by simpa[deltaAt,de1,de2] using hc)) (by norm_num),
  fun hc=>g0_ hζ0 hδ1 hd0_ hge0 (by simpa[deltaAt,de2,nOf,N2] using hnon.2.2.2.2.2 2 (by decide) (by decide) (by simpa[deltaAt,de2,de3] using hc)) (by simpa[mOf,mm] using ckz 1 mm 8),
  fun hc=>g0_ hζ0 hδ1 hd0_ hge0 (by simpa[deltaAt,de3,nOf,N2] using hnon.2.2.2.2.2 3 (by decide) (by decide) (by simpa[deltaAt,de3,de4] using hc)) (by simpa[mOf,mm] using ckz 2 mm 8),
  fun hc=>g0_ hζ0 hδ1 hd0_ hge0 (by simpa[deltaAt,de4,nOf,N2] using hnon.2.2.2.2.2 4 (by decide) le_rfl (by simpa[deltaAt,de4,de5] using hc)) (by simpa[mOf,mm] using ckz 3 mm 8)⟩
private lemma sol_mpr:Audit.A3722s24.claim_1→Audit.A3722.claim_24:=
 fun h F K _ _ _ _ _ _ ξ t δ hcard ht hodd hξ => by
  have hno:N2 t%2=1:=odd_pow2_add1 (8*t+4) (by omega)
  have hδ1:1≤δ:=by cases hodd;omega
  obtain ⟨hnar,hnon⟩:=h t δ ht (Nat.odd_iff.1 hodd)
  obtain ⟨ζ1,hζ1,hd1_,hge1,hhas1⟩:=bch_tr F K ξ (d:=δ) (b:=1) hcard hno (Or.inr le_rfl) hξ
  obtain ⟨ζ0,hζ0,hd0_,hge0,_⟩:=bch_tr F K ξ (d:=δ+1) (b:=0) hcard hno (Or.inl (by omega)) hξ
  have a1:=mpr_n1 ht hζ1 hd1_ hge1 hnar;have a2:=mpr_n2 hno hζ1 hd1_ hge1 hhas1 hnar
  have b1:=mpr_m1 ht hδ1 hζ0 hd0_ hge0 hnon;have b2:=mpr_m2 hδ1 hζ0 hd0_ hge0 hnon
  exact ⟨⟨a1.1,a1.2.1,a1.2.2.1,a1.2.2.2.1,a1.2.2.2.2,a2.1,a2.2.1,a2.2.2.1,a2.2.2.2.1,a2.2.2.2.2⟩,
   ⟨b1.1,b1.2.1,b1.2.2.1,b1.2.2.2.1,b1.2.2.2.2,b2.1,b2.2.1,b2.2.2.1,b2.2.2.2⟩⟩
theorem solution:Audit.A3722.claim_24↔Audit.A3722s24.claim_1:=⟨sol_mp,sol_mpr⟩

end Sub.S3722s24
