import Mathlib
import Audit.A2920

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8178

open Audit.A2920

open Finset

variable {a b c f g u m t z p : ℕ}

structure RowData (a b c f g : ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hf : 0 < f
  hg : 0 < g
  cop : a.Coprime b
  shift : c+a*g=b*f
  gap : 2*g ≤ f
  wide : 5*a ≤ 2*b

abbrev TripleN := Σ _x : ℕ, Σ _y : ℕ, ℕ
abbrev CellN := Σ _t : ℕ, ℕ

def rawSols (a b c m : ℕ) : Finset TripleN :=
  (range (m/a+1)).sigma (fun x => (range ((m-a*x)/b+1)).sigma (fun y =>
    (range ((m-a*x-b*y)/c+1)).filter (fun z => m-a*x-b*y-c*z=0)))

theorem solCard (h : RowData a b c f g) (m : ℕ) :
    repCount [a,b,c] m = (rawSols a b c m).card := by
  simp only [repCount,h.ha.ne',h.hb.ne',h.hc.ne',ite_false,rawSols,card_sigma,card_filter]

theorem solMem (h : RowData a b c f g) (x y z : ℕ) :
    (⟨x,⟨y,z⟩⟩:TripleN) ∈ rawSols a b c m ↔ a*x+b*y+c*z=m := by
  simp only [rawSols,mem_sigma,mem_filter,mem_range,Nat.lt_succ_iff,
    Nat.le_div_iff_mul_le h.ha,Nat.le_div_iff_mul_le h.hb,Nat.le_div_iff_mul_le h.hc]
  rw [mul_comm x a,mul_comm y b,mul_comm z c]
  omega

def encodeCell (a f : ℕ) (x : TripleN) : CellN := ⟨(x.2.1+f*x.2.2)/a,x.2.2⟩

def amount (a b g u t z : ℕ) : ℤ :=
  ((u:ℤ)+a*t)*b-(a:ℤ)*g*z

theorem amountEq (h : RowData a b c f g) {y : ℕ} (he : y+f*z = u+a*t) :
    amount a b g u t z = ((b*y+c*z:ℕ):ℤ) := by
  have h₁ := congrArg (Nat.cast : ℕ → ℤ) h.shift
  have h₂ := congrArg (Nat.cast : ℕ → ℤ) he
  unfold amount
  push_cast at *
  linear_combination -(z:ℤ)*h₁ - (b:ℤ)*h₂

theorem amountCong (a b g u t z : ℕ) :
    (a:ℤ) ∣ amount a b g u t z - (u:ℤ)*b := by
  refine ⟨(t:ℤ)*b-g*z,?_⟩
  unfold amount
  ring

theorem rowEq (h : RowData a b c f g) (hu : u < a) (hn : (a:ℤ) ∣ (m:ℤ)-u*b)
    {x y z : ℕ} (hx : a*x+b*y+c*z=m) : y+f*z = u+a*((y+f*z)/a) := by
  have hc : a*x + b*(y+f*z) = m+a*(g*z) := by
    rw [← hx]
    calc
      _ = a*x+b*y+b*f*z := by ring
      _ = _ := by rw [← h.shift];ring
  have hm : (y+f*z) ≡ u [MOD a] := by
    apply Nat.ModEq.cancel_left_of_coprime h.cop
    have he : b*(y+f*z) ≡ m [MOD a] := by
      have ht := congrArg (fun v => v%a) hc
      simpa only [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mul_add_mod_self_left] using ht
    apply he.trans
    rw [Nat.modEq_iff_dvd,Nat.cast_mul,mul_comm (b:ℤ),← dvd_neg,neg_sub]
    exact hn
  have hv : (y+f*z)%a = u := Eq.trans hm (Nat.mod_eq_of_lt hu)
  simpa only [hv] using (Nat.mod_add_div (y+f*z) a).symm

theorem cellInj (h : RowData a b c f g) (hu : u<a) (hn : (a:ℤ) ∣ (m:ℤ)-u*b) :
    Set.InjOn (encodeCell a f) ↑(rawSols a b c m) := by
  rintro ⟨x,⟨y,z⟩⟩ hx ⟨X,⟨Y,Z⟩⟩ hX he
  have hz : z=Z := congrArg Sigma.snd he
  subst Z
  have ht : (y+f*z)/a = (Y+f*z)/a := congrArg Sigma.fst he
  have h₁ := (solMem h x y z).mp hx
  have h₂ := (solMem h X Y z).mp hX
  have hy := rowEq h hu hn h₁
  rw [ht,← rowEq h hu hn h₂] at hy
  have : y=Y := Nat.add_right_cancel hy
  subst Y
  have : x=X := Nat.mul_left_cancel h.ha (by omega)
  subst X
  rfl

theorem hitCell (h : RowData a b c f g) (hu : u<a) (hn : (a:ℤ) ∣ (m:ℤ)-u*b) :
    (⟨t,z⟩:CellN) ∈ (rawSols a b c m).image (encodeCell a f) ↔
      f*z ≤ u+a*t ∧ amount a b g u t z ≤ m := by
  constructor
  · rintro hh
    obtain ⟨⟨x,⟨y,w⟩⟩,hx,he⟩ := mem_image.mp hh
    have hz : w=z := congrArg Sigma.snd he
    subst w
    have ht : (y+f*z)/a = t := congrArg Sigma.fst he
    have h₁ := (solMem h x y z).mp hx
    have hy := rowEq h hu hn h₁
    rw [ht] at hy
    rw [amountEq h hy]
    omega
  · rintro ⟨hf,hm⟩
    let y := u+a*t-f*z
    have hy : y+f*z=u+a*t := Nat.sub_add_cancel hf
    have hd := dvd_sub hn (amountCong a b g u t z)
    rw [sub_sub_sub_cancel_right] at hd
    obtain ⟨x,hx⟩ := hd
    have hx' : 0 ≤ x := nonneg_of_mul_nonneg_right
      (by rw [← hx];exact sub_nonneg.mpr hm) (by exact_mod_cast h.ha : (0:ℤ) < a)
    rw [amountEq h hy] at hx
    apply mem_image.mpr
    refine ⟨⟨x.toNat,⟨y,z⟩⟩,(solMem h _ _ _).mpr ?_,?_⟩
    · zify
      rw [Int.toNat_of_nonneg hx']
      push_cast at hx
      linarith
    · change (⟨(y+f*z)/a,z⟩:CellN)=_
      rw [hy,Nat.add_mul_div_left _ _ h.ha,Nat.div_eq_of_lt hu,zero_add]

-- Within a row the amounts decrease as z increases. Through the
-- fourth layer, every later row is more expensive than the entire row.
theorem rowStrict (h : RowData a b c f g) (hu : u<a) {j w : ℕ}
    (hj : j ≤ 3) (ht : j < t) (hz : f*z ≤ u+a*t) :
    amount a b g u j w < amount a b g u t z := by
  have hg : 2*g*z ≤ f*z := Nat.mul_le_mul_right _ h.gap
  have hw : (t-j)*(5*a) ≤ (t-j)*(2*b) := Nat.mul_le_mul_left _ h.wide
  have h₁ : (t+1)*a ≤ 5*(t-j)*a := Nat.mul_le_mul_right _ (by omega)
  zify at hg hw h₁ hu hz
  rw [Nat.cast_sub ht.le] at hw h₁
  have h₂ : (g:ℤ)*z < ((t:ℤ)-j)*b := by linarith
  have h₃ := mul_lt_mul_of_pos_left h₂ (show (0:ℤ)<a by exact_mod_cast h.ha)
  unfold amount
  linarith only [h₃,show (0:ℤ) ≤ a*g*w by positivity]

def cutRows (a f u t z : ℕ) : Finset CellN :=
  (range (t+1)).sigma fun j => Icc (if j=t then z else 0) ((u+a*j)/f)

def isSlot (a f p u t z : ℕ) : Prop :=
  t ≤ 3 ∧ z ≤ (u+a*t)/f ∧ (∑ j ∈ range (t+1), (u+a*j)/f) + t = p+z

theorem cutCard (hs : isSlot a f p u t z) : (cutRows a f u t z).card = p+1 := by
  obtain ⟨_,hz,he⟩ := hs
  rw [sum_range_succ] at he
  rw [cutRows,card_sigma,sum_range_succ,Nat.card_Icc,ite_eq_left rfl]
  have h : (∑ j ∈ range t, (Icc (if j=t then z else 0) ((u+a*j)/f)).card)
      = ∑ j ∈ range t, ((u+a*j)/f+1) := by
    refine sum_congr rfl ?_
    intro j hj
    rw [ite_eq_right (mem_range.mp hj).ne,Nat.card_Icc,Nat.sub_zero]
  rw [h,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  omega

theorem cutMem (h : RowData a b c f g) (hu : u<a) (hs : isSlot a f p u t z)
    {j w : ℕ} (hw : f*w ≤ u+a*j) :
    (⟨j,w⟩:CellN) ∈ cutRows a f u t z ↔
      amount a b g u j w ≤ amount a b g u t z := by
  have hz := (Nat.le_div_iff_mul_le h.hf).mp hs.2.1
  rw [mul_comm] at hz
  have h₀ : w ≤ (u+a*j)/f := (Nat.le_div_iff_mul_le h.hf).mpr (by rwa [mul_comm w f])
  simp only [cutRows,mem_sigma,mem_range,mem_Icc,h₀,and_true]
  rcases lt_trichotomy j t with hj|hj|hj
  · have hk := rowStrict (w:=w) h hu (hj.le.trans hs.1) hj hz
    rw [ite_eq_right hj.ne]
    exact iff_of_true ⟨by omega,Nat.zero_le _⟩ hk.le
  · subst j
    rw [ite_eq_left rfl,and_iff_right (Nat.lt_succ_self _)]
    unfold amount
    rw [sub_le_sub_iff_left,mul_le_mul_iff_right₀ (by
      exact_mod_cast Nat.mul_pos h.ha h.hg : (0:ℤ)<a*g)]
    exact_mod_cast Iff.rfl
  · have hk := rowStrict (w:=z) h hu hs.1 hj hw
    exact iff_of_false (fun h₁ => by omega) (not_le_of_gt hk)

theorem atLevel (h : RowData a b c f g) (hu : u<a) (hn : (a:ℤ) ∣ (m:ℤ)-u*b)
    (hs : isSlot a f p u t z) :
    repCount [a,b,c] m ≤ p ↔ (m:ℤ) < amount a b g u t z := by
  let S := (rawSols a b c m).image (encodeCell a f)
  have hc : S.card = repCount [a,b,c] m :=
    (card_image_of_injOn (cellInj h hu hn)).trans (solCard h m).symm
  rw [← hc]
  constructor
  · intro hcard
    by_contra! he
    have hsub : cutRows a f u t z ⊆ S := by
      rintro ⟨j,w⟩ hw
      have ht := (mem_Icc.mp (mem_sigma.mp hw).2).2
      have hf : f*w ≤ u+a*j := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le h.hf).mp ht
      exact (hitCell h hu hn).mpr ⟨hf,((cutMem h hu hs hf).mp hw).trans he⟩
    have ht := card_le_card hsub
    rw [cutCard hs] at ht
    omega
  · intro he
    have hsub : S ⊆ (cutRows a f u t z).erase ⟨t,z⟩ := by
      rintro ⟨j,w⟩ hw
      obtain ⟨hf,hh⟩ := (hitCell h hu hn).mp hw
      apply mem_erase.mpr
      refine ⟨?_,(cutMem h hu hs hf).mpr (hh.trans he.le)⟩
      intro h'
      have eq : amount a b g u j w = amount a b g u t z :=
        congrArg (fun x : CellN => amount a b g u x.1 x.2) h'
      exact (not_lt.mpr hh) (he.trans_eq eq.symm)
    have hz : (⟨t,z⟩:CellN) ∈ cutRows a f u t z := by
      simp only [cutRows,mem_sigma,mem_range,mem_Icc,ite_true]
      exact ⟨Nat.lt_succ_self _,le_rfl,hs.2.1⟩
    have ht := card_le_card hsub
    rw [card_erase_of_mem hz,cutCard hs] at ht
    omega

theorem levelZ (h : RowData a b c f g) (hu : u<a) {N : ℤ}
    (hn : (a:ℤ) ∣ N-u*b) (hs : isSlot a f p u t z) :
    repCountZ [a,b,c] N ≤ p ↔ N < amount a b g u t z := by
  unfold repCountZ
  split
  next he =>
    have h' : (a:ℤ) ∣ (N.toNat:ℤ)-u*b := by rwa [Int.toNat_of_nonneg he]
    rw [atLevel h hu h' hs,Int.toNat_of_nonneg he]
  next he =>
    have hh : f*z ≤ u+a*t := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le h.hf).mp hs.2.1
    rw [amountEq h (Nat.sub_add_cancel hh)]
    omega

theorem residueExists (h : RowData a b c f g) (N : ℤ) :
    ∃ u : ℕ, u<a ∧ (a:ℤ) ∣ N-u*b := by
  let A : ℤ := a
  let B : ℤ := b
  let X := Int.gcdA A B
  let Y := Int.gcdB A B
  have hA : 0 < A := by unfold A; exact_mod_cast h.ha
  have hi : A*X+B*Y = 1 := by
    rw [show A*X+B*Y = (Int.gcd A B:ℤ) from (Int.gcd_eq_gcd_ab _ _).symm]
    unfold A B
    rw [Int.gcd_natCast_natCast,h.cop,Int.natCast_one]
  let u := (Y*N % A).toNat
  have hu : (u:ℤ) = Y*N%A := Int.toNat_of_nonneg (Int.emod_nonneg _ hA.ne')
  have hl : (u:ℤ) < A := hu.trans_lt (Int.emod_lt_of_pos _ hA)
  refine ⟨u,by unfold A at hl; exact_mod_cast hl, X*N+B*(Y*N/A),?_⟩
  change N-(u:ℤ)*B = A*_
  rw [hu]
  linear_combination -(N*hi) - B*(Int.emod_add_mul_ediv (Y*N) A)

theorem topLevel (h : RowData a b c f g) (p : ℕ) (M : ℤ)
    (hl : ∀ u : ℕ, u<a → ∃ t z, isSlot a f p u t z ∧ amount a b g u t z ≤ M)
    (he : ∃ u t z : ℕ, u<a ∧ isSlot a f p u t z ∧ amount a b g u t z = M) :
    pFrob [a,b,c] p = M-a := by
  let S := {N : ℤ | repCountZ [a,b,c] N ≤ p}
  have h₀ : 0 < (a:ℤ) := by exact_mod_cast h.ha
  have hub (N : ℤ) (hn : N ∈ S) : N ≤ M-a := by
    obtain ⟨u,hu,hd⟩ := residueExists h N
    obtain ⟨t,z,hs,hb⟩ := hl u hu
    have hv := (levelZ h hu hd hs).mp hn
    have hh := dvd_sub (amountCong a b g u t z) hd
    rw [sub_sub_sub_cancel_right] at hh
    have := Int.le_of_dvd (sub_pos.mpr hv) hh
    omega
  obtain ⟨u,t,z,hu,hs,rfl⟩ := he
  have hm : amount a b g u t z - a ∈ S := by
    have hd : (a:ℤ) ∣ amount a b g u t z - a - u*b := by
      rw [sub_right_comm]
      exact dvd_sub (amountCong a b g u t z) (dvd_refl _)
    exact (levelZ h hu hd hs).mpr (by omega)
  change sSup S = _
  exact le_antisymm (csSup_le ⟨_,hm⟩ hub) (le_csSup ⟨_,hub⟩ hm)

def band (f w q : ℕ) := q*f ≤ w ∧ w < (q+1)*f

theorem bandDiv (_hf : 0 < f) {w q : ℕ} (h : band f w q) : w/f = q :=
  Nat.div_eq_of_lt_le h.1 h.2

theorem mkSlot1 (hf : 0 < f) (q0 q1 : ℕ)
    (h0 : band f u q0) (h1 : band f (u+a*1) q1)
    (hz : z ≤ q1) (he : q0+q1+1=p+z) : isSlot a f p u 1 z := by
  refine ⟨by decide,(bandDiv hf h1).symm ▸ hz,?_⟩
  simp only [sum_range_succ,sum_range_zero,zero_add,mul_zero,add_zero,
    bandDiv hf h0,bandDiv hf h1]
  exact he

theorem mkSlot2 (hf : 0 < f) (q0 q1 q2 : ℕ)
    (h0 : band f u q0) (h1 : band f (u+a*1) q1) (h2 : band f (u+a*2) q2)
    (hz : z ≤ q2) (he : q0+q1+q2+2=p+z) : isSlot a f p u 2 z := by
  refine ⟨by decide,(bandDiv hf h2).symm ▸ hz,?_⟩
  simp only [sum_range_succ,sum_range_zero,zero_add,mul_zero,add_zero,
    bandDiv hf h0,bandDiv hf h1,bandDiv hf h2]
  exact he

theorem mkSlot3 (hf : 0 < f) (q0 q1 q2 q3 : ℕ)
    (h0 : band f u q0) (h1 : band f (u+a*1) q1) (h2 : band f (u+a*2) q2) (h3 : band f (u+a*3) q3)
    (hz : z ≤ q3) (he : q0+q1+q2+q3+3=p+z) : isSlot a f p u 3 z := by
  refine ⟨by decide,(bandDiv hf h3).symm ▸ hz,?_⟩
  simp only [sum_range_succ,sum_range_zero,zero_add,mul_zero,add_zero,
    bandDiv hf h0,bandDiv hf h1,bandDiv hf h2,bandDiv hf h3]
  exact he

def peakAmt (a b g v t z : ℕ) : ℤ :=
  ((v:ℤ)-1+a*t)*b-(a:ℤ)*g*z

theorem amountLe {v : ℕ} (hu : u<v) :
    amount a b g u t z ≤ peakAmt a b g v t z := by
  have hv : (u:ℤ) ≤ v-1 := by omega
  unfold amount peakAmt
  gcongr

theorem amountEnd {v : ℕ} (hv : 0 < v) :
    amount a b g (v-1) t z = peakAmt a b g v t z := by
  rw [amount,peakAmt,Nat.cast_sub hv,Nat.cast_one]

theorem singlePeak (h : RowData a b c f g) (p t z : ℕ)
    (hh : ∀ u, u<a → isSlot a f p u t z) :
    pFrob [a,b,c] p = peakAmt a b g a t z - a := by
  have ha := h.ha
  exact topLevel h _ _ (fun u hu => ⟨t,z,hh u hu,amountLe hu⟩)
    ⟨a-1,t,z,by omega,hh _ (by omega),amountEnd ha⟩

theorem doublePeak (h : RowData a b c f g) (p v t z j w : ℕ)
    (hv : 0<v) (ha : v<a)
    (h₁ : ∀ u, u<v → isSlot a f p u t z)
    (h₂ : ∀ u, v≤u → u<a → isSlot a f p u j w) :
    pFrob [a,b,c] p = max (peakAmt a b g v t z) (peakAmt a b g a j w) - a := by
  apply topLevel h
  · intro u hu
    by_cases h' : u<v
    · exact ⟨t,z,h₁ u h',(amountLe h').trans (le_max_left _ _)⟩
    exact ⟨j,w,h₂ u (by omega) hu,(amountLe hu).trans (le_max_right _ _)⟩
  · cases le_total (peakAmt a b g v t z) (peakAmt a b g a j w) with
    | inl he =>
      rw [max_eq_right he]
      exact ⟨a-1,j,w,by omega,h₂ _ (by omega) (by omega),amountEnd h.ha⟩
    | inr he =>
      rw [max_eq_left he]
      exact ⟨v-1,t,z,by omega,h₁ _ (by omega),amountEnd hv⟩

theorem crossLE {x y u v : ℕ} (hx : x ≤ y) (hu : u ≤ v) :
    y*u+x*v ≤ y*v+x*u := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hu
  nlinarith [Nat.zero_le (t*r)]

-- Bound the loss from the two floor functions by twice the distance
-- from the last residue. At least one of the two gaps is a full g.
theorem floorLoss {Q R x y : ℕ} (hu : u<a) (hg : g ≤ f)
    (_hQ : Q*f < a) (_hR : R*f < 2*a)
    (h₁ : 2*(Q*f)+g ≤ 2*a) (h₂ : 2*(R*f)+g ≤ 4*a)
    (h₃ : Q*f+g ≤ a ∨ R*f+g ≤ 2*a)
    (hx : u < (x+1)*f) (hy : u+a < (y+1)*f) :
    2*(u+1)+(Q+R)*g ≤ 2*a+(x+y)*g := by
  rcases lt_trichotomy (x+R) (Q+y) with h|h|h
  · by_cases hq : x+1 ≤ Q
    · have hc := crossLE hq hg
      have ht := Nat.mul_le_mul_right g (show x+R+1 ≤ Q+y by omega)
      linarith only [h₁,hx,hc,ht]
    have hr : y+1 ≤ R ∨ Q+R ≤ x+y := by omega
    rcases hr with h'|h'
    · omega
    have ht := Nat.mul_le_mul_right g h'
    linarith
  · by_cases hq : x+1 ≤ Q
    · have hr : y+1 ≤ R := by omega
      have ht := congrArg (fun k => k*g) h
      rcases h₃ with h₃|h₃
      · linarith only [hx,h₃,ht,crossLE hq hg]
      · linarith only [hy,h₃,ht,crossLE hr hg]
    have ht := Nat.mul_le_mul_right g (show Q+R ≤ x+y by omega)
    linarith
  · by_cases hr : y+1 ≤ R
    · have hc := crossLE hr hg
      have ht := Nat.mul_le_mul_right g (show Q+y+1 ≤ x+R by omega)
      linarith only [h₂,hy,hc,ht]
    have ht := Nat.mul_le_mul_right g (show Q+R ≤ x+y by omega)
    linarith

theorem firstRowPeak (h : RowData a b c f g) (p Q R Z : ℕ)
    (hq : Q*f<a) (hq' : a ≤ (Q+1)*f) (hr : R*f<2*a) (hr' : 2*a ≤ (R+1)*f)
    (hp : Q+1=p) (hZ : Q+R+1=p+Z)
    (h₁ : 2*(Q*f)+g ≤ 2*a) (h₂ : 2*(R*f)+g ≤ 4*a)
    (h₃ : Q*f+g ≤ a ∨ R*f+g ≤ 2*a) :
    pFrob [a,b,c] p = peakAmt a b g a 1 Z - a := by
  have ha := h.ha
  apply topLevel h
  · intro u hu
    let x := u/f
    let y := (u+a)/f
    have hx : band f u x := ⟨by simpa [x] using Nat.div_mul_le_self u f,
      by simpa [x,mul_comm f] using Nat.lt_mul_div_succ u h.hf⟩
    have hy : band f (u+a) y := ⟨by simpa [y] using Nat.div_mul_le_self (u+a) f,
      by simpa [y,mul_comm f] using Nat.lt_mul_div_succ (u+a) h.hf⟩
    have hxl : x ≤ Q := by
      by_contra! hl
      have := Nat.mul_le_mul_right f (show Q+1≤x by omega)
      have := hx.1
      omega
    have hyl : Q ≤ y := (Nat.le_div_iff_mul_le h.hf).mpr (by omega)
    let z := x+y+1-p
    have hz : x+y+1 = p+z := (Nat.add_sub_of_le (hp.ge.trans
      (Nat.add_le_add_right (hyl.trans (Nat.le_add_left _ x)) 1))).symm
    refine ⟨1,z,mkSlot1 h.hf x y hx (by rwa [mul_one]) (by omega) hz,?_⟩
    have hfg : g ≤ f := by have := h.gap; omega
    have hf := floorLoss hu hfg hq hr h₁ h₂ h₃ hx.2 hy.2
    have hn : 2*(u+1)+Z*g ≤ 2*a+z*g := by
      linarith only [hf,congrArg (· * g) hz,congrArg (· * g) hZ]
    have hw : 2*a ≤ b := by have := h.wide; omega
    have hv := crossLE (show u+1 ≤ a by omega) hw
    have he : (u+1)*b + a*g*Z ≤ a*b + a*g*z := by
      linarith only [Nat.mul_le_mul_left a hn,hv]
    zify at he
    unfold amount peakAmt
    linarith only [he]
  · refine ⟨a-1,1,Z,by omega,?_,amountEnd ha⟩
    exact mkSlot1 h.hf Q R (by unfold band;omega) (by unfold band; rw [mul_one];omega)
      (by omega) hZ

theorem beyond2 (h : RowData a b c f g) (hf : 3*a ≤ f) :
    pFrob [a,b,c] 2 = peakAmt a b g a 2 0 - a := by
  apply singlePeak h
  intro u hu
  apply mkSlot2 h.hf 0 0 0 <;> first | (unfold band; omega) | omega

theorem beyond3 (h : RowData a b c f g) (hf : 4*a ≤ f) :
    pFrob [a,b,c] 3 = peakAmt a b g a 3 0 - a := by
  apply singlePeak h
  intro u hu
  apply mkSlot3 h.hf 0 0 0 0 <;> first | (unfold band; omega) | omega

theorem equal2 (h : RowData a b c f g) (hf : f=a) :
    pFrob [a,b,c] 2 = peakAmt a b g a 1 0 - a := by
  apply singlePeak h
  intro u hu
  apply mkSlot1 h.hf 0 1 <;> first | (unfold band; omega) | omega

theorem equal3 (h : RowData a b c f g) (hf : f=a) :
    pFrob [a,b,c] 3 = peakAmt a b g a 2 2 - a := by
  apply singlePeak h
  intro u hu
  apply mkSlot2 h.hf 0 1 2 <;> first | (unfold band; omega) | omega

theorem double2 (h : RowData a b c f g) (hf : f=2*a) :
    pFrob [a,b,c] 2 = peakAmt a b g a 2 1 - a := by
  apply singlePeak h
  intro u hu
  apply mkSlot2 h.hf 0 0 1 <;> first | (unfold band; omega) | omega

theorem double3 (h : RowData a b c f g) (hf : f=2*a) :
    pFrob [a,b,c] 3 = peakAmt a b g a 2 0 - a := by
  apply singlePeak h
  intro u hu
  apply mkSlot2 h.hf 0 0 1 <;> first | (unfold band; omega) | omega

theorem middle2 (h : RowData a b c f g) (hf : 2*a < f ∧ f < 3*a) :
    pFrob [a,b,c] 2 = max (peakAmt a b g (f-2*a) 2 0) (peakAmt a b g a 2 1) - a := by
  have := h.ha
  apply doublePeak h _ _ _ _ _ _ (by omega) (by omega)
  · intro u hu
    apply mkSlot2 h.hf 0 0 0 <;> first | (unfold band; omega) | omega
  · intro u hu hu'
    apply mkSlot2 h.hf 0 0 1 <;> first | (unfold band; omega) | omega

theorem middle3 (h : RowData a b c f g) (hf : 2*a < f ∧ f < 3*a) :
    pFrob [a,b,c] 3 = max (peakAmt a b g (f-2*a) 3 1) (peakAmt a b g a 2 0) - a := by
  have := h.ha
  apply doublePeak h _ _ _ _ _ _ (by omega) (by omega)
  · intro u hu
    apply mkSlot3 h.hf 0 0 0 1 <;> first | (unfold band; omega) | omega
  · intro u hu hu'
    apply mkSlot2 h.hf 0 0 1 <;> first | (unfold band; omega) | omega

theorem late3 (h : RowData a b c f g) (hf : 3*a < f ∧ f < 4*a) :
    pFrob [a,b,c] 3 = max (peakAmt a b g (f-3*a) 3 0) (peakAmt a b g a 3 1) - a := by
  have := h.ha
  apply doublePeak h _ _ _ _ _ _ (by omega) (by omega)
  · intro u hu
    apply mkSlot3 h.hf 0 0 0 0 <;> first | (unfold band; omega) | omega
  · intro u hu hu'
    apply mkSlot3 h.hf 0 0 0 1 <;> first | (unfold band; omega) | omega

theorem short2 (h : RowData a b c f g) (hf : a < f ∧ f < 2*a) :
    pFrob [a,b,c] 2 = max (peakAmt a b g (f-a) 2 1) (peakAmt a b g a 1 0) - a := by
  have := h.ha
  apply doublePeak h _ _ _ _ _ _ (by omega) (by omega)
  · intro u hu
    apply mkSlot2 h.hf 0 0 1 <;> first | (unfold band; omega) | omega
  · intro u hu hu'
    apply mkSlot1 h.hf 0 1 <;> first | (unfold band; omega) | omega

theorem short3 (h : RowData a b c f g) (hf : 3*a ≤ 2*f ∧ f < 2*a) :
    pFrob [a,b,c] 3 = max (peakAmt a b g (f-a) 2 0) (peakAmt a b g a 2 1) - a := by
  have := h.ha
  apply doublePeak h _ _ _ _ _ _ (by omega) (by omega)
  · intro u hu
    apply mkSlot2 h.hf 0 0 1 <;> first | (unfold band; omega) | omega
  · intro u hu hu'
    apply mkSlot2 h.hf 0 1 1 <;> first | (unfold band; omega) | omega

theorem amountBound (h : RowData a b c f g) {v j w : ℕ} (d : ℕ)
    (hd : u+1+a*t+d ≤ v+a*j) (hg : w*g ≤ z*g+2*d) :
    amount a b g u t z ≤ peakAmt a b g v j w := by
  have hw : 2*a ≤ b := by have := h.wide; omega
  have he : (u+1+a*t)*b+a*g*w ≤ (v+a*j)*b+a*g*z := by
    linarith only [Nat.mul_le_mul_right b hd,Nat.mul_le_mul_left a hg,Nat.mul_le_mul_left d hw]
  zify at he
  unfold amount peakAmt
  linarith

theorem shorter3 (h : RowData a b c f g) (hf : a < f ∧ 2*f+g ≤ 3*a) :
    pFrob [a,b,c] 3 = peakAmt a b g a 2 2 - a := by
  have := h.hg
  apply topLevel h
  · intro u hu
    by_cases h₁ : u+a<f
    · refine ⟨2,0,?_,amountBound h g (by omega) (by omega)⟩
      apply mkSlot2 h.hf 0 0 1 <;> first | (unfold band; omega) | omega
    by_cases h₂ : u+2*a<2*f
    · refine ⟨2,1,?_,amountBound h g (by omega) (by omega)⟩
      apply mkSlot2 h.hf 0 1 1 <;> first | (unfold band; omega) | omega
    refine ⟨2,2,?_,amountLe hu⟩
    apply mkSlot2 h.hf 0 1 2 <;> first | (unfold band; omega) | omega
  · refine ⟨a-1,2,2,by omega,?_,amountEnd h.ha⟩
    apply mkSlot2 h.hf 0 1 2 <;> first | (unfold band; omega) | omega

theorem mixed3 (h : RowData a b c f g) (hf : f+g ≤ a ∧ a+g ≤ 2*f) :
    pFrob [a,b,c] 3 = peakAmt a b g (2*f-a) 2 3 - a := by
  have := h.hg
  apply topLevel h
  · intro u hu
    by_cases h₁ : u+a<2*f
    · by_cases h₂ : u+2*a<3*f
      · refine ⟨2,2,?_,amountBound h g (by omega) (by omega)⟩
        apply mkSlot2 h.hf 0 1 2 <;> first | (unfold band; omega) | omega
      refine ⟨2,3,?_,amountLe (by omega)⟩
      apply mkSlot2 h.hf 0 1 3 <;> first | (unfold band; omega) | omega
    by_cases h₂ : u<f
    · refine ⟨1,0,?_,amountBound h (2*g) (by omega) (by omega)⟩
      apply mkSlot1 h.hf 0 2 <;> first | (unfold band; omega) | omega
    by_cases h₃ : u+a<3*f
    · refine ⟨1,1,?_,amountBound h g (by omega) (by omega)⟩
      apply mkSlot1 h.hf 1 2 <;> first | (unfold band; omega) | omega
    refine ⟨1,2,?_,amountBound h g (by omega) (by omega)⟩
    apply mkSlot1 h.hf 1 3 <;> first | (unfold band; omega) | omega
  · refine ⟨2*f-a-1,2,3,by omega,?_,amountEnd (by omega)⟩
    apply mkSlot2 h.hf 0 1 3 <;> first | (unfold band; omega) | omega

open Nat (fib)

theorem fibShiftSeq (v : ℕ → ℕ) (hv : ∀ i, v (i+2) = v i + v (i+1))
    (i k : ℕ) (hk : 2 ≤ k) : v (i+k)+v i*fib (k-2) = v (i+2)*fib k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  rw [Nat.add_sub_cancel]
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show fib (1+2) = 2 by decide,Nat.fib_one]
    have h := hv i
    have h' := hv (i+1)
    rw [show i+1+1=i+2 by omega] at h'
    rw [show i+(1+2) = i+1+2 by omega]
    omega
  | more r ih ih' =>
    have hh := hv (i+(r+2))
    rw [show i+(r+1+2) = i+(r+2)+1 by omega] at ih'
    rw [show i+(r+2+2)=i+(r+2)+2 by omega,hh,Nat.fib_add_two (n:=r+2),Nat.fib_add_two (n:=r)]
    rw [Nat.fib_add_two (n:=r)] at ih
    rw [show r+2+1 = r+1+2 by omega]
    linarith

theorem fibGap (k : ℕ) (hk : 3 ≤ k) : 2*fib (k-2) ≤ fib k := by
  have h := Nat.fib_add_two (n:=k-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at h
  have hh := Nat.fib_mono (by omega : k-2 ≤ k-2+1)
  omega

theorem fibWide (i : ℕ) (hi : 3 ≤ i) : 5*fib i ≤ 2*fib (i+2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [show n+3 = n+1+2 by omega,Nat.fib_add_two]
  have h := Nat.fib_mono (show n ≤ n+1 by omega)
  omega

theorem fibRow (i k : ℕ) (hi : 3 ≤ i) (hk : 3 ≤ k) :
    RowData (fib i) (fib (i+2)) (fib (i+k)) (fib k) (fib (k-2)) := by
  refine ⟨Nat.fib_pos.mpr (by omega),Nat.fib_pos.mpr (by omega),Nat.fib_pos.mpr (by omega),
    Nat.fib_pos.mpr (by omega),Nat.fib_pos.mpr (by omega),?_,
    fibShiftSeq fib (fun _ => Nat.fib_add_two) _ _ (by omega),fibGap _ hk,fibWide _ hi⟩
  rw [Nat.fib_add_two,Nat.coprime_self_add_right]
  exact Nat.fib_coprime_fib_succ _

theorem fibSquareGap (i : ℕ) (hi : 2 ≤ i) :
    (fib (i-2) : ℤ)*fib (i+2) - (fib i:ℤ)^2 = -(-1:ℤ)^i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hi
  clear hi
  rw [Nat.add_sub_cancel]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+2 = n+2+1 by omega,pow_succ]
    rw [show n+2+1 = n+1+2 by omega]
    have ha := Nat.fib_add_two (n:=n)
    have hb := Nat.fib_add_two (n:=n+1)
    have hc := Nat.fib_add_two (n:=n+2)
    have hd := Nat.fib_add_two (n:=n+1+2)
    rw [show n+1+1=n+2 by omega] at hb
    rw [show n+2+1=n+1+2 by omega] at hc
    rw [show n+1+2+1=n+2+2 by omega] at hd
    rw [hd,hc,hb,ha]
    rw [hc,hb,ha] at ih
    push_cast at *
    linear_combination -ih

theorem peakFormula (h : RowData a b c f g) {v d : ℕ}
    (hs : v+a*t=d+z*f)
    (he : pFrob [a,b,c] p = peakAmt a b g v t z - a) :
    pFrob [a,b,c] p = ((d:ℤ)-1)*b + z*c - a := by
  have hx := h.shift
  zify at hx hs
  rw [he,peakAmt]
  linear_combination (b:ℤ)*hs - (z:ℤ)*hx

theorem preferEarly (h : RowData a b c f g) {v : ℕ} (hv : g ≤ 2*v) (t : ℕ) :
    peakAmt a b g a t 0 ≤ peakAmt a b g v (t+1) 1 := by
  have hw : 2*a ≤ b := by have := h.wide; omega
  have he : a*g ≤ v*b := by
    linarith only [Nat.mul_le_mul_left a hv,Nat.mul_le_mul_left v hw]
  zify at he
  unfold peakAmt
  push_cast
  linarith only [he]

theorem preferLate (h : RowData a b c f g) {v : ℕ} (hv : g + 2*v ≤ 2*a) (t : ℕ) :
    peakAmt a b g v t 0 ≤ peakAmt a b g a t 1 := by
  have hw : 2*a ≤ b := by have := h.wide; omega
  have he : a*g+v*b ≤ a*b := by
    linarith only [Nat.mul_le_mul_left a hv,crossLE (by omega : v ≤ a) hw]
  zify at he
  unfold peakAmt
  push_cast
  linarith only [he]

theorem fibBounds (i : ℕ) (hi : 3 ≤ i) :
    0 < fib (i-2) ∧ fib (i-2) ≤ fib (i-1) ∧ fib (i-1) ≤ 2*fib (i-2) ∧
    fib i = fib (i-2) + fib (i-1) ∧ fib (i+1) = fib (i-1)+fib i ∧
    fib (i+2) = fib i + fib (i+1) ∧ fib (i+3) = fib (i+1)+fib (i+2) := by
  refine ⟨Nat.fib_pos.mpr (by omega),Nat.fib_mono (by omega),?_,?_,
    Nat.fib_add_one (by omega),Nat.fib_add_two,Nat.fib_add_two (n:=i+1)⟩
  · have ht := Nat.fib_add_two (n:=i-3)
    rw [show i-3+2=i-1 by omega,show i-3+1=i-2 by omega] at ht
    have := Nat.fib_mono (by omega : i-3 ≤ i-2)
    omega
  · rw [← show i-2+2=i by omega] 
    simpa only [Nat.add_sub_cancel,show i-2+2-1=i-1 by omega,show i-2+1=i-1 by omega]
      using Nat.fib_add_two (n:=i-2)

theorem fibPrev (i : ℕ) (hi : 4 ≤ i) :
    1 ≤ fib (i-3) ∧ fib (i-3) ≤ fib (i-2) ∧
    fib (i-1) = fib (i-3)+fib (i-2) ∧ fib (i-2) = fib (i-4)+fib (i-3) := by
  have h := Nat.fib_add_two (n:=i-3)
  have h' := Nat.fib_add_two (n:=i-4)
  rw [show i-3+2=i-1 by omega,show i-3+1=i-2 by omega] at h
  rw [show i-4+2=i-2 by omega,show i-4+1=i-3 by omega] at h'
  exact ⟨Nat.fib_pos.mpr (by omega),Nat.fib_mono (by omega),h,h'⟩

theorem fibPrev2 (i : ℕ) (hi : 5 ≤ i) :
    1 ≤ fib (i-4) ∧ fib (i-4) ≤ fib (i-3) ∧ fib (i-3) = fib (i-5)+fib (i-4) ∧
    fib (i-5) ≤ fib (i-4) := by
  have h := Nat.fib_add_two (n:=i-5)
  rw [show i-5+2=i-3 by omega,show i-5+1=i-4 by omega] at h
  exact ⟨Nat.fib_pos.mpr (by omega),Nat.fib_mono (by omega),h,Nat.fib_mono (by omega)⟩

theorem lucTerms (i : ℕ) : luc (i+1) = fib (i+2) + fib i := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h h' =>
    have he : luc (k+2+1) = luc (k+1+1)+luc (k+1) := rfl
    rw [he,h,h',Nat.fib_add_two (n:=k+2),Nat.fib_add_two (n:=k),show k+2+1 = k+1+2 by omega]
    omega

theorem lucFields (i : ℕ) (hi : 3 ≤ i) :
    luc i = fib i + 2*fib (i-1) ∧ luc (i+2) = 4*fib i+3*fib (i-1) ∧
    fib (i+4) = 5*fib i+3*fib (i-1) ∧ fib (i+5) = 8*fib i+5*fib (i-1) ∧
    2*fib (i-1) = fib i + fib (i-3) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fibBounds i hi
  have ha := lucTerms (i-1)
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at ha
  have hb := lucTerms (i+1)
  rw [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] at hb
  have hc : fib (i+4) = fib (i+2)+fib (i+3) := Nat.fib_add_two (n:=i+2)
  have hd : fib (i+5) = fib (i+3)+fib (i+4) := Nat.fib_add_two (n:=i+3)
  have he := Nat.fib_add_two (n:=i-3)
  rw [show i-3+2=i-1 by omega,show i-3+1=i-2 by omega] at he
  omega

theorem lucPairCop (i : ℕ) : (luc i).Coprime (luc (i+1)) := by
  induction i with
  | zero => decide
  | succ i ih =>
    change (luc (i+1)).Coprime (luc (i+1)+luc i)
    exact Nat.coprime_self_add_right.mpr ih.symm

theorem lucRow (i k : ℕ) (hi : 3 ≤ i) (hk : 3 ≤ k) :
    RowData (luc i) (luc (i+2)) (luc (i+k)) (fib k) (fib (k-2)) := by
  have hp (n : ℕ) : 0 < luc n := by
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more n hn hn' => exact add_pos hn' hn
  have hs (j) : luc (j+2) = luc j + luc (j+1) := Nat.add_comm _ _
  refine ⟨hp _,hp _,hp _,Nat.fib_pos.mpr (by omega),Nat.fib_pos.mpr (by omega),?_,
    fibShiftSeq luc hs _ _ (by omega),fibGap _ hk,?_⟩
  · rw [hs,Nat.coprime_self_add_right]; exact lucPairCop i
  · obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fibBounds i hi
    obtain ⟨ha,hb,_⟩ := lucFields i hi
    omega

theorem lucSign (i : ℕ) (hi : 3 ≤ i) :
    ((fib (i+2):ℤ)-luc i)*luc (i+2) - (luc i:ℤ)*fib i = -3*(-1:ℤ)^i := by
  obtain ⟨_,_,_,h₃,h₄,h₅,_⟩ := fibBounds i hi
  obtain ⟨ha,hb,_⟩ := lucFields i hi
  have he := fibSquareGap i (by omega)
  rw [ha,hb,h₅,h₄,h₃]
  rw [h₅,h₄,h₃] at he
  push_cast at *
  linear_combination 3*he

theorem lucTwo (general : claim_11) : claim_9 := by
  intro i hi
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fibBounds i hi
  obtain ⟨u₀,u₁,u₂,u₃,u₄⟩ := lucFields i hi
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    have h := lucRow i k hi (by omega)
    have := Nat.fib_mono hk
    simpa using peakFormula (d:=3*luc i) h (by omega) (beyond2 h (by omega))
  · have h := lucRow i (i+3) hi (by omega)
    rw [show i+(i+3)=2*i+3 by omega,show i+3-2=i+1 by omega] at h
    by_cases hf : fib (i+3) = 2*luc i
    · simpa using peakFormula (d:=luc i) h (by omega) (double2 h hf)
    have hv := short2 h (by omega)
    rw [max_eq_left (preferEarly h (by omega) 1)] at hv
    simpa using peakFormula (d:=luc i) h (by omega) hv
  · have h := lucRow i (i+2) hi (by omega)
    rw [show i+(i+2)=2*i+2 by omega,Nat.add_sub_cancel] at h
    have hv := short2 h (by omega)
    have hh : peakAmt (luc i) (luc (i+2)) (fib i) (fib (i+2)-luc i) 2 1 -
        peakAmt (luc i) (luc (i+2)) (fib i) (luc i) 1 0 = -3*(-1:ℤ)^i := by
      rw [peakAmt,peakAmt,Nat.cast_sub (by omega : luc i ≤ fib (i+2))]
      push_cast
      linear_combination lucSign i hi
    split
    next ho =>
      rw [ho.neg_one_pow] at hh
      rw [max_eq_left (by omega)] at hv
      simpa using peakFormula (d:=luc i) h (by omega) hv
    next ho =>
      rw [(Nat.not_odd_iff_even.mp ho).neg_one_pow] at hh
      rw [max_eq_right (by omega)] at hv
      simpa using peakFormula (d:=2*luc i) h (by omega) hv
  · have h := lucRow i (i+1) hi (by omega)
    rw [show i+(i+1)=2*i+1 by omega,show i+1-2=i-1 by omega] at h
    have hv := firstRowPeak h 2 1 2 2 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by omega) (by omega)
    simpa using peakFormula (d:=2*fib (i-1)) h (by omega) hv
  · intro h
    subst i
    have h := lucRow 3 3 (by decide) (by decide)
    have hv := firstRowPeak h 2 1 3 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    norm_num [peakAmt,show luc 3 = 4 by decide,show luc 5 = 11 by decide,
      show luc 6 = 18 by decide,show fib 1 = 1 by decide] at hv ⊢
    exact hv
  · intro k hk _ _ r hr
    rw [show r+1=r+2-1 by ring]
    exact general i k 2 hi hk hr (by simp)

theorem lucThree (general : claim_11) : claim_10 := by
  intro i hi
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fibBounds i hi
  obtain ⟨u₀,u₁,u₂,u₃,u₄⟩ := lucFields i hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    have h := lucRow i k hi (by omega)
    have := Nat.fib_mono hk
    simpa using peakFormula (d:=4*luc i) h (by omega) (beyond3 h (by omega))
  · have h := lucRow i (i+4) hi (by omega)
    rw [show i+(i+4)=2*i+4 by omega,show i+4-2=i+2 by omega] at h
    have hv : pFrob [luc i,luc (i+2),luc (2*i+4)] 3 =
        peakAmt (luc i) (luc (i+2)) (fib (i+2)) (luc i) 3 1 - luc i := by
      by_cases he : fib (i+4) = 3*luc i
      · apply singlePeak h
        intro u hu
        apply mkSlot3 h.hf 0 0 0 1 <;> first | (unfold band;omega) | omega
      have hw := late3 h (by omega)
      rwa [max_eq_right (preferLate h (by omega) 3)] at hw
    have hr := peakFormula (d:=4*fib (i-1)-fib (i-2)) h (by omega) hv
    rw [Nat.cast_sub (by omega : fib (i-2) ≤ 4*fib (i-1))] at hr
    simpa using hr
  · have h := lucRow i (i+3) hi (by omega)
    rw [show i+(i+3)=2*i+3 by omega,show i+3-2=i+1 by omega] at h
    by_cases he : fib (i+3) = 2*luc i
    · simpa using peakFormula (d:=4*fib (i+1)) h (by omega) (double3 h he)
    have hv := short3 h (by omega)
    have hu : (2*luc i-fib (i+3))*luc (i+2) ≤ luc i*fib (i+1) := by
      have hx : 3*(2*luc i-fib (i+3)) ≤ fib (i+1) := by omega
      have hy : luc (i+2) ≤ 3*luc i := by omega
      linarith only [Nat.mul_le_mul_left (2*luc i-fib (i+3)) hy,Nat.mul_le_mul_left (luc i) hx]
    zify [show fib (i+3) ≤ 2*luc i by omega] at hu
    rw [max_eq_left (by
      rw [peakAmt,peakAmt,Nat.cast_sub (by omega : luc i ≤ fib (i+3))]
      push_cast
      linarith only [hu])] at hv
    simpa using peakFormula (d:=4*fib (i+1)) h (by omega) hv
  · have h := lucRow i (i+2) hi (by omega)
    rw [show i+(i+2)=2*i+2 by omega,Nat.add_sub_cancel] at h
    simpa using peakFormula (d:=fib i+2*fib (i-3)) h (by omega) (shorter3 h (by omega))
  · have h := lucRow i (i+1) hi (by omega)
    rw [show i+(i+1)=2*i+1 by omega,show i+1-2=i-1 by omega] at h
    simpa using peakFormula (d:=fib (i-1)) h (by omega) (mixed3 h (by omega))
  · intro hi'
    obtain ⟨_,hs,ha,hb⟩ := fibPrev i hi'
    have := Nat.fib_mono (by omega : i-4 ≤ i-3)
    have h := lucRow i i hi hi
    rw [← two_mul i] at h
    have hv := firstRowPeak h 3 2 4 4 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by omega) (by omega)
    simpa using peakFormula (d:=2*fib (i-3)) h (by omega) hv
  · intro h
    subst i
    have h := lucRow 3 3 (by decide) (by decide)
    have hv := doublePeak h 3 2 1 0 1 2 (by decide) (by decide)
      (by intro u hu; unfold isSlot; interval_cases u <;> decide)
      (by intro u hu hw; rw [show luc 3=4 by decide] at hw; unfold isSlot; interval_cases u <;> decide)
    norm_num [peakAmt,show luc 3 = 4 by decide,show luc 5 = 11 by decide,
      show luc 6 = 18 by decide,show fib 1 = 1 by decide] at hv ⊢
    exact hv
  · intro k hk _ r hr
    rw [show r+2=r+3-1 by ring]
    exact general i k 3 hi hk hr (by simp)

theorem fibTwo (general : claim_6) : claim_4 := by
  intro i hi
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fibBounds i hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    have h := fibRow i k hi (by omega)
    have := Nat.fib_mono hk
    have hv := beyond2 h (by omega)
    have hh := peakFormula (d:=3*fib i) h (by omega) hv
    simpa using hh
  · have h := fibRow i (i+2) hi (by omega)
    rw [show i+(i+2)=2*i+2 by omega,Nat.add_sub_cancel] at h
    have hv := middle2 h (by omega)
    have hh : peakAmt (fib i) (fib (i+2)) (fib i) (fib i) 2 1 -
        peakAmt (fib i) (fib (i+2)) (fib i) (fib (i+2)-2*fib i) 2 0 = -(-1:ℤ)^i := by
      have hs : ((fib (i+2)-2*fib i:ℕ):ℤ) = fib i - (fib (i-2):ℤ) := by omega
      rw [peakAmt,peakAmt,hs]
      push_cast
      linear_combination fibSquareGap i (by omega)
    split
    next ho =>
      rw [ho.neg_one_pow] at hh
      rw [max_eq_right (by omega)] at hv
      simpa using peakFormula (d:=fib (i-2)) h (by omega) hv
    next ho =>
      rw [(Nat.not_odd_iff_even.mp ho).neg_one_pow] at hh
      rw [max_eq_left (by omega)] at hv
      simpa using peakFormula (d:=fib (i+2)) h (by omega) hv
  · have h := fibRow i (i+1) hi (by omega)
    rw [show i+(i+1)=2*i+1 by omega,show i+1-2=i-1 by omega] at h
    have hv := short2 h (by omega)
    rw [max_eq_left (preferEarly h (by omega) 1)] at hv
    simpa using peakFormula (d:=fib i) h (by omega) hv
  · have h := fibRow i i hi hi
    rw [← two_mul i] at h
    simpa using peakFormula (d:=2*fib i) h (by omega) (equal2 h rfl)
  · intro hi'
    obtain ⟨_,hs,ha,hb⟩ := fibPrev i (by omega)
    obtain ⟨_,hc,hd,he⟩ := fibPrev2 i hi'
    have h := fibRow i (i-1) hi (by omega)
    rw [show i+(i-1)=2*i-1 by omega,show i-1-2=i-3 by omega] at h
    have hv := firstRowPeak h 2 1 3 3 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by omega) (by omega)
    simpa using peakFormula (d:=fib (i-4)) h (by omega) hv
  · intro h
    subst i
    have h := fibRow 4 3 (by decide) (by decide)
    have hv := firstRowPeak h 2 1 2 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    norm_num [peakAmt,show fib 4 = 3 by decide,show fib 6 = 8 by decide,
      show fib 7 = 13 by decide,show fib 1 = 1 by decide] at hv ⊢
    exact hv
  · intro k hk _ r hr
    rw [show r+1=r+2-1 by ring]
    exact general i k 2 hi hk hr (by simp)

theorem fibThree (general : claim_6) : claim_5 := by
  intro i hi
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fibBounds i hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    have h := fibRow i k hi (by omega)
    have := Nat.fib_mono hk
    simpa using peakFormula (d:=4*fib i) h (by omega) (beyond3 h (by omega))
  · have h := fibRow i (i+2) hi (by omega)
    rw [show i+(i+2)=2*i+2 by omega,Nat.add_sub_cancel] at h
    have hv := middle3 h (by omega)
    rw [max_eq_left (preferEarly h (by omega) 2)] at hv
    simpa using peakFormula (d:=fib i) h (by omega) hv
  · have h := fibRow i (i+1) hi (by omega)
    rw [show i+(i+1)=2*i+1 by omega,show i+1-2=i-1 by omega] at h
    have hv := short3 h (by omega)
    rw [max_eq_right (preferLate h (by omega) 2)] at hv
    simpa using peakFormula (d:=fib i+fib (i-2)) h (by omega) hv
  · have h := fibRow i i hi hi
    rw [← two_mul i] at h
    simpa using peakFormula (d:=fib i) h (by omega) (equal3 h rfl)
  · intro hi'
    obtain ⟨_,hs,ha,hb⟩ := fibPrev i hi'
    have h := fibRow i (i-1) hi (by omega)
    rw [show i+(i-1)=2*i-1 by omega,show i-1-2=i-3 by omega] at h
    simpa using peakFormula (d:=fib (i-2)) h (by omega) (mixed3 h (by omega))
  · intro hi'
    obtain ⟨_,hs,ha,hb⟩ := fibPrev i (by omega)
    obtain ⟨_,hc,hd,he⟩ := fibPrev2 i (by omega)
    have hh := Nat.fib_add_two (n:=i-6)
    rw [show i-6+2=i-4 by omega,show i-6+1=i-5 by omega] at hh
    have := Nat.fib_mono (by omega : i-6 ≤ i-5)
    have := Nat.fib_pos.mpr (by omega : 0 < i-5)
    have h := fibRow i (i-2) hi (by omega)
    rw [show i+(i-2)=2*i-2 by omega,show i-2-2=i-4 by omega] at h
    have hv := firstRowPeak h 3 2 5 5 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by omega) (by omega)
    simpa using peakFormula (d:=fib (i-5)) h (by omega) hv
  · intro h
    subst i
    have h := fibRow 5 3 (by decide) (by decide)
    have hv := firstRowPeak h 3 2 4 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    norm_num [peakAmt,show fib 5 = 5 by decide,show fib 7 = 13 by decide,
      show fib 8 = 21 by decide,show fib 1 = 1 by decide] at hv ⊢
    exact hv
  · intro k hk _ r hr
    rw [show r+2=r+3-1 by ring]
    exact general i k 3 hi hk hr (by simp)

-- Multiplication by b permutes the residue classes modulo a.
theorem residuePerm (h : RowData a b c f g) :
    ∃ E : Fin a ≃ Fin a, ∀ x, (E x).val = x.val*b%a := by
  let e (x : Fin a) : Fin a := ⟨x.val*b%a,Nat.mod_lt _ h.ha⟩
  have he : Function.Injective e := by
    intro x y eq
    have hh : x.val*b ≡ y.val*b [MOD a] := congrArg Fin.val eq
    have ht : x.val%a = y.val%a := Nat.ModEq.cancel_right_of_coprime h.cop hh
    rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at ht
    exact Fin.ext ht
  exact ⟨Equiv.ofBijective e ⟨he,Finite.surjective_of_injective he⟩,fun _ => rfl⟩

theorem amountPos (h : RowData a b c f g) (hs : isSlot a f p u t z) (ht : 0<t) :
    0 < amount a b g u t z := by
  have hz : f*z ≤ u+a*t := by rw [mul_comm];exact (Nat.le_div_iff_mul_le h.hf).mp hs.2.1
  rw [amountEq h (Nat.sub_add_cancel hz)]
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  by_cases hw : z=0
  · rw [hw,mul_zero,Nat.sub_zero]
    positivity
  · have := Nat.pos_of_ne_zero hw
    positivity

theorem slotApery (h : RowData a b c f g) (hu : u<a) (hs : isSlot a f 2 u t z)
    (ht : 0<t) :
    let w := (amount a b g u t z).toNat
    w%a=u*b%a ∧ 0<w ∧ 2+1 ≤ repCount [a,b,c] w ∧
      (a ≤ w → repCount [a,b,c] (w-a) ≤ 2) := by
  intro w
  have hw := amountPos h hs ht
  have hc : (w:ℤ) = amount a b g u t z := Int.toNat_of_nonneg hw.le
  have hd : (a:ℤ) ∣ (w:ℤ)-u*b := by rw [hc]; exact amountCong _ _ _ _ _ _
  refine ⟨?_,by omega,?_,?_⟩
  · have hm : u*b ≡ w [MOD a] := Nat.modEq_iff_dvd.mpr (by rw [Nat.cast_mul]; exact hd)
    exact Nat.ModEq.symm hm
  · have hh := atLevel h hu hd hs
    omega
  · intro h'
    have hd' : (a:ℤ) ∣ ((w-a:ℕ):ℤ)-u*b := by
      rw [Nat.cast_sub h',sub_right_comm]
      exact dvd_sub hd (dvd_refl _)
    exact (atLevel h hu hd' hs).mpr (by have := h.ha; omega)

theorem genusRaw (general : claim_1) (h : RowData a b c f g) (T Z : ℕ → ℕ)
    (ht : ∀ i<a, 0 < T i ∧ isSlot a f 2 i (T i) (Z i)) :
    (pSylv [a,b,c] 2:ℚ) =
      (∑ x ∈ range a, (amount a b g x (T x) (Z x) : ℚ))/a - ((a:ℚ)-1)/2 := by
  obtain ⟨E,hE⟩ := residuePerm h
  let w (x : ℕ) := (amount a b g x (T x) (Z x)).toNat
  let M (j : Fin a) := w (E.symm j).val
  have hm : IsAperySet [a,b,c] 2 M := by
    intro j
    let u := E.symm j
    have he := hE u
    rw [show E u = j from E.apply_symm_apply _] at he
    have hh := slotApery h u.isLt (ht _ u.isLt).2 (ht _ u.isLt).1
    simp only [show ¬ (2=0 ∧ (j.val=0)) by omega,ite_false]
    exact ⟨hh.1.trans he.symm,hh.2⟩
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have hab : a ≤ b := by have := h.wide; omega
  have hac : a ≤ c := by
    have hg : 1+g ≤ f := by have := h.gap; have := h.hg; omega
    linarith only [Nat.mul_le_mul_left a hg,Nat.mul_le_mul_right f hab,h.shift]
  have h' := (general 3 2 1 [a,b,c] M (by decide) (by decide) (by simp)
    (by simp [ha,hb,hc]) (by simp [hab,hac]) (by
      simp only [List.foldr_cons,List.foldr_nil,Nat.gcd_zero_right,← Nat.gcd_assoc,h.cop,Nat.gcd_one_left])
    hm).2
  have hs : (∑ j : Fin a, (M j:ℚ)) = ∑ x ∈ range a, (amount a b g x (T x) (Z x):ℚ) := by
    rw [← Equiv.sum_comp E,← Fin.sum_univ_eq_sum_range (fun x => (amount a b g x (T x) (Z x):ℚ))]
    apply sum_congr rfl
    intro x _
    have hn := amountPos h (ht _ x.isLt).2 (ht _ x.isLt).1
    simp only [M,E.symm_apply_apply,w]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn.le]
  exact h'.trans (by rw [← hs];rfl)

theorem genusFormula (general : claim_1) (h : RowData a b c f g) (T Z : ℕ → ℕ)
    (ht : ∀ i<a, 0 < T i ∧ isSlot a f 2 i (T i) (Z i)) :
    (pSylv [a,b,c] 2:ℚ) = ((a:ℚ)-1)*(b-1)/2 +
      ((∑ i ∈ range a, T i : ℕ):ℚ)*b - ((∑ i ∈ range a, Z i : ℕ):ℚ)*g := by
  have ha := h.ha
  have hp : (a:ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs : (∑ i ∈ range a, (i:ℚ)) = (a:ℚ)*(a-1)/2 := by
    have hsum := congrArg (Nat.cast : ℕ → ℚ) (sum_range_id_mul_two a)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_sub ha,Nat.cast_one,Nat.cast_ofNat] at hsum
    linarith
  rw [genusRaw general h T Z ht]
  simp only [amount,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add,
    sum_sub_distrib,← sum_mul,← mul_sum,sum_add_distrib,Nat.cast_sum,hs]
  field_simp
  ring

def before (r i : ℕ) := if i < r then 1 else 0
def afterAt (r i : ℕ) := if i < r then 0 else 1

theorem sumBefore {r : ℕ} (hr : r ≤ a) : (∑ i ∈ range a, before r i) = r := by
  rw [← sum_range_add_sum_Ico (before r) hr]
  have h : ∑ i ∈ range r, before r i = ∑ _i ∈ range r, 1 :=
    sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
  rw [h,sum_const,card_range,smul_eq_mul,mul_one,sum_eq_zero
    (fun i hi => show before r i = 0 from ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)),add_zero]

theorem sumAfter {r : ℕ} (hr : r ≤ a) : (∑ i ∈ range a, afterAt r i) = a-r := by
  have h : (∑ i ∈ range a, (afterAt r i + before r i)) = ∑ _i ∈ range a, 1 :=
    sum_congr rfl (fun i _ => by unfold afterAt before;split <;> rfl)
  rw [sum_add_distrib,sumBefore hr,sum_const,card_range,smul_eq_mul,mul_one] at h
  omega

theorem genusConstant (general : claim_1) (h : RowData a b c f g) (t : ℕ)
    (ht : 0<t) (hs : ∀ u<a, isSlot a f 2 u t 0) :
    (pSylv [a,b,c] 2:ℚ) = ((a:ℚ)-1)*(b-1)/2 + a*t*b := by
  simpa [mul_assoc] using genusFormula general h (fun _ => t) (fun _ => 0)
    (fun i hi => ⟨ht,hs i hi⟩)

theorem genusLate (general : claim_1) (h : RowData a b c f g)
    (hf : 2*a < f ∧ f < 3*a) :
    (pSylv [a,b,c] 2:ℚ) = ((a:ℚ)-1)*(b-1)/2 + 2*a*b - (3*a-f)*g := by
  have hh (u) (hu : u < a) : 0 < (2:ℕ) ∧ isSlot a f 2 u 2 (afterAt (f-2*a) u) := by
    refine ⟨by decide,?_⟩
    unfold afterAt
    split
    · apply mkSlot2 h.hf 0 0 0 <;> first | (unfold band; omega) | omega
    · apply mkSlot2 h.hf 0 0 1 <;> first | (unfold band; omega) | omega
  rw [genusFormula general h (fun _ => 2) (afterAt (f-2*a)) hh,
    sumAfter (by omega),sum_const,card_range,smul_eq_mul,
    Nat.cast_sub (by omega : f-2*a ≤ a),Nat.cast_sub (by omega : 2*a ≤ f)]
  push_cast
  ring

theorem genusMiddle (general : claim_1) (h : RowData a b c f g)
    (hf : a < f ∧ f < 2*a) :
    (pSylv [a,b,c] 2:ℚ) = ((a:ℚ)-1)*(b-1)/2 + f*b - (f-a)*g := by
  have hh (u) (hu : u < a) :
      0 < 1+before (f-a) u ∧ isSlot a f 2 u (1+before (f-a) u) (before (f-a) u) := by
    refine ⟨by omega,?_⟩
    unfold before
    split
    · apply mkSlot2 h.hf 0 0 1 <;> first | (unfold band; omega) | omega
    · apply mkSlot1 h.hf 0 1 <;> first | (unfold band; omega) | omega
  rw [genusFormula general h (fun u => 1+before (f-a) u) (before (f-a)) hh,
    sum_add_distrib,sumBefore (by omega),sum_const,card_range,smul_eq_mul,Nat.cast_add,
    Nat.cast_sub hf.1.le]
  push_cast
  ring

theorem genusEarly (general : claim_1) (h : RowData a b c f g)
    (hf : a+g=2*f) :
    (pSylv [a,b,c] 2:ℚ) = ((a:ℚ)-1)*(b-1)/2 + a*b - (3*a-2*f-2*g)*g := by
  let Z := fun u => afterAt g u + afterAt f u + afterAt (f+g) u
  have hg := h.hg
  have hgap := h.gap
  have hh (u) (hu : u<a) : 0 < (1:ℕ) ∧ isSlot a f 2 u 1 (Z u) := by
    refine ⟨by decide,?_⟩
    unfold Z afterAt
    split_ifs <;> first
      | omega
      | (apply mkSlot1 h.hf 0 1 <;> first | (unfold band; omega) | omega)
      | (apply mkSlot1 h.hf 0 2 <;> first | (unfold band; omega) | omega)
      | (apply mkSlot1 h.hf 1 2 <;> first | (unfold band; omega) | omega)
      | (apply mkSlot1 h.hf 1 3 <;> first | (unfold band; omega) | omega)
  have hs : ∑ i ∈ range a, Z i = (a-g)+(a-f)+(a-(f+g)) := by
    unfold Z
    rw [sum_add_distrib,sum_add_distrib,sumAfter (by omega),sumAfter (by omega),sumAfter (by omega)]
  rw [genusFormula general h (fun _ => 1) Z hh,hs,sum_const,card_range,smul_eq_mul,mul_one,
    Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega : g ≤ a),Nat.cast_sub (by omega : f ≤ a),
    Nat.cast_sub (by omega : f+g ≤ a)]
  push_cast
  ring

theorem repeatedFive (general : claim_1) : (pSylv [2,5,5] 2:ℚ) = 12 := by
  let M : Fin 2 → ℕ := fun i => if i.val = 0 then 10 else 15
  have hm : IsAperySet [2,5,5] 2 M := by
    unfold IsAperySet M
    decide +kernel
  have h := (general 3 2 1 [2,5,5] M (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hm).2
  change (pSylv [2,5,5] 2:ℚ) = (∑ j : Fin 2, (M j:ℚ))/2 - (2-1)/2 at h
  norm_num [Fin.sum_univ_two,M] at h
  exact h

theorem fibGenusTwo (general : claim_1) (tailFormula : claim_15) : claim_13 := by
  intro i hi
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fibBounds i hi
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    have h := fibRow i k hi (by omega)
    have := Nat.fib_mono hk
    rw [genusConstant general h 2 (by decide) (by
      intro u hu
      apply mkSlot2 h.hf 0 0 0 <;> first | (unfold band; omega) | omega)]
    push_cast
    ring
  · have h := fibRow i (i+2) hi (by omega)
    rw [show i+(i+2)=2*i+2 by omega,Nat.add_sub_cancel] at h
    rw [genusLate general h (by omega)]
    ring
  · have h := fibRow i (i+1) hi (by omega)
    rw [show i+(i+1)=2*i+1 by omega,show i+1-2=i-1 by omega] at h
    rw [genusMiddle general h (by omega),h₅,h₄]
    push_cast
    ring
  · have h := fibRow i i hi hi
    rw [← two_mul i] at h
    rw [genusConstant general h 1 (by decide) (by
      intro u hu
      apply mkSlot1 h.hf 0 1 <;> first | (unfold band; omega) | omega)]
    push_cast
    ring
  · by_cases h' : i=3
    · subst i
      norm_num [show fib 3=2 by decide,show fib 5=5 by decide,repeatedFive general]
    obtain ⟨_,hs,ha,hb⟩ := fibPrev i (by omega)
    have h := fibRow i (i-1) hi (by omega)
    rw [show i+(i-1)=2*i-1 by omega,show i-1-2=i-3 by omega] at h
    rw [genusEarly general h (by omega),h₅,h₄,h₃,ha]
    push_cast
    ring
  · intro k hk _ r hr
    simpa only [Nat.cast_ofNat,show (2:ℚ)*2=4 by norm_num,show ∀ x : ℚ, x+2+1=x+3 from fun x => by ring]
      using tailFormula i k 2 hi hk hr

theorem prove_claim_4 : Audit.A2920.claim_4 := fibTwo prove_claim_6

theorem prove_claim_5 : Audit.A2920.claim_5 := fibThree prove_claim_6

theorem prove_claim_9 : Audit.A2920.claim_9 := lucTwo prove_claim_11

theorem prove_claim_10 : Audit.A2920.claim_10 := lucThree prove_claim_11

theorem prove_claim_13 : Audit.A2920.claim_13 := fibGenusTwo prove_claim_1 prove_claim_15

end Sub.S8178
