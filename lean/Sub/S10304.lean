import Mathlib
import Audit.A7865

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10304

open Audit.A7865
open Finset Filter
variable {f : SeqZ} {n k a : ℕ}
variable {r m s t q : ℕ}

def slots (f : SeqZ) (a d : ℕ) := (range d).filter fun j => f (a+j) = 1

theorem slotSum (h : signSeq f n) (fit : a+r ≤ n) :
    win f a r = 2 * ((slots f a r).card:ℤ) - r := by
  have e (x) (hx : x ∈ range r) :
      f (a+x) = 2*(if f (a+x) = 1 then (1:ℤ) else 0)-1 := by
    rcases h _ (show a+x < n by have := mem_range.mp hx;omega) with w|w <;> simp [w]
  rw [win,sum_congr rfl e,sum_sub_distrib,← mul_sum,sum_boole]
  simp [slots]

theorem slotCut {j : ℕ} (h : j ≤ r) :
    slots f a j = (slots f a r).filter (fun u => u < j) := by
  ext x
  simp only [slots,mem_filter,mem_range]
  exact ⟨fun z => ⟨⟨z.1.trans_le h,z.2⟩,z.1⟩,fun z => ⟨z.2,z.1.2⟩⟩

theorem compareSlots (P Q : Finset ℕ) (ps : P.card = s) (qs : Q.card = s)
    (below : ∀ x ∈ P, x < r)
    (pre : ∀ j ≤ r, (P.filter (· < j)).card ≤ (Q.filter (· < j)).card)
    (z : Fin s) : Q.orderEmbOfFin qs z ≤ P.orderEmbOfFin ps z := by
  by_contra! big
  let j := P.orderEmbOfFin ps z + 1
  have low : (Iic z).image (P.orderEmbOfFin ps) ⊆ P.filter (· < j) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨P.orderEmbOfFin_mem ps i,
      Nat.lt_succ_of_le ((P.orderEmbOfFin ps).monotone (mem_Iic.mp hi))⟩
  have high : Q.filter (· < j) ⊆ (Iio z).image (Q.orderEmbOfFin qs) := by
    intro x hx
    obtain ⟨mem,small⟩ := mem_filter.mp hx
    obtain ⟨i,rfl⟩ := (Set.ext_iff.mp (Q.range_orderEmbOfFin qs) x).mpr mem
    exact mem_image.mpr ⟨i,mem_Iio.mpr ((Q.orderEmbOfFin qs).lt_iff_lt.mp
      (lt_of_lt_of_le small big)),rfl⟩
  have bad := (card_le_card low).trans
    ((pre j (below _ (P.orderEmbOfFin_mem ps z))).trans (card_le_card high))
  rw [card_image_of_injective _ (P.orderEmbOfFin ps).injective,
    card_image_of_injective _ (Q.orderEmbOfFin qs).injective,Fin.card_Iic,Fin.card_Iio] at bad
  omega

theorem slide (f : SeqZ) (a k d : ℕ) :
    win f (a+d) k = win f a k - win f a d + win f (a+k) d := by
  have x := splitWindow f a k d
  rw [add_comm k d,splitWindow] at x
  linarith

theorem rowsLower (h : signSeq f n) (eq : n = m*k+r) (fit : r < k) (hm : 1 ≤ m)
    (b : ℤ) (high : ∀ x, x+k ≤ n → b ≤ win f x k) (i : ℕ) (im : i ≤ m) :
    b - ((k:ℤ)-r) ≤ win f (i*k) r := by
  rcases im.eq_or_lt with e|e
  · subst i
    have mk := Nat.mul_le_mul_right k hm
    rw [one_mul] at mk
    have t := high (n-k) (by omega)
    have u := (windowBound h (show n-k+(k-r) ≤ n by omega)).2
    have z := splitWindow f (n-k) (k-r) r
    rw [show k-r+r=k by omega,show n-k+(k-r)=m*k by omega] at z
    rw [Nat.cast_sub fit.le] at u
    linarith
  have size : i*k+k ≤ n := by
    have z := Nat.mul_le_mul_right k e
    rw [Nat.succ_mul] at z
    omega
  have a := high _ size
  have u := (windowBound h (show i*k+r+(k-r) ≤ n by omega)).2
  have z := splitWindow f (i*k) r (k-r)
  rw [Nat.add_sub_of_le fit.le] at z
  rw [Nat.cast_sub fit.le] at u
  linarith

theorem manyFull (h : ∀ x, x+k ≤ n → (t:ℤ)+2 ≤ win f x k)
    (i a : ℕ) (fit : a+i*k ≤ n) : (i:ℤ)*((t:ℤ)+2) ≤ win f a (i*k) := by
  induction i with
  | zero => simp [win]
  | succ i ih =>
    rw [Nat.succ_mul,← add_assoc] at fit
    rw [Nat.succ_mul,splitWindow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega)) (h _ fit)

def alignedRows (f : SeqZ) (k m r s : ℕ) : Prop :=
  (∀ i ≤ m, (slots f (i*k) r).card = s) ∧
  (∀ i < m, ∀ x, r ≤ x → x < k → f (i*k+x) = 1) ∧
  (∀ i < m, ∀ j ≤ r, win f (i*k) j ≤ win f ((i+1)*k) j)

theorem rowEnd (eq : n = m*k+r) {i : ℕ} (im : i ≤ m) : i*k+r ≤ n :=
  (Nat.add_le_add_right (Nat.mul_le_mul_right k im) r).trans eq.ge

theorem blockEnd (eq : n = m*k+r) {i : ℕ} (im : i < m) : i*k+k ≤ n := by
  have t := Nat.mul_le_mul_right k im
  rw [Nat.succ_mul] at t
  omega

theorem fullOnes (h : signSeq f n) (fit : a+r ≤ n) (eq : win f a r = r) :
    ∀ j < r, f (a+j) = 1 := by
  have ub : ∀ i ∈ range r, f (a+i) ≤ (1:ℤ) := by
    intro i hi
    have := h _ (show a+i < n by have := mem_range.mp hi;omega)
    omega
  intro j hj
  apply (sum_eq_sum_iff_of_le ub).mp _ j (mem_range.mpr hj)
  simpa [win] using eq

theorem forcedRows (h : signSeq f n) (eq : n = m*k+r) (fit : r < k)
    (hm : 1 ≤ m) (L : (t:ℤ)+2 = k-2*(r:ℤ)+2*s)
    (high : ∀ x, x+k ≤ n → (t:ℤ)+2 ≤ win f x k)
    (tot : win f 0 n ≤ (m:ℤ)*((t:ℤ)+2)+2*s-r) : alignedRows f k m r s := by
  have pivot (i : ℕ) (im : i ≤ m) :
      win f 0 (i*k) = (i:ℤ)*((t:ℤ)+2) ∧ win f (i*k) r = 2*(s:ℤ)-r := by
    have pre := manyFull high i 0 (by have := rowEnd eq im;omega)
    have piece := rowsLower h eq fit hm _ high i im
    have z : n = i*k+r+(m-i)*k := by
      rw [add_right_comm,← Nat.add_mul,Nat.add_sub_of_le im,eq]
    have tail := manyFull high (m-i) (i*k+r) z.ge
    rw [Nat.cast_sub im] at tail
    have identity : win f 0 n = win f 0 (i*k)+win f (i*k) r+win f (i*k+r) ((m-i)*k) := by
      conv => lhs;rw [z,splitWindow,zero_add,splitWindow,zero_add]
    constructor <;> linarith only [identity,pre,piece,tot,tail,L]
  have row (i : ℕ) (im : i < m) : win f (i*k) k = (t:ℤ)+2 := by
    have z := (pivot (i+1) im).1
    rw [Nat.succ_mul,splitWindow,zero_add,(pivot i im.le).1,Nat.cast_succ] at z
    linarith only [z]
  refine ⟨?_,?_,?_⟩
  · intro i im
    have z := (pivot i im).2
    rw [slotSum h (rowEnd eq im)] at z
    omega
  · intro i im x l u
    have total := splitWindow f (i*k) r (k-r)
    rw [Nat.add_sub_of_le fit.le,row i im,(pivot i im.le).2] at total
    have tail : win f (i*k+r) (k-r) = (↑(k-r):ℤ) := by
      rw [Nat.cast_sub fit.le]
      linarith only [total,L]
    have e := fullOnes h (show i*k+r+(k-r) ≤ n by have := blockEnd eq im;omega)
      tail (x-r) (by omega)
    rwa [add_assoc,Nat.add_sub_of_le l] at e
  intro i im j jr
  have z := high (i*k+j) (by have e := rowEnd eq im;rw [Nat.succ_mul] at e;omega)
  rw [slide,row i im] at z
  rw [Nat.succ_mul]
  linarith only [z]

def patternRows (f : SeqZ) (n k m r s : ℕ) : Prop :=
  (r = 0 ∧ ∀ x < n, f x = 1) ∨
  (0 < r ∧ ∃ pick : ℕ → Fin s → Fin r,
    (∀ i ≤ m, StrictMono (pick i)) ∧
    (∀ i < m, ∀ j, pick (i+1) j ≤ pick i j) ∧
    ∀ x < n, f x = if x % k < r ∧ (∀ j, (pick (x/k) j).val ≠ x % k) then -1 else 1)

theorem rowIndices (eq : n = m*k+r) (fit : r < k) {x : ℕ} (hx : x < n) :
    x/k ≤ m ∧ (r ≤ x%k → x/k < m) := by
  have a := Nat.div_add_mod' x k
  have b : x/k ≤ m := by
    by_contra! c
    have z := Nat.mul_le_mul_right k c
    rw [Nat.succ_mul] at z
    omega
  refine ⟨b, fun l => lt_of_le_of_ne b ?_⟩
  intro c
  rw [c] at a
  omega

theorem rowsPattern (h : signSeq f n) (eq : n = m*k+r) (fit : r < k)
    (rows : alignedRows f k m r s) : patternRows f n k m r s := by
  have tail (x : ℕ) (hx : x < n) (l : r ≤ x%k) : f x = 1 := by
    have z := rows.2.1 _ ((rowIndices eq fit hx).2 l) _ l (Nat.mod_lt x (by omega))
    rwa [Nat.div_add_mod'] at z
  by_cases r0 : r = 0
  · exact Or.inl ⟨r0,fun x hx => tail x hx (by omega)⟩
  right
  let P (i : ℕ) := slots f (i*k) r
  have bound (i x) (hx : x ∈ P i) : x < r := mem_range.mp (mem_filter.mp hx).1
  have exactSize (i : ℕ) : (P (min i m)).card = s := rows.1 _ (min_le_right _ _)
  let emb (i : ℕ) := (P (min i m)).orderEmbOfFin (exactSize i)
  let pick (i : ℕ) (j : Fin s) : Fin r :=
    ⟨emb i j,bound _ _ (orderEmbOfFin_mem _ _ _)⟩
  have pickAt (i) (hi : i ≤ m) (j : Fin s) :
      (pick i j).val = (P i).orderEmbOfFin (rows.1 i hi) j := by
    change emb i j = _
    unfold emb
    simp [min_eq_left hi]
  refine ⟨by omega,pick,fun i _ _ _ le => (emb i).strictMono le,?_,?_⟩
  · intro i im j
    change (pick (i+1) j).val ≤ (pick i j).val
    rw [pickAt _ im,pickAt _ im.le]
    apply compareSlots _ _ _ _ (bound i)
    intro u ur
    have l := rows.2.2 i im u ur
    have x := rowEnd eq im.le
    have y := rowEnd eq (i:=i+1) im
    rw [slotSum h (show i*k+u ≤ n by omega),
      slotSum h (show (i+1)*k+u ≤ n by omega),slotCut ur,slotCut ur] at l
    unfold P
    change _ ≤ ((slots f ((i+1)*k) r).filter (· < u)).card
    omega
  intro x hx
  by_cases lr : x%k < r
  · have im := (rowIndices eq fit hx).1
    have iff : f x = 1 ↔ ∃ j, (pick (x/k) j).val = x%k := by
      have w : x%k ∈ P (x/k) ↔ f x = 1 := by
        simp [P,slots,lr,Nat.div_add_mod']
      rw [← w,← Finset.mem_coe,← range_orderEmbOfFin _ (rows.1 _ im)]
      exact exists_congr fun j => by rw [pickAt _ im]
    split_ifs with a
    · have b : f x ≠ 1 := fun y => by
        obtain ⟨j,u⟩ := iff.mp y
        exact a.2 j u
      exact (h _ hx).resolve_right b
    apply iff.mpr
    by_contra! no
    exact a ⟨lr,no⟩
  simp [lr,tail x hx (not_lt.mp lr)]

theorem patternAligned (h : signSeq f n) (eq : n = m*k+r) (fit : r < k)
    (sr : s ≤ r) (pat : patternRows f n k m r s) : alignedRows f k m r s := by
  rcases pat with ⟨rfl,all⟩|⟨hr,pick,sorted,shifts,shape⟩
  · have : s = 0 := by omega
    refine ⟨fun i im => by simp [slots,this],fun i im x _ xk => all _ ?_,?_⟩
    · have := blockEnd eq im
      omega
    · intro i im j jr
      simp [show j = 0 by omega, win]
  have hk : 0 < k := by omega
  have descr (i x : ℕ) (xk : x < k) (xn : i*k+x < n) :
      f (i*k+x) = if x < r ∧ (∀ j, (pick i j).val ≠ x) then -1 else 1 := by
    rw [shape _ xn,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt xk,
      mul_comm i k,Nat.mul_add_div hk,Nat.div_eq_of_lt xk,add_zero]
  let p (i : ℕ) (l : Fin s) := (pick i l).val
  have inj (i) (hi : i ≤ m) : Function.Injective (p i) :=
    fun _ _ e => (sorted i hi).injective (Fin.ext e)
  have selected (i) (hi : i ≤ m) : slots f (i*k) r = univ.image (p i) := by
    ext x
    simp only [slots,mem_filter,mem_range,mem_image,mem_univ,true_and]
    by_cases hx : x < r
    · have xn := rowEnd eq hi
      rw [descr i x (hx.trans fit) (by omega)]
      simp [hx,p]
    simp only [hx,false_and,false_iff,not_exists]
    exact fun j e => hx (e ▸ (pick i j).isLt)
  refine ⟨fun i im => by rw [selected _ im,card_image_of_injective _ (inj i im)];simp,?_,?_⟩
  · intro i im x xr xk
    have z := blockEnd eq im
    rw [descr i x xk (by omega)]
    simp [not_lt.mpr xr]
  intro i im j jr
  have card (l) (hl : l ≤ m) :
      win f (l*k) j = 2*((univ.filter fun a => p l a < j).card:ℤ) - j := by
    have z := rowEnd eq hl
    rw [slotSum h (by omega),slotCut jr,selected _ hl,filter_image,
        card_image_of_injective _ (inj l hl)]
  rw [card i im.le,card (i+1) im]
  have sub : (univ.filter fun a => p i a < j) ⊆ (univ.filter fun a => p (i+1) a < j) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (show p (i+1) a ≤ p i a from shifts i im a)
      (mem_filter.mp ha).2⟩
  have := card_le_card sub
  omega

theorem rowWeights (h : signSeq f n) (eq : n = m*k+r) (fit : r < k)
    (L : (t:ℤ)+2 = k-2*(r:ℤ)+2*s)
    (rows : alignedRows f k m r s) :
    win f 0 n = (m:ℤ)*((t:ℤ)+2)+2*s-r ∧
    ∀ x, x+k ≤ n → (t:ℤ)+2 ≤ win f x k := by
  have core (i) (im : i ≤ m) : win f (i*k) r = 2*(s:ℤ)-r := by
    rw [slotSum h (rowEnd eq im),rows.1 i im]
  have extra (i : ℕ) (im : i < m) (j : ℕ) (l : r ≤ j) (u : j ≤ k) :
      win f (i*k) j = 2*(s:ℤ)-r+(j-r:ℕ) := by
    have v : win f (i*k+r) (j-r) = (↑(j-r):ℤ) := by
      have c : ∀ x ∈ range (j-r), f (i*k+r+x) = 1 := by
        intro x hx
        rw [add_assoc]
        have := mem_range.mp hx
        exact rows.2.1 i im _ (by omega) (by omega)
      rw [win,sum_congr rfl c]
      simp
    have e := splitWindow f (i*k) r (j-r)
    rwa [Nat.add_sub_of_le l,core i im.le,v] at e
  have full (i) (im : i < m) : win f (i*k) k = (t:ℤ)+2 := by
    rw [extra i im k fit.le le_rfl,Nat.cast_sub fit.le,L]
    ring
  constructor
  · have all (i : ℕ) (im : i ≤ m) : win f 0 (i*k) = (i:ℤ)*((t:ℤ)+2) := by
      induction i with
      | zero => simp [win]
      | succ i ih =>
        rw [Nat.succ_mul,splitWindow,zero_add,full i im,ih (by omega),Nat.cast_succ]
        ring
    rw [eq,splitWindow,zero_add,all _ le_rfl,core _ le_rfl]
    ring
  intro x hx
  have atBlock (i j : ℕ) (jk : j < k) (endx : i*k+j+k ≤ n) :
      (t:ℤ)+2 ≤ win f (i*k+j) k := by
    have im : i < m := by
      by_contra! no
      have := Nat.mul_le_mul_right k no
      omega
    rw [slide,full i im,← Nat.succ_mul]
    suffices win f (i*k) j ≤ win f (i.succ*k) j by omega
    rcases le_or_gt j r with jr|rj
    · exact rows.2.2 i im j jr
    have im' : i+1 < m := by
      by_contra! no
      have z := Nat.mul_le_mul_right k no
      rw [Nat.succ_mul] at z
      omega
    rw [extra i im j rj.le jk.le,extra (i+1) im' j rj.le jk.le]
  have z := atBlock (x/k) (x%k) (Nat.mod_lt x (by omega)) (by rwa [Nat.div_add_mod'])
  rwa [Nat.div_add_mod'] at z

theorem boundaryParams (tk : t < k) (par : t % 2 = k % 2)
    (big : k < boundary k t q) (en : n+1 = boundary k t q) :
    ∃ m r, n = m*k+r ∧ r < k ∧ 1 ≤ m ∧ remChoice k t q ≤ r ∧
      (t:ℤ)+2 = k-2*(r:ℤ)+2*remChoice k t q ∧
      (q:ℤ) = (m:ℤ)*((t:ℤ)+2)+2*remChoice k t q-r := by
  let s := remChoice k t q
  let u := (k-t-2)/2
  let m := divInput k t q/(t+2)
  have hs : s < t+2 := Nat.mod_lt _ (by omega)
  have du : u*2 + t+2 = k := by unfold u;omega
  have rlt : u+s < k := by omega
  have e : n = m*k+(u+s) := by
    change n+1 = m*k+(k-t)/2+s at en
    omega
  have hm : 1 ≤ m := by
    by_contra! no
    rw [show m = 0 from Nat.lt_one_iff.mp no,zero_mul] at e
    omega
  have w : m*(t+2) + s = q+u := Nat.div_add_mod' _ _
  have y : (m:ℤ)*((t:ℤ)+2) + s = (q:ℤ)+u := by exact_mod_cast w
  change ∃ m r, n = m*k+r ∧ r < k ∧ 1 ≤ m ∧ s ≤ r ∧ (t:ℤ)+2 = k-2*(r:ℤ)+2*s ∧
    (q:ℤ) = (m:ℤ)*((t:ℤ)+2)+2*s-r
  refine ⟨m,u+s,e,rlt,hm,by omega,by omega,by omega⟩

theorem orientSeq (h : signSeq f n) {z : ℤ} (hz : z = -1 ∨ z = 1) :
    signSeq (fun x => z*f x) n := by
  intro x hx
  rcases h x hx with w|w <;> rcases hz with rfl|rfl <;> simp [w]

theorem orientedWin (z : ℤ) (f : SeqZ) (a k : ℕ) :
    win (fun x => z*f x) a k = z*win f a k := by simp [win,mul_sum]

theorem orientHigh (h : signSeq f n) (par : t % 2 = k % 2)
    (haway : ∀ a, a+k ≤ n → (t:ℤ) < |win f a k|) :
    ∃ z : ℤ, (z = -1 ∨ z = 1) ∧ ∀ x, x+k ≤ n → (t:ℤ)+2 ≤ win (fun i => z*f i) x k := by
  have avoid (a) (ha : a+k ≤ n) : win f a k ≠ (t:ℤ) := by
    have := lt_abs.mp (haway a ha)
    omega
  have pt : (t:ℤ)%2 = (k:ℤ)%2 := by omega
  by_cases first : win f 0 k < (t:ℤ)
  · refine ⟨-1,Or.inl rfl,fun x hx => ?_⟩
    rw [orientedWin,neg_one_mul]
    have a := (signsStay h t pt avoid x hx).mpr first
    have b := lt_abs.mp (haway x hx)
    have c := windowParity h hx
    omega
  refine ⟨1,Or.inr rfl,fun x hx => ?_⟩
  rw [orientedWin,one_mul]
  have a := mt (signsStay h t pt avoid x hx).mp first
  have b := avoid _ hx
  have c := windowParity h hx
  omega

theorem prove_claim_5 : Audit.A7865.claim_5 := by
  intro k t q n tk par big en f h
  obtain ⟨m,r,e,fit,hm,sr,L,toteq⟩ := boundaryParams tk par big en
  have hk : 0 < k := by omega
  have dm : n/k = m := by rw [e,mul_comm m k,Nat.mul_add_div hk,Nat.div_eq_of_lt fit,add_zero]
  have md : n%k = r := by rw [e,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt fit]
  let s := remChoice k t q
  change _ ↔ ∃ z : ℤ, (z = -1 ∨ z = 1) ∧ patternRows (fun i => z*f i) n k (n/k) (n%k) s
  rw [dm,md]
  constructor
  · rintro ⟨tot,away⟩
    obtain ⟨z,hz,high⟩ := orientHigh h par away
    have g := orientSeq h hz
    refine ⟨z,hz,rowsPattern g e fit (forcedRows g e fit hm L high ?_)⟩
    rw [orientedWin,← toteq,← tot]
    rcases hz with rfl|rfl
    · rw [neg_one_mul];exact neg_le_abs _
    rw [one_mul];exact le_abs_self _
  rintro ⟨z,hz,shape⟩
  have g := orientSeq h hz
  have rows := patternAligned g e fit sr shape
  obtain ⟨total,high⟩ := rowWeights g e fit L rows
  have preserve (i j : ℕ) : |win f i j| = |win (fun x => z*f x) i j| := by
    rw [orientedWin,abs_mul]
    rcases hz with rfl|rfl <;> simp
  refine ⟨?_,fun a ha => ?_⟩
  · rw [preserve,total,← toteq,abs_of_nonneg (by positivity)]
  rw [preserve]
  exact lt_of_lt_of_le (by omega : (t:ℤ) < (t:ℤ)+2) ((high _ ha).trans (le_abs_self _))

open ArithmeticFunction

abbrev divisorSign : ArithmeticFunction ℤ :=
  (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) * ArithmeticFunction.liouville

theorem divisorDichotomy (n : ℕ) : divisorSign n = 0 ∨ divisorSign n = 1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => left; exact ArithmeticFunction.map_zero
  | one => right; simp [divisorSign,liouville_apply_one]
  | coprime a b _ _ h ia ib =>
    have m : ArithmeticFunction.IsMultiplicative divisorSign :=
      isMultiplicative_zeta.natCast.mul isMultiplicative_liouville
    rw [m.map_mul_of_coprime h]
    rcases ia with l|l <;> rcases ib with r|r <;> simp [l,r]
  | prime_pow p e hp _ =>
    have val (j : ℕ) : liouville (p^j) = (-1:ℤ)^j := by
      rw [liouville_apply (pow_ne_zero _ hp.ne_zero),cardFactors_apply_prime_pow hp]
    have alt (k : ℕ) : (∑ i ∈ range k, (-1:ℤ)^i) = 0 ∨ (∑ i ∈ range k, (-1:ℤ)^i) = 1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ']
        simp only [pow_succ',← mul_sum,pow_zero]
        rcases ih with eq|eq <;> simp [eq]
    unfold divisorSign
    rw [coe_zeta_mul_apply,Nat.sum_divisors_prime_pow hp]
    simpa only [val] using alt (e+1)

theorem dyadic (r : ℕ) :
    r*2^r ≤ 2*(∑ i ∈ Ioc 0 (2^r), 2^r / i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let N := 2^r
    have h1 : ∑ i ∈ Ioc 0 N, 2*(N/i) ≤ ∑ i ∈ Ioc 0 N, (N*2)/i := by
      apply sum_le_sum
      intro i hi
      rw [Nat.le_div_iff_mul_le (mem_Ioc.mp hi).1, mul_assoc,mul_comm N 2]
      exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N i)
    have h2 : ∑ _i ∈ Ioc N (N*2), 1 ≤ ∑ i ∈ Ioc N (N*2), (N*2)/i := by
      apply sum_le_sum
      intro i hi
      rw [Nat.le_div_iff_mul_le (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1),one_mul]
      exact (mem_Ioc.mp hi).2
    have both := Nat.add_le_add h1 h2
    rw [← mul_sum,sum_const,smul_eq_mul,mul_one,Nat.card_Ioc,← sum_union
      (Ioc_disjoint_Ioc_of_le le_rfl),Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (by omega)] at both
    rw [pow_succ,Nat.succ_mul]
    change r*N ≤ _ at ih
    rw [show N*2-N = N by omega] at both
    unfold N at *
    linarith only [both,ih]

noncomputable def signedSum (n : ℕ) : ℤ := ∑ i ∈ Ioc 0 n, liouville i

theorem sumIdentity (N : ℕ) :
    ∑ i ∈ Ioc 0 N, signedSum (N/i) = ∑ i ∈ Ioc 0 N, divisorSign i := by
  unfold divisorSign
  rw [sum_Ioc_mul_eq_sum_sum]
  apply sum_congr rfl
  intro i hi
  have nz := (mem_Ioc.mp hi).1.ne'
  simp [signedSum,natCoe_apply,zeta_apply,nz]

theorem liouvilleSign (x : ℕ) (pos : 0 < x) :
    liouville x = -1 ∨ liouville x = 1 := by
  rw [liouville_apply pos.ne']
  rcases neg_one_pow_eq_or ℤ (cardFactors x) with h|h
  · exact Or.inr h
  exact Or.inl h

def shiftedSign (c : ℤ) : SeqZ := fun i => c * liouville (1+i)

theorem globalSign (c : ℤ) (hc : c = 1 ∨ c = -1) (n : ℕ) :
    signSeq (shiftedSign c) n := by
  intro i _
  unfold shiftedSign
  rcases hc with rfl|rfl <;> rcases liouvilleSign (1+i) (by omega) with z|z <;> simp [z]

theorem shiftedPrefix (c : ℤ) (n : ℕ) : win (shiftedSign c) 0 n = c * signedSum n := by
  have eq : Ioc 0 n = Ico 1 (n+1) := by ext i; simp; omega
  simp [win,shiftedSign,signedSum,eq,sum_Ico_eq_sum_range,mul_sum]

theorem eventualSide {k : ℕ} (ev : k%2 = 0) {A : ℕ}
    (bad : ∀ u, A ≤ u → win liouville u k ≠ 0) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ a, A ≤ a → 1 ≤ win (shiftedSign c) a k := by
  let g := fun j => liouville (1+A+j)
  have no (x) : win g x k ≠ 0 := by
    simpa [win,g,add_assoc] using bad (1+A+x) (by omega)
  have stays (b : ℕ) : win g b k < 0 ↔ win g 0 k < 0 :=
    signsStay (f:=g) (n:=b+k) (fun j _ => liouvilleSign _ (by omega))
      0 (by omega) (fun x _ => no x) b le_rfl
  have shift (c : ℤ) (b : ℕ) : win (shiftedSign c) (A+b) k = c * win g b k := by
    simp [win,shiftedSign,g,mul_sum,add_assoc]
  by_cases z : win g 0 k < 0
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro a ha
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [shift,neg_one_mul]
    have := (stays b).mpr z
    omega
  refine ⟨1,Or.inl rfl,?_⟩
  intro a ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [shift,one_mul]
  have := (stays b).not.mpr z
  have v := no b
  omega

theorem uniformDrift {c : ℤ} (hc : c = 1 ∨ c = -1) {A k : ℕ} (hk : 0 < k)
    (high : ∀ a, A ≤ a → 1 ≤ win (shiftedSign c) a k) :
    ∃ C : ℕ, ∀ n : ℕ, (n:ℤ) ≤ k*(c*signedSum n)+C := by
  refine ⟨A+k*(A+k+1),?_⟩
  intro n
  push_cast
  rw [← shiftedPrefix]
  have first : ∀ t : ℕ, -(t:ℤ) ≤ win (shiftedSign c) 0 t :=
    fun t => (windowBound (globalSign c hc t) (show 0+t ≤ t by omega)).1
  have kp : 0 ≤ (k:ℤ) := by omega
  by_cases le : n ≤ A
  · have l : -(A:ℤ) ≤ win (shiftedSign c) 0 n := (by have := first n; omega)
    nlinarith [mul_le_mul_of_nonneg_left l kp]
  let m := (n-A)/k
  let r := (n-A)%k
  have sep : n = A+(m*k+r) := by
    have eq := Nat.div_add_mod' (n-A) k
    unfold m r
    omega
  have left : (m:ℤ) ≤ win (shiftedSign c) A (m*k) := by
    have z := liftBlocks (fun i => shiftedSign c (A+i)) k (m*k) 1
      (fun a _ => by simpa [win,add_assoc] using high (A+a) (by omega)) m le_rfl
    simpa [win] using z
  have tail := (windowBound (globalSign c hc n) (show A+m*k+r ≤ n by omega)).1
  have ne : (n:ℤ) = A + ((m:ℤ)*k+r) := by exact_mod_cast sep
  have wt : win (shiftedSign c) 0 n =
      win (shiftedSign c) 0 A + (win (shiftedSign c) A (m*k) +
      win (shiftedSign c) (A+m*k) r) := by
    conv => lhs; rw [sep,splitWindow,zero_add,splitWindow]
  have rl : r < k := Nat.mod_lt _ hk
  have l : (m:ℤ)-A-k ≤ win (shiftedSign c) 0 n := by have := first A; omega
  nlinarith [mul_le_mul_of_nonneg_left l kp, show (r:ℤ) < k by omega]

theorem driftImpossible {c : ℤ} (hc : c = 1 ∨ c = -1) (k C : ℕ)
    (bound : ∀ n : ℕ, (n:ℤ) ≤ k*(c*signedSum n)+C) : False := by
  let r := 2*(k+C)+1
  let N := 2^r
  have sumBound : ∑ i ∈ Ioc 0 N, c*signedSum (N/i) ≤ (N:ℤ) := by
    rw [← mul_sum,sumIdentity,mul_sum]
    have u : ∑ i ∈ Ioc 0 N, c*divisorSign i ≤ ∑ _i ∈ Ioc 0 N, (1:ℤ) := by
      apply sum_le_sum
      intro i _
      rcases hc with a|a <;> rcases divisorDichotomy i with z|z <;> norm_num [a,z]
    simpa using u
  have up : ∑ i ∈ Ioc 0 N, ((N/i:ℕ):ℤ) ≤
      ∑ i ∈ Ioc 0 N, ((k:ℤ)*(c*signedSum (N/i))+C) := by
    apply sum_le_sum
    exact fun i _ => bound (N/i)
  rw [sum_add_distrib,← mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at up
  have lo : (r:ℤ)*N ≤ 2*∑ i ∈ Ioc 0 N, ((N/i:ℕ):ℤ) := by
    exact_mod_cast dyadic r
  have rdef : (r:ℤ) = 2*((k:ℤ)+C)+1 := by unfold r;push_cast;rfl
  have pos : (0:ℤ) < N := by unfold N; positivity
  rw [rdef] at lo
  linarith only [pos,lo,up,mul_le_mul_of_nonneg_left sumBound (Int.natCast_nonneg k)]

theorem prove_claim_19 : Audit.A7865.claim_19 := by
  intro k hk par
  by_contra small
  obtain ⟨A,cap⟩ := (Set.not_infinite.mp small).bddAbove
  have bad (u : ℕ) (hu : A+1 ≤ u) : win liouville u k ≠ 0 := by
    intro e
    have h : u ≤ A := cap (show u ∈ {v : ℕ | 0 < v ∧
      ∑ i ∈ range k, liouville (v+i) = 0} from ⟨by omega,e⟩)
    omega
  obtain ⟨c,hc,side⟩ := eventualSide par bad
  obtain ⟨C,bd⟩ := uniformDrift hc (by omega : 0 < k) side
  exact driftImpossible hc k C bd

-- [REPAIR] TYPO_FIX: Corollary 5.2 lists a₁,...,aₖ but sums i=0,...,k-1.
-- The frozen statement uses zero-based offsets from the first term a.
-- This sums exactly the k listed terms, all positive, as in Corollary 5.1.
theorem prove_claim_20 : Audit.A7865.claim_20 := by
  intro k d hk ev pd
  by_contra small
  obtain ⟨A,cap⟩ := (Set.not_infinite.mp small).bddAbove
  apply prove_claim_19 k hk ev
  apply Set.finite_Iic A |>.subset
  rintro a ⟨pa,zero⟩
  have z : ∑ i ∈ range k, liouville (a*d+i*d) = 0 := by
    simp_rw [← add_mul,liouville_apply_mul]
    rw [← sum_mul,zero,zero_mul]
  have b : a*d ≤ A := cap (show a*d ∈ {b : ℕ | 0 < b ∧ ∑ i ∈ range k, liouville (b+i*d) = 0}
    from ⟨by positivity,z⟩)
  exact (Nat.le_mul_of_pos_right _ pd).trans b

end Sub.S10304
