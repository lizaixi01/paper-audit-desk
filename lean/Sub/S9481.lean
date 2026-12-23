import Mathlib
import Audit.A3807

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9481

open Audit.A3807
theorem auxF {x s:Nat} (h:x < 2^s):x.testBit s = false:=by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h];simp
theorem auxTS (x i:Nat):x.testBit (i+1)=(x/2).testBit i := (Nat.testBit_div_two x i).symm
theorem auxAdd {t j:Nat} (h:t.testBit j = false) :
    (t+2^j).testBit j = true∧∀ u, u ≠ j → (t+2^j).testBit u = t.testBit u:=by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero] at *;have ht:t%2=0:=by
      rw [Nat.testBit_eq_decide_div_mod_eq] at h;simp at h;omega
    constructor
    · rw [Nat.testBit_eq_decide_div_mod_eq];simp;omega
    · intro u hu;cases u with
      | zero=>exact absurd rfl hu
      | succ u =>
        rw [auxTS, auxTS]
        congr 1
        omega
  | succ j ih =>
    have h2:(t/2).testBit j = false:=by
      rw [← auxTS];exact h
    obtain ⟨h1, h2'⟩:=ih h2;have hdiv:(t+2^(j+1))/2 = t/2+2^j:=by
      rw [pow_succ];omega
    constructor
    · rw [auxTS, hdiv];exact h1
    · intro u hu;cases u with
      | zero =>
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq];simp only [pow_zero, Nat.div_one]
        have:(t+2^(j+1))%2 = t%2:=by
          rw [pow_succ];omega
        rw [this]
      | succ u =>
        rw [auxTS, auxTS, hdiv];exact h2' u (fun e=>hu (by rw [e]))
theorem auxSub {t j:Nat} (h:t.testBit j = true) :
    2^j ≤ t∧(t-2^j).testBit j = false ∧
    ∀ u, u ≠ j → (t-2^j).testBit u = t.testBit u:=by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero] at *;have ht:t%2=1:=by
      rw [Nat.testBit_eq_decide_div_mod_eq] at h;simp at h;omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.testBit_eq_decide_div_mod_eq];simp;omega
    · intro u hu;cases u with
      | zero=>exact absurd rfl hu
      | succ u =>
        rw [auxTS, auxTS]
        congr 1
        omega
  | succ j ih =>
    have h2:(t/2).testBit j = true:=by
      rw [← auxTS];exact h
    obtain ⟨hle, h1, h2'⟩:=ih h2;have hdiv:(t-2^(j+1))/2 = t/2-2^j:=by
      rw [pow_succ];omega
    refine ⟨by rw [pow_succ]; omega, ?_, ?_⟩
    · rw [auxTS, hdiv];exact h1
    · intro u hu;cases u with
      | zero =>
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq];simp only [pow_zero, Nat.div_one];have hle':2^(j+1) ≤ t:=by rw [pow_succ]; omega
        have:(t-2^(j+1))%2 = t%2:=by
          rw [pow_succ] at hle' ⊢;omega
        rw [this]
      | succ u =>
        rw [auxTS, auxTS, hdiv];exact h2' u (fun e=>hu (by rw [e]))
def auxBm:Nat → Nat → Nat:=fun r =>
  Nat.rec (fun _=>0)
    (fun r ih j=>if j = r then 2^(2^r)-1
      else let b:=ih j; b+2^(2^r)*b) r
theorem auxBmS (r j:Nat) :
    auxBm (r+1) j = if j = r then 2^(2^r)-1
      else let b:=auxBm r j; b+2^(2^r)*b:=rfl
theorem auxBmL (r j:Nat):auxBm r j < 2^(2^r):=by
  induction r generalizing j with
  | zero=>simp [auxBm]
  | succ r ih =>
    rw [auxBmS];by_cases hj:j = r
    · rw [if_pos hj];have h1:1 ≤ 2^(2^r):=Nat.one_le_two_pow;have h2:2^(2^r) < 2^(2^(r+1)):=by
        apply Nat.pow_lt_pow_right (by norm_num);rw [pow_succ]
        have:0 < 2^r:=Nat.two_pow_pos r
        omega
      omega
    · rw [if_neg hj];simp only [];have hb:=ih j;have hhalf:0 < 2^(2^r):=Nat.two_pow_pos _;have heq:2^(2^(r+1))=2^(2^r)*2^(2^r):=by
        rw [pow_succ, pow_mul, pow_two]
      rw [heq]
      nlinarith [hb, hhalf]
theorem auxBmT {r j s:Nat} (hj:j < r) (hs:s < 2^r) :
    (auxBm r j).testBit s = !s.testBit j:=by
  induction r generalizing j s with
  | zero=>omega
  | succ r ih =>
    rw [auxBmS];by_cases hjr:j = r
    · rw [if_pos hjr];by_cases hs2:s < 2^r
      · have hbit:s.testBit j = false:=by rw [hjr]; exact auxF hs2
        rw [hbit];simp only [Bool.not_false];rw [Nat.testBit_eq_decide_div_mod_eq];have hdiv:(2^(2^r)-1)/2^s=2^(2^r - s)-1:=by
          apply Nat.div_eq_of_lt_le
          · have h1:(2^(2^r - s)-1)*2^s=2^(2^r)-2^s:=by
              rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hs2)]
            rw [h1];have h2:1 ≤ 2^s:=Nat.one_le_two_pow;omega
          · have h1:(2^(2^r - s)-1+1)*2^s=2^(2^r):=by
              have hpos:0 < 2^(2^r - s):=Nat.two_pow_pos _;rw [Nat.sub_add_cancel hpos, ← pow_add]
              congr 1
              omega
            rw [h1];have h2:1 ≤ 2^(2^r):=Nat.one_le_two_pow;omega
        rw [hdiv];have hge:1 ≤ 2^r - s:=by omega
        have heven:2^(2^r - s)%2=0:=by
          obtain ⟨k, hk⟩:∃ k, 2^r - s = k+1:=⟨2^r - s-1, by omega⟩;rw [hk, pow_succ];omega
        have hpos:2 ≤ 2^(2^r - s):=by
          calc 2=2^1:=rfl
          _ ≤ 2^(2^r - s):=Nat.pow_le_pow_right (by norm_num) hge
        simp;omega
      · have hs3:2^r ≤ s:=by omega
        have hbit:s.testBit j = true:=by
          rw [hjr];rw [Nat.testBit_eq_decide_div_mod_eq];have hdiv:s/2^r=1:=by
            apply Nat.div_eq_of_lt_le
            · simpa using hs3
            · have:s < 2^r*2:=by
                have:=hs
                rwa [pow_succ] at this
              simpa [mul_comm] using this
          simp [hdiv]
        rw [hbit];simp only [Bool.not_true];apply auxF
        calc 2^(2^r)-1 < 2^(2^r):=by
              have:0 < 2^(2^r):=Nat.two_pow_pos _
              omega
        _ ≤ 2^s:=Nat.pow_le_pow_right (by norm_num) hs3
    · rw [if_neg hjr];simp only [];have hjr':j < r:=by omega
      by_cases hs2:s < 2^r
      · have hmod:(auxBm r j+2^(2^r)*auxBm r j)%2^(2^r) = auxBm r j:=by
          rw [Nat.add_mul_mod_self_left];exact Nat.mod_eq_of_lt (auxBmL r j)
        have:(auxBm r j+2^(2^r)*auxBm r j).testBit s
           =(auxBm r j).testBit s:=by
          have h1:=Nat.testBit_mod_two_pow (auxBm r j+2^(2^r)*auxBm r j) (2^r) s;rw [hmod] at h1;rw [h1];simp [hs2]
        rw [this];exact ih hjr' hs2
      · have hs3:2^r ≤ s:=by omega
        obtain ⟨s', rfl⟩:∃ s', s=2^r+s':=⟨s-2^r, by omega⟩;have hs':s' < 2^r:=by
          have:=hs
          rw [pow_succ] at this;omega
        have hdiv:(auxBm r j+2^(2^r)*auxBm r j)/2^(2^r) = auxBm r j:=by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)];simp [Nat.div_eq_of_lt (auxBmL r j)]
        have hbit:(auxBm r j+2^(2^r)*auxBm r j).testBit (2^r+s')
           =(auxBm r j).testBit s':=by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          congr 2
          rw [pow_add, ← Nat.div_div_eq_div_mul, hdiv]
        rw [hbit, ih hjr' hs']
        congr 1
        have hne:(2^r+s').testBit j = s'.testBit j:=by
          have hbitj:s'.testBit r = false:=auxF hs'
          have:=(auxAdd hbitj).2 j (ne_of_lt hjr')
          rwa [add_comm] at this
        rw [hne]
def auxSwap (r j mask:Nat):Nat := ((mask&&&auxBm r j)<<<2^j)|||((mask>>>2^j)&&&auxBm r j)
theorem auxSwT {r j s mask:Nat} (hj:j < r) (hs:s < 2^r) :
    (auxSwap r j mask).testBit s =
      if s.testBit j then mask.testBit (s-2^j) else mask.testBit (s+2^j):=by
  unfold auxSwap;rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, auxBmT hj hs];by_cases hb:s.testBit j = true
  · rw [if_pos hb, hb];simp only [Bool.not_true, Bool.and_false, Bool.or_false];have hle:2^j ≤ s:=(auxSub hb).1;have hbm:(auxBm r j).testBit (s-2^j) = true:=by
      have hs':s-2^j < 2^r:=lt_of_le_of_lt (Nat.sub_le s _) hs;rw [auxBmT hj hs', (auxSub hb).2.1];rfl
    rw [hbm];simp [hle]
  · have hb':s.testBit j = false:=by
      cases h:s.testBit j with
      | false=>rfl
      | true=>exact absurd h hb
    rw [if_neg hb, hb'];simp only [Bool.not_false, Bool.and_true];by_cases hle:2^j ≤ s
    · have hbm:(auxBm r j).testBit (s-2^j) = false:=by
        have hs':s-2^j < 2^r:=lt_of_le_of_lt (Nat.sub_le s _) hs;rw [auxBmT hj hs'];have hbit:(s-2^j).testBit j = true:=by
          by_contra hc
          have hc':(s-2^j).testBit j = false:=by
            cases h:(s-2^j).testBit j with
            | false=>rfl
            | true=>exact absurd h hc
          have:=(auxAdd hc').1
          rw [Nat.sub_add_cancel hle] at this;rw [hb'] at this;exact Bool.noConfusion this
        rw [hbit];rfl
      rw [hbm];simp [hle, add_comm s (2^j)]
    · simp [hle, add_comm s (2^j)]
def auxX (r:Nat):Nat → Nat → Nat → Nat:=fun j =>
  Nat.rec (fun _ mask=>mask)
    (fun j ih c mask=>ih c (if c.testBit j then auxSwap r j mask else mask)) j
theorem auxXZ (r c mask:Nat):auxX r 0 c mask = mask:=rfl
theorem auxXS (r j c mask:Nat) :
    auxX r (j+1) c mask
      = auxX r j c (if c.testBit j then auxSwap r j mask else mask):=rfl
theorem auxDLS {u j:Nat} (h:u ≠ j) :
    decide (u < j+1) = decide (u < j):=by
  by_cases h2:u < j
  · simp [h2, Nat.lt_succ_of_lt h2]
  · have h3:¬ u < j+1:=by omega
    simp [h2, h3]
theorem auxXT {r j s c mask:Nat} (hj:j ≤ r) (hs:s < 2^r) :
    (auxX r j c mask).testBit s = mask.testBit (s^^^(c%2^j)):=by
  induction j generalizing mask with
  | zero =>
    show (auxX r 0 c mask).testBit s = mask.testBit (s^^^(c%2^0));rw [auxXZ];simp [Nat.mod_one]
  | succ j ih =>
    have hjr:j < r:=by omega
    have hj':j ≤ r:=le_of_lt hjr;rw [auxXS];by_cases hc:c.testBit j = true
    · rw [if_pos hc, ih hj'];set t:=s^^^(c%2^j) with ht;have htlt:t < 2^r:=by
        apply Nat.xor_lt_two_pow hs
        calc c%2^j < 2^j:=Nat.mod_lt _ (Nat.two_pow_pos j)
        _ ≤ 2^r:=Nat.pow_le_pow_right (by norm_num) hj'
      have htbit:t.testBit j = s.testBit j:=by
        rw [ht, Nat.testBit_xor, Nat.testBit_mod_two_pow];simp
      rw [auxSwT hjr htlt, htbit];have hidx:(if s.testBit j then t-2^j else t+2^j) = s^^^(c%2^(j+1)):=by
        apply Nat.eq_of_testBit_eq;intro u;by_cases hu:u = j
        · rw [hu, Nat.testBit_xor, Nat.testBit_mod_two_pow, hc];by_cases hb:s.testBit j = true
          · rw [if_pos hb, (auxSub (by rw [htbit]; exact hb)).2.1, hb];simp
          · have hb':s.testBit j = false:=by
              cases h:s.testBit j with
              | false=>rfl
              | true=>exact absurd h hb
            rw [if_neg hb, (auxAdd (by rw [htbit]; exact hb')).1, hb'];simp
        · rw [Nat.testBit_xor, Nat.testBit_mod_two_pow];by_cases hb:s.testBit j = true
          · rw [if_pos hb, (auxSub (by rw [htbit]; exact hb)).2.2 u hu, ht, Nat.testBit_xor, Nat.testBit_mod_two_pow];rw [auxDLS hu]
          · have hb':s.testBit j = false:=by
              cases h:s.testBit j with
              | false=>rfl
              | true=>exact absurd h hb
            rw [if_neg hb, (auxAdd (by rw [htbit]; exact hb')).2 u hu, ht, Nat.testBit_xor, Nat.testBit_mod_two_pow];rw [auxDLS hu]
      rw [← hidx];by_cases hb:s.testBit j = true <;> simp [hb]
    · have hc':c.testBit j = false:=by
        cases h:c.testBit j with
        | false=>rfl
        | true=>exact absurd h hc
      rw [if_neg hc, ih hj']
      congr 2
      apply Nat.eq_of_testBit_eq;intro u;rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow];by_cases hu:u = j
      · subst hu
        simp [hc']
      · have h1:decide (u < j+1) = decide (u < j):=by
          by_cases h2:u < j
          · simp [h2, Nat.lt_succ_of_lt h2]
          · have h3:¬ u < j+1:=by omega
            simp [h2, h3]
        rw [h1]
theorem auxRS (n:Nat) :
    List.range (n+1)=0 :: (List.range n).map Nat.succ :=
  List.range_succ_eq_map
theorem auxCPF {α:Type} {l:List α} {f:α → Bool}
    (h:∀ x ∈ l, f x = false):l.countP f=0:=by
  induction l with
  | nil=>rfl
  | cons a l ih =>
    rw [List.countP_cons, ih (fun x hx=>h x (List.mem_cons_of_mem a hx)), h a (by simp)];simp
theorem auxXFC {α:Type} (l:List α) (f:α → Bool) :
    (l.map f).foldr (·^^·) false = decide (l.countP f%2=1):=by
  induction l with
  | nil=>rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.countP_cons, ih];cases hf:f a with
    | false =>
      simp only [Bool.false_xor];by_cases hc:l.countP f%2=1 <;> simp [hc]
    | true =>
      simp only [Bool.true_xor];by_cases hc:l.countP f%2=1
      · have:(l.countP f+1)%2=0:=by omega
        simp [hc, this]
      · have h2:l.countP f%2=0:=by omega
        have:(l.countP f+1)%2=1:=by omega
        simp [hc, this]
theorem auxCPS {n i:Nat} (hi:i < n) (bit:Bool) :
    (List.range n).countP (fun t=>decide (t = i)&&bit) = bit.toNat:=by
  induction n with
  | zero=>omega
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton];by_cases hin:i = n
    · rw [← hin];have h0:(List.range i).countP (fun t=>decide (t = i)&&bit)=0:=by
        apply auxCPF;intro x hx;rw [List.mem_range] at hx;simp [ne_of_lt hx]
      rw [h0];cases bit <;> simp
    · have hi':i < n:=by omega
      rw [ih hi'];simp [Ne.symm hin]
theorem auxPL (n v:Nat):gtParity n v ≤ 1:=by
  induction n generalizing v with
  | zero=>simp [gtParity]
  | succ n ih =>
    show v%2^^^gtParity n (v/2) ≤ 1;have h1:v%2=0∨v%2=1:=by omega
    have h2:gtParity n (v/2)=0∨gtParity n (v/2)=1:=by
      have:=ih (v/2)
      omega
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']
theorem auxPEC (n v:Nat) :
    gtParity n v=((List.range n).countP fun i=>v.testBit i)%2:=by
  induction n generalizing v with
  | zero=>rfl
  | succ n ih =>
    rw [show gtParity (n+1) v = v%2^^^gtParity n (v/2) from rfl];rw [ih, auxRS, List.countP_cons, List.countP_map];have hmap:(List.range n).countP ((fun i=>v.testBit i) ∘ (·+1))
       =(List.range n).countP (fun i=>(v/2).testBit i):=by
      apply List.countP_congr;intro x _;simp only [Function.comp_apply];rw [auxTS]
    rw [hmap];have hbit0:v.testBit 0 = decide (v%2=1):=by
      rw [Nat.testBit_eq_decide_div_mod_eq];simp
    rw [hbit0];have h1:v%2=0∨v%2=1:=by omega
    have h2:(List.range n).countP (fun i=>(v/2).testBit i)%2=0 ∨ (List.range n).countP (fun i=>(v/2).testBit i)%2=1:=by omega
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h'] <;> omega
def auxW (i len:Nat) (w:gtWord):Nat := (List.range len).countP fun t=>w.1.testBit (i+t)||w.2.testBit (i+t)
theorem auxWS (i len:Nat) (w:gtWord) :
    auxW i (len+1) w
      = auxW i len w+(w.1.testBit (i+len)||w.2.testBit (i+len)).toNat:=by
  unfold auxW;rw [List.range_succ, List.countP_append, List.countP_singleton];cases hb:(w.1.testBit (i+len)||w.2.testBit (i+len)) <;> simp [hb]
theorem auxWC {i len:Nat} {w₁ w₂:gtWord}
    (h:∀ t, t < len → w₁.1.testBit (i+t) = w₂.1.testBit (i+t) ∧ w₁.2.testBit (i+t) = w₂.2.testBit (i+t)) :
    auxW i len w₁ = auxW i len w₂:=by
  unfold auxW;apply List.countP_congr;intro t ht;rw [List.mem_range] at ht;obtain ⟨h1, h2⟩:=h t ht;rw [h1, h2]
theorem auxWE (n:Nat) (w:gtWord) :
    gtWeight n w = auxW 0 n w:=by
  induction n generalizing w with
  | zero=>rfl
  | succ n ih =>
    obtain ⟨a, b⟩:=w;rw [show gtWeight (n+1) (a, b)
       =(if a%2=0∧b%2=0 then 0 else 1)+gtWeight n (a/2, b/2) from rfl]
    rw [ih];unfold auxW;rw [auxRS, List.countP_cons, List.countP_map];have hmap:(List.range n).countP
          ((fun t=>(a, b).1.testBit (0+t)||(a, b).2.testBit (0+t)) ∘ Nat.succ)
       =(List.range n).countP (fun t=>(a/2, b/2).1.testBit (0+t) || (a/2, b/2).2.testBit (0+t)):=by
      apply List.countP_congr;intro x _;simp only [Function.comp_apply, Prod.fst, Prod.snd, zero_add];rw [auxTS, auxTS]
    rw [hmap];have hbit:∀ x:Nat, x.testBit (0+0) = decide (x%2=1):=by
      intro x;rw [Nat.testBit_eq_decide_div_mod_eq];simp
    simp only [Prod.fst, Prod.snd] at hbit ⊢;rw [hbit a, hbit b];have h1:a%2=0∨a%2=1:=by omega
    have h2:b%2=0∨b%2=1:=by omega
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h'] <;> omega
def auxSyn (M:List gtWord) (n:Nat) (w:gtWord):Nat := (M.map fun u=>gtTr n u w).foldr (fun b acc=>b+2*acc) 0
theorem auxSynL (M:List gtWord) (n:Nat) (w:gtWord) :
    auxSyn M n w < 2^M.length:=by
  induction M with
  | nil=>simp [auxSyn]
  | cons u M ih =>
    show gtTr n u w+2*auxSyn M n w < 2^(M.length+1);have h1:gtTr n u w ≤ 1:=auxPL n _;rw [pow_succ];omega
theorem auxSynT {M:List gtWord} {n j:Nat} {w:gtWord} (hj:j < M.length) :
    (auxSyn M n w).testBit j = decide (gtTr n (M.getD j (0, 0)) w=1):=by
  induction M generalizing j with
  | nil=>simp at hj
  | cons u M ih =>
    cases j with
    | zero =>
      show (gtTr n u w+2*auxSyn M n w).testBit 0 = decide (gtTr n u w=1);rw [Nat.testBit_eq_decide_div_mod_eq];simp only [pow_zero, Nat.div_one];have h1:gtTr n u w=0∨gtTr n u w=1:=by
        have:=auxPL n ((u.1&&&w.2)^^^(u.2&&&w.1))
        unfold gtTr;omega
      rcases h1 with h | h <;> simp [h] <;> omega
    | succ j =>
      have hj':j < M.length:=by
        simp only [List.length_cons] at hj;omega
      show (gtTr n u w+2*auxSyn M n w).testBit (j+1)
          = decide (gtTr n (M.getD j (0, 0)) w=1)
      rw [auxTS];have hdiv:(gtTr n u w+2*auxSyn M n w)/2 = auxSyn M n w:=by
        have h1:gtTr n u w ≤ 1:=auxPL n _;omega
      rw [hdiv];exact ih hj'
theorem auxSynZ {M:List gtWord} {n:Nat} {w:gtWord}
    (h:gtInDual n M w = true):auxSyn M n w=0:=by
  apply Nat.eq_of_testBit_eq;intro j;by_cases hj:j < M.length
  · rw [auxSynT hj];have hmem:M.getD j (0, 0) ∈ M:=by
      rw [List.getD_eq_getElem M (0, 0) hj];exact List.getElem_mem hj
    have htr:gtTr n (M.getD j (0, 0)) w=0:=by
      have:=(List.all_eq_true.mp h) _ hmem
      simpa using this
    have hdec:decide (gtTr n (M.getD j (0, 0)) w=1) = false:=by rw [htr]; rfl
    rw [hdec];simp [Nat.testBit_eq_decide_div_mod_eq]
  · have hlt:auxSyn M n w < 2^j := lt_of_lt_of_le (auxSynL M n w)
        (Nat.pow_le_pow_right (by norm_num) (by omega:M.length ≤ j))
    simp [auxF hlt]
def auxCol (M:List gtWord) (n i v:Nat):Nat := auxSyn M n ((if v%2=1 then 2^i else 0), (if v/2=1 then 2^i else 0))
def auxCO (M:List gtWord) (n:Nat):List (Nat × Nat × Nat) := (List.range n).map fun i=>(auxCol M n i 1, auxCol M n i 2, auxCol M n i 3)
def auxC (c:Nat × Nat × Nat) (i:Nat) (w:gtWord):Nat := if w.1.testBit i&&w.2.testBit i then c.2.2
  else if w.1.testBit i then c.1
  else if w.2.testBit i then c.2.1
  else 0
def auxS:Nat → List (Nat × Nat × Nat) → gtWord → Nat:=fun i cols =>
  List.rec (motive:=fun _=>Nat → gtWord → Nat) (fun _ _=>0)
    (fun c cs ih i w=>auxC c i w^^^ih (i+1) w) cols i
theorem auxSN (i:Nat) (w:gtWord) :
    auxS i [] w=0:=rfl
theorem auxST (i:Nat) (cols:List (Nat × Nat × Nat))
    (w:gtWord) (j:Nat) :
    (auxS i cols w).testBit j
     =((cols.zipIdx i).map fun p=>(auxC p.1 p.2 w).testBit j).foldr (·^^·) false:=by
  induction cols generalizing i with
  | nil=>simp [auxSN]
  | cons c cs ih =>
    show (auxC c i w^^^auxS (i+1) cs w).testBit j = _;rw [Nat.testBit_xor, ih, List.zipIdx_cons];simp
theorem auxSC {i:Nat} {cols:List (Nat × Nat × Nat)} {w₁ w₂:gtWord}
    (h:∀ t, i ≤ t → t < i+cols.length → w₁.1.testBit t = w₂.1.testBit t∧w₁.2.testBit t = w₂.2.testBit t) :
    auxS i cols w₁ = auxS i cols w₂:=by
  induction cols generalizing i with
  | nil=>rfl
  | cons c cs ih =>
    show auxC c i w₁^^^auxS (i+1) cs w₁
        = auxC c i w₂^^^auxS (i+1) cs w₂
    obtain ⟨h1, h2⟩:=h i le_rfl (by simp);have hcontrib:auxC c i w₁ = auxC c i w₂:=by
      unfold auxC;rw [h1, h2]
    rw [hcontrib]
    congr 1
    apply ih;intro t ht1 ht2;apply h t (by omega);simp only [List.length_cons] at ht2 ⊢;omega
theorem auxSA (i:Nat) (P:List (Nat × Nat × Nat))
    (c:Nat × Nat × Nat) (w:gtWord) :
    auxS i (P ++ [c]) w
      = auxS i P w^^^auxC c (i+P.length) w:=by
  induction P generalizing i with
  | nil =>
    show auxC c i w^^^0=0^^^auxC c (i+0) w;simp
  | cons a P ih =>
    show auxC a i w^^^auxS (i+1) (P ++ [c]) w
       =(auxC a i w^^^auxS (i+1) P w) ^^^ auxC c (i+(P.length+1)) w
    rw [ih];have hidx:i+1+P.length = i+(P.length+1):=by omega
    rw [hidx, Nat.xor_assoc]
theorem auxTC {n i v:Nat} (hi:i < n) (u:gtWord) :
    gtTr n u ((if v%2=1 then 2^i else 0), (if v/2=1 then 2^i else 0))
     =((u.1.testBit i&&decide (v/2=1)) ^^
          (u.2.testBit i&&decide (v%2=1))).toNat:=by
  unfold gtTr;rw [auxPEC];have hcount:(List.range n).countP
        (fun t=>((u.1&&&(if v/2=1 then 2^i else 0)) ^^^ (u.2&&&(if v%2=1 then 2^i else 0))).testBit t)
     =((u.1.testBit i&&decide (v/2=1)) ^^
          (u.2.testBit i&&decide (v%2=1))).toNat:=by
    have hfun:(fun t=>((u.1&&&(if v/2=1 then 2^i else 0)) ^^^ (u.2&&&(if v%2=1 then 2^i else 0))).testBit t)
       =(fun t=>decide (t = i) && ((u.1.testBit i&&decide (v/2=1)) ^^
              (u.2.testBit i&&decide (v%2=1)))):=by
      funext t
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and];by_cases hv1:v%2=1 <;> by_cases hv2:v/2=1 <;> by_cases ht:t = i
      · simp [hv1, hv2, ht, Nat.testBit_two_pow]
      · simp [hv1, hv2, ht, Ne.symm ht, Nat.testBit_two_pow]
      · simp [hv1, hv2, ht, Nat.testBit_two_pow]
      · simp [hv1, hv2, ht, Ne.symm ht, Nat.testBit_two_pow]
      · simp [hv1, hv2, ht, Nat.testBit_two_pow]
      · simp [hv1, hv2, ht, Ne.symm ht, Nat.testBit_two_pow]
      · simp [hv1, hv2, ht, Nat.testBit_two_pow]
      · simp [hv1, hv2, ht, Ne.symm ht, Nat.testBit_two_pow]
    rw [hfun];exact auxCPS hi _
  rw [hcount];cases hb:((u.1.testBit i&&decide (v/2=1)) ^^
      (u.2.testBit i&&decide (v%2=1))) <;> simp [hb]
theorem auxZZ {f:Nat → Nat × Nat × Nat} (n i:Nat) :
    ((List.range n).map f).zipIdx i=(List.range n).map (fun t=>(f t, i+t)):=by
  apply List.ext_getElem
  · simp
  · intro t ht1 ht2;simp [List.getElem_zipIdx, List.getElem_map, List.getElem_range]
theorem auxXFF (l:List Bool) (h:∀ x ∈ l, x = false) :
    l.foldr (·^^·) false = false:=by
  induction l with
  | nil=>rfl
  | cons a l ih =>
    simp only [List.foldr_cons];rw [h a (by simp), ih (fun x hx=>h x (List.mem_cons_of_mem a hx))];rfl
theorem auxSEC {M:List gtWord} {n:Nat} (w:gtWord) :
    auxSyn M n w = auxS 0 (auxCO M n) w:=by
  apply Nat.eq_of_testBit_eq;intro j;rw [auxST];unfold auxCO;rw [auxZZ];by_cases hj:j < M.length
  · rw [auxSynT hj];have hmap:((List.range n).map (fun t =>
          ((auxCol M n t 1, auxCol M n t 2, auxCol M n t 3), 0+t))).map
          (fun p=>(auxC p.1 p.2 w).testBit j)
       =(List.range n).map (fun t =>
            (M.getD j (0, 0)).1.testBit t&&w.2.testBit t ^^
              ((M.getD j (0, 0)).2.testBit t&&w.1.testBit t)):=by
      rw [List.map_map];apply List.map_congr_left;intro t ht;rw [List.mem_range] at ht;simp only [Function.comp_apply, zero_add];set u:=M.getD j (0, 0) with hu;have hcol:∀ v, (auxCol M n t v).testBit j
         =((u.1.testBit t&&decide (v/2=1)) ^^
              (u.2.testBit t&&decide (v%2=1))):=by
        intro v;unfold auxCol;rw [auxSynT hj, auxTC ht];cases hb:((u.1.testBit t&&decide (v/2=1)) ^^
            (u.2.testBit t&&decide (v%2=1))) <;> simp [hb]
      unfold auxC;by_cases h1:w.1.testBit t = true <;> by_cases h2:w.2.testBit t = true
      · simp only [h1, h2, Bool.and_self, if_true];rw [hcol 3];norm_num [h1, h2]
      · have h2':w.2.testBit t = false:=by
          cases h:w.2.testBit t with
          | false=>rfl
          | true=>exact absurd h h2
        simp only [h1, h2', Bool.and_false, Bool.false_eq_true, if_false, if_true];rw [hcol 1];norm_num [h1, h2']
      · have h1':w.1.testBit t = false:=by
          cases h:w.1.testBit t with
          | false=>rfl
          | true=>exact absurd h h1
        simp only [h1', h2, Bool.false_and, Bool.false_eq_true, if_false, if_true];rw [hcol 2];norm_num [h1', h2]
      · have h1':w.1.testBit t = false:=by
          cases h:w.1.testBit t with
          | false=>rfl
          | true=>exact absurd h h1
        have h2':w.2.testBit t = false:=by
          cases h:w.2.testBit t with
          | false=>rfl
          | true=>exact absurd h h2
        simp only [h1', h2', Bool.and_false, Bool.false_and, if_false];simp [h1', h2']
    rw [hmap, auxXFC];have htr:gtTr n (M.getD j (0, 0)) w
       =((List.range n).countP (fun t =>
            (M.getD j (0, 0)).1.testBit t&&w.2.testBit t ^^
              ((M.getD j (0, 0)).2.testBit t&&w.1.testBit t)))%2:=by
      unfold gtTr;rw [auxPEC]
      congr 2
      funext t
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and]
    rw [htr]
  · have hlt:auxSyn M n w < 2^j := lt_of_lt_of_le (auxSynL M n w)
        (Nat.pow_le_pow_right (by norm_num) (by omega:M.length ≤ j))
    rw [auxF hlt];have hfalse:∀ x ∈ ((List.range n).map (fun t =>
          ((auxCol M n t 1, auxCol M n t 2, auxCol M n t 3), 0+t))).map
          (fun p=>(auxC p.1 p.2 w).testBit j), x = false:=by
      intro x hx;rw [List.mem_map] at hx;obtain ⟨p, hp, rfl⟩:=hx;rw [List.mem_map] at hp;obtain ⟨t, _, rfl⟩:=hp;simp only [zero_add];unfold auxC;by_cases h1:w.1.testBit t = true <;> by_cases h2:w.2.testBit t = true
      · simp only [h1, h2, Bool.and_self, if_true];apply auxF;exact lt_of_lt_of_le (auxSynL M n _) (Nat.pow_le_pow_right (by norm_num) (by omega:M.length ≤ j))
      · have h2':w.2.testBit t = false:=by
          cases h:w.2.testBit t with
          | false=>rfl
          | true=>exact absurd h h2
        simp only [h1, h2', Bool.and_false, Bool.false_eq_true, if_false, if_true];apply auxF;exact lt_of_lt_of_le (auxSynL M n _) (Nat.pow_le_pow_right (by norm_num) (by omega:M.length ≤ j))
      · have h1':w.1.testBit t = false:=by
          cases h:w.1.testBit t with
          | false=>rfl
          | true=>exact absurd h h1
        simp only [h1', h2, Bool.false_and, Bool.false_eq_true, if_false, if_true];apply auxF;exact lt_of_lt_of_le (auxSynL M n _) (Nat.pow_le_pow_right (by norm_num) (by omega:M.length ≤ j))
      · have h1':w.1.testBit t = false:=by
          cases h:w.1.testBit t with
          | false=>rfl
          | true=>exact absurd h h1
        have h2':w.2.testBit t = false:=by
          cases h:w.2.testBit t with
          | false=>rfl
          | true=>exact absurd h h2
        simp [h1', h2']
    exact (auxXFF _ hfalse).symm
def auxStep (r:Nat) (c:Nat × Nat × Nat) (ms:List Nat):List Nat := ms.zipIdx.map (fun p=>if p.2=0 then p.1 else
    let prev:=ms.getD (p.2-1) 0;let s1:=auxX r r c.1 prev
    p.1|||(s1|||auxX r r c.2.1 (prev|||s1)))
def auxDp (r:Nat):List (Nat × Nat × Nat) → List Nat → List Nat:=fun cols =>
  List.rec (motive:=fun _=>List Nat → List Nat) (fun ms=>ms)
    (fun c cs ih ms=>ih (auxStep r c ms)) cols
theorem auxSL (r:Nat) (c:Nat × Nat × Nat) (ms:List Nat) :
    (auxStep r c ms).length = ms.length:=by
  simp [auxStep]
theorem auxStepT {r d w s:Nat} {c:Nat × Nat × Nat} {ms:List Nat}
    (hlen:ms.length = d) (hw:w < d) (hs:s < 2^r)
    (hc:c.1 < 2^r∧c.2.1 < 2^r∧c.2.2 < 2^r∧c.2.2 = c.1^^^c.2.1) :
    ((auxStep r c ms).getD w 0).testBit s = true ↔
      (ms.getD w 0).testBit s = true ∨
      (1 ≤ w∧((ms.getD (w-1) 0).testBit (s^^^c.1) = true ∨ (ms.getD (w-1) 0).testBit (s^^^c.2.1) = true ∨ (ms.getD (w-1) 0).testBit (s^^^c.2.2) = true)):=by
  have hwlen:w < ms.length:=by omega
  have hget:(auxStep r c ms).getD w 0
      = if w=0 then ms.getD w 0 else
        ms.getD w 0|||(auxX r r c.1 (ms.getD (w-1) 0) ||| auxX r r c.2.1 (ms.getD (w-1) 0 ||| auxX r r c.1 (ms.getD (w-1) 0))):=by
    unfold auxStep;simp [List.getD_eq_getElem?_getD, hwlen]
  rw [hget];by_cases hw0:w=0
  · simp [hw0]
  · rw [if_neg hw0];have hshift:∀ (x:Nat) (mask:Nat), x < 2^r → (auxX r r x mask).testBit s = mask.testBit (s^^^x):=by
      intro x mask hx;rw [auxXT le_rfl hs, Nat.mod_eq_of_lt hx]
    have hshift2:(auxX r r c.2.1 (ms.getD (w-1) 0 ||| auxX r r c.1 (ms.getD (w-1) 0))).testBit s
       =((ms.getD (w-1) 0).testBit (s^^^c.2.1) || (ms.getD (w-1) 0).testBit (s^^^c.2.2)):=by
      rw [hshift c.2.1 _ hc.2.1, Nat.testBit_or];have ht:s^^^c.2.1 < 2^r:=Nat.xor_lt_two_pow hs hc.2.1;have h1:(auxX r r c.1 (ms.getD (w-1) 0)).testBit (s^^^c.2.1)
         =(ms.getD (w-1) 0).testBit (s^^^c.2.2):=by
        rw [auxXT le_rfl ht, Nat.mod_eq_of_lt hc.1];have hidx:s^^^c.2.1^^^c.1 = s^^^c.2.2:=by
          rw [Nat.xor_assoc, Nat.xor_comm c.2.1 c.1, ← hc.2.2.2]
        rw [hidx]
      rw [h1]
    rw [Nat.testBit_or, Nat.testBit_or, hshift c.1 _ hc.1, hshift2];have hw1:1 ≤ w:=by omega
    constructor
    · intro h;by_cases hA:(ms.getD w 0).testBit s = true
      · exact Or.inl hA
      by_cases hB:(ms.getD (w-1) 0).testBit (s^^^c.1) = true
      · exact Or.inr ⟨hw1, Or.inl hB⟩
      by_cases hC:(ms.getD (w-1) 0).testBit (s^^^c.2.1) = true
      · exact Or.inr ⟨hw1, Or.inr (Or.inl hC)⟩
      by_cases hD:(ms.getD (w-1) 0).testBit (s^^^c.2.2) = true
      · exact Or.inr ⟨hw1, Or.inr (Or.inr hD)⟩
      have hA':(ms.getD w 0).testBit s = false:=by
        cases hh:(ms.getD w 0).testBit s with
        | false=>rfl
        | true=>exact absurd hh hA
      have hB':(ms.getD (w-1) 0).testBit (s^^^c.1) = false:=by
        cases hh:(ms.getD (w-1) 0).testBit (s^^^c.1) with
        | false=>rfl
        | true=>exact absurd hh hB
      have hC':(ms.getD (w-1) 0).testBit (s^^^c.2.1) = false:=by
        cases hh:(ms.getD (w-1) 0).testBit (s^^^c.2.1) with
        | false=>rfl
        | true=>exact absurd hh hC
      have hD':(ms.getD (w-1) 0).testBit (s^^^c.2.2) = false:=by
        cases hh:(ms.getD (w-1) 0).testBit (s^^^c.2.2) with
        | false=>rfl
        | true=>exact absurd hh hD
      rw [hA', hB', hC', hD'] at h;exact Bool.noConfusion h
    · intro h;rcases h with h | ⟨-, h | h | h⟩ <;> rw [h] <;> simp
def auxSp (P:List (Nat × Nat × Nat)) (ms:List Nat) (d r:Nat):Prop := ∀ w s, w < d → s < 2^r → ((ms.getD w 0).testBit s = true ↔
      ∃ a b, a < 2^P.length∧b < 2^P.length ∧ auxW 0 P.length (a, b) = w∧auxS 0 P (a, b) = s)
theorem auxLtF {a len:Nat} (ha:a < 2^(len+1))
    (hb:a.testBit len = false):a < 2^len:=by
  by_contra h
  have hle:2^len ≤ a:=by omega
  have hdiv:a/2^len=1:=by
    apply Nat.div_eq_of_lt_le
    · simpa using hle
    · have:a < 2^len*2:=by
        rwa [pow_succ] at ha
      simpa [mul_comm] using this
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv] at hb;simp at hb
theorem auxSS {P:List (Nat × Nat × Nat)} {ms:List Nat} {d r:Nat}
    {c:Nat × Nat × Nat} (hlen:ms.length = d)
    (hc:c.1 < 2^r∧c.2.1 < 2^r∧c.2.2 < 2^r∧c.2.2 = c.1^^^c.2.1)
    (hspec:auxSp P ms d r) :
    auxSp (P ++ [c]) (auxStep r c ms) d r:=by
  intro w s hw hs;rw [auxStepT hlen hw hs hc];have hlenP:(P ++ [c]).length = P.length+1:=by simp
  constructor
  · rintro (h | ⟨hw1, h | h | h⟩)
    · obtain ⟨a, b, ha, hb, hweight, hsyn⟩:=(hspec w s hw hs).mp h
      refine ⟨a, b, ?_, ?_, ?_, ?_⟩
      · rw [hlenP]
        calc a < 2^P.length:=ha
        _ ≤ 2^(P.length+1):=Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [hlenP]
        calc b < 2^P.length:=hb
        _ ≤ 2^(P.length+1):=Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [hlenP, auxWS];have hba:a.testBit (0+P.length) = false:=by
          simp only [zero_add];exact auxF ha
        have hbb:b.testBit (0+P.length) = false:=by
          simp only [zero_add];exact auxF hb
        rw [hba, hbb];change auxW 0 P.length (a, b)+0 = w;rw [add_zero, hweight]
      · rw [auxSA];have hcontrib:auxC c (0+P.length) (a, b)=0:=by
          unfold auxC;simp only [zero_add, Prod.fst, Prod.snd, auxF ha, auxF hb, Bool.and_false, Bool.false_eq_true, if_false]
        rw [hcontrib, hsyn];simp
    · -- c.1 case: add first component
      have hw':w-1 < d:=by omega
      have hs':s^^^c.1 < 2^r:=Nat.xor_lt_two_pow hs hc.1;obtain ⟨a, b, ha, hb, hweight, hsyn⟩:=(hspec (w-1) (s^^^c.1) hw' hs').mp h;refine ⟨a+2^P.length, b, ?_, ?_, ?_, ?_⟩
      · rw [hlenP, pow_succ];omega
      · rw [hlenP]
        calc b < 2^P.length:=hb
        _ ≤ 2^(P.length+1):=Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [hlenP, auxWS];have hweight':auxW 0 P.length (a+2^P.length, b)
            = auxW 0 P.length (a, b):=by
          apply auxWC;intro t ht;constructor
          · show (a+2^P.length).testBit (0+t) = a.testBit (0+t);simp only [zero_add];exact (auxAdd (auxF ha)).2 t (by omega)
          · rfl
        have hbit:(a+2^P.length).testBit (0+P.length) = true:=by
          simp only [zero_add];exact (auxAdd (auxF ha)).1
        rw [hweight', hbit];simp only [Bool.true_or, Bool.or_true];change auxW 0 P.length (a, b)+1 = w;rw [hweight];omega
      · rw [auxSA];have hsyn':auxS 0 P (a+2^P.length, b)
            = auxS 0 P (a, b):=by
          apply auxSC;intro t ht1 ht2;simp only [zero_add, List.length_cons, List.length_nil] at ht2;constructor
          · show (a+2^P.length).testBit t = a.testBit t;exact (auxAdd (auxF ha)).2 t (by omega)
          · rfl
        have hcontrib:auxC c (0+P.length) (a+2^P.length, b) = c.1:=by
          unfold auxC;simp only [zero_add, Prod.fst, Prod.snd];rw [(auxAdd (auxF ha)).1, auxF hb];simp
        rw [hsyn', hcontrib, hsyn];rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · -- c.2.1 case: add second component
      have hw':w-1 < d:=by omega
      have hs':s^^^c.2.1 < 2^r:=Nat.xor_lt_two_pow hs hc.2.1;obtain ⟨a, b, ha, hb, hweight, hsyn⟩:=(hspec (w-1) (s^^^c.2.1) hw' hs').mp h;refine ⟨a, b+2^P.length, ?_, ?_, ?_, ?_⟩
      · rw [hlenP]
        calc a < 2^P.length:=ha
        _ ≤ 2^(P.length+1):=Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [hlenP, pow_succ];omega
      · rw [hlenP, auxWS];have hweight':auxW 0 P.length (a, b+2^P.length)
            = auxW 0 P.length (a, b):=by
          apply auxWC;intro t ht;constructor
          · rfl
          · show (b+2^P.length).testBit (0+t) = b.testBit (0+t);simp only [zero_add];exact (auxAdd (auxF hb)).2 t (by omega)
        have hbit:(b+2^P.length).testBit (0+P.length) = true:=by
          simp only [zero_add];exact (auxAdd (auxF hb)).1
        rw [hweight', hbit];simp only [Bool.true_or, Bool.or_true];change auxW 0 P.length (a, b)+1 = w;rw [hweight];omega
      · rw [auxSA];have hsyn':auxS 0 P (a, b+2^P.length)
            = auxS 0 P (a, b):=by
          apply auxSC;intro t ht1 ht2;constructor
          · rfl
          · show (b+2^P.length).testBit t = b.testBit t;exact (auxAdd (auxF hb)).2 t (by omega)
        have hcontrib:auxC c (0+P.length) (a, b+2^P.length) = c.2.1:=by
          unfold auxC;simp only [zero_add, Prod.fst, Prod.snd];rw [(auxAdd (auxF hb)).1, auxF ha];simp
        rw [hsyn', hcontrib, hsyn];rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · -- c.2.2 case: add both components
      have hw':w-1 < d:=by omega
      have hs':s^^^c.2.2 < 2^r:=Nat.xor_lt_two_pow hs hc.2.2.1;obtain ⟨a, b, ha, hb, hweight, hsyn⟩:=(hspec (w-1) (s^^^c.2.2) hw' hs').mp h;refine ⟨a+2^P.length, b+2^P.length, ?_, ?_, ?_, ?_⟩
      · rw [hlenP, pow_succ];omega
      · rw [hlenP, pow_succ];omega
      · rw [hlenP, auxWS];have hweight':auxW 0 P.length (a+2^P.length, b+2^P.length)
            = auxW 0 P.length (a, b):=by
          apply auxWC;intro t ht;constructor
          · show (a+2^P.length).testBit (0+t) = a.testBit (0+t);simp only [zero_add];exact (auxAdd (auxF ha)).2 t (by omega)
          · show (b+2^P.length).testBit (0+t) = b.testBit (0+t);simp only [zero_add];exact (auxAdd (auxF hb)).2 t (by omega)
        have hbit:(a+2^P.length).testBit (0+P.length) = true:=by
          simp only [zero_add];exact (auxAdd (auxF ha)).1
        rw [hweight', hbit];simp only [Bool.true_or, Bool.or_true];change auxW 0 P.length (a, b)+1 = w;rw [hweight];omega
      · rw [auxSA];have hsyn':auxS 0 P (a+2^P.length, b+2^P.length)
            = auxS 0 P (a, b):=by
          apply auxSC;intro t ht1 ht2;constructor
          · show (a+2^P.length).testBit t = a.testBit t;exact (auxAdd (auxF ha)).2 t (by omega)
          · show (b+2^P.length).testBit t = b.testBit t;exact (auxAdd (auxF hb)).2 t (by omega)
        have hcontrib:auxC c (0+P.length)
            (a+2^P.length, b+2^P.length) = c.2.2:=by
          unfold auxC;simp only [zero_add, Prod.fst, Prod.snd];rw [(auxAdd (auxF ha)).1, (auxAdd (auxF hb)).1];simp
        rw [hsyn', hcontrib, hsyn];rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rintro ⟨a, b, ha, hb, hweight, hsyn⟩
    rw [hlenP] at ha hb hweight;set a0:=if a.testBit P.length then a-2^P.length else a with ha0;set b0:=if b.testBit P.length then b-2^P.length else b with hb0;have ha0lt:a0 < 2^P.length:=by
      by_cases hba:a.testBit P.length = true
      · rw [ha0, if_pos hba];have hle:2^P.length ≤ a:=(auxSub hba).1;rw [pow_succ] at ha;omega
      · have hba':a.testBit P.length = false:=by
          cases h:a.testBit P.length with
          | false=>rfl
          | true=>exact absurd h hba
        rw [ha0, if_neg hba];exact auxLtF ha hba'
    have hb0lt:b0 < 2^P.length:=by
      by_cases hbb:b.testBit P.length = true
      · rw [hb0, if_pos hbb];have hle:2^P.length ≤ b:=(auxSub hbb).1;rw [pow_succ] at hb;omega
      · have hbb':b.testBit P.length = false:=by
          cases h:b.testBit P.length with
          | false=>rfl
          | true=>exact absurd h hbb
        rw [hb0, if_neg hbb];exact auxLtF hb hbb'
    have hbitsa:∀ t, t < P.length → a0.testBit t = a.testBit t:=by
      intro t ht;by_cases hba:a.testBit P.length = true
      · rw [ha0, if_pos hba];exact (auxSub hba).2.2 t (by omega)
      · rw [ha0, if_neg hba]
    have hbitsb:∀ t, t < P.length → b0.testBit t = b.testBit t:=by
      intro t ht;by_cases hbb:b.testBit P.length = true
      · rw [hb0, if_pos hbb];exact (auxSub hbb).2.2 t (by omega)
      · rw [hb0, if_neg hbb]
    have hweight0:auxW 0 P.length (a0, b0)
        = auxW 0 P.length (a, b):=by
      apply auxWC;intro t ht;simp only [zero_add, Prod.fst, Prod.snd];exact ⟨hbitsa t ht, hbitsb t ht⟩
    have hsyn0:auxS 0 P (a0, b0) = auxS 0 P (a, b):=by
      apply auxSC;intro t ht1 ht2;simp only [zero_add] at ht2;exact ⟨hbitsa t ht2, hbitsb t ht2⟩
    rw [auxWS] at hweight;rw [auxSA] at hsyn;by_cases hba:a.testBit P.length = true <;> by_cases hbb:b.testBit P.length = true
    · have hcontrib:auxC c (0+P.length) (a, b) = c.2.2:=by
        unfold auxC;simp [hba, hbb]
      rw [hcontrib] at hsyn;have hbit:(a.testBit (0+P.length)||b.testBit (0+P.length)) = true:=by
        simp [hba]
      rw [hbit] at hweight;change auxW 0 P.length (a, b)+1 = w at hweight;refine Or.inr ⟨by omega, Or.inr (Or.inr ?_)⟩;have hw':w-1 < d:=by omega
      have hs':s^^^c.2.2 < 2^r:=Nat.xor_lt_two_pow hs hc.2.2.1;apply (hspec (w-1) (s^^^c.2.2) hw' hs').mpr;refine ⟨a0, b0, ha0lt, hb0lt, by rw [hweight0]; omega, ?_⟩;rw [hsyn0, ← hsyn, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · have hbb':b.testBit P.length = false:=by
        cases h:b.testBit P.length with
        | false=>rfl
        | true=>exact absurd h hbb
      have hcontrib:auxC c (0+P.length) (a, b) = c.1:=by
        unfold auxC;simp [hba, hbb']
      rw [hcontrib] at hsyn;have hbit:(a.testBit (0+P.length)||b.testBit (0+P.length)) = true:=by
        simp [hba]
      rw [hbit] at hweight;change auxW 0 P.length (a, b)+1 = w at hweight;refine Or.inr ⟨by omega, Or.inl ?_⟩;have hw':w-1 < d:=by omega
      have hs':s^^^c.1 < 2^r:=Nat.xor_lt_two_pow hs hc.1;apply (hspec (w-1) (s^^^c.1) hw' hs').mpr;refine ⟨a0, b0, ha0lt, hb0lt, by rw [hweight0]; omega, ?_⟩;rw [hsyn0, ← hsyn, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · have hba':a.testBit P.length = false:=by
        cases h:a.testBit P.length with
        | false=>rfl
        | true=>exact absurd h hba
      have hcontrib:auxC c (0+P.length) (a, b) = c.2.1:=by
        unfold auxC;simp [hba', hbb]
      rw [hcontrib] at hsyn;have hbit:(a.testBit (0+P.length)||b.testBit (0+P.length)) = true:=by
        simp [hbb]
      rw [hbit] at hweight;change auxW 0 P.length (a, b)+1 = w at hweight;refine Or.inr ⟨by omega, Or.inr (Or.inl ?_)⟩;have hw':w-1 < d:=by omega
      have hs':s^^^c.2.1 < 2^r:=Nat.xor_lt_two_pow hs hc.2.1;apply (hspec (w-1) (s^^^c.2.1) hw' hs').mpr;refine ⟨a0, b0, ha0lt, hb0lt, by rw [hweight0]; omega, ?_⟩;rw [hsyn0, ← hsyn, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · have hba':a.testBit P.length = false:=by
        cases h:a.testBit P.length with
        | false=>rfl
        | true=>exact absurd h hba
      have hbb':b.testBit P.length = false:=by
        cases h:b.testBit P.length with
        | false=>rfl
        | true=>exact absurd h hbb
      have hcontrib:auxC c (0+P.length) (a, b)=0:=by
        unfold auxC;simp [hba', hbb']
      rw [hcontrib] at hsyn;simp only [Nat.xor_zero] at hsyn;have hbit:(a.testBit (0+P.length)||b.testBit (0+P.length)) = false:=by
        simp [hba', hbb']
      rw [hbit] at hweight;change auxW 0 P.length (a, b)+0 = w at hweight;rw [add_zero] at hweight;refine Or.inl ?_;apply (hspec w s hw hs).mpr;exact ⟨a0, b0, ha0lt, hb0lt, by rw [hweight0, hweight], by rw [hsyn0, hsyn]⟩
theorem auxDS {P cols:List (Nat × Nat × Nat)} {ms:List Nat} {d r:Nat}
    (hlen:ms.length = d)
    (hcols:∀ c ∈ cols, c.1 < 2^r∧c.2.1 < 2^r∧c.2.2 < 2^r∧c.2.2 = c.1^^^c.2.1)
    (hspec:auxSp P ms d r) :
    auxSp (P ++ cols) (auxDp r cols ms) d r:=by
  induction cols generalizing P ms with
  | nil =>
    simp only [List.append_nil];exact hspec
  | cons c cs ih =>
    have hc:c.1 < 2^r∧c.2.1 < 2^r∧c.2.2 < 2^r∧c.2.2 = c.1^^^c.2.1 := hcols c (by simp);have hcs:∀ x ∈ cs, x.1 < 2^r∧x.2.1 < 2^r∧x.2.2 < 2^r ∧ x.2.2 = x.1^^^x.2.1 := fun x hx=>hcols x (List.mem_cons_of_mem c hx);have hstep:auxSp (P ++ [c]) (auxStep r c ms) d r := auxSS hlen hc hspec;have hlen':(auxStep r c ms).length = d:=by
      rw [auxSL, hlen]
    have h:=ih hlen' hcs hstep;have happ:P ++ c :: cs=(P ++ [c]) ++ cs:=by simp
    rw [happ];exact h
theorem auxIS {d r:Nat} (hd:0 < d) :
    auxSp [] (1 :: List.replicate (d-1) 0) d r:=by
  intro w s hw hs;constructor
  · intro h;by_cases hw0:w=0
    · subst hw0
      simp only [List.getD_cons_zero] at h;have hs0:s=0:=by
        by_contra hne
        have:(1:Nat).testBit s = false:=by
          rw [Nat.testBit_eq_decide_div_mod_eq];have hdiv:1/2^s=0:=by
            apply Nat.div_eq_of_lt
            calc 1 < 2^1:=by norm_num
            _ ≤ 2^s:=Nat.pow_le_pow_right (by norm_num) (by omega)
          simp [hdiv]
        rw [this] at h;exact Bool.noConfusion h
      exact ⟨0, 0, by simp, by simp, rfl, by simp [hs0, auxS]⟩
    · obtain ⟨w', rfl⟩:∃ w', w = w'+1:=⟨w-1, by omega⟩
      simp only [List.getD_cons_succ] at h;have hget:(List.replicate (d-1) 0).getD w' 0=0:=by
        rw [List.getD_eq_getElem?_getD];cases hge:(List.replicate (d-1) 0)[w']? with
        | none=>rfl
        | some x =>
          have hx:x ∈ List.replicate (d-1) 0:=List.mem_of_getElem? hge;simp at hx;simp [hx]
      rw [hget] at h;simp [Nat.testBit_eq_decide_div_mod_eq] at h
  · rintro ⟨a, b, ha, hb, hweight, hsyn⟩
    simp only [List.length_nil, pow_zero] at ha hb;have ha0:a=0:=by omega
    have hb0:b=0:=by omega
    subst ha0;subst hb0;simp only [List.length_nil] at hweight;have hw0:w=0:=by
      unfold auxW at hweight;simp at hweight;omega
    subst hw0;have hs0:s=0:=by
      simp [auxS] at hsyn;omega
    subst hs0;simp
theorem auxCX {M:List gtWord} {n i:Nat} (hi:i < n) :
    auxCol M n i 3 = auxCol M n i 1^^^auxCol M n i 2:=by
  apply Nat.eq_of_testBit_eq;intro j;by_cases hj:j < M.length
  · have hcol:∀ v, (auxCol M n i v).testBit j
       =(((M.getD j (0, 0)).1.testBit i&&decide (v/2=1)) ^^
            ((M.getD j (0, 0)).2.testBit i&&decide (v%2=1))):=by
      intro v;unfold auxCol;rw [auxSynT hj, auxTC hi];cases hb:(((M.getD j (0, 0)).1.testBit i&&decide (v/2=1)) ^^
          ((M.getD j (0, 0)).2.testBit i&&decide (v%2=1))) <;> simp [hb]
    rw [hcol 3, Nat.testBit_xor, hcol 1, hcol 2];norm_num;exact Bool.xor_comm _ _
  · have hlt:∀ v, auxCol M n i v < 2^j:=fun v =>
      lt_of_lt_of_le (auxSynL M n _)
        (Nat.pow_le_pow_right (by norm_num) (by omega:M.length ≤ j))
    rw [auxF (hlt 3), Nat.testBit_xor, auxF (hlt 1), auxF (hlt 2)];rfl
theorem auxCC {M:List gtWord} {n:Nat} :
    ∀ c ∈ auxCO M n, c.1 < 2^M.length∧c.2.1 < 2^M.length∧c.2.2 < 2^M.length ∧ c.2.2 = c.1^^^c.2.1:=by
  intro c hc;unfold auxCO at hc;rw [List.mem_map] at hc;obtain ⟨i, hi, rfl⟩:=hc;rw [List.mem_range] at hi;exact ⟨auxSynL M n _, auxSynL M n _, auxSynL M n _, auxCX hi⟩
theorem auxGWZ (n:Nat):gtWeight n (0, 0)=0:=by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [show gtWeight (n+1) (0, 0)
       =(if (0:Nat)%2=0∧(0:Nat)%2=0 then 0 else 1) +
          gtWeight n ((0:Nat)/2, (0:Nat)/2) from rfl]
    simp [ih]
theorem auxCPP {α:Type} {l:List α} {p:α → Bool} {t:α}
    (ht:t ∈ l) (hp:p t = true):0 < l.countP p:=by
  induction l with
  | nil=>simp at ht
  | cons a l ih =>
    rw [List.countP_cons];by_cases ha:a = t
    · subst ha
      simp [hp]
    · have ht':t ∈ l:=by
        cases ht with
        | head=>exact absurd rfl ha
        | tail _ h=>exact h
      have:=ih ht'
      omega
theorem auxGWS (n a b:Nat) :
    gtWeight (n+1) (a, b)
     =(if a%2=0∧b%2=0 then 0 else 1)+gtWeight n (a/2, b/2):=rfl
theorem auxGLS {n D:Nat} {w:gtWord} (hw:w ∈ gtLow n D) :
    gtWeight n w ≤ D∧w.1 < 2^n∧w.2 < 2^n:=by
  induction n generalizing D w with
  | zero =>
    have hw0:w=(0, 0):=by
      have h2:w ∈ [(0, 0)]:=hw;simpa using h2
    subst hw0;simp [auxGWZ, Nat.two_pow_pos]
  | succ n ih =>
    cases D with
    | zero =>
      have hw0:w=(0, 0):=by
        have h2:w ∈ [(0, 0)]:=hw;simpa using h2
      subst hw0;simp [auxGWZ, Nat.two_pow_pos]
    | succ D =>
      have hw':w ∈ (gtLow n (D+1)).map (fun (a, b)=>(2*a, 2*b)) ++
          ((gtLow n D).flatMap (fun (a, b) =>
            [(2*a+1, 2*b), (2*a, 2*b+1), (2*a+1, 2*b+1)])):=hw
      rcases List.mem_append.mp hw' with h | h
      · rw [List.mem_map] at h;obtain ⟨⟨a, b⟩, hab, rfl⟩:=h;obtain ⟨hweight, ha, hb⟩:=ih hab;refine ⟨?_, ?_, ?_⟩
        · have heq:gtWeight (n+1) (2*a, 2*b) = gtWeight n (a, b):=by
            rw [auxGWS, show (2*a)/2 = a from by omega, show (2*b)/2 = b from by omega];simp
          rw [heq];exact hweight
        · show 2*a < 2^(n+1);rw [pow_succ];omega
        · show 2*b < 2^(n+1);rw [pow_succ];omega
      · rw [List.mem_flatMap] at h;obtain ⟨⟨a, b⟩, hab, hw''⟩:=h;obtain ⟨hweight, ha, hb⟩:=ih hab;simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw'';rcases hw'' with rfl | rfl | rfl
        · refine ⟨?_, ?_, ?_⟩
          · have heq:gtWeight (n+1) (2*a+1, 2*b)
               =1+gtWeight n (a, b):=by
              rw [auxGWS, show (2*a+1)/2 = a from by omega, show (2*b)/2 = b from by omega];simp
            rw [heq];omega
          · show 2*a+1 < 2^(n+1);rw [pow_succ];omega
          · show 2*b < 2^(n+1);rw [pow_succ];omega
        · refine ⟨?_, ?_, ?_⟩
          · have heq:gtWeight (n+1) (2*a, 2*b+1)
               =1+gtWeight n (a, b):=by
              rw [auxGWS, show (2*a)/2 = a from by omega, show (2*b+1)/2 = b from by omega];simp
            rw [heq];omega
          · show 2*a < 2^(n+1);rw [pow_succ];omega
          · show 2*b+1 < 2^(n+1);rw [pow_succ];omega
        · refine ⟨?_, ?_, ?_⟩
          · have heq:gtWeight (n+1) (2*a+1, 2*b+1)
               =1+gtWeight n (a, b):=by
              rw [auxGWS, show (2*a+1)/2 = a from by omega, show (2*b+1)/2 = b from by omega];simp
            rw [heq];omega
          · show 2*a+1 < 2^(n+1);rw [pow_succ];omega
          · show 2*b+1 < 2^(n+1);rw [pow_succ];omega
theorem auxSZ (M:List gtWord):(0, 0) ∈ gtSpan M:=by
  have h:∀ (M:List gtWord) (L:List gtWord), (0, 0) ∈ L → (0, 0) ∈ M.foldl (fun L a=>L ++ L.map (gtPlus a)) L:=by
    intro M;induction M with
    | nil=>intro L hL; exact hL
    | cons a M ih =>
      intro L hL;apply ih;exact List.mem_append_left _ hL
  exact h M [(0, 0)] (by simp)
theorem auxWZ {n:Nat} {w:gtWord} (hweight:auxW 0 n w=0)
    (hb1:w.1 < 2^n) (hb2:w.2 < 2^n):w=(0, 0):=by
  have hbits:∀ t, t < n → w.1.testBit t = false∧w.2.testBit t = false:=by
    intro t ht
    by_contra hcon
    have hpos:0 < auxW 0 n w:=by
      unfold auxW;apply auxCPP (List.mem_range.mpr ht);by_cases h1:w.1.testBit t = true
      · simp [h1]
      · have h1':w.1.testBit t = false:=by
          cases h:w.1.testBit t with
          | false=>rfl
          | true=>exact absurd h h1
        have h2:w.2.testBit t = true:=by
          by_contra h2
          have h2':w.2.testBit t = false:=by
            cases h:w.2.testBit t with
            | false=>rfl
            | true=>exact absurd h h2
          exact hcon ⟨h1', h2'⟩
        simp [h2]
    omega
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq
    intro t;by_cases ht:t < n
    · rw [(hbits t ht).1];simp [Nat.testBit_eq_decide_div_mod_eq]
    · rw [auxF (lt_of_lt_of_le hb1
        (Nat.pow_le_pow_right (by norm_num) (by omega:n ≤ t)))]
      simp [Nat.testBit_eq_decide_div_mod_eq]
  · apply Nat.eq_of_testBit_eq
    intro t;by_cases ht:t < n
    · rw [(hbits t ht).2];simp [Nat.testBit_eq_decide_div_mod_eq]
    · rw [auxF (lt_of_lt_of_le hb2
        (Nat.pow_le_pow_right (by norm_num) (by omega:n ≤ t)))]
      simp [Nat.testBit_eq_decide_div_mod_eq]
theorem auxNB {M:List gtWord} {n k d:Nat} (hd:0 < d)
    (hdp:(auxDp M.length (auxCO M n) (1 :: List.replicate (d-1) 0)).map
        (fun m=>m%2)=1 :: List.replicate (d-1) 0) :
    gtNoBadWords M n k d = true:=by
  unfold gtNoBadWords;rw [List.all_eq_true];intro w hw;obtain ⟨hweight, hb1, hb2⟩:=auxGLS hw;by_cases hdual:gtInDual n M w = true
  · by_cases hw0:w=(0, 0)
    · subst hw0
      cases k with
      | zero=>simp
      | succ k =>
        simp [List.contains_iff_mem, auxSZ]
    · exfalso
      have hsyn:auxS 0 (auxCO M n) w=0:=by
        rw [← auxSEC];exact auxSynZ hdual
      have hweightPos:1 ≤ gtWeight n w:=by
        by_contra hcon
        have h0:gtWeight n w=0:=by omega
        rw [auxWE] at h0;exact hw0 (auxWZ h0 hb1 hb2)
      have hlen:(1 :: List.replicate (d-1) 0).length = d:=by
        simp only [List.length_cons, List.length_replicate];omega
      have hspec:=auxDS (P:=[]) (cols:=auxCO M n)
        (ms:=1 :: List.replicate (d-1) 0) (d:=d) (r:=M.length)
        hlen auxCC (auxIS hd)
      simp only [List.nil_append] at hspec;have hcolsLen:(auxCO M n).length = n:=by
        simp [auxCO]
      have hbit:=(hspec (gtWeight n w) 0 (by omega)
        (Nat.two_pow_pos _)).mpr
        ⟨w.1, w.2, by rwa [hcolsLen], by rwa [hcolsLen], ?_, ?_⟩
      · have hmod:((auxDp M.length (auxCO M n)
            (1 :: List.replicate (d-1) 0)).getD (gtWeight n w) 0)%2=0:=by
          have h:=congrArg (fun l=>l.getD (gtWeight n w) ((fun m=>m%2) 0)) hdp;rw [List.getD_map] at h;obtain ⟨w', hw'⟩:∃ w', gtWeight n w = w'+1:=⟨gtWeight n w-1, by omega⟩;rw [hw'] at h ⊢;simp only [List.getD_cons_succ] at h;have hget:(List.replicate (d-1) 0).getD w' ((fun m=>m%2) 0)=0:=by
            rw [List.getD_eq_getElem?_getD];cases hge:(List.replicate (d-1) 0)[w']? with
            | none=>rfl
            | some x =>
              have hx:x ∈ List.replicate (d-1) 0:=List.mem_of_getElem? hge;simp at hx;simp [hx]
          rw [hget] at h;exact h
        rw [Nat.testBit_eq_decide_div_mod_eq] at hbit;simp only [pow_zero, Nat.div_one, hmod] at hbit;exact Bool.noConfusion hbit
      · rw [hcolsLen, ← auxWE]
      · cases w with
        | mk a b=>exact hsyn
  · have hdual':gtInDual n M w = false:=by
      cases h:gtInDual n M w with
      | false=>rfl
      | true=>exact absurd h hdual
    cases k <;> simp [hdual']
theorem auxPX (n p q:Nat) :
    gtParity n (p^^^q) = gtParity n p^^^gtParity n q:=by
  induction n generalizing p q with
  | zero=>simp [gtParity]
  | succ n ih =>
    have hmod:(p^^^q)%2 = p%2^^^q%2:=by
      have h1:p%2=0∨p%2=1:=by omega
      have h2:q%2=0∨q%2=1:=by omega
      rcases h1 with h | h <;> rcases h2 with h' | h' <;>
        (have h3:(p^^^q)%2^1 = p%2^1^^^q%2^1 := Nat.xor_mod_two_pow; simp only [pow_one] at h3; rw [h3, h, h'])
    have hdiv:(p^^^q)/2 = p/2^^^q/2:=by
      apply Nat.eq_of_testBit_eq;intro t;rw [← auxTS, Nat.testBit_xor, auxTS, auxTS, Nat.testBit_xor]
    show (p^^^q)%2^^^gtParity n ((p^^^q)/2)
       =(p%2^^^gtParity n (p/2))^^^(q%2^^^gtParity n (q/2))
    rw [hmod, hdiv, ih];have h1:p%2=0∨p%2=1:=by omega
    have h2:q%2=0∨q%2=1:=by omega
    have h3:gtParity n (p/2)=0∨gtParity n (p/2)=1:=by
      have:=auxPL n (p/2)
      omega
    have h4:gtParity n (q/2)=0∨gtParity n (q/2)=1:=by
      have:=auxPL n (q/2)
      omega
    rcases h1 with h | h <;> rcases h2 with h' | h' <;>
      rcases h3 with h'' | h'' <;> rcases h4 with h''' | h''' <;>
      simp [h, h', h'', h''']
theorem auxTCm (n:Nat) (a u:gtWord):gtTr n a u = gtTr n u a:=by
  unfold gtTr;rw [Nat.and_comm a.1 u.2, Nat.and_comm a.2 u.1, Nat.xor_comm]
theorem auxTP (n:Nat) (u a x:gtWord) :
    gtTr n u (gtPlus a x) = gtTr n u a^^^gtTr n u x:=by
  unfold gtTr gtPlus;have heq:(u.1&&&(a.2^^^x.2))^^^(u.2&&&(a.1^^^x.1))
     =((u.1&&&a.2)^^^(u.2&&&a.1))^^^((u.1&&&x.2)^^^(u.2&&&x.1)):=by
    apply Nat.eq_of_testBit_eq;intro t;simp only [Nat.testBit_xor, Nat.testBit_and];cases u.1.testBit t <;> cases u.2.testBit t <;> cases a.1.testBit t <;>
      cases a.2.testBit t <;> cases x.1.testBit t <;> cases x.2.testBit t <;> rfl
  rw [heq, auxPX]
theorem auxTSZ {M:List gtWord} {n:Nat} {u:gtWord}
    (hu:gtInDual n M u = true) :
    ∀ x ∈ gtSpan M, gtTr n u x=0:=by
  have hrows:∀ a ∈ M, gtTr n u a=0:=by
    intro a ha;have h:=(List.all_eq_true.mp hu) a ha;simp only [beq_iff_eq] at h;rw [auxTCm] at h;exact h
  have h:∀ (M:List gtWord) (L:List gtWord), (∀ x ∈ L, gtTr n u x=0) → (∀ a ∈ M, gtTr n u a=0) → ∀ x ∈ M.foldl (fun L a=>L ++ L.map (gtPlus a)) L, gtTr n u x=0:=by
    intro M;induction M with
    | nil=>intro L hL _ x hx; exact hL x hx
    | cons a M ih =>
      intro L hL hM x hx;apply ih _ _ (fun b hb=>hM b (List.mem_cons_of_mem a hb)) x hx;intro y hy;rcases List.mem_append.mp hy with hy | hy
      · exact hL y hy
      · rw [List.mem_map] at hy;obtain ⟨z, hz, rfl⟩:=hy;rw [auxTP, hM a (by simp), hL z hz];rfl
  exact h M [(0, 0)] (by
    intro x hx;simp only [List.mem_singleton] at hx;rw [hx];unfold gtTr;simp [auxPEC]) hrows
theorem auxWOS {M:List gtWord} {n k d:Nat} {w u:gtWord}
    (hk:k ≠ 0) (hb1:w.1 < 2^n) (hb2:w.2 < 2^n)
    (hweight:gtWeight n w = d) (hdual:gtInDual n M w = true)
    (hsepDual:gtInDual n M u = true) (hsepTr:gtTr n u w=1) :
    gtAtDistance M n k d w:=by
  refine ⟨hb1, hb2, hweight, hdual, ?_⟩;rw [if_neg hk]
  by_contra hcon
  have hmem:w ∈ gtSpan M:=by
    rw [← List.contains_iff_mem];cases h:(gtSpan M).contains w with
    | false=>exact absurd h hcon
    | true=>rfl
  have h0:=auxTSZ hsepDual w hmem;rw [hsepTr] at h0;exact Nat.one_ne_zero h0
theorem auxWZ2 {M:List gtWord} {n d:Nat} {w:gtWord}
    (hb1:w.1 < 2^n) (hb2:w.2 < 2^n)
    (hweight:gtWeight n w = d) (hdual:gtInDual n M w = true)
    (hw:w ≠ (0, 0)) :
    gtAtDistance M n 0 d w :=
  ⟨hb1, hb2, hweight, hdual, by simpa using hw⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem aux31_0:gtNoBadWords (gtQuasiRows [[1,0,0,0,0,0,0],[3,1,3,2,0,0,2]] 7) 14 0 6 = true := auxNB (by norm_num) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem aux31_1:gtNoBadWords (gtQuasiRows [[1,0,1,1,1,0,0],[1,3,2,2,1,0,3]] 7) 14 8 3 = true := auxNB (by norm_num) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem aux31_2:gtNoBadWords (gtQuasiRows [[1,0,0,0,0],[1,1,3,0,0],[1,1,2,2,0]] 5) 15 5 4 = true := auxNB (by norm_num) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem aux31_3:gtNoBadWords (gtQuasiRows [[1,1,0,0,0,0],[1,0,1,3,0,0],[1,1,2,1,2,0]] 6) 18 6 5 = true := auxNB (by norm_num) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem aux31_4:gtNoBadWords (gtQuasiRows [[1,0,0,0,0],[1,3,1,0,0],[1,1,1,1,2],[1,1,3,2,3]] 5) 20 10 4 = true := auxNB (by norm_num) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem aux31_5:gtNoBadWords (gtQuasiRows [[1,0,0,0,0],[1,2,1,2,0],[0,1,0,1,3],[1,2,3,2,1],[1,0,2,2,0]] 5) 25 15 4 = true := auxNB (by norm_num) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem aux31_6:gtNoBadWords (gtQuasiRows [[2,2,3,1,0,0,0],[3,0,3,1,0,0,0],[1,3,3,1,2,3,0],[3,2,3,2,2,0,0]] 7) 28 14 5 = true := auxNB (by norm_num) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem aux31_7:gtNoBadWords (gtQuasiRows [[1,1,1,0,0],[1,0,2,0,0],[1,1,3,2,0],[1,2,1,2,3],[1,0,2,1,0],[1,2,1,0,0]] 5) 30 20 4 = true := auxNB (by norm_num) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem aux31_8:gtNoBadWords (gtQuasiRows [[0,0,1,2,2],[0,1,1,2,1],[0,0,1,0,3],[0,0,1,2,1],[0,0,1,0,1],[1,2,1,2,3],[1,1,1,3,2],[0,1,2,1,3]] 5) 40 30 4 = true := auxNB (by norm_num) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem prove_claim_31:claim_31:=by
  intro r hr
  fin_cases hr
  · refine ⟨by decide, by decide, by decide, by decide, aux31_0, ⟨(8640, 13056), auxWZ2 (by decide) (by decide) (by decide) (by decide) (by norm_num)⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, aux31_1, ⟨(11264, 0), auxWOS (u:=(897, 1024)) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, aux31_2, ⟨(8832, 4096), auxWOS (u:=(4306, 0)) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, aux31_3, ⟨(19456, 153600), auxWOS (u:=(23055, 0)) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, aux31_4, ⟨(983040, 393216), auxWOS (u:=(131705, 0)) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, aux31_5, ⟨(31457280, 12582912), auxWOS (u:=(4194599, 0)) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, aux31_6, ⟨(235405312, 101711872), auxWOS (u:=(1060555, 0)) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, aux31_7, ⟨(1006632960, 402653184), auxWOS (u:=(134217991, 0)) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, aux31_8, ⟨(619012161536, 137438953472), auxWOS (u:=(137438961706, 0)) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩

end Sub.S9481
