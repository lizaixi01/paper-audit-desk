import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Audit.A6964

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10766

/- An elementary proof of Lemma 10, valid already for real x ≥ 4096.
   Write P(x) for the reciprocal prime sum and M(x) for ∑ Λ(n)/n.
   First bound M(x) ≤ log x − 0.30 by a linear combination of
   log-factorials. The integral weights below are just witnesses:
   the kernel checks every required remainder, log bracket and sum.
   Then combine a finite estimate at 4096 with one-step Abel summation.
   No estimate for the Meissel-Mertens constant is assumed. -/
open Finset Real Audit.A6964
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction

/- Integer bounds for 512 times the binary logarithm, by 13 comparisons. -/

def binaryBelow (x b : ℕ) : List ℕ → ℕ
  | [] => b
  | t::ts => binaryBelow x (if 2^(b+t) ≤ x then b+t else b) ts

def scaleLog (n : ℕ) :=
  binaryBelow (n^512) 0 [4096,2048,1024,512,256,128,64,32,16,8,4,2,1]

lemma binary_lower (x b : ℕ) (ts : List ℕ) (h : 2^b ≤ x) :
    2^(binaryBelow x b ts) ≤ x := by
  induction ts generalizing b with
  | nil => exact h
  | cons t ts ih =>
    rw [binaryBelow]
    apply ih
    split
    · assumption
    · exact h

lemma scale_lower {n : ℕ} (hn : 0 < n) :
    (scaleLog n : ℝ)*log 2 ≤ 512 * log n := by
  have h₁ : 2^scaleLog n ≤ n^512 :=
    binary_lower _ _ _ (by simp [show 1 ≤ n^512 from pow_pos hn _])
  have h₂ : (2 : ℝ)^scaleLog n ≤ (n : ℝ)^512 := by exact_mod_cast h₁
  have := log_le_log (by positivity) h₂
  rw [log_pow, log_pow] at this
  push_cast at this
  exact this

lemma scale_upper {n : ℕ} (hn : 0 < n) (hb : n^512 < 2^(scaleLog n+1)) :
    512 * log n ≤ ((scaleLog n : ℝ)+1)*log 2 := by
  have h : (n : ℝ)^512 ≤ (2 : ℝ)^(scaleLog n+1) := by exact_mod_cast hb.le
  have := log_le_log (by positivity) h
  rw [log_pow, log_pow] at this
  push_cast at this
  exact this

lemma log4096 : log 4096 = 12 * log 2 := by
  have h := log_pow 2 12
  norm_num at h
  exact h

lemma log12 : 512 * log 12 ≤ 1836 * log 2 := by
  have h := scale_upper (n:=12) (by decide) (by decide +kernel)
  rw [show scaleLog 12 = 1835 by decide +kernel] at h
  norm_num at h
  exact h

def posWeights : List (ℕ × ℕ) :=
  [(12,10833913),(13,769231),(14,714286),(15,666667),(16,625000),(17,588235),(18,555556),(19,526316),(20,500000),(21,476190),(22,454545),(23,434783),(27,425651),(29,344828),(31,274433),(32,41173),(33,263105),(35,285714),(45,7969),(53,188679),(55,29790),(59,116424),(72,546863)]

def negWeights : List (ℕ × ℕ) :=
  [(24,4583625),(36,2607974),(38,170488),(60,429728),(61,79841),(62,134864),(84,129690),(86,15320),(87,108457),(91,19804),(92,43166),(93,1569),(95,11677),(99,47687),(102,50476),(105,75810),(106,108420),(112,46372),(124,85875),(125,15956),(129,11570),(130,15357),(132,33214),(135,86574),(138,69580),(140,71429),(147,79173),(148,7940),(150,7079),(154,36638),(156,14979),(164,54570),(165,1787),(174,15851),(176,34833),(177,21636),(189,41032),(191,35647),(196,8146),(208,60627),(213,30688),(215,3791),(222,40774),(228,59942),(231,31150),(234,28545)]

def powers : List (ℕ × ℕ) :=
  [(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(5,2),(5,3),(5,4),(5,5),(7,2),(7,3),(7,4),(11,2),(11,3),(13,2),(13,3),(17,2),(19,2),(23,2),(29,2),(31,2),(37,2),(41,2),(43,2),(47,2),(53,2),(59,2),(61,2)]

def rwt (i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j,q)::xs => q*(i%j)+rwt i xs

def checkAt (i : ℕ) : Bool := decide (rwt i posWeights + 10000000 ≤ rwt i negWeights)

set_option maxRecDepth 20000 in
lemma smallCheck : (List.range' 12 1524).all checkAt = true := by decide +kernel


def upperTerm (n : ℕ) : ℕ :=
  if (if n ≤ 64 then decide (Nat.Prime n) else Nat.gcd n (Nat.factorial 64) == 1) then
    (10000*(6144-scaleLog n)+n-1)/n else 0

def upperLoop : ℕ → ℕ
  | 0 => 0
  | n+1 => upperLoop n + upperTerm n

set_option maxRecDepth 20000 in
lemma upperCheck : upperLoop 4097 = 94611988 := by decide +kernel

lemma powersCheck : (powers.map (fun p => 10000 * scaleLog p.1 / (p.1^p.2))).sum = 5446398 := by decide +kernel
lemma powersDistinct : (powers.map (fun p => p.1^p.2)).Nodup := by decide +kernel
lemma powersGood : powers.all (fun p => decide (Nat.Prime p.1 ∧ 2 ≤ p.2 ∧ p.1^p.2 ≤ 4096)) = true := by decide +kernel
lemma logCheck : scaleLog 12 = 1835 := by decide +kernel
lemma goodWeights : (posWeights ++ negWeights).all (fun p => decide (12 ≤ p.1 ∧ p.1 ≤ 234)) = true := by decide +kernel

/- The two lists encode a majorant by a linear combination of floors.
   Mass difference 10^7 gives leading coefficient one.
   For every integer i in [12,1536), the signed weighted sum of i % j
   is at most -10^7. The estimates above and below are kernel checks. -/
def mass (w : List (ℕ × ℕ)) := (w.map Prod.snd).sum

def weightedSize (w : List (ℕ × ℕ)) := (w.map fun t => t.2*t.1).sum

def weightedLog (w : List (ℕ × ℕ)) := (w.map fun t => t.2*scaleLog t.1).sum

def fw (i : ℕ) (w : List (ℕ × ℕ)) := (w.map fun t => t.2*(t.1*(i/t.1))).sum

lemma totals : mass posWeights = 19669351 ∧ weightedSize posWeights = 348247161 ∧
    weightedLog posWeights = 39991188510 ∧ mass negWeights = 9669351 ∧
    weightedSize negWeights = 480918657 ∧ weightedLog negWeights = 26071246343 := by
  decide +kernel

lemma upperScales : (posWeights ++ negWeights).all
    (fun p => decide (p.1^512 < 2^(scaleLog p.1+1))) = true := by decide +kernel

lemma fill (i : ℕ) (w : List (ℕ × ℕ)) :
    fw i w + rwt i w = mass w * i := by
  induction w with
  | nil => simp [fw,rwt,mass]
  | cons t w ih =>
    rcases t with ⟨j,q⟩
    change q*(j*(i/j)) + fw i w + (q*(i%j) + rwt i w) = (q + mass w)*i
    rw [add_add_add_comm,← mul_add,Nat.div_add_mod,ih,add_mul]

lemma crude (i : ℕ) (w : List (ℕ × ℕ)) (h : ∀ t ∈ w, 0 < t.1) :
    rwt i w + mass w ≤ weightedSize w := by
  induction w with
  | nil => simp [mass,weightedSize,rwt]
  | cons t w ih =>
    rcases t with ⟨j,q⟩
    change q*(i%j) + rwt i w + (q + mass w) ≤ q*j + weightedSize w
    rw [add_add_add_comm,← mul_add_one]
    exact Nat.add_le_add (Nat.mul_le_mul_left q (Nat.mod_lt i (h _ List.mem_cons_self)))
      (ih fun t ht => h _ (List.mem_cons_of_mem _ ht))

lemma grid_bound {i : ℕ} (hi : 12 ≤ i) :
    10000000*(i+1) + fw i negWeights ≤
      fw i posWeights + (if 1536 ≤ i then 348247161 else 0) := by
  obtain ⟨a,b,_,d,_,_⟩ := totals
  have ha := fill i posWeights
  have hb := fill i negWeights
  rw [a] at ha
  rw [d] at hb
  split
  · have hc := crude i posWeights (by
      intro t ht
      have hh := of_decide_eq_true (List.all_eq_true.mp goodWeights t (List.mem_append_left _ ht))
      omega)
    rw [a,b] at hc
    omega
  · have hm : i ∈ List.range' 12 1524 :=
      List.mem_range'.mpr ⟨i-12,by omega,by omega⟩
    have hc := of_decide_eq_true (List.all_eq_true.mp smallCheck i hm)
    omega

lemma ratio_bound {x n : ℕ} (hn : 0 < n) (hx : n ≤ x) :
    120000000*(x:ℝ)/n + (fw (12*x/n) negWeights : ℝ) ≤
      (fw (12*x/n) posWeights : ℝ) + (if n ≤ x/128 then 348247161 else 0) := by
  let i := 12*x/n
  have hi : 12 ≤ i := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hg := grid_bound hi
  have hcase : 1536 ≤ i ↔ n ≤ x/128 := by
    unfold i
    rw [Nat.le_div_iff_mul_le hn,Nat.le_div_iff_mul_le (by decide : 0 < 128)]
    omega
  simp only [hcase] at hg
  have hg' : 10000000*((i:ℝ)+1) + (fw i negWeights : ℝ) ≤
      (fw i posWeights : ℝ) + (if n ≤ x/128 then 348247161 else 0) := by
    split <;> rename_i h <;> simp only [h,ite_true,ite_false] at hg <;> exact_mod_cast hg
  have h' : 12*x < (i+1)*n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self i)
  have hi' : (12:ℝ)*x < ((i:ℝ)+1)*n := by exact_mod_cast h'
  refine le_trans (add_le_add_left ?_ _) hg'
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
  linarith

/- The weighted divisor sums are exactly log-factorials. -/
lemma factorial_sum {x y : ℕ} (hy : y ≤ x) :
    (∑ n ∈ range (x+1), Λ n * (↑(y/n):ℝ)) = log y.factorial := by
  have hswap :
      (∑ k ∈ range (y+1), ∑ n ∈ k.divisors, Λ n) =
      ∑ n ∈ range (x+1), ∑ _k ∈ (range (y+1)).filter (fun k => k ≠ 0 ∧ n ∣ k), Λ n := by
    apply Finset.sum_comm' (f := fun _ n => Λ n)
    intro k n
    simp only [mem_range,Nat.mem_divisors,mem_filter]
    constructor
    · rintro ⟨hk,hd,hn⟩
      have hnk := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
      exact ⟨⟨hk,hn,hd⟩,by omega⟩
    · rintro ⟨⟨hk,hn,hd⟩,_⟩
      exact ⟨hk,hd,hn⟩
  simp only [vonMangoldt_sum, sum_const, Nat.card_multiples', nsmul_eq_mul] at hswap
  rw [sum_range_succ', Nat.cast_zero, log_zero, add_zero] at hswap
  push_cast at hswap
  rw [Real.sum_log_add_one_eq_log_factorial] at hswap
  rw [hswap]
  exact sum_congr rfl fun _ _ => mul_comm _ _

noncomputable def weightedFact (x : ℕ) (w : List (ℕ × ℕ)) : ℝ :=
  (w.map fun t => (t.2:ℝ)*t.1*log (12*x/t.1).factorial).sum

lemma floor_fact (x : ℕ) (w : List (ℕ × ℕ)) (hw : ∀ t ∈ w, 12 ≤ t.1) :
    (∑ n ∈ range (x+1), Λ n * (fw (12*x/n) w : ℝ)) = weightedFact x w := by
  induction w with
  | nil => simp [fw,weightedFact]
  | cons t w ih =>
    rcases t with ⟨j,q⟩
    have hj : 12 ≤ j := hw _ List.mem_cons_self
    have hx : 12*x/j ≤ x := by
      rw [Nat.div_le_iff_le_mul (by omega : 0 < j)]
      have h' := Nat.mul_le_mul_right x hj
      rw [Nat.mul_comm j x] at h'
      omega
    have hw' : ∀ t ∈ w, 12 ≤ t.1 := fun _ h => hw _ (List.mem_cons_of_mem _ h)
    have he (n : ℕ) :
        Λ n * (fw (12*x/n) ((j,q)::w) : ℝ) =
          (q:ℝ)*j * (Λ n * (↑((12*x/j)/n):ℝ)) + Λ n * (fw (12*x/n) w : ℝ) := by
      change Λ n * (↑(q*(j*(12*x/n/j)) + fw (12*x/n) w):ℝ) = _
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul, Nat.mul_comm n j]
      push_cast
      ring
    simp_rw [he]
    rw [sum_add_distrib,← mul_sum,factorial_sum hx,ih hw']
    rfl

lemma psi_bound {x : ℕ} (hx : 4096 ≤ x) :
    (∑ n ∈ range (x/128+1), Λ n) ≤ 3*(x:ℝ)/128 := by
  let y : ℝ := (x:ℝ)/128
  have hy : 16 ≤ y := by
    unfold y
    have : (4096:ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have hp : 0 < y := by linarith
  have hr : 4 ≤ √y := by
    calc
      (4:ℝ) = √((4:ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √y := Real.sqrt_le_sqrt (by linarith)
  have hl4 : log 4 ≤ 7/5 := by
    have := log_pow 2 2
    norm_num at this
    linarith [log_two_lt_d9]
  have hl : log y ≤ (4/5)*√y := by
    have hl' := log_le_sub_one_of_pos (show 0 < √y/4 by positivity)
    rw [log_div (by positivity) (by norm_num),log_sqrt hp.le] at hl'
    linarith
  have hb : Chebyshev.psi y ≤ 3*y := by
    apply le_trans (Chebyshev.psi_le (by linarith))
    nlinarith [Real.sq_sqrt hp.le, mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg y),
      mul_le_mul_of_nonneg_right hl4 hp.le]
  have hm : ⌊y⌋₊ = x/128 := by
    rw [show y = (x:ℝ)/(↑(128:ℕ):ℝ) by unfold y; norm_num,
      Nat.floor_div_natCast,Nat.floor_natCast]
  have hf : Icc 0 (x/128) = range (x/128+1) := by ext; simp
  rw [Chebyshev.psi_eq_sum_Icc,hm,hf] at hb
  unfold y at hb
  linarith

/- Uniform two-sided estimates for each of the log-factorials. -/
noncomputable def lead (x : ℕ) := 12*(log (x:ℝ)+log 12-1)
noncomputable def unitLog := 12*log 2/512
noncomputable def err := (10:ℝ)/4096

lemma log_small {x : ℕ} (hx : 4096 ≤ x) : log x + 1 ≤ err*x := by
  have hx' : (4096:ℝ) ≤ x := by exact_mod_cast hx
  have hp : (0:ℝ) < x := by linarith
  have hh := log_le_sub_one_of_pos (show 0 < (x:ℝ)/4096 by positivity)
  rw [log_div hp.ne' (by norm_num),log4096] at hh
  unfold err
  linarith [log_two_lt_d9]

lemma factorial_term {x j : ℕ} (hx : 4096 ≤ x) (hj : 12 ≤ j) (hj' : j ≤ 234)
    (hb : j^512 < 2^(scaleLog j+1)) :
    (lead x - ((scaleLog j:ℝ)+1)*unitLog - (j:ℝ)*err)*x ≤ (j:ℝ)*log (12*x/j).factorial ∧
      (j:ℝ)*log (12*x/j).factorial ≤ (lead x - (scaleLog j:ℝ)*unitLog + (j:ℝ)*err)*x := by
  have hKnown := scale_upper (show 0 < j by omega) hb
  clear hb
  have hx' : (4096:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  have hj₁ : (12:ℝ) ≤ j := by exact_mod_cast hj
  have hj₂ : (j:ℝ) ≤ 234 := by exact_mod_cast hj'
  have hj0 : (0:ℝ) < j := by linarith
  let y : ℝ := 12*x/j
  have hy : 1 ≤ y := (le_div_iff₀ hj0).mpr (by linarith)
  have hy' : y ≤ x := (div_le_iff₀ hj0).mpr (by linarith only [mul_le_mul_of_nonneg_right hj₁ hx0.le])
  have hlog : log y + 1 ≤ err*x :=
    (add_le_add_left (log_le_log (by linarith) hy') _).trans (log_small hx)
  have hbase : (j:ℝ)*(y*log y-y) = (lead x - 12*log j)*x := by
    have hmul : (j:ℝ)*y = 12*x := by unfold y; field_simp
    have hly : log y = log 12 + log x - log j := by
      unfold y
      rw [log_div (by positivity) hj0.ne', log_mul (by norm_num) hx0.ne']
    rw [mul_sub,← mul_assoc,hmul,hly]
    unfold lead
    ring
  have hf : ⌊y⌋₊ = 12*x/j := by
    rw [show y = (↑(12*x:ℕ):ℝ)/j by unfold y; push_cast; rfl,
      Nat.floor_div_natCast,Nat.floor_natCast]
  have hlow := Real.le_sum_log hy
  have hupp := Real.sum_log_le hy
  rw [Real.sum_log_eq_log_factorial,hf] at hlow hupp
  have h₁ : (scaleLog j:ℝ)*unitLog ≤ 12*log j := by
    unfold unitLog
    linarith [scale_lower (by omega : 0 < j)]
  have h₂ : 12*log j ≤ ((scaleLog j:ℝ)+1)*unitLog := by
    unfold unitLog
    linarith only [hKnown]
  constructor
  · linarith only [hbase, mul_le_mul_of_nonneg_left hlow hj0.le,
      mul_le_mul_of_nonneg_left hlog hj0.le, mul_le_mul_of_nonneg_right h₂ hx0.le,hj0]
  · linarith only [hbase, mul_le_mul_of_nonneg_left hupp hj0.le,
      mul_le_mul_of_nonneg_left hlog hj0.le, mul_le_mul_of_nonneg_right h₁ hx0.le]

lemma weigh_estimates {x : ℕ} (hx : 4096 ≤ x)
    (w : List (ℕ × ℕ)) (hw : ∀ t ∈ w, t ∈ posWeights ++ negWeights) :
    ((mass w:ℝ)*lead x - ((weightedLog w:ℝ)+mass w)*unitLog - weightedSize w*err)*x ≤
      weightedFact x w ∧
    weightedFact x w ≤ ((mass w:ℝ)*lead x - (weightedLog w:ℝ)*unitLog + weightedSize w*err)*x := by
  induction w with
  | nil => simp [mass,weightedLog,weightedSize,weightedFact]
  | cons t w ih =>
    rcases t with ⟨j,q⟩
    have h := hw _ List.mem_cons_self
    obtain ⟨hj,hj'⟩ := of_decide_eq_true (List.all_eq_true.mp goodWeights _ h)
    have hb := of_decide_eq_true (List.all_eq_true.mp upperScales (j,q) h)
    dsimp only at hb
    obtain ⟨hlo,hhi⟩ := factorial_term (j:=j) hx hj hj' hb
    obtain ⟨hwl,hwh⟩ := ih (fun t ht => hw _ (List.mem_cons_of_mem _ ht))
    change (↑(q + mass w)*lead x - (↑(q * scaleLog j + weightedLog w) + ↑(q + mass w))*unitLog -
      ↑(q*j + weightedSize w)*err)*x ≤
        (q:ℝ)*j*log (12*x/j).factorial + weightedFact x w ∧
      (q:ℝ)*j*log (12*x/j).factorial + weightedFact x w ≤
        (↑(q + mass w)*lead x - ↑(q * scaleLog j + weightedLog w)*unitLog +
         ↑(q*j + weightedSize w)*err)*x
    push_cast
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) q),hwl]
    · linarith only [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α:=ℝ) q),hwh]

noncomputable def mangoldtSum (x : ℕ) := ∑ n ∈ range (x+1), Λ n/(n:ℝ)

lemma aggregation {x : ℕ} (hx : 4096 ≤ x) :
    120000000*(x:ℝ)*mangoldtSum x + weightedFact x negWeights ≤
      weightedFact x posWeights + 348247161*(3*(x:ℝ)/128) := by
  have hp : ∀ t ∈ posWeights, 12 ≤ t.1 := fun t ht =>
    (of_decide_eq_true (List.all_eq_true.mp goodWeights t (List.mem_append_left _ ht))).1
  have hn : ∀ t ∈ negWeights, 12 ≤ t.1 := fun t ht =>
    (of_decide_eq_true (List.all_eq_true.mp goodWeights t (List.mem_append_right _ ht))).1
  have hs : (∑ n ∈ range (x+1), (if n ≤ x/128 then Λ n else 0)) ≤ 3*(x:ℝ)/128 := by
    have hf : (range (x+1)).filter (fun n => n ≤ x/128) = range (x/128+1) := by
      ext n
      simp only [mem_filter,mem_range]
      omega
    rw [← sum_filter,hf]
    exact psi_bound hx
  have hh : 120000000*(x:ℝ)*mangoldtSum x + weightedFact x negWeights ≤
      weightedFact x posWeights + 348247161*(∑ n ∈ range (x+1), if n ≤ x/128 then Λ n else 0) := by
    rw [← floor_fact x _ hn,← floor_fact x _ hp,mangoldtSum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro n hmem
    by_cases hz : n = 0
    · subst n
      simp
    have hh := mul_le_mul_of_nonneg_left (ratio_bound (Nat.pos_of_ne_zero hz)
      (Nat.le_of_lt_succ (mem_range.mp hmem))) (vonMangoldt_nonneg (n:=n))
    simp only [div_eq_mul_inv] at hh ⊢
    split <;> rename_i h <;> simp only [h,ite_true,ite_false] at hh <;>
      linarith only [hh]
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num)) _)

theorem mangoldt_bound {x : ℕ} (hx : 4096 ≤ x) :
    mangoldtSum x ≤ log x - 3/10 := by
  obtain ⟨a,b,c,d,e,f⟩ := totals
  have h₁ := (weigh_estimates hx posWeights (fun _ h => List.mem_append_left _ h)).2
  have h₂ := (weigh_estimates hx negWeights (fun _ h => List.mem_append_right _ h)).1
  rw [a,b,c] at h₁
  rw [d,e,f] at h₂
  push_cast at h₁ h₂
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hnum : 120000000*mangoldtSum x ≤
      10000000*lead x - (39991188510 - 26071246343 - 9669351)*unitLog +
      (348247161 + 480918657)*err + 348247161*(3/128) := by
    apply (mul_le_mul_iff_left₀ hx0).mp
    linarith only [h₁,h₂,aggregation hx]
  unfold lead unitLog err at hnum
  linarith only [log12,log_two_lt_d9,hnum]

/- At 4096 we bound log(4096) times the prime sum minus the Mangoldt sum.
   A prime larger than 64 survives the gcd test. We only use a one-way
   implication, so no primality oracle or completeness assertion is needed. -/
noncomputable def invP (n : ℕ) : ℝ := if Nat.Prime n then 1/(n:ℝ) else 0
noncomputable def primeSum (x : ℕ) := ∑ n ∈ range (x+1), invP n
noncomputable def corr (n : ℕ) : ℝ := if Nat.Prime n then 0 else Λ n/(n:ℝ)
noncomputable def binUnit : ℝ := log 2 / 5120000

lemma unit_nonneg : 0 ≤ binUnit := by unfold binUnit; positivity

lemma anchor_term (n : ℕ) :
    log 4096 * invP n - Λ n/(n:ℝ) + corr n ≤ (upperTerm n : ℝ) * binUnit := by
  by_cases h : Nat.Prime n
  · have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.pos
    have hu : upperTerm n = (10000*(6144-scaleLog n)+n-1)/n := by
      have hpass : (if n ≤ 64 then decide (Nat.Prime n) else Nat.gcd n (Nat.factorial 64) == 1) = true := by
        split
        · exact decide_eq_true h
        · rename_i h64
          have hc := h.coprime_iff_not_dvd.mpr (mt (Nat.Prime.dvd_factorial h).mp h64)
          exact beq_iff_eq.mpr hc
      simp only [upperTerm,hpass,ite_true]
    have hround : 10000*6144 ≤ upperTerm n*n + 10000*scaleLog n := by
      rw [hu,Nat.mul_comm _ n]
      have he := Nat.div_add_mod (10000*(6144-scaleLog n)+n-1) n
      have hm := Nat.mod_lt (10000*(6144-scaleLog n)+n-1) h.pos
      omega
    have hround' : (10000:ℝ)*6144 ≤ (upperTerm n:ℝ)*n + 10000*scaleLog n := by
      exact_mod_cast hround
    rw [invP,ite_eq_left h,corr,ite_eq_left h,vonMangoldt_apply_prime h,log4096,add_zero]
    unfold binUnit
    rw [← mul_div_assoc, ← sub_div]
    apply (div_le_iff₀ hn).mpr
    linarith only [scale_lower h.pos,
      mul_le_mul_of_nonneg_right hround' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · simp only [invP,ite_eq_right h,corr,mul_zero,zero_sub,neg_add_cancel]
    exact mul_nonneg (by positivity) unit_nonneg

lemma upperSum (x : ℕ) : ∑ n ∈ range x, upperTerm n = upperLoop x := by
  induction x with
  | zero => simp [upperLoop]
  | succ n ih => rw [sum_range_succ,ih,upperLoop]

lemma corr_nonneg (n : ℕ) : 0 ≤ corr n := by
  unfold corr
  split
  · exact le_rfl
  · positivity

lemma corr_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k) :
    (↑(10000 * scaleLog p / p^k) : ℝ)*binUnit ≤ corr (p^k) := by
  have hk0 : k ≠ 0 := by omega
  have hnp : ¬Nat.Prime (p^k) := by
    intro h
    have hpp := (Nat.dvd_prime h).mp (dvd_pow_self p hk0)
    have he := hpp.resolve_left hp.ne_one
    have hle : p^2 ≤ p^k := Nat.pow_le_pow_right hp.pos hk
    nlinarith [hp.two_le]
  rw [corr, ite_eq_right hnp, vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hp]
  refine (mul_le_mul_of_nonneg_right Nat.cast_div_le unit_nonneg).trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  unfold binUnit
  linarith only [scale_lower hp.pos]

lemma corr_list (w : List (ℕ × ℕ)) (h : ∀ t ∈ w, Nat.Prime t.1 ∧ 2 ≤ t.2) :
    ((w.map (fun t => (10000*scaleLog t.1 / (t.1^t.2) : ℕ))).sum : ℝ)*binUnit ≤
    (w.map fun t => corr (t.1^t.2)).sum := by
  induction w with
  | nil => simp
  | cons t w ih =>
    obtain ⟨hp,hk⟩ := h _ List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add (corr_pow hp hk) (ih (fun _ ht => h _ (List.mem_cons_of_mem _ ht)))

lemma corr_lower : 5446398*binUnit ≤ ∑ n ∈ range (4096+1), corr n := by
  let s := powers.map (fun t => t.1^t.2)
  have hs : s.toFinset ⊆ range (4096+1) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    have h := of_decide_eq_true (List.all_eq_true.mp powersGood t ht)
    exact mem_range.mpr (Nat.lt_succ_of_le h.2.2)
  have hcl := corr_list powers (by
    intro t ht
    have h := of_decide_eq_true (List.all_eq_true.mp powersGood t ht)
    exact ⟨h.1,h.2.1⟩)
  rw [powersCheck] at hcl
  push_cast at hcl
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => corr_nonneg n))
  rw [List.sum_toFinset _ (show s.Nodup from powersDistinct)]
  unfold s
  rw [List.map_map]
  exact hcl

lemma anchor : log 4096 * primeSum 4096 - mangoldtSum 4096 ≤ 89165590*binUnit := by
  have h := sum_le_sum (s := range (4096+1)) (fun n _ => anchor_term n)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,← Nat.cast_sum,upperSum,upperCheck] at h
  push_cast at h
  unfold primeSum mangoldtSum
  linarith only [h,corr_lower]

lemma anchor_numeric (P M L T : ℝ) (h1 : 0.6931471803 < L) (h2 : L < 0.6931471808)
    (ha : 12*L*P-M ≤ 89165590*(L/5120000)) (hu : (3*L-T+1)*(12*L) ≤ 8) :
    12*L*(P+7/10-T)-M < 3/10 := by
  have hs := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.6931471803) h1.le
  linarith only [ha,hu,h1,h2,hs]

lemma anchor_slack {P M : ℝ} (ha : log 4096 * P - M ≤ 89165590*binUnit) :
    log 4096 * (P + 7/10 - log (log 4096)) - M < 3/10 := by
  have hl : 0 < log 4096 := log_pos (by norm_num)
  have hu := log_le_sub_one_of_pos (show 0 < 8/log 4096 by positivity)
  rw [log_div (by norm_num) hl.ne'] at hu
  have hu' := (le_div_iff₀ hl).mp (le_sub_iff_add_le.mp hu)
  have h8 : log 8 = 3*log 2 := by
    have h := log_pow 2 3
    norm_num at h
    exact h
  rw [h8] at hu'
  unfold binUnit at ha
  rw [log4096] at ha hu' ⊢
  exact anchor_numeric P M (log 2) (log (12*log 2)) log_two_gt_d9 log_two_lt_d9 ha hu'

/- Discrete Abel summation. The auxiliary quantity is
   P(n) + 0.7 − log log n − (M(n) + 0.3)/log n.
   The Mangoldt bound makes it nonincreasing. -/
lemma abel_step {L M P S T u : ℝ} (hl : 0 < L) (hlm : L ≤ M)
    (hs : S ≤ L - 3/10) (hu : u ≤ T/M)
    (h : L*(P+7/10-log L)-S < 3/10) :
    M*(P+u+7/10-log M)-(S+T) < 3/10 := by
  have hm := hl.trans_le hlm
  have hlog := log_le_sub_one_of_pos (div_pos hl hm)
  rw [log_div hl.ne' hm.ne'] at hlog
  have haux : (S+3/10)/L - (S+3/10)/M ≤ 1-L/M := by
    calc
      _ = (S+3/10)*(1/L-1/M) := by ring
      _ ≤ L*(1/L-1/M) := mul_le_mul_of_nonneg_right (by linarith)
        (sub_nonneg.mpr (one_div_le_one_div_of_le hl hlm))
      _ = 1-L/M := by field_simp
  have hi : P+7/10-log L < (S+3/10)/L :=
    (lt_div_iff₀ hl).mpr (by linarith)
  have hnext : P+u+7/10-log M < (S+T+3/10)/M := by
    rw [show (S+T+3/10)/M=(S+3/10)/M+T/M by ring]
    linarith only [haux,hlog,hi,hu]
  linarith only [(lt_div_iff₀ hm).mp hnext]

lemma inv_bound {n : ℕ} (hn : 1 < n) :
    invP n ≤ (Λ n/(n:ℝ))/log n := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_pos hp
  unfold invP
  split
  · rename_i h
    rw [vonMangoldt_apply_prime h]
    have : (0:ℝ) < n := by linarith
    apply le_of_eq
    field_simp
  · positivity

lemma invariant_sum (n : ℕ) (hn : 4096 ≤ n) :
    log n * (primeSum n + 7/10 - log (log n)) - mangoldtSum n < 3/10 := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [Nat.cast_ofNat]
    have ha := anchor
    generalize primeSum 4096 = P, mangoldtSum 4096 = M at ha ⊢
    exact anchor_slack ha
  | succ n hn ih =>
    have hp : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hl := log_pos hp
    have hle : log n ≤ log ((n+1:ℕ):ℝ) :=
      log_le_log (by linarith) (Nat.cast_le.mpr (Nat.le_succ n))
    have hr : primeSum (n+1) = primeSum n + invP (n+1) := sum_range_succ _ _
    have hm : mangoldtSum (n+1) = mangoldtSum n + Λ (n+1)/((n+1:ℕ):ℝ) := sum_range_succ _ _
    rw [hr,hm]
    exact abel_step hl hle (mangoldt_bound hn) (inv_bound (by omega : 1 < n+1)) ih

lemma integer_reciprocals (n : ℕ) (hn : 4096 ≤ n) :
    primeSum n < log (log n) + 3/10 := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hl := log_pos hp
  apply (mul_lt_mul_iff_right₀ hl).mp
  linarith only [invariant_sum n hn, mangoldt_bound hn]

theorem real_reciprocals {x : ℝ} (hh : 4096 ≤ x) :
    reciprocalPrimeSum x < log (log x) + 3/10 := by
  have hn : 4096 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hh)
  have hx0 : 0 ≤ x := by linarith
  have hp : 1 < (⌊x⌋₊:ℝ) := by exact_mod_cast (by omega : 1 < ⌊x⌋₊)
  have hl := log_le_log (log_pos hp) (log_le_log (by linarith) (Nat.floor_le hx0))
  rw [reciprocalPrimeSum, sum_filter]
  exact lt_of_lt_of_le (integer_reciprocals _ hn) (add_le_add_left hl _)

theorem prove_claim_10 : Audit.A6964.claim_10 := by
  intro x hx
  apply real_reciprocals
  linarith

end Sub.S10766
