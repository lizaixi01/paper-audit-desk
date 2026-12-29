import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Sqrt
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
namespace Sub.S10773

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

/- A coarse gap bound by inclusion-exclusion is enough. No tabulated
   Jacobsthal values and no analytic sieve estimate enter the argument. -/
def primeSet (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p
def primeProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

lemma pp_pos {s : Finset ℕ} (hs : primeSet s) : 0 < primeProduct s :=
  Finset.prod_pos (fun p hp => (hs p hp).pos)

lemma pp_dvd {s : Finset ℕ} {m : ℕ} (hs : primeSet s) (h : ∀ p ∈ s, p ∣ m) :
    primeProduct s ∣ m := by
  by_cases hm : m = 0
  · exact hm.symm ▸ dvd_zero _
  have hsub : s ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨hs p hp,h p hp,hm⟩
  exact (prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd m)

lemma pp_factor {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) : p ∣ primeProduct s :=
  dvd_prod_of_mem (fun p => p) hp

noncomputable def sieveTerm (t : Finset ℕ) (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ primeProduct t ∣ n then (-1:ℝ)^t.card else 0

lemma sieve_vanish {s : Finset ℕ} {n : ℕ} (hs : primeSet s) (hn : 0 < n)
    (h : ∃ p ∈ s, p ∣ n) : ∑ t ∈ s.powerset, sieveTerm t n = 0 := by
  obtain ⟨p,hp,hpn⟩ := h
  calc
    _ = ∑ t ∈ s.powerset, ∏ q ∈ t, (if q ∣ n then (-1:ℝ) else 0) := by
      apply sum_congr rfl
      intro t ht
      have ht' := mem_powerset.mp ht
      by_cases hd : primeProduct t ∣ n
      · rw [sieveTerm,ite_eq_left (And.intro hn.ne' hd)]
        symm
        have hu : ∀ q ∈ t, q ∣ n := fun _ hq => (pp_factor hq).trans hd
        rw [prod_ite_of_true hu,prod_const]
      · rw [sieveTerm,ite_eq_right (not_and.mpr fun _ => hd)]
        have hbad : ¬∀ q ∈ t, q ∣ n := fun h' => hd (pp_dvd (fun q hq => hs q (ht' hq)) h')
        push Not at hbad
        obtain ⟨q,hq,hno⟩ := hbad
        exact (prod_eq_zero hq (by simp [hno])).symm
    _ = ∏ q ∈ s, ((1:ℝ)+(if q ∣ n then -1 else 0)) := (prod_one_add _).symm
    _ = 0 := prod_eq_zero hp (by simp [hpn])

lemma sieve_initial (t : Finset ℕ) (a : ℕ) :
    ∑ n ∈ range (a+1), sieveTerm t n =
      (↑(a/primeProduct t) : ℝ) * (-1:ℝ)^t.card := by
  unfold sieveTerm
  rw [← sum_filter, sum_const, Nat.card_multiples', nsmul_eq_mul]

lemma quot_error (m : ℕ) {d : ℕ} (hd : 0 < d) :
    (↑(m/d):ℝ) ≤ (m:ℝ)/d ∧ (m:ℝ)/d < (↑(m/d):ℝ)+1 := by
  refine ⟨Nat.cast_div_le, (div_lt_iff₀ (Nat.cast_pos.mpr hd)).mpr ?_⟩
  exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (m/d))

lemma sieve_estimate {t : Finset ℕ} (ht : primeSet t) (a L : ℕ) :
    (L:ℝ)*(∏ p ∈ t, (-1:ℝ)/p) - 1 < ∑ n ∈ Ico (a+1) (a+L+1), sieveTerm t n := by
  rw [sum_Ico_eq_sub _ (by omega),sieve_initial,sieve_initial,prod_div_distrib,
    prod_const,← Nat.cast_prod,← sub_mul]
  change (L:ℝ)*((-1:ℝ)^t.card/(primeProduct t:ℝ))-1 <
    ((↑((a+L)/primeProduct t):ℝ) - (↑(a/primeProduct t):ℝ))*(-1:ℝ)^t.card
  obtain ⟨ha,ha'⟩ := quot_error a (pp_pos ht)
  obtain ⟨hb,hb'⟩ := quot_error (a+L) (pp_pos ht)
  rw [Nat.cast_add, add_div] at hb hb'
  have hm : (-1:ℝ)^t.card = 1 ∨ (-1:ℝ)^t.card = -1 := by
    rcases Nat.even_or_odd t.card with he | ho
    · exact Or.inl he.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  rcases hm with h | h <;> rw [h] <;> simp only [div_eq_mul_inv] at * <;> linarith

lemma obstruction {s : Finset ℕ} {d L : ℕ} (hs : primeSet s) (hd : 0 < d)
    (h : ∀ i < L, ∃ p ∈ s, p ∣ d+i) : L < 4^s.card := by
  have hh : (∑ t ∈ s.powerset, ((L:ℝ)*(∏ p ∈ t, (-1:ℝ)/p) - 1)) <
      ∑ t ∈ s.powerset, ∑ n ∈ Ico (d-1+1) (d-1+L+1), sieveTerm t n :=
    sum_lt_sum_of_nonempty s.powerset_nonempty (fun t ht =>
      sieve_estimate (fun p hp => hs p (mem_powerset.mp ht hp)) (d-1) L)
  have hz : ∑ n ∈ Ico (d-1+1) (d-1+L+1), ∑ t ∈ s.powerset, sieveTerm t n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
    have hi := h (n-d) (by omega)
    rw [show d+(n-d)=n by omega] at hi
    exact sieve_vanish hs (by omega) hi
  rw [sum_comm (s:=s.powerset) (t:=Ico _ _),hz,sum_sub_distrib,← mul_sum,
      ← prod_one_add,sum_const,card_powerset,nsmul_eq_mul] at hh
  push_cast at hh
  have hlow : (1/2:ℝ)^s.card ≤ ∏ p ∈ s, ((1:ℝ)+(-1:ℝ)/p) := by
    rw [← prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
    intro p hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    have hq := (le_div_iff₀ (by linarith : (0:ℝ)<p)).mpr
      (by linarith : (-(1/2):ℝ)*p ≤ -1)
    linarith
  have hlt : (L:ℝ)*(1/2:ℝ)^s.card < (2:ℝ)^s.card := by
    linarith only [hh,mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α:=ℝ) L)]
  rw [div_pow,one_pow,← div_eq_mul_one_div] at hlt
  have h' := (div_lt_iff₀ (by positivity)).mp hlt
  rw [← mul_pow,show (2:ℝ)*2=4 by norm_num] at h'
  exact_mod_cast h'

lemma listed_iff {l s : ℕ} : l ∈ primesBelow s ↔ l < s ∧ Nat.Prime l := by
  simp only [primesBelow, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Nat.prime_def_lt]
  constructor
  · rintro ⟨hlt, hl, hall⟩
    refine ⟨hlt, hl, fun d hd hdv => ?_⟩
    have hd0 := Nat.pos_of_dvd_of_pos hdv (show 0 < l by omega)
    by_contra hn
    have hd2 : 2 ≤ d := by omega
    have := hall d hd
    simp [hd2, Nat.mod_eq_zero_of_dvd hdv] at this
  · rintro ⟨hlt, hl, hall⟩
    refine ⟨hlt, hl, fun d hd => ?_⟩
    split
    · have hn : l % d ≠ 0 := fun h => by
        have := hall d hd (Nat.dvd_of_mod_eq_zero h)
        omega
      simp [hn]
    · rfl

lemma listed_nodup (s : ℕ) : (primesBelow s).Nodup :=
  List.nodup_range.filter _

lemma divides_rad {l n : ℕ} (hl : Nat.Prime l) (hn : 0 < n) (hd : l ∣ n) :
    l ∣ rad n := by
  apply List.dvd_prod
  apply List.mem_filter.mpr
  exact ⟨listed_iff.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd),hl⟩,
    by simp [Nat.mod_eq_zero_of_dvd hd]⟩

lemma rad_pos (n : ℕ) : 0 < rad n := by
  apply List.prod_pos
  intro l hl
  exact (listed_iff.mp (List.mem_filter.mp hl).1).2.pos

lemma rad_dvd (n : ℕ) : rad n ∣ n := by
  let l := (primesBelow (n+1)).filter (fun p => n % p == 0)
  have hn : l.Nodup := (listed_nodup _).filter _
  have hp : primeSet l.toFinset := by
    intro p h
    exact (listed_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp h)).1).2
  have hh := pp_dvd (m:=n) hp (by
    intro p h
    exact Nat.dvd_of_mod_eq_zero (eq_of_beq (List.mem_filter.mp (List.mem_toFinset.mp h)).2))
  unfold primeProduct at hh
  rw [List.prod_toFinset _ hn] at hh
  simpa [l,rad] using hh

lemma is_window {k c : ℕ} {h : ℤ} (hk : k ≤ 1) :
    h ∈ J k c ↔ h*(h+k) < (c:ℤ) := by
  constructor
  · intro hh
    exact of_decide_eq_true (List.mem_filter.mp hh).2
  · intro hh
    have h₁ : h ≤ c := by
      by_contra! hb
      have hge : 1 ≤ h := by omega
      nlinarith [show 0 ≤ (k:ℤ) by omega]
    have h₂ : -(c:ℤ) ≤ h := by
      by_contra! hb
      have hge : h ≤ -1 := by omega
      have hsmall : h + k ≤ -(c:ℤ) := by omega
      nlinarith [mul_nonneg (show 0 ≤ -h-1 by omega) (show 0 ≤ -(h+k) by omega)]
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ?_,decide_eq_true hh⟩
    exact ⟨(h + c + 1).toNat,List.mem_range.mpr (by omega),by omega⟩

lemma deficit_bounds {k c : ℕ} {h : ℤ} (hk : k ≤ 1) (hh : h ∈ J k c) :
    0 < deficit k c h ∧ deficit k c h ≤ c ∧
    (deficit k c h : ℤ) = (c:ℤ)-h*(h+k) := by
  have hpos := (is_window hk).mp hh
  have hzero : 0 ≤ h*(h+k) := by
    by_cases ha : h < 0
    · exact mul_nonneg_of_nonpos_of_nonpos ha.le (by omega)
    · exact mul_nonneg (by omega) (by omega)
  unfold deficit
  omega

lemma deficits_pos {k c : ℕ} (hk : k ≤ 1) :
    0 < ((J k c).map (deficit k c)).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hx
  exact (deficit_bounds hk hh).1

lemma offset_period_size {k c : ℕ} (hk : k ≤ 1) (hc : 0 < c) :
    modOffset k c ≤ c^(2*c+3) := by
  have aux (w : List ℕ) (hw : ∀ n ∈ w, n ≤ c) : w.prod ≤ c^w.length := by
    induction w with
    | nil => simp
    | cons n w ih =>
      rw [List.prod_cons,List.length_cons,pow_succ']
      exact Nat.mul_le_mul (hw _ List.mem_cons_self)
        (ih (fun n h => hw _ (List.mem_cons_of_mem _ h)))
  have hlen : (J k c).length ≤ 2*c+3 := by
    unfold J
    exact (List.length_filter_le _ _).trans (by simp)
  refine le_trans (Nat.le_of_dvd (deficits_pos hk) (rad_dvd _)) ?_
  refine (aux _ ?_).trans (Nat.pow_le_pow_right hc (by simpa using hlen))
  intro n hn
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hn
  exact (deficit_bounds hk hh).2.1

lemma residue_primes {k c d : ℕ} (hk : k ≤ 1) :
    allowedResidue k c d = true ↔
    ∀ h ∈ J k c, ∃ p : ℕ, Nat.Prime p ∧ p ∣ deficit k c h ∧ (p:ℤ) ∣ (d:ℤ)+h := by
  rw [allowedResidue,List.all_eq_true]
  constructor
  · intro H h hh
    have hg := of_decide_eq_true (H h hh)
    have hn : ¬Nat.Coprime ((d:ℤ)+h).natAbs (deficit k c h) := fun h' => (ne_of_gt hg) h'
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact ⟨p,hp,h₂,Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h₁)⟩
  · intro H h hh
    obtain ⟨p,hp,h₁,h₂⟩ := H h hh
    have hd := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h₂)) h₁
    exact decide_eq_true (hp.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_right _ (deficit_bounds hk hh).1) hd))

lemma allowed_transfer {k c d e : ℕ} (hk : k ≤ 1) (hm : d ≡ e [MOD modOffset k c])
    (hd : allowedResidue k c d = true) : allowedResidue k c e = true := by
  rw [residue_primes hk] at hd ⊢
  intro h hh
  obtain ⟨p,hp,h₁,h₂⟩ := hd h hh
  have hpm : p ∣ modOffset k c :=
    divides_rad hp (deficits_pos hk) (h₁.trans (List.dvd_prod (List.mem_map.mpr ⟨h,hh,rfl⟩)))
  have hdif := Nat.modEq_iff_dvd.mp (hm.of_dvd hpm)
  refine ⟨p,hp,h₁,?_⟩
  rw [show (e:ℤ)+h = ((e:ℤ)-d)+((d:ℤ)+h) by omega]
  exact dvd_add hdif h₂

def orderAt (k c d : ℕ) := d*(d-k)-c
def inRow (k c d : ℕ) : Prop := k ≤ 1 ∧ 0 < c ∧ c+k ≤ d ∧ 3 ≤ d

lemma row_bounds {k c d : ℕ} (hr : inRow k c d) :
    2 ≤ orderAt k c d ∧ (d-1)^2 ≤ orderAt k c d ∧ orderAt k c d < d^2 ∧
    orderAt k c d + c = d*(d-k) ∧
    (orderAt k c d:ℤ) = (d:ℤ)*(d-k)-c := by
  obtain ⟨hk,hc,hcd,hd⟩ := hr
  have hs : (d-1)^2 + c ≤ d*(d-k) := by
    zify [show 1 ≤ d by omega, show k ≤ d by omega]
    nlinarith
  have hm : d*(d-k) ≤ d^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h₁ : 2 ≤ (d-1)^2 := by nlinarith [show 2 ≤ d-1 by omega]
  have h₂ : orderAt k c d + c = d*(d-k) := Nat.sub_add_cancel (by omega)
  refine ⟨by omega,by omega,by omega,h₂,?_⟩
  zify [show k ≤ d by omega] at h₂
  omega

lemma row_min {k c d : ℕ} (hr : inRow k c d) :
    isMinimum (positivePair (orderAt k c d+1)) (2*d-k) := by
  have hn := (row_bounds hr).2.2.2.2
  have he := (row_bounds hr).2.2.2.1
  obtain ⟨hk,hc,hcd,hd⟩ := hr
  refine ⟨⟨d,d-k,by omega,by omega,by omega,by omega⟩,?_⟩
  rintro j hj ⟨a,b,_,_,hab,rfl⟩
  have hsum : a+b+k+1 ≤ 2*d := by omega
  zify at hsum hab hcd
  have hpos : 0 ≤ (a:ℤ)+b := by omega
  have hsq := mul_self_le_mul_self hpos (show (a:ℤ)+b ≤ 2*d-k-1 by omega)
  have hgap := sq_nonneg ((a:ℤ)-b)
  rcases show k=0 ∨ k=1 by omega with h|h <;> subst k <;>
    push_cast at * <;> nlinarith

lemma same_sum {k c d a b : ℕ} (hr : inRow k c d) (hs : 2*d-k = a+b) :
    let h : ℤ := (a:ℤ)-d
    (a:ℤ)*b = orderAt k c d + ((c:ℤ)-h*(h+k)) := by
  have hn := (row_bounds hr).2.2.2.2
  obtain ⟨hk,_,_,hd⟩ := hr
  zify [show k ≤ 2*d by omega] at hs
  dsimp only
  rw [hn]
  linear_combination -(a:ℤ) * hs

lemma gcd_mate {a b n D : ℕ} (he : n+D = a*b) : Nat.gcd a n = Nat.gcd a D := by
  apply Nat.dvd_antisymm
  · have ha := Nat.gcd_dvd_left a n
    refine Nat.dvd_gcd ha ((Nat.dvd_add_iff_right (Nat.gcd_dvd_right a n)).mpr ?_)
    rw [he]
    exact dvd_mul_of_dvd_left ha _
  · have ha := Nat.gcd_dvd_left a D
    refine Nat.dvd_gcd ha ((Nat.dvd_add_iff_left (Nat.gcd_dvd_right a D)).mpr ?_)
    rw [he]
    exact dvd_mul_of_dvd_left ha _

lemma row_criterion {k c d : ℕ} (hr : inRow k c d) :
    allowedResidue k c d = true ↔ ¬coprimePair (orderAt k c d+1) (2*d-k) := by
  have hn := (row_bounds hr).1
  have he := (row_bounds hr).2.2.2.2
  have hk := hr.1
  have hd := hr.2.2.2
  rw [allowedResidue,List.all_eq_true]
  constructor
  · rintro hall ⟨a,b,_,_,hm,hs,hcop⟩
    let h : ℤ := (a:ℤ)-d
    have h₁ : (a:ℤ)*b = orderAt k c d + ((c:ℤ)-h*(h+k)) := same_sum hr hs
    have hh : h ∈ J k c := by
      rw [is_window hk]
      zify at hm
      omega
    have hg := of_decide_eq_true (hall h hh)
    have heq : orderAt k c d + deficit k c h = a*b := by
      zify
      rw [(deficit_bounds hk hh).2.2]
      exact h₁.symm
    rw [show (d:ℤ)+h=a by unfold h;omega,Int.natAbs_natCast,
      ← gcd_mate heq] at hg
    rw [Nat.add_sub_cancel] at hcop
    omega
  · intro hno h hh
    have hdef := deficit_bounds hk hh
    let x : ℤ := (d:ℤ)+h
    let y : ℤ := (d:ℤ)-k-h
    have heq : x*y = (orderAt k c d:ℤ) + deficit k c h := by
      rw [he,hdef.2.2]
      unfold x y
      ring
    have hsum : x+y = 2*(d:ℤ)-k := by unfold x y;omega
    have hpos : (0:ℤ) < x*y := by rw [heq];omega
    have hx : 0 < x := by
      by_contra! hb
      exact (not_le.mpr hpos) (mul_nonpos_of_nonpos_of_nonneg hb (by omega))
    have hy : 0 < y := pos_of_mul_pos_right hpos hx.le
    let a := x.toNat
    let b := y.toNat
    have ha : (a:ℤ)=x := Int.toNat_of_nonneg hx.le
    have hb : (b:ℤ)=y := Int.toNat_of_nonneg hy.le
    have hm : orderAt k c d + deficit k c h = a*b := by
      zify
      rw [ha,hb,heq]
    have hgd : Nat.gcd a (orderAt k c d) ≠ 1 := by
      intro he'
      refine hno ⟨a,b,by omega,by omega,?_,by omega,by simpa using he'⟩
      have := hdef.1
      omega
    have hd0 := Nat.gcd_pos_of_pos_right a (show 0 < orderAt k c d by omega)
    apply decide_eq_true
    rw [show ((d:ℤ)+h).natAbs = a by change x.natAbs = a;rw [← ha, Int.natAbs_natCast],
      ← gcd_mate hm]
    omega

/- The coarse gap is eventually shorter than the interval of first
   entries at the next sum. A finite initial segment will be harmless. -/
lemma prime_power_bound {n B : ℕ} (hn : 0 < n) (hb : 0 < B) :
    B^n.primeFactors.card ≤ B^B*n := by
  let s := n.primeFactors
  let t := s.filter (fun p => B ≤ p)
  let u := s.filter (fun p => ¬ B ≤ p)
  have hu : u.card ≤ B := by
    rw [← card_range B]
    apply card_le_card
    intro p hp
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  have ht : B^t.card ≤ n := by
    have hle : B^t.card ≤ primeProduct t := by
      rw [← prod_const]
      exact prod_le_prod (fun p hp => (mem_filter.mp hp).2)
    exact hle.trans (Nat.le_of_dvd hn ((prod_dvd_prod_of_subset t s (fun p => p)
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)))
  rw [← show u.card + t.card = n.primeFactors.card from
    (Nat.add_comm _ _).trans (card_filter_add_card_filter_not (fun p => B ≤ p)), pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb hu) ht

lemma gap_eventually_small : ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ d n : ℕ, D₀ ≤ d → 0 < n → n ≤ d^2 →
    (4^n.primeFactors.card)^2 ≤ d := by
  let B : ℕ := 4^6
  refine ⟨B^B+3,by omega,?_⟩
  intro d n hd hn hle
  have hh := prime_power_bound hn (show 0 < B by unfold B; positivity)
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ = B^n.primeFactors.card := by
      unfold B
      rw [← pow_mul,← pow_mul,← pow_mul]
      congr 1
      ring
    _ ≤ B^B*n := hh
    _ ≤ d*d^2 := Nat.mul_le_mul (by omega) hle
    _ = d^3 := by ring

lemma gap_witness {d n : ℕ} (hd : 0 < d) :
    ∃ i < 4^n.primeFactors.card, Nat.Coprime (d+i) n ∨ n=0 := by
  by_cases hn : n=0
  · exact ⟨0,by positivity,Or.inr hn⟩
  by_contra! hb
  have hs : primeSet n.primeFactors := fun p hp => (Nat.mem_primeFactors.mp hp).1
  apply (lt_irrefl (4^n.primeFactors.card))
  apply obstruction hs hd
  intro i hi
  obtain ⟨p,hp,hpd,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hb i hi).1
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩, hpd⟩

lemma following_sum {k c d : ℕ} (hr : inRow k c d)
    (hh : (4^(orderAt k c d).primeFactors.card)^2 ≤ d) :
    coprimePair (orderAt k c d+1) (2*d-k+1) := by
  have hn := (row_bounds hr).1
  have he := (row_bounds hr).2.2.2.2
  obtain ⟨hk,hc,_,hd⟩ := hr
  obtain ⟨i,hi,hcop⟩ := gap_witness (n:=orderAt k c d) (show 0 < d by omega)
  have hsq := (Nat.pow_lt_pow_left hi (by decide : 2 ≠ 0)).trans_le hh
  have hil : i < d := by nlinarith
  refine ⟨d+i,d+1-k-i,by omega,by omega,?_,by omega,?_⟩
  · zify [show k ≤ d+1 by omega,show i ≤ d+1-k by omega] at hsq ⊢
    nlinarith [mul_nonneg (show (0:ℤ) ≤ i by omega) (show 0 ≤ 1-(k:ℤ) by omega)]
  · rw [Nat.add_sub_cancel]
    exact hcop.resolve_right (by omega)

lemma minimum_unique {f : ℕ → Prop} {a b : ℕ} (ha : isMinimum f a) (hb : isMinimum f b) :
    a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (hb.2 _ h ha.1).elim
  · exact h
  · exact (ha.2 _ h hb.1).elim

lemma exceptional_eventually : ∃ D₀ : ℕ, 3 ≤ D₀ ∧
    ∀ k c d : ℕ, inRow k c d → D₀ ≤ d →
      (exceptional (orderAt k c d) ↔ allowedResidue k c d = true) := by
  obtain ⟨D₀,h₀,hsmall⟩ := gap_eventually_small
  refine ⟨D₀,h₀,?_⟩
  intro k c d hr hd
  rw [row_criterion hr]
  have ha := row_min hr
  obtain ⟨hn,_,hn',_⟩ := row_bounds hr
  constructor
  · rintro ⟨_,a,b,ha',hb,he⟩ h
    have he' := minimum_unique ha ha'
    exact hb.2 _ (by omega) h
  · intro h
    have hf := following_sum hr (hsmall _ _ hd (by omega) hn'.le)
    refine ⟨hn,2*d-k,2*d-k+1,ha,⟨hf,?_⟩,rfl⟩
    rintro j hj hcop
    by_cases h' : j = 2*d-k
    · exact h (h' ▸ hcop)
    obtain ⟨a,b,h₁,h₂,h₃,h₄,_⟩ := hcop
    exact ha.2 j (by omega) ⟨a,b,h₁,h₂,h₃,h₄⟩

/- Factors governing an allowed row. The product of all active
   primes divides n. Splitting them into two groups of nearly equal
   cardinality, one group has product at most D whenever n ≤ D². -/
def smallPrimes (c : ℕ) := (range (c+1)).filter Nat.Prime

def active (k c d : ℕ) :=
  (smallPrimes c).filter (fun p => p ∣ orderAt k c d)

def candidates (c D : ℕ) :=
  (smallPrimes c).powerset.filter (fun t => primeProduct t ≤ D)

def poly (k c d : ℕ) : ℤ := (d:ℤ)*(d-k)-c

def roots (k c D : ℕ) (t : Finset ℕ) :=
  (range D).filter (fun d => ∀ p ∈ t, (p:ℤ) ∣ poly k c d)

lemma active_primes (k c d : ℕ) : primeSet (active k c d) :=
  fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2

lemma active_hit {k c d : ℕ} (hr : inRow k c d)
    (ha : allowedResidue k c d = true) (i : ℕ) (hi : i < c.sqrt) :
    ∃ p ∈ active k c d, p ∣ d+i := by
  have hk := hr.1
  have hi' : i*(i+k) < c :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : i+k ≤ c.sqrt))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi (by omega)) (Nat.sqrt_le c))
  have hj : (i:ℤ) ∈ J k c := (is_window hk).mpr (by exact_mod_cast hi')
  obtain ⟨p,hp,hpD,hpi⟩ := (residue_primes hk).mp ha i hj
  obtain ⟨hd,hle,he⟩ := deficit_bounds hk hj
  have hpc := (Nat.le_of_dvd hd hpD).trans hle
  have hprod : (orderAt k c d:ℤ) + deficit k c i = ((d:ℤ)+i)*(d-k-i) := by
    rw [he,(row_bounds hr).2.2.2.2]
    ring
  have hpn : p ∣ orderAt k c d := by
    apply Int.natCast_dvd_natCast.mp
    have hD := Int.natCast_dvd_natCast.mpr hpD
    have hu := dvd_mul_of_dvd_left hpi ((d:ℤ)-k-i)
    rw [← hprod] at hu
    simpa using dvd_sub hu hD
  have hps : p ∈ smallPrimes c := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpc),hp⟩
  exact ⟨p,mem_filter.mpr ⟨hps,hpn⟩,Int.natCast_dvd_natCast.mp (by simpa using hpi)⟩

lemma offset_size {k c d : ℕ} (hr : inRow k c d)
    (ha : allowedResidue k c d = true) : c < 16^(active k c d).card := by
  have h := obstruction (active_primes k c d) (show 0 < d by have := hr.2.2.2;omega)
    (active_hit hr ha)
  have h' := Nat.mul_self_le_mul_self (show c.sqrt.succ ≤ 4^(active k c d).card from h)
  rw [← mul_pow,show (4:ℕ)*4=16 by decide] at h'
  exact (Nat.lt_succ_sqrt c).trans_le h'

lemma half_product {s : Finset ℕ} {D : ℕ} (h : primeProduct s ≤ D^2) :
    ∃ t ⊆ s, primeProduct t ≤ D ∧ s.card ≤ 2*t.card+1 := by
  obtain ⟨t,ht,htc⟩ := exists_subset_card_eq (by omega : s.card/2 ≤ s.card)
  have he : primeProduct (s \ t)*primeProduct t = primeProduct s := prod_sdiff ht
  have hh := card_sdiff_add_card_eq_card ht
  by_cases hb : primeProduct t ≤ D
  · exact ⟨t,ht,hb,by omega⟩
  have hc : primeProduct (s \ t) ≤ D := by
    by_contra! hg
    have hu := Nat.mul_lt_mul_of_lt_of_lt hg (lt_of_not_ge hb)
    rw [he] at hu
    rw [sq] at h
    omega
  exact ⟨s\t,sdiff_subset,hc,by omega⟩

lemma weighted_witness {k c d D : ℕ} (hr : inRow k c d)
    (ha : allowedResidue k c d = true) (hd : d < D) (r : ℕ) :
    ∃ t ∈ candidates c D, d ∈ roots k c D t ∧
      (c:ℝ)^r ≤ (16:ℝ)^r * ((16:ℝ)^(2*r))^t.card := by
  have h₁ := (row_bounds hr).1
  have h₂ := (row_bounds hr).2.2.1
  have hprod : primeProduct (active k c d) ≤ D^2 := by
    apply le_trans _ (Nat.pow_le_pow_left hd.le 2)
    exact (Nat.le_of_dvd (by omega : 0 < orderAt k c d)
      (pp_dvd (active_primes k c d) fun _ h => (mem_filter.mp h).2)).trans h₂.le
  obtain ⟨t,ht,hp,hc⟩ := half_product hprod
  have ht' : t ⊆ smallPrimes c := fun _ h => (mem_filter.mp (ht h)).1
  refine ⟨t,mem_filter.mpr ⟨mem_powerset.mpr ht',hp⟩,mem_filter.mpr ⟨mem_range.mpr hd,?_⟩,?_⟩
  · intro p h
    rw [poly,← (row_bounds hr).2.2.2.2]
    exact Int.natCast_dvd_natCast.mpr (mem_filter.mp (ht h)).2
  · have hpow := (offset_size hr ha).le.trans (Nat.pow_le_pow_right (by decide) hc)
    have hhigh : c^r ≤ 16^r * (16^(2*r))^t.card := by
      rw [← pow_mul,← pow_add,show r+2*r*t.card=(2*t.card+1)*r by ring,pow_mul]
      exact Nat.pow_le_pow_left hpow r
    exact_mod_cast hhigh

/- Relative to any one solution a, every root is congruent modulo p
   either to a or to k−a. The subset on which the first choice holds
   and the quotient by the prime product together determine the root. -/
def rootClass (a d : ℕ) (t : Finset ℕ) := t.filter (fun p : ℕ => (p:ℤ) ∣ (d:ℤ)-a)

lemma other_root {p a d k c : ℕ} (hp : Nat.Prime p)
    (ha : (p:ℤ) ∣ poly k c a) (hd : (p:ℤ) ∣ poly k c d)
    (hne : ¬(p:ℤ) ∣ (d:ℤ)-a) : (p:ℤ) ∣ (d:ℤ)+a-k := by
  have hdiff := dvd_sub hd ha
  rw [show poly k c d - poly k c a = ((d:ℤ)-a)*((d:ℤ)+a-k) by unfold poly; ring] at hdiff
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiff).resolve_left hne

lemma root_congr {a d e k c D : ℕ} {t : Finset ℕ} (hp : primeSet t)
    (ha : a ∈ roots k c D t) (hd : d ∈ roots k c D t) (he : e ∈ roots k c D t)
    (hcl : rootClass a d t = rootClass a e t) : d ≡ e [MOD primeProduct t] := by
  apply Nat.modEq_iff_dvd.mpr
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  apply pp_dvd hp
  intro p h
  have ha' := (mem_filter.mp ha).2 p h
  have hd' := (mem_filter.mp hd).2 p h
  have he' := (mem_filter.mp he).2 p h
  have heq : ((p:ℤ) ∣ (d:ℤ)-a) ↔ ((p:ℤ) ∣ (e:ℤ)-a) := by
    have heq' : p ∈ rootClass a d t ↔ p ∈ rootClass a e t := by rw [hcl]
    simpa [rootClass,h] using heq'
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  by_cases h₁ : (p:ℤ) ∣ (d:ℤ)-a
  · simpa using dvd_sub (heq.mp h₁) h₁
  · have h₂ := other_root (hp p h) ha' he' (mt heq.mpr h₁)
    have h₃ := other_root (hp p h) ha' hd' h₁
    simpa using dvd_sub h₂ h₃

lemma roots_card {k c D : ℕ} {t : Finset ℕ} (hp : primeSet t) :
    (roots k c D t).card ≤ 2^t.card * (D/primeProduct t+1) := by
  by_cases h : (roots k c D t).Nonempty
  · obtain ⟨a,ha⟩ := h
    rw [← card_powerset, ← card_range (D/primeProduct t+1), ← card_product]
    apply card_le_card_of_injOn (fun d => (rootClass a d t, d/primeProduct t))
    · intro d hd
      have hle : d < D := mem_range.mp (mem_filter.mp hd).1
      exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle.le))⟩
    · intro d hd e he hde
      have hpair := Prod.mk.inj hde
      have hm : d % primeProduct t = e % primeProduct t := root_congr hp ha hd he hpair.1
      have h₁ := Nat.div_add_mod d (primeProduct t)
      rw [hm,hpair.2,Nat.div_add_mod] at h₁
      exact h₁.symm
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

lemma wt_roots {k c D : ℕ} {t : Finset ℕ} (ht : t ∈ candidates c D)
    {z : ℝ} (hz : 0 < z) :
    ((roots k c D t).card:ℝ)*z^t.card ≤
      2*D*(∏ p ∈ t, (2*z)/(p:ℝ)) := by
  obtain ⟨h₀,h₁⟩ := mem_filter.mp ht
  have hp : primeSet t := fun p h => (mem_filter.mp (mem_powerset.mp h₀ h)).2
  have hm := pp_pos hp
  have h₁' : (primeProduct t:ℝ) ≤ D := by exact_mod_cast h₁
  have h₂ : (1:ℝ) ≤ (D:ℝ)/(primeProduct t:ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hm)).mpr h₁'
  have hcr : ((roots k c D t).card:ℝ) ≤
      (2:ℝ)^t.card * ((↑(D/primeProduct t):ℝ)+1) :=
    by exact_mod_cast (roots_card hp (k:=k) (c:=c) (D:=D))
  have hnum := hcr.trans (mul_le_mul_of_nonneg_left (show
      (↑(D/primeProduct t):ℝ) + 1 ≤ 2*((D:ℝ)/(primeProduct t:ℝ)) by
    linarith only [h₂, (Nat.cast_div_le (m:=D) (n:=primeProduct t) (α:=ℝ))]) (by positivity))
  refine (mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ z^t.card)).trans ?_
  rw [prod_div_distrib,prod_const,← Nat.cast_prod, mul_pow]
  unfold primeProduct
  exact le_of_eq (by ring)

def accepted (B k c D : ℕ) :=
  (range D).filter (fun d => B ≤ d ∧ c+k ≤ d ∧ allowedResidue k c d = true)

noncomputable def hist (B k c D : ℕ) : ℝ := (accepted B k c D).card

lemma hist_nonneg (B k c D : ℕ) : 0 ≤ hist B k c D := Nat.cast_nonneg _

lemma hist_le {B k c D : ℕ} : hist B k c D ≤ D := by
  have h : (accepted B k c D).card ≤ (range D).card := card_le_card (filter_subset _ _)
  exact Nat.cast_le.mpr (by simpa using h)

lemma roots_total (k c D : ℕ) {z : ℝ} (hz : 0 < z) :
    (∑ d ∈ range D, ∑ t ∈ candidates c D, if d ∈ roots k c D t then z^t.card else 0) ≤
      2*(D:ℝ)*(∏ p ∈ smallPrimes c, (1+2*z/(p:ℝ))) := by
  rw [sum_comm]
  have hroot (t : Finset ℕ) : (range D).filter (fun d => d ∈ roots k c D t) =
      roots k c D t := by
    ext d
    simp [roots]
  calc
    _ ≤ ∑ t ∈ candidates c D, 2*(D:ℝ)*(∏ p ∈ t, (2*z)/(p:ℝ)) := by
      apply sum_le_sum
      intro t ht
      rw [← sum_filter,hroot,sum_const,nsmul_eq_mul]
      exact wt_roots ht hz
    _ ≤ ∑ t ∈ (smallPrimes c).powerset, 2*(D:ℝ)*(∏ p ∈ t, (2*z)/(p:ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro t _ _
      exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [← mul_sum,← prod_one_add]

lemma hist_weighted {B k c : ℕ} (hB : 3 ≤ B) (hk : k ≤ 1) (hc : 0 < c)
    (D r : ℕ) :
    hist B k c D * (c:ℝ)^r ≤
      (16:ℝ)^r * (2*D*(∏ p ∈ smallPrimes c, (1+2*(16:ℝ)^(2*r)/(p:ℝ)))) := by
  let z := (16:ℝ)^(2*r)
  have hz : 0 < z := by unfold z; positivity
  let f (d : ℕ) : ℝ := ∑ t ∈ candidates c D, if d ∈ roots k c D t then z^t.card else 0
  have hf : ∀ d, 0 ≤ f d := by
    intro d
    exact sum_nonneg (fun _ _ => by split <;> positivity)
  have hsum : hist B k c D * (c:ℝ)^r ≤ (16:ℝ)^r * ∑ d ∈ accepted B k c D, f d := by
    rw [hist,← nsmul_eq_mul,← sum_const,mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hd₁,hd₂,hcd,ha⟩ := mem_filter.mp hd
    have hr : inRow k c d := ⟨hk,hc,hcd,by omega⟩
    obtain ⟨t,ht,hm,hw⟩ := weighted_witness hr ha (mem_range.mp hd₁) r
    have hv : z^t.card ≤ f d := by
      unfold f
      refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> positivity) ht)
      exact le_of_eq (ite_eq_left hm).symm
    exact hw.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => hf d)).trans
    (roots_total k c D hz)

lemma exp_euler {z : ℝ} (hz : 0 < z) (c : ℕ) :
    (∏ p ∈ smallPrimes c, (1+2*z/(p:ℝ))) ≤ exp (2*z*reciprocalPrimeSum c) := by
  rw [reciprocalPrimeSum,Nat.floor_natCast,mul_sum,exp_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p _
  rw [← mul_div_assoc,mul_one,add_comm]
  exact Real.add_one_le_exp _

lemma recip_mono {x y : ℝ} (h : x ≤ y) :
    reciprocalPrimeSum x ≤ reciprocalPrimeSum y := by
  unfold reciprocalPrimeSum
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.floor_mono h)))) (fun _ _ _ => by positivity)

lemma exp_majorant {x z : ℝ} (hx : 4096 ≤ x) (hz : 0 < z) :
    exp (2*z*reciprocalPrimeSum x) ≤ exp (2*z*log (2*z))*x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hp : 0 < 2*z := by positivity
  have hu := log_le_sub_one_of_pos (div_pos hl hp)
  rw [log_div hl.ne' hp.ne'] at hu
  have haux := (le_div_iff₀ hp).mp (le_sub_iff_add_le.mp hu)
  have hm := mul_lt_mul_of_pos_left (real_reciprocals hx) hp
  conv_rhs => rhs; rw [← exp_log hx0]
  rw [← exp_add]
  apply Real.exp_le_exp.mpr
  linarith

lemma euler_majorant {z : ℝ} (hz : 0 < z) {c : ℕ} (hc : 0 < c) :
    (∏ p ∈ smallPrimes c, (1+2*z/(p:ℝ))) ≤ (4096*exp (2*z*log (2*z)))*c := by
  let y : ℝ := max 4096 c
  have hm := recip_mono (show (c:ℝ) ≤ y by exact le_max_right _ _)
  apply le_trans (exp_euler hz c)
  apply le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*z)))
  apply le_trans (exp_majorant (le_max_left 4096 (c:ℝ)) hz)
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hy : max 4096 (c:ℝ) ≤ 4096*c := max_le (by linarith) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hy (Real.exp_pos (2*z*log (2*z))).le]

/- Uniform polynomial decay to every fixed order, with no additive
   error term depending on c. -/
theorem all_moments (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ B k c D : ℕ,
    3 ≤ B → k ≤ 1 → 0 < c → (c:ℝ)^r * hist B k c D ≤ C*D := by
  let z := (16:ℝ)^(2*(r+1))
  have hz : 0 < z := by unfold z; positivity
  let C := (16:ℝ)^(r+1)*2*(4096*exp (2*z*log (2*z)))
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B k c D hB hk hc
  have h := hist_weighted hB hk hc D (r+1)
  have h' := mul_le_mul_of_nonneg_left (euler_majorant hz hc)
    (by positivity : (0:ℝ) ≤ (16:ℝ)^(r+1)*(2*D))
  rw [pow_succ (c:ℝ)] at h
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hc : (0:ℝ) < c)).mp
  unfold C
  unfold z at *
  linarith only [h,h']

/- Complete periods and endpoints. -/
def residueBlock (k c D : ℕ) :=
  (range D).filter (fun d : ℕ => allowedResidue k c d = true)

lemma block_card (k c : ℕ) :
    (residueBlock k c (modOffset k c)).card = residueCount k c := by
  unfold residueCount
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]
  rfl

lemma residues_le (k c : ℕ) : residueCount k c ≤ modOffset k c := by
  have h : (residueBlock k c (modOffset k c)).card ≤ (range (modOffset k c)).card :=
    card_le_card (filter_subset _ _)
  rwa [block_card,card_range] at h

lemma density_nonneg (k c : ℕ) : 0 ≤ offsetDensity k c := by unfold offsetDensity; positivity

lemma full_period {k c : ℕ} (hk : k ≤ 1) (D : ℕ) :
    let M := modOffset k c
    (D/M)*residueCount k c ≤ (residueBlock k c D).card ∧
      (residueBlock k c D).card ≤ (D/M+1)*residueCount k c := by
  let M := modOffset k c
  have hM : 0 < M := rad_pos _
  have hres : residueCount k c = (residueBlock k c M).card := (block_card _ _).symm
  dsimp only
  rw [hres]
  constructor
  · rw [← card_range (D/M),← card_product]
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => M*x.1+x.2)
    · intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
      obtain ⟨_,hr⟩ := mem_filter.mp hx₂
      have h₁ : x.1+1 ≤ D/M := mem_range.mp hx₁
      have h₂ : x.2 < M := mem_range.mp (mem_filter.mp hx₂).1
      have hlt := (Nat.mul_le_mul_left M h₁).trans (Nat.mul_div_le D M)
      rw [Nat.mul_add,Nat.mul_one] at hlt
      refine mem_filter.mpr ⟨mem_range.mpr (by change M*x.1+x.2 < D; omega),allowed_transfer hk ?_ hr⟩
      exact (Nat.mul_add_mod M _ _).symm
    · intro x hx y hy he
      have hx' : x.2 < M := mem_range.mp (mem_filter.mp (mem_product.mp hx).2).1
      have hy' : y.2 < M := mem_range.mp (mem_filter.mp (mem_product.mp hy).2).1
      change M*x.1+x.2=M*y.1+y.2 at he
      have h₁ := congrArg (fun v => v/M) he
      have h₂ := congrArg (fun v => v%M) he
      simp only [Nat.mul_add_div hM,Nat.div_eq_of_lt hx',Nat.div_eq_of_lt hy',Nat.add_zero] at h₁
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] at h₂
      exact Prod.ext h₁ h₂
  · rw [← card_range (D/M+1),← card_product]
    apply card_le_card_of_injOn (fun d => (d/M,d%M))
    · intro d hd
      obtain ⟨hd₁,ha⟩ := mem_filter.mp hd
      have hlt : d < D := mem_range.mp hd₁
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt d hM),allowed_transfer hk (Nat.mod_modEq d M).symm ha⟩⟩
    · intro d _ e _ he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      have h := Nat.div_add_mod d M
      rw [h₁,h₂,Nat.div_add_mod] at h
      exact h.symm

lemma block_error {k c : ℕ} (hk : k ≤ 1) (D : ℕ) :
    |((residueBlock k c D).card:ℝ) - offsetDensity k c * D| ≤ modOffset k c := by
  let M := modOffset k c
  have hM : 0 < M := rad_pos _
  obtain ⟨h₁,h₂⟩ := full_period (c:=c) hk D
  have h₁' : (↑(D/M):ℝ) * residueCount k c ≤ ((residueBlock k c D).card:ℝ) := by exact_mod_cast h₁
  have h₂' : ((residueBlock k c D).card:ℝ) ≤ ((↑(D/M):ℝ)+1)*residueCount k c := by exact_mod_cast h₂
  have hR : (residueCount k c:ℝ) ≤ M := by exact_mod_cast residues_le k c
  obtain ⟨hq,hq'⟩ := quot_error D hM
  have hpos := Nat.cast_nonneg (α:=ℝ) (residueCount k c)
  have he : offsetDensity k c*D = ((D:ℝ)/M)*residueCount k c := by
    unfold offsetDensity M
    ring
  rw [he,abs_le]
  change - (M:ℝ) ≤ _ ∧ _ ≤ (M:ℝ)
  constructor <;> linarith only [h₁',h₂',hR,mul_le_mul_of_nonneg_right hq hpos,
    mul_le_mul_of_nonneg_right hq'.le hpos]

lemma hist_error {B k c D : ℕ} (hk : k ≤ 1) :
    |hist B k c D - offsetDensity k c * D| ≤ (modOffset k c:ℝ) + B + c + 1 := by
  have hsub : accepted B k c D ⊆ residueBlock k c D := by
    intro d hd
    obtain ⟨hd',_,_,h⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd',h⟩
  have hsup : residueBlock k c D ⊆ accepted B k c D ∪ range (B+c+1) := by
    intro d hd
    obtain ⟨hd',h⟩ := mem_filter.mp hd
    by_cases ha : d < B+c+1
    · exact mem_union_right _ (mem_range.mpr ha)
    · exact mem_union_left _ (mem_filter.mpr ⟨hd',by omega,by omega,h⟩)
  have hl : ((residueBlock k c D).card:ℝ) ≤ hist B k c D + (B:ℝ)+c+1 := by
    have h := (card_le_card hsup).trans (card_union_le _ _)
    rw [card_range] at h
    unfold hist
    exact_mod_cast (by omega : (residueBlock k c D).card ≤ (accepted B k c D).card+B+c+1)
  have hu : hist B k c D ≤ ((residueBlock k c D).card:ℝ) := Nat.cast_le.mpr (card_le_card hsub)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (block_error (c:=c) hk D)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) B,Nat.cast_nonneg (α:=ℝ) c]

lemma density_moment {r B k c : ℕ} {C : ℝ} (hk : k ≤ 1)
    (h : ∀ D : ℕ, (c:ℝ)^r * hist B k c D ≤ C*D) :
    (c:ℝ)^r * offsetDensity k c ≤ C := by
  by_contra! hh
  let E := (modOffset k c:ℝ) + B + c + 1
  have hpos : 0 < (c:ℝ)^r * offsetDensity k c - C := by linarith
  obtain ⟨D,hD⟩ := exists_nat_gt ((c:ℝ)^r*E / ((c:ℝ)^r*offsetDensity k c - C))
  have hlt := (div_lt_iff₀ hpos).mp hD
  have he := (abs_le.mp (hist_error (B:=B) (c:=c) (D:=D) hk)).1
  unfold E at hlt
  linarith only [h D,hlt,mul_le_mul_of_nonneg_left he (show 0 ≤ (c:ℝ)^r by positivity)]

noncomputable def invSq (j : ℕ) : ℝ := 1 / ((↑(j+1:ℕ):ℝ)^2)
noncomputable def densityPair (j : ℕ) : ℝ := offsetDensity 0 (j+1) + offsetDensity 1 (j+1)

lemma invSq_sum : Summable invSq :=
  (summable_nat_add_iff (f:=fun n : ℕ => (1:ℝ)/(n:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide))

lemma density_sum (k : ℕ) (hk : k ≤ 1) : Summable (fun j : ℕ => offsetDensity k (j+1)) := by
  obtain ⟨C,_,h⟩ := all_moments 2
  apply Summable.of_nonneg_of_le (fun j => density_nonneg _ _) _
    (invSq_sum.mul_left C)
  intro j
  have h' := density_moment (r:=2) (B:=3) (c:=j+1) (C:=C) hk
    (fun D => h 3 k (j+1) D le_rfl hk (by omega))
  change offsetDensity k (j+1) ≤ C*(1 / ((↑(j+1:ℕ):ℝ)^2))
  rw [← div_eq_mul_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rwa [mul_comm]

theorem convergence : Summable densityPair :=
  (density_sum 0 (by decide)).add (density_sum 1 le_rfl)

lemma offset_three : offsetDensity 0 3 = 1/6 := by
  have hm : modOffset 0 3 = 6 := by decide +kernel
  have hr : residueCount 0 3 = 1 := by decide +kernel
  rw [offsetDensity,hm,hr]
  norm_num

lemma densityPair_nonneg (j : ℕ) : 0 ≤ densityPair j :=
  add_nonneg (density_nonneg _ _) (density_nonneg _ _)

noncomputable def leadDensity := ∑' j : ℕ, densityPair j

theorem density_lower : 1/6 ≤ leadDensity := by
  apply le_trans _ (convergence.le_tsum 2 (fun j _ => densityPair_nonneg j))
  change 1/6 ≤ offsetDensity 0 3 + offsetDensity 1 3
  rw [offset_three]
  exact le_add_of_nonneg_right (density_nonneg _ _)

/- Count full rows of the two canonical forms by summing their
   intervals backwards. The row with index d contains the integers
   in [(d−1)²,d²). This also keeps the endpoints exact. -/
noncomputable def excInd (n : ℕ) : ℝ := by
  classical
  exact if exceptional n then 1 else 0

noncomputable def excBelow (m : ℕ) := ∑ n ∈ range m, excInd n

lemma exc_nonneg (n : ℕ) : 0 ≤ excInd n := by
  unfold excInd
  split <;> norm_num

lemma below_mono : Monotone excBelow := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun n _ _ => exc_nonneg n)

lemma exc_eq (X : ℝ) : (exceptionalCount X:ℝ) = excBelow (⌊X⌋₊+1) := by
  classical
  unfold exceptionalCount countMatching excBelow excInd
  rw [sum_boole]

lemma backwards (m t : ℕ) (ht : t ≤ m) :
    (∑ j ∈ range t, excInd (m-(j+1))) = excBelow m - excBelow (m-t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih (by omega)]
    have he : excBelow (m-t) = excBelow (m-(t+1)) + excInd (m-(t+1)) := by
      rw [show m-t = m-(t+1)+1 by omega]
      exact sum_range_succ _ _
    rw [he]
    ring

def rowEquiv (B : ℕ) : Prop :=
  ∀ k c d : ℕ, inRow k c d → B ≤ d →
    (exceptional (orderAt k c d) ↔ allowedResidue k c d = true)

noncomputable def hit (B k c d : ℕ) : ℝ :=
  if B ≤ d ∧ c+k ≤ d ∧ allowedResidue k c d = true then 1 else 0

lemma sum_hit (B k c D : ℕ) :
    hist B k c D = ∑ d ∈ range D, hit B k c d := by
  rw [hist,accepted,← sum_boole]
  rfl

lemma backwards_row {B d D k : ℕ} (hB : 3 ≤ B) (he : rowEquiv B) (hk : k ≤ 1)
    (hd : B ≤ d) (hd' : d < D) :
    (∑ j ∈ range D, hit B k (j+1) d) =
      excBelow (d*(d-k)) - excBelow (d*(d-k)-(d-k)) := by
  have hdm := Nat.le_mul_of_pos_left (d-k) (show 0 < d by omega)
  rw [← backwards _ _ hdm]
  have hsub : range (d-k) ⊆ range D := range_mono (by omega)
  rw [← sum_subset hsub (f:=fun j => hit B k (j+1) d) (by
    intro j _ hj
    have := not_lt.mp (mt mem_range.mpr hj)
    simp [hit,show ¬j+1+k ≤ d by omega])]
  apply sum_congr rfl
  intro j hj
  have hlt := mem_range.mp hj
  have hc : j+1+k ≤ d := by omega
  have hr : inRow k (j+1) d := ⟨hk,by omega,hc,by omega⟩
  have he' := he k _ _ hr hd
  unfold orderAt at he'
  simp only [hit,excInd,he',hd,hc,true_and]

lemma row_sum {B d D : ℕ} (hB : 3 ≤ B) (he : rowEquiv B) (hd' : d < D) :
    (∑ j ∈ range D, (hit B 0 (j+1) d + hit B 1 (j+1) d)) =
      if B ≤ d then excBelow (d^2)-excBelow ((d-1)^2) else 0 := by
  split
  · rename_i hd
    rw [sum_add_distrib,backwards_row hB he (by decide) hd hd',
      backwards_row hB he le_rfl hd hd', Nat.sub_zero]
    have h₁ : d*d-d = d*(d-1) := by rw [Nat.mul_sub,Nat.mul_one]
    have h₂ : d*(d-1)-(d-1)=(d-1)^2 := by
      rw [sq,Nat.sub_mul,Nat.one_mul]
    rw [h₁,h₂,sq d]
    linarith only
  · rename_i hd
    simp [hit,hd]

noncomputable def histPair (B D j : ℕ) := hist B 0 (j+1) D + hist B 1 (j+1) D
noncomputable def histTotal (B D : ℕ) := ∑ j ∈ range D, histPair B D j

lemma hist_eq {B D : ℕ} (hB : 3 ≤ B) (he : rowEquiv B) :
    histTotal B D = ∑ d ∈ range D,
      if B ≤ d then excBelow (d^2)-excBelow ((d-1)^2) else 0 := by
  unfold histTotal histPair
  simp_rw [sum_hit,← sum_add_distrib]
  rw [sum_comm]
  exact sum_congr rfl (fun d hd => row_sum hB he (mem_range.mp hd))

lemma square_count {B D : ℕ} (hB : 3 ≤ B) (he : rowEquiv B) (hD : B ≤ D) :
    excBelow ((D-1)^2) = excBelow ((B-1)^2) + histTotal B D := by
  rw [hist_eq hB he]
  induction D,hD using Nat.le_induction with
  | base =>
    rw [sum_eq_zero (fun d hd => ite_eq_right (not_le.mpr (mem_range.mp hd))),add_zero]
  | succ D hD ih =>
    rw [sum_range_succ,ite_eq_left hD,Nat.add_sub_cancel]
    linarith

lemma hist_vanish {B D j : ℕ} (hj : j ∉ range D) (k : ℕ) :
    hist B k (j+1) D = 0 := by
  rw [sum_hit]
  apply sum_eq_zero
  intro d hd
  have := mem_range.mp hd
  have hn := not_lt.mp (mt mem_range.mpr hj)
  simp [hit,show ¬ j+1+k ≤ d by omega]

lemma hist_hasSum (B D : ℕ) : HasSum (histPair B D) (histTotal B D) := by
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [histPair,hist_vanish hj,hist_vanish hj,add_zero]

/- Two elementary estimates to relate logarithmic weights to row length. -/
lemma log_weight {X r L : ℝ} (hx : 1 ≤ X) (hr : 0 < r) (hl : 0 < L) :
    log X ^ r ≤ (L*r)^r * X^(1/L : ℝ) := by
  have hx0 := zero_le_one.trans hx
  have he : 0 < 1/(L*r) := by positivity
  have hh := Real.log_le_rpow_div hx0 he
  rw [div_div_eq_mul_div,div_one,mul_comm] at hh
  have hc : 1 / (L*r) * r = 1/L := by field_simp
  apply le_trans (Real.rpow_le_rpow (Real.log_nonneg hx) hh hr.le)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hx0,hc]

lemma quarter_twice {X : ℝ} (hx : 0 < X) :
    X^(1/4:ℝ)*X^(1/4:ℝ) = √X := by
  rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]
  norm_num

lemma period_short {X : ℝ} {k c : ℕ} (hk : k ≤ 1) (hc : 0 < c)
    (hx : 0 < X) (hs : 20*(c:ℝ)^2 < log X) :
    (modOffset k c:ℝ) ≤ X^(1/4:ℝ) ∧ (c:ℝ) ≤ X^(1/4:ℝ) := by
  have hc0 : (0:ℝ) < c := Nat.cast_pos.mpr hc
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hpow : (c:ℝ)^(2*c+3) ≤ X^(1/4:ℝ) := by
    rw [Real.rpow_def_of_pos hx, ← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    push_cast
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_self hc0.le)
      (by positivity : (0:ℝ) ≤ 2*(c:ℝ)+3)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hc0.le]
  exact ⟨le_trans (by exact_mod_cast offset_period_size hk hc) hpow,
    le_trans (le_self_pow₀ hc1 (by omega)) hpow⟩

lemma density_le_one (k c : ℕ) : offsetDensity k c ≤ 1 := by
  have hm : 0 < modOffset k c := rad_pos _
  rw [offsetDensity,div_le_one (by positivity)]
  exact_mod_cast residues_le k c

lemma hist_to_sqrt {B k c D : ℕ} {X : ℝ} (hk : k ≤ 1)
    (hl : √X ≤ D) (hu : (D:ℝ) ≤ √X + 2) :
    |hist B k c D - offsetDensity k c * √X| ≤ (modOffset k c:ℝ) + B + c + 3 := by
  have hm : |offsetDensity k c * D - offsetDensity k c * √X| ≤ 2 := by
    rw [← mul_sub,abs_of_nonneg (mul_nonneg (density_nonneg _ _) (sub_nonneg.mpr hl))]
    nlinarith [mul_le_mul_of_nonneg_right (density_le_one k c) (sub_nonneg.mpr hl)]
  apply le_trans (abs_sub_le _ (offsetDensity k c * (D:ℝ)) _)
  linarith only [hist_error (B:=B) (D:=D) (c:=c) hk,hm]

/- For small c the period fits within X^(1/4), so a pointwise period
   error suffices. -/
lemma short_discrepancy {B k c D : ℕ} {X A : ℝ} (ha : 0 < A)
    (hk : k ≤ 1) (hc : 0 < c) (hx : 1 ≤ X) (ht : 1 ≤ log X)
    (hl : √X ≤ D) (hu : (D:ℝ) ≤ √X + 2) (hs : 20*(c:ℝ)^2 < log X) :
    |hist B k c D - offsetDensity k c * √X| * ((c:ℝ)^2 * log X^A) ≤
      (((B:ℝ)+5)*(4*(A+1))^(A+1))*√X := by
  have hx0 := zero_lt_one.trans_le hx
  have ht0 := zero_lt_one.trans_le ht
  have hq1 : 1 ≤ X^(1/4:ℝ) := Real.one_le_rpow hx (by norm_num)
  obtain ⟨hm,hc'⟩ := period_short hk hc hx0 hs
  have hh : |hist B k c D - offsetDensity k c * √X| ≤ ((B:ℝ)+5)*X^(1/4:ℝ) := by
    have hb := mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg (α:=ℝ) B)
    linarith only [hist_to_sqrt (B:=B) (c:=c) hk hl hu,hb,hq1,hm,hc']
  have hc2 : (c:ℝ)^2 ≤ log X := by nlinarith [sq_nonneg (c:ℝ)]
  have hp : (c:ℝ)^2 * log X^A ≤ log X^(A+1) := by
    rw [Real.rpow_add_one ht0.ne', mul_comm]
    exact mul_le_mul_of_nonneg_left hc2 (by positivity)
  have hf := hp.trans (log_weight hx (by linarith) (show (0:ℝ) < 4 by norm_num))
  apply le_trans (mul_le_mul hh hf (by positivity) (by positivity))
  rw [← quarter_twice hx0]
  exact le_of_eq (by ring)

/- For larger c we use moments of order 2R+2, with R an integer
   at least A. This still works for c outside the observed rows. -/
lemma weighted_variation {B k c D r : ℕ} {X C : ℝ} (hk : k ≤ 1)
    (hx : 1 ≤ X) (hu : (D:ℝ) ≤ √X + 2) (hC : 0 < C)
    (h : ∀ d : ℕ, (c:ℝ)^r * hist B k c d ≤ C*d) :
    |hist B k c D - offsetDensity k c * √X| * (c:ℝ)^r ≤ 4*C*√X := by
  have h₁ : 1 ≤ √X := by simpa using Real.sqrt_monotone hx
  have h₂ := mul_le_mul_of_nonneg_right (density_moment hk h) (Real.sqrt_nonneg X)
  have h₃ := mul_le_mul_of_nonneg_left (show (D:ℝ) ≤ 3 * √X by linarith) hC.le
  have h₄ : |hist B k c D - offsetDensity k c * √X| ≤
      hist B k c D + offsetDensity k c * √X := by
    have := mul_nonneg (density_nonneg k c) (Real.sqrt_nonneg X)
    rw [abs_le]
    constructor <;> linarith [hist_nonneg B k c D]
  apply le_trans (mul_le_mul_of_nonneg_right h₄ (by positivity : (0:ℝ) ≤ (c:ℝ)^r))
  linarith only [h D,h₂,h₃]

lemma long_discrepancy {B k c D R : ℕ} {X C A : ℝ} (hr : A ≤ R)
    (hk : k ≤ 1) (hx : 1 ≤ X) (ht : 1 ≤ log X) (hu : (D:ℝ) ≤ √X + 2)
    (hs : log X ≤ 20*(c:ℝ)^2) (hC : 0 < C)
    (h : ∀ d : ℕ, (c:ℝ)^(2*R+2) * hist B k c d ≤ C*d) :
    |hist B k c D - offsetDensity k c * √X| * ((c:ℝ)^2 * log X^A) ≤
      (4*C*20^R)*√X := by
  have hp : log X^A ≤ (20*(c:ℝ)^2)^R := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le ht hr)
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans ht) hs R
  have hf := weighted_variation (D:=D) hk hx hu hC h
  have hw := mul_le_mul_of_nonneg_right hf (by positivity : (0:ℝ) ≤ 20^R)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (sq_nonneg (c:ℝ))) (abs_nonneg _))
  rw [mul_pow,← pow_mul]
  rw [pow_add] at hw
  linarith only [hw]

/- A single summable majorant for the discrepancies of both shapes. -/
lemma discrepancy_constants {B : ℕ} (hB : 3 ≤ B) {A : ℝ} (ha : 0 < A) :
    ∃ U : ℝ, 0 < U ∧ ∀ X : ℝ, 1 ≤ X → 1 ≤ log X →
      ∀ D : ℕ, √X ≤ D → (D:ℝ) ≤ √X + 2 →
        ∀ k : ℕ, k ≤ 1 → ∀ j : ℕ,
          |hist B k (j+1) D - offsetDensity k (j+1) * √X| ≤
            U*√X*log X^(-A)*invSq j := by
  let R := ⌈A⌉₊
  obtain ⟨C,hC,h⟩ := all_moments (2*R+2)
  let U := ((B:ℝ)+5)*(4*(A+1))^(A+1)
  let V := 4*C*20^R
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  refine ⟨U+V,by positivity,?_⟩
  intro X hx ht D hl hu k hk j
  have ht0 := zero_lt_one.trans_le ht
  have hpow : 0 < log X^A := by positivity
  rw [Real.rpow_neg ht0.le,invSq, ← div_eq_mul_inv,← div_eq_mul_one_div]
  have hdis :
      |hist B k (j+1) D - offsetDensity k (j+1) * √X| * ((↑(j+1:ℕ):ℝ)^2 * log X^A)
        ≤ (U+V)*√X := by
    rcases lt_or_ge (20*((↑(j+1:ℕ):ℝ)^2)) (log X) with hs | hs
    · apply le_trans (short_discrepancy ha hk (by omega) hx ht hl hu hs)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV.le) (Real.sqrt_nonneg _)
    · apply le_trans (long_discrepancy (Nat.le_ceil A) hk hx ht hu hs hC
        (fun d => h B k (j+1) d hB hk (by omega)))
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU.le) (Real.sqrt_nonneg _)
  apply (le_div_iff₀ (by positivity)).mpr
  apply (le_div_iff₀ hpow).mpr
  rwa [mul_assoc]

lemma aggregate_discrepancy {B : ℕ} (hB : 3 ≤ B) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → 1 ≤ log X →
      ∀ D : ℕ, √X ≤ D → (D:ℝ) ≤ √X + 2 →
        |histTotal B D - leadDensity * √X| ≤ C*√X*log X^(-A) := by
  obtain ⟨U,hU,h⟩ := discrepancy_constants hB ha
  have hn : 0 ≤ ∑' j : ℕ, invSq j := tsum_nonneg (fun j => by unfold invSq; positivity)
  refine ⟨2*U*(∑' j : ℕ, invSq j),by positivity,?_⟩
  intro X hx ht D hl hu
  have hsum : HasSum densityPair leadDensity := convergence.hasSum
  have hm : ∀ j : ℕ, ‖histPair B D j - densityPair j * √X‖ ≤
      (2*U*√X*log X^(-A))*invSq j := by
    intro j
    rw [Real.norm_eq_abs,histPair,densityPair,add_mul,add_sub_add_comm]
    apply le_trans (abs_add_le _ _)
    linarith only [h X hx ht D hl hu 0 (by decide) j,h X hx ht D hl hu 1 le_rfl j]
  have hs := ((hist_hasSum B D).sub (hsum.mul_right (√X))).norm_le_of_bounded
    (invSq_sum.hasSum.mul_left (2*U*√X*log X^(-A))) hm
  rw [Real.norm_eq_abs] at hs
  linarith only [hs]

/- Restore the initial rows and bracket a real cutoff by adjacent
   complete squares. -/
lemma complete_squares {B : ℕ} (hB : 3 ≤ B) (he : rowEquiv B) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → 1 ≤ log X →
      ∀ D : ℕ, B ≤ D → √X ≤ D → (D:ℝ) ≤ √X + 2 →
        |excBelow ((D-1)^2) - leadDensity * √X| ≤ C*√X*log X^(-A) := by
  obtain ⟨V,hV,h⟩ := aggregate_discrepancy hB ha
  let a := excBelow ((B-1)^2)
  let U := (|a|+1)*(2*A)^A
  have hU : 0 < U := by unfold U; positivity
  refine ⟨U+V,by positivity,?_⟩
  intro X hx ht D hd hl hu
  have ht0 := zero_lt_one.trans_le ht
  have hinit : |a| ≤ U*√X*log X^(-A) := by
    rw [Real.rpow_neg ht0.le,← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    have hm := log_weight hx ha (show (0:ℝ) < 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at hm
    unfold U
    rw [mul_assoc (|a|+1)]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hm (by positivity) (by positivity)
  rw [square_count hB he hd,add_sub_assoc]
  apply le_trans (abs_add_le _ _)
  change |a| + _ ≤ _
  linarith only [hinit,h X hx ht D hl hu]

lemma square_bracket {X : ℝ} (hx : 0 ≤ X) :
    ⌊√X⌋₊^2 ≤ ⌊X⌋₊ + 1 ∧ ⌊X⌋₊ + 1 ≤ (⌊√X⌋₊+1)^2 := by
  have hl : ((⌊√X⌋₊:ℝ)^2) ≤ X := by
    exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.sqrt_nonneg X)) 2).trans_eq
      (Real.sq_sqrt hx)
  have hu : X < (↑⌊√X⌋₊+1:ℝ)^2 := by
    exact (Real.sq_sqrt hx).symm.trans_lt
      (pow_lt_pow_left₀ (Nat.lt_floor_add_one (√X)) (Real.sqrt_nonneg X) (by decide))
  constructor
  · exact_mod_cast (hl.trans (Nat.lt_floor_add_one X).le)
  · exact Nat.succ_le_of_lt (by exact_mod_cast ((Nat.floor_le hx).trans_lt hu))

theorem prove_claim_8 : Audit.A6964.claim_8 := by
  refine ⟨leadDensity,convergence.hasSum,density_lower,?_⟩
  intro A ha
  obtain ⟨B,hB,he⟩ := exceptional_eventually
  obtain ⟨C,hC,h⟩ := complete_squares hB he ha
  refine ⟨C, max (2+exp 1) ((B:ℝ)^2),hC,?_,?_⟩
  · exact lt_of_lt_of_le (by linarith [Real.exp_pos 1]) (le_max_left _ _)
  intro X hX
  obtain ⟨hx',hb⟩ := max_le_iff.mp hX
  have hx : 1 ≤ X := by linarith [Real.exp_pos 1]
  have ht : 1 ≤ log X := by
    simpa using Real.log_le_log (Real.exp_pos 1) (show exp 1 ≤ X by linarith)
  let q := ⌊√X⌋₊
  have hb' : B ≤ q := Nat.le_floor (by simpa [Real.sqrt_sq] using Real.sqrt_monotone hb)
  have hl : √X < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (q:ℝ) ≤ √X := Nat.floor_le (Real.sqrt_nonneg _)
  have h₁ := h X hx ht (q+1) (by omega) (by push_cast; linarith) (by push_cast; linarith)
  have h₂ := h X hx ht (q+2) (by omega) (by push_cast; linarith) (by push_cast; linarith)
  rw [show q+1-1=q by omega,abs_le] at h₁
  rw [show q+2-1=q+1 by omega,abs_le] at h₂
  obtain ⟨h₃,h₄⟩ := square_bracket (zero_le_one.trans hx)
  rw [exc_eq,abs_le]
  exact ⟨h₁.1.trans (sub_le_sub (below_mono h₃) le_rfl),
    (sub_le_sub (below_mono h₄) le_rfl).trans h₂.2⟩

end Sub.S10773
