import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7783

open Filter
abbrev Speeds (n : ℕ) := Fin n → ℤ

def goodSpeeds {n : ℕ} (v : Speeds n) : Prop :=
  (∀ i, v i ≠ 0) ∧ Function.Injective v

noncomputable def coeffBox {r : ℕ} (N : Fin r → ℝ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (-⌊N i⌋) ⌊N i⌋

def dotZ {r : ℕ} (w a : Speeds r) : ℤ := ∑ i, a i * w i

noncomputable def prog {r : ℕ} (w : Speeds r) (N : Fin r → ℝ) : Finset ℤ :=
  (coeffBox N).image (dotZ w)

def tProper {r : ℕ} (t : ℝ) (w : Speeds r) (N : Fin r → ℝ) : Prop :=
  Set.InjOn (dotZ w) (↑(coeffBox (fun i => t * N i)) : Set (Speeds r))

def lineThroughZero {r : ℕ} (b v : Fin r → ℝ) : Prop := ∃ x : ℝ, v = x • b

def primVec {r : ℕ} (c : Speeds r) : Prop :=
  ∀ d : ℤ, (∀ i, d ∣ c i) → IsUnit d

def lacunary {r : ℕ} (n L : ℕ) (c a : Speeds (r+1)) : ℤ :=
  ∑ j, (n:ℤ) ^ ((j.val + 1)*L*n^100) * (a j * c (Fin.last r) - a (Fin.last r) * c j)

def collisionSetup {n r : ℕ} (L : ℕ) (w c : Speeds (r+1))
    (N : Fin (r+1) → ℝ) (a : Fin n → Speeds (r+1)) : Prop :=
  r+1 ≤ n ∧ (∀ j, 0 < N j) ∧ tProper ((n:ℝ) ^ (L*n)) w N ∧
  (prog w N).card ≤ (6 * n^(L*n))^n * n^(6*n^2) ∧
  (∀ i, a i ∈ coeffBox N) ∧ goodSpeeds (fun i => dotZ w (a i)) ∧
  primVec c ∧ c (Fin.last r) ≠ 0 ∧
  (∀ j, |(c j:ℝ)| / N j ≤ |(c (Fin.last r):ℝ)| / N (Fin.last r)) ∧
  (∃ (i j : Fin n) (q : ℤ), 0 < q ∧ a j - a i = q • c) ∧
  (∀ i, ¬ lineThroughZero (fun j => (c j:ℝ)) (fun j => (a i j:ℝ)))

-- Apply Proposition 2.1 with rank n, dimensions 1 and dilation n^(L*n).
def claim_1 : Prop :=
  ∀ L n r : ℕ, 1 ≤ L → 2 ≤ n →
    ∀ (w c : Speeds (r+1)) (N : Fin (r+1) → ℝ) (a : Fin n → Speeds (r+1)),
      collisionSetup L w c N a → ∀ i, lacunary n L c (a i) ≠ 0

theorem radixPeel {B : ℤ} (pos : 0 < B) {r : ℕ}
    (a : Fin r → ℤ) (bd : ∀ j, |a j| < B)
    (sumZ : ∑ j, B ^ j.val * a j = 0) : ∀ j, a j = 0 := by
  induction r with
  | zero => exact fun j => Fin.elim0 j
  | succ r ih =>
    let tail := ∑ j : Fin r, B ^ j.val * a j.succ
    rw [Fin.sum_univ_succ] at sumZ
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,
      ← Finset.mul_sum] at sumZ
    change a 0 + B * tail = 0 at sumZ
    have div : B ∣ a 0 := ⟨-tail,by linarith⟩
    have z : a 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by
      have t : |a 0| < |B| := (bd 0).trans_le (le_abs_self _)
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at t
      exact_mod_cast t)
    rw [z,zero_add] at sumZ
    have zero := (mul_eq_zero.mp sumZ).resolve_left pos.ne'
    exact Fin.cases z (ih (fun j => a j.succ) (fun j => bd j.succ) zero)

theorem boxBound {r : ℕ} {N : Fin r → ℝ} {w x : Speeds r} {s : ℝ}
    (p : ∀ j, 0 < N j) (hs : 1 ≤ s) (hp : tProper s w N)
    (hx : x ∈ coeffBox N) (j : Fin r) : |x j| ≤ ((prog w N).card : ℤ) := by
  have sub : (↑(coeffBox N) : Set (Speeds r)) ⊆
      (↑(coeffBox (fun i => s * N i)) : Set (Speeds r)) := by
    intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    have scale := Int.floor_mono (le_mul_of_one_le_left (p i).le hs)
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
    exact Finset.mem_Icc.mpr ⟨(neg_le_neg scale).trans a,b.trans scale⟩
  have eq : (prog w N).card = (coeffBox N).card :=
    Finset.card_image_iff.mpr (hp.mono sub)
  rw [eq,coeffBox,Fintype.card_piFinset]
  have one : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      1 ≤ (Finset.Icc (-⌊N i⌋) ⌊N i⌋).card := by
    intro i _
    have u := Int.floor_nonneg.mpr (p i).le
    rw [Int.card_Icc]
    omega
  have upper := Finset.single_le_prod one (Finset.mem_univ j)
  have d := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx j)
  have e : |x j| ≤ ⌊N j⌋ := abs_le.mpr d
  apply le_trans _ (Int.ofNat_le.mpr upper)
  rw [Int.card_Icc]
  have t := Int.floor_nonneg.mpr (p j).le
  omega

theorem baseRoom {L n : ℕ} (hL : 1 ≤ L) (hn : 2 ≤ n) :
    4 * ((6 * n^(L*n))^n * n^(6*n^2))^2 < n^(L*n^100) := by
  have six : 6 ≤ n^3 := le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_left hn _)
  have four : 4 ≤ n^2 := le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_left hn _)
  have grow : 32 * n^2 ≤ n^100 := by
    have a : 32 ≤ n^98 := le_trans (by decide : 32 ≤ 2^5)
      ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 98)))
    rw [show 100 = 98 + 2 by decide,pow_add]
    exact Nat.mul_le_mul_right _ a
  have exponent : 2 + ((3 + L*n)*n + 6*n^2)*2 < L*n^100 := by
    have a := Nat.mul_le_mul_left L grow
    have b := Nat.mul_le_mul_right (n^2) hL
    have c : n ≤ n^2 := by nlinarith
    nlinarith
  have siz : (6*n^(L*n))^n * n^(6*n^2) ≤ n^((3 + L*n)*n + 6*n^2) := by
    rw [pow_add n ((3+L*n)*n),pow_mul n (3+L*n) n,pow_add n 3]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ six) _)
  have z := Nat.mul_le_mul four (Nat.pow_le_pow_left siz 2)
  rw [← pow_mul,← pow_add] at z
  exact z.trans_lt (pow_lt_pow_right₀ (by omega) exponent)

theorem prove_claim_1 : claim_1 := by
  intro L n r hL hn w c N a setup i
  obtain ⟨_,p,proper,cap,mem,_,_,cnz,_,⟨u,v,q,hq,diff⟩,off⟩ := setup
  let B : ℤ := (n:ℤ)^(L*n^100)
  let M : ℤ := (prog w N).card
  have m0 : 0 ≤ M := Int.natCast_nonneg _
  have b0 : 0 < B := by unfold B; positivity
  have room : 4*M^2 < B := by
    have e := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left cap 2)).trans_lt (baseRoom hL hn)
    unfold M B
    exact_mod_cast e
  have st : 1 ≤ (n:ℝ)^(L*n) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
  have va (k j) : |a k j| ≤ M := boxBound p st proper (mem k) j
  have vc (j) : |c j| ≤ 2*M := by
    have e : a v j - a u j = q * c j := by simpa using congrFun diff j
    have l : 1 ≤ q := hq
    calc
      |c j| ≤ q * |c j| := le_mul_of_one_le_left (abs_nonneg _) l
      _ = |a v j - a u j| := by rw [e,abs_mul,abs_of_pos hq]
      _ ≤ |a v j| + |a u j| := abs_sub _ _
      _ ≤ 2*M := by linarith only [va v j,va u j]
  let last := Fin.last r
  let f := fun j => a i j * c last - a i last * c j
  have digits (j) : |f j| < B := by
    refine lt_of_le_of_lt ?_ room
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul,abs_mul]
    have term (k l) := mul_le_mul (va i k) (vc l) (abs_nonneg _) m0
    linarith only [term j last,term last j]
  have code : B * (∑ j, B^j.val * f j) = lacunary n L c (a i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change B * (B^j.val * f j) = (n:ℤ)^((j.val+1)*L*n^100) * f j
    rw [← mul_assoc,← pow_succ']
    unfold B
    rw [← pow_mul]
    congr 2
    ring
  intro zero
  have vanish := radixPeel b0 f digits
    ((mul_eq_zero.mp (code.trans zero)).resolve_left b0.ne')
  apply off i
  refine ⟨(a i last:ℝ) / (c last:ℝ),?_⟩
  funext j
  have eq : (a i j:ℝ) * (c last:ℝ) = (a i last:ℝ) * (c j:ℝ) := by
    exact_mod_cast sub_eq_zero.mp (vanish j)
  change (a i j:ℝ) = (a i last:ℝ)/(c last:ℝ)*(c j:ℝ)
  rw [div_mul_eq_mul_div,eq_div_iff (by exact_mod_cast cnz : (c last:ℝ) ≠ 0)]
  exact eq

end Audit.A7783
