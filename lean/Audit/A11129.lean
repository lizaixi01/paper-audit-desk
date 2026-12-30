import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11129

open Finset
open scoped Classical

-- Label the two parts separately by Fin n. An ordered pair gives
-- one undirected edge, with the first endpoint always in the left part.
abbrev HoleEdges (n : ℕ) := Finset (Fin n × Fin n)

noncomputable def holeDelta (β α : ℝ) : ℝ :=
  1 / (4 * Real.exp 1) * (β / 2) ^ (2 / α^2 : ℝ)

noncomputable def holeDensity {n : ℕ} (G : HoleEdges n) (A B : Finset (Fin n)) : ℝ :=
  ((G ∩ (A ×ˢ B)).card : ℝ) / ((A.card * B.card : ℕ) : ℝ)

-- The full density is p because the family uses exactly m edges.
def holeRegular {n : ℕ} (G : HoleEdges n) (ε p : ℝ) : Prop :=
  ∀ A B : Finset (Fin n), ε*n ≤ (A.card:ℝ) → ε*n ≤ (B.card:ℝ) →
    |holeDensity G A B - p| ≤ ε*p

noncomputable def holeFamily {n : ℕ} (T S : HoleEdges n) (m : ℕ) (ε : ℝ) :=
  (T.powersetCard m).filter fun G =>
    S ⊆ G ∧ holeRegular G ε ((m:ℝ) / ((n^2:ℕ):ℝ))

-- [REPAIR] TYPO_ONLY: in the displayed hypothesis of Lemma 9.2 read d_G(A,B) as the density in the host T, as in the proof and preceding paragraph. Use the preceding formula for δ for all positive β as quantified in the lemma. For β ≥ 1 the bound needs no hole hypothesis.
def claim_1 : Prop :=
  ∀ α₀ β : ℝ, 0 < α₀ → 0 < β → ∃ ε : ℝ, 0 < ε ∧
    ∀ (n : ℕ) (T : HoleEdges n) (A B : Finset (Fin n)) (α : ℝ), α₀ ≤ α → α ≤ 1 →
      α*n ≤ (A.card:ℝ) → α*n ≤ (B.card:ℝ) → holeDensity T A B < holeDelta β α →
      ∀ S ⊆ T, ∀ m : ℕ, (S.card:ℝ)/ε ≤ m → m ≤ n^2 →
        ((holeFamily T S m ε).card:ℝ) ≤ β^m * ((n^2).choose (m-S.card):ℝ)

-- Pick exactly k marked edges, keep the remaining edges as a second
-- coordinate and recover the entire graph, including its prescribed S.
theorem holeEncode {n m k : ℕ} {T S E : HoleEdges n} {ε : ℝ}
    (mark : ∀ G ∈ holeFamily T S m ε, k ≤ ((G \ S) ∩ E).card) :
    (holeFamily T S m ε).card ≤ E.card.choose k * (n^2).choose (m-S.card-k) := by
  let codes := E.powersetCard k ×ˢ (univ : HoleEdges n).powersetCard (m-S.card-k)
  let decode := fun p : HoleEdges n × HoleEdges n => p.1 ∪ p.2 ∪ S
  have sub : holeFamily T S m ε ⊆ codes.image decode := by
    intro G hG
    obtain ⟨g,s,_⟩ := mem_filter.mp hG
    obtain ⟨D,hD,cD⟩ := exists_subset_card_eq (mark G hG)
    have ds : D ⊆ G \ S := hD.trans inter_subset_left
    refine mem_image.mpr ⟨(D,(G \ S) \ D),mem_product.mpr ⟨mem_powersetCard.mpr
      ⟨hD.trans inter_subset_right,cD⟩,mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩,?_⟩
    · rw [card_sdiff_of_subset ds,card_sdiff_of_subset s,(mem_powersetCard.mp g).2,cD]
    · exact (congrArg (fun R => R ∪ S) (union_sdiff_of_subset ds)).trans (sdiff_union_of_subset s)
  have c : codes.card = E.card.choose k * (n^2).choose (m-S.card-k) := by
    simp [codes,sq]
  exact (card_le_card sub).trans (card_image_le.trans c.le)

theorem holeRatio {N m u : ℕ} (M : 2*m ≤ N) (mu : u ≤ m) (k : ℕ) (ku : k ≤ u) :
    (N.choose (u-k):ℝ) ≤ (2*(m:ℝ)/N)^k * (N.choose u:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j := u-(k+1)
    have jm : j+1 ≤ m := by unfold j; omega
    have jn : j ≤ N := by omega
    have step : N.choose j * N ≤ (2*m) * N.choose (j+1) := calc
      _ ≤ N.choose j * (2*(N-j)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (N.choose j * (N-j)) := by ring
      _ = 2*(j+1)*N.choose (j+1) := by rw [← Nat.choose_succ_right_eq]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have lt : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have a : (N.choose j:ℝ) ≤ 2*(m:ℝ)/N * (N.choose (j+1):ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ lt).mpr
      exact_mod_cast step
    rw [show j+1 = u-k by unfold j; omega] at a
    rw [pow_succ',mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))

theorem holeCost {E k N m u : ℕ} {δ : ℝ}
    (M : 2*m ≤ N) (mu : u ≤ m) (ku : k ≤ u) (ke : k ≤ E)
    (kp : 0 < k) (mass : (E:ℝ)*m ≤ 2*δ*k*N) :
    ((E.choose k * N.choose (u-k) : ℕ):ℝ) ≤ (4*Real.exp 1*δ)^k * (N.choose u:ℝ) := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk : (0:ℝ) < k := by exact_mod_cast kp
  have cost : Real.exp 1 / k * E * (2*(m:ℝ)/N) ≤ 4*Real.exp 1*δ := by
    calc
      _ = 2*Real.exp 1 * ((E:ℝ)*m) / ((k:ℝ)*N) := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity : 0 < (k:ℝ)*N)]
        exact (mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ 2*Real.exp 1)).trans
          (by apply le_of_eq; ring)
  have ec : (E.choose k:ℝ) ≤ (Real.exp 1/k * E)^k :=
    (single_le_sum (f:=fun i => (E.choose i : ℝ)) (by intros; positivity)
      (mem_range.mpr (Nat.lt_succ_self k))).trans (Real.sum_choose_le_exp_pow ke)
  rw [Nat.cast_mul]
  refine (mul_le_mul ec (holeRatio M mu k ku) (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cost k) (by positivity)

-- Keep the original A and B, avoiding any divisibility assumption
-- on α*n. Here a is their product of sizes and N is n².
theorem holeMargin {α ε a N m s c : ℝ}
    (hm : 0 ≤ m) (hN : 0 < N) (ha : 0 < a) (large : α^2*N ≤ a)
    (e1 : ε ≤ 1/4) (e2 : ε ≤ α^2/4) (sm : s ≤ ε*m)
    (reg : |c/a - m/N| ≤ ε*(m/N)) :
    a*m/(2*N) ≤ c - s := by
  have c1 : (3/4:ℝ)*(m/N) ≤ c/a := by
    linarith only [(abs_le.mp reg).1,mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ m/N)]
  have c2 := (le_div_iff₀ ha).mp c1
  have s1 := sm.trans (mul_le_mul_of_nonneg_right e2 hm)
  have s2 := (mul_le_mul_of_nonneg_right ((le_div_iff₀ hN).mpr large) hm)
  rw [div_mul_eq_mul_div] at s2
  have s3 : 4*s ≤ a*(m/N) := by
    rw [← mul_div_assoc]
    linarith only [s1,s2]
  rw [show a*m/(2*N) = a*(m/N)/2 by ring]
  linarith only [c2,s3]

theorem holeRates {α β a : ℝ} {N m E k : ℕ} (hp : 0 < α) (hb : 0 < β) (small : β < 1)
    (hN : (0:ℝ) < N) (ha : 0 < a) (large : α^2*(N:ℝ) ≤ a)
    (hole : (E:ℝ)/a < holeDelta β α) (cost : a*m/(2*(N:ℝ)) ≤ k) (ke : k ≤ E) :
    2*m ≤ N ∧ (E:ℝ)*m ≤ 2*holeDelta β α*k*N ∧ (4*Real.exp 1*holeDelta β α)^k ≤ β^m := by
  have pos : 0 < holeDelta β α := by unfold holeDelta; positivity
  have bound : holeDelta β α ≤ 1/4 := by
    have q := Real.rpow_le_one (by positivity : 0 ≤ β/2) (by linarith : β/2 ≤ 1)
      (by positivity : 0 ≤ 2/α^2)
    have s := Real.add_one_le_exp 1
    unfold holeDelta
    have e : 1/(4*Real.exp 1) ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity : 0 < 4*Real.exp 1)]
      linarith only [s]
    simpa using mul_le_mul e q (by positivity) (by norm_num)
  have ec := (div_lt_iff₀ ha).mp hole
  have ck := (div_le_iff₀ (by positivity : 0 < 2*(N:ℝ))).mp cost
  have km : (k:ℝ) ≤ E := by exact_mod_cast ke
  refine ⟨?_,?_,?_⟩
  · have le : a*m ≤ (a/4)*(2*N) := ck.trans (mul_le_mul_of_nonneg_right
      (km.trans (ec.le.trans ((mul_le_mul_of_nonneg_right bound ha.le).trans (by linarith))))
      (by positivity))
    have : 2*(m:ℝ) ≤ N := le_of_mul_le_mul_left (by linarith only [le] : a*(2*m) ≤ a*N) ha
    exact_mod_cast this
  · calc
      _ ≤ holeDelta β α * a * m := mul_le_mul_of_nonneg_right ec.le (by positivity)
      _ = holeDelta β α * (a*m) := mul_assoc _ _ _
      _ ≤ holeDelta β α * (k*(2*N)) := mul_le_mul_of_nonneg_left ck pos.le
      _ = _ := by ring
  have base : 4*Real.exp 1*holeDelta β α = (β/2)^(2/α^2:ℝ) := by
    unfold holeDelta
    rw [← mul_assoc,mul_one_div,div_self (by positivity),one_mul]
  have line : (m:ℝ) ≤ 2/α^2*k := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < α^2)]
    have z := (mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ (m:ℝ))).trans ck
    apply le_of_mul_le_mul_right _ hN
    linarith only [z]
  rw [base,← Real.rpow_mul_natCast (by positivity : 0 ≤ β/2)]
  refine (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith : β/2 ≤ 1) line).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem holeMark {n m : ℕ} {T S G : HoleEdges n} {α ε : ℝ} {A B : Finset (Fin n)}
    (g : G ∈ holeFamily T S m ε) (hN : (0:ℝ) < (n^2:ℕ))
    (ha : (0:ℝ) < (A.card*B.card:ℕ))
    (large : α^2*((n^2:ℕ):ℝ) ≤ (A.card*B.card:ℕ))
    (e1 : ε ≤ 1/4) (e2 : ε ≤ α^2/4) (sm : (S.card:ℝ) ≤ ε*m)
    (la : ε*n ≤ (A.card:ℝ)) (lb : ε*n ≤ (B.card:ℝ)) :
    ((A.card*B.card:ℕ):ℝ)*m / (2*((n^2:ℕ):ℝ)) ≤
      (((G \ S) ∩ (T ∩ (A ×ˢ B))).card:ℝ) := by
  obtain ⟨g1,_,reg⟩ := mem_filter.mp g
  have sub := (mem_powersetCard.mp g1).1
  have s : (G ∩ (A ×ˢ B)) \ S ⊆ (G \ S) ∩ (T ∩ (A ×ˢ B)) := by
    intro x hx
    obtain ⟨h,y⟩ := mem_sdiff.mp hx
    obtain ⟨u,v⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨u,y⟩,mem_inter.mpr ⟨sub u,v⟩⟩
  have lower := holeMargin (c:=((G ∩ (A ×ˢ B)).card:ℝ)) (by positivity)
    hN ha large e1 e2 sm (reg A B la lb)
  refine lower.trans (sub_le_iff_le_add.mpr ?_)
  have bound := card_le_card s
  have nsub := le_card_sdiff S (G ∩ (A ×ˢ B))
  exact_mod_cast (show (G ∩ (A ×ˢ B)).card ≤ ((G \ S) ∩ (T ∩ (A ×ˢ B))).card + S.card by omega)

theorem prove_claim_1 : claim_1 := by
  intro α₀ β h₀ hb
  let ε := min (α₀^2/4) (1/4)
  have ep : 0 < ε := by unfold ε; positivity
  refine ⟨ε,ep,?_⟩
  intro n T A B α lo hi la lb hole S _ m ms mn
  let F := holeFamily T S m ε
  have e1 : ε ≤ 1/4 := min_le_right _ _
  have e2 : ε ≤ α^2/4 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀.le lo 2) (by norm_num))
  have hp := h₀.trans_le lo
  have ea : ε ≤ α := by nlinarith only [e2,hp,hi,mul_le_mul_of_nonneg_left hi hp.le]
  have sm : (S.card:ℝ) ≤ ε*m := by rw [mul_comm]; exact (div_le_iff₀ ep).mp ms
  have all : F.card ≤ (n^2).choose (m-S.card) := by
    simpa using (holeEncode (T:=T) (S:=S) (E:=T) (k:=0) (m:=m) (ε:=ε) (by simp))
  have easy (u : 1 ≤ β^m) : (F.card:ℝ) ≤ β^m * ((n^2).choose (m-S.card):ℝ) :=
    (Nat.cast_le.mpr all).trans (le_mul_of_one_le_left (by positivity) u)
  by_cases largeβ : 1 ≤ β
  · exact easy (one_le_pow₀ largeβ)
  have small := lt_of_not_ge largeβ
  by_cases zero : m = 0
  · exact easy (by simp [zero])
  by_cases empty : F = ∅
  · change (F.card:ℝ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    positivity
  let N := n^2
  let a := ((A.card*B.card:ℕ):ℝ)
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < n^2 by omega)
  have large : α^2*(N:ℝ) ≤ a := by
    have := mul_le_mul la lb (by positivity) (by positivity)
    unfold N a
    push_cast
    linarith only [this]
  have ha : 0 < a := lt_of_lt_of_le (by positivity) large
  let E := T ∩ (A ×ˢ B)
  let k := ⌈a*m/(2*(N:ℝ))⌉₊
  have kp : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have mark : ∀ G ∈ F, k ≤ ((G \ S) ∩ E).card :=
    fun _ g => Nat.ceil_le.mpr (holeMark g hN ha large e1 e2 sm
      ((mul_le_mul_of_nonneg_right ea (Nat.cast_nonneg n)).trans la)
      ((mul_le_mul_of_nonneg_right ea (Nat.cast_nonneg n)).trans lb))
  obtain ⟨G,g⟩ := nonempty_iff_ne_empty.mpr empty
  have ke := (mark G g).trans (card_le_card inter_subset_right)
  have ku := (mark G g).trans (card_le_card inter_subset_left)
  obtain ⟨good,sg,_⟩ := mem_filter.mp g
  rw [card_sdiff_of_subset sg,(mem_powersetCard.mp good).2] at ku
  obtain ⟨M,mass,power⟩ := holeRates hp hb small hN ha large hole
    (Nat.le_ceil (a*m/(2*(N:ℝ)))) ke
  have cost := holeCost M (Nat.sub_le m S.card) ku ke kp mass
  exact (Nat.cast_le.mpr (holeEncode mark)).trans (cost.trans
    (mul_le_mul_of_nonneg_right power (by positivity)))

end Audit.A11129
