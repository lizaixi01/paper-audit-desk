import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9828

open Finset Filter
open scoped Classical Topology

noncomputable def pairs (V : Type) [Fintype V] [LinearOrder V] : Finset (V × V) :=
  univ.filter fun e => e.1 < e.2

def linked {V : Type} (g : Finset (V × V)) (x y : V) : Prop :=
  (x, y) ∈ g ∨ (y, x) ∈ g

def pathOn {V : Type} (R : V → V → Prop) (n : ℕ) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain R ∧ l.length = n

def arrows {V : Type} (g : Finset (V × V)) (n : ℕ) : Prop :=
  ∀ blue ⊆ g, pathOn (linked blue) n ∨ pathOn (linked (g \ blue)) n

def possible (n m : ℕ) : Prop :=
  ∃ (N : ℕ) (g : Finset (Fin N × Fin N)), g ⊆ pairs (Fin N) ∧ g.card = m ∧ arrows g n

def leastEdges (n m : ℕ) : Prop := IsLeast {k | possible n k} m

def apart {V : Type} (R : V → V → Prop) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ R a b

def gap {V : Type} (R : V → V → Prop) (k : ℕ) : Prop :=
  ∃ A B : Finset V, A.card = k ∧ B.card = k ∧ apart R A B

variable {V : Type} [Fintype V]
theorem dfs (R : V → V → Prop) (n : ℕ) (no : ¬ pathOn R n) (d : ℕ) :
    ∀ (A B : Finset V) (l : List V),
    A.card = B.card + d →
    A.card + B.card + l.length = Fintype.card V →
    l.Nodup → l.IsChain R → l.length ≤ n →
    (∀ x ∈ l, x ∉ A ∧ x ∉ B) → apart R A B →
    ∃ U W : Finset V, U.card = W.card ∧ Fintype.card V + 1 ≤ 2*U.card + n ∧ apart R U W := by
  induction d with
  | zero =>
    intro A B l h htot hl hc hn _ hsep
    have hne : l.length ≠ n := fun e => no ⟨l, hl, hc, e⟩
    exact ⟨A, B, by omega, by omega, hsep⟩
  | succ d ih =>
    intro A B l h htot hl hc hn hfree hsep
    have hlt : l.length < n := lt_of_le_of_ne hn (fun e => no ⟨l, hl, hc, e⟩)
    by_cases step : ∃ x ∈ A, (x :: l).IsChain R
    · obtain ⟨x, hx, hchain⟩ := step
      have hxB := disjoint_left.mp hsep.1 hx
      have hxL : x ∉ l := fun xl => (hfree x xl).1 hx
      have hs := card_erase_add_one hx
      refine ih (A.erase x) B (x :: l) (by omega) (by simp only [List.length_cons]; omega)
        (List.nodup_cons.mpr ⟨hxL, hl⟩) hchain (by simpa using hlt) ?_ ?_
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨notMem_erase _ _, hxB⟩
        · exact ⟨fun e => (hfree y hy).1 (mem_of_mem_erase e), (hfree y hy).2⟩
      · exact ⟨hsep.1.mono_left (erase_subset _ _),
          fun y hy z hz => hsep.2 y (mem_of_mem_erase hy) z hz⟩
    · cases l with
      | nil =>
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
        exact (step ⟨x, hx, by simp⟩).elim
      | cons x l =>
        have hA := (hfree x (by simp)).1
        have hB := (hfree x (by simp)).2
        have hs := card_insert_of_notMem hB
        simp only [List.length_cons] at htot hlt
        refine ih A (insert x B) l (by omega) (by omega) hl.of_cons hc.tail (by omega) ?_ ?_
        · intro y hy
          have hy' := hfree y (by simp [hy])
          exact ⟨hy'.1, fun u => (mem_insert.mp u).elim
            (fun e => (List.nodup_cons.mp hl).1 (e ▸ hy)) hy'.2⟩
        · refine ⟨disjoint_insert_right.mpr ⟨hA, hsep.1⟩, ?_⟩
          intro y hy z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact fun edge => step ⟨y, hy, List.isChain_cons_cons.mpr ⟨edge, hc⟩⟩
          · exact hsep.2 y hy z hz

theorem balanced {R : V → V → Prop} {n : ℕ} (no : ¬ pathOn R n) :
    ∃ U W : Finset V, U.card = W.card ∧ Fintype.card V + 1 ≤ 2*U.card + n ∧ apart R U W :=
  dfs R n no (Fintype.card V) univ ∅ [] (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp [apart])

omit [Fintype V] in
theorem shrink {R : V → V → Prop} {A B : Finset V} {k : ℕ} (h : apart R A B)
    (hA : k ≤ A.card) (hB : k ≤ B.card) : gap R k := by
  obtain ⟨X, hx⟩ := powersetCard_nonempty.mpr hA
  obtain ⟨hX, x⟩ := mem_powersetCard.mp hx
  obtain ⟨Y, hy⟩ := powersetCard_nonempty.mpr hB
  obtain ⟨hY, y⟩ := mem_powersetCard.mp hy
  exact ⟨X, Y, x, y, h.1.mono hX hY, fun a ha b hb => h.2 a (hX ha) b (hY hb)⟩

theorem row_sum [DecidableEq V] (S A B : Finset V) (ab : Disjoint A B) :
    S.card + A.card + B.card ≤ Fintype.card V + (S ∩ A).card + (S ∩ B).card := by
  have hc := card_union_add_card_inter S (A ∪ B)
  have hu := card_le_univ (S ∪ (A ∪ B))
  rw [inter_union_distrib_left, card_union_of_disjoint
    (ab.mono (show S ∩ A ⊆ A from inter_subset_right) (show S ∩ B ⊆ B from inter_subset_right)),
    card_union_of_disjoint ab] at hc
  omega

theorem cross {x y z t k : ℕ}
    (a : 2*k ≤ x+y+1) (b : 2*k ≤ z+t+1) (c : 2*k ≤ x+z+1) (d : 2*k ≤ y+t+1) :
    k ≤ x ∧ k ≤ t ∨ k ≤ y ∧ k ≤ z := by omega

omit [Fintype V] in
theorem linked_swap {g : Finset (V × V)} {x y : V} (h : linked g x y) : linked g y x :=
  h.symm

omit [Fintype V] in
theorem mixed_gap {g blue : Finset (V × V)} {U W A B : Finset V} {k : ℕ}
    (b : apart (linked blue) U W) (r : apart (linked (g \ blue)) A B)
    (h₁ : k ≤ (U ∩ A).card) (h₂ : k ≤ (W ∩ B).card) : gap (linked g) k := by
  refine shrink ⟨b.1.mono (show U ∩ A ⊆ U from inter_subset_left) (show W ∩ B ⊆ W from inter_subset_left), ?_⟩ h₁ h₂
  intro x hx y hy edge
  obtain ⟨xu, xa⟩ := mem_inter.mp hx
  obtain ⟨yw, yb⟩ := mem_inter.mp hy
  have hb := b.2 x xu y yw
  apply r.2 x xa y yb
  exact edge.imp (fun e => mem_sdiff.mpr ⟨e, fun h => hb (Or.inl h)⟩)
    (fun e => mem_sdiff.mpr ⟨e, fun h => hb (Or.inr h)⟩)

theorem arrow_of_expansion {g : Finset (V × V)} {n k : ℕ}
    (size : 4*k+3*n ≤ Fintype.card V+5) (hit : ¬ gap (linked g) k) : arrows g n := by
  intro blue _
  by_contra! h
  obtain ⟨U, W, eq, ineq, b⟩ := balanced h.1
  obtain ⟨A, B, eq', ineq', r⟩ := balanced h.2
  have s₁ := row_sum U A B r.1
  have s₂ := row_sum W A B r.1
  have s₃ := row_sum A U W b.1
  have s₄ := row_sum B U W b.1
  rw [inter_comm A, inter_comm A] at s₃
  rw [inter_comm B, inter_comm B] at s₄
  apply hit
  rcases cross (x := (U ∩ A).card) (y := (U ∩ B).card)
      (z := (W ∩ A).card) (t := (W ∩ B).card) (k := k)
      (by omega) (by omega) (by omega) (by omega) with h | h
  · exact mixed_gap b r h.1 h.2
  · exact mixed_gap b ⟨r.1.symm, fun x hx y hy a => r.2 y hy x hx (linked_swap a)⟩ h.1 h.2

theorem twice_pairs (W : Type) [Fintype W] [LinearOrder W] :
    2 * (pairs W).card + Fintype.card W = Fintype.card W * Fintype.card W := by
  let U : Finset W := univ
  let lt : W × W → Prop := fun e => e.1 < e.2
  have h := card_filter_add_card_filter_not (s := U.offDiag) lt
  have p : U.offDiag.filter lt = pairs W := by
    ext e
    simp only [mem_filter, mem_offDiag, U, pairs, lt, mem_univ, true_and]
    exact and_iff_right_of_imp (fun h => h.ne)
  have pp : U.offDiag.filter (fun e => ¬ lt e) = (pairs W).image Prod.swap := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_offDiag, U, lt, mem_univ, true_and, mem_image, pairs]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨(y,x), lt_of_le_of_ne (le_of_not_gt h') (Ne.symm h), rfl⟩
    · rintro ⟨⟨a,b⟩, h, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (b,a) = (x,y) from e)
      exact ⟨h.ne.symm, not_lt_of_gt h⟩
  rw [p, pp, card_image_of_injective _ Prod.swap_injective, offDiag_card, show U = univ from rfl,
    card_univ] at h
  have hle : Fintype.card W ≤ Fintype.card W * Fintype.card W := by
    simpa [sq] using Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card W)
  omega

noncomputable def orderedPair [LinearOrder V] (e : V × V) : V × V :=
  if e.1 < e.2 then e else e.swap

noncomputable def bridges [LinearOrder V] (A B : Finset V) :=
  (A ×ˢ B).image orderedPair

omit [Fintype V] in
theorem count_bridges [LinearOrder V] {A B : Finset V} (h : Disjoint A B) :
    (bridges A B).card = A.card * B.card := by
  rw [bridges, ← card_product, card_image_iff]
  rintro ⟨x,y⟩ xy ⟨a,b⟩ ab eq
  obtain ⟨hx, hy⟩ := mem_product.mp xy
  obtain ⟨ha, hb⟩ := mem_product.mp ab
  simp only [orderedPair, Prod.swap_prod_mk] at eq
  split at eq <;> split at eq
  · exact eq
  · exact (disjoint_iff_ne.mp h x hx b hb (Prod.mk.inj eq).1).elim
  · exact (disjoint_iff_ne.mp h x hx b hb (Prod.mk.inj eq).2).elim
  · exact Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1

theorem bridges_sub [LinearOrder V] {A B : Finset V} (h : Disjoint A B) :
    bridges A B ⊆ pairs V := by
  intro e he
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp he
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  have hne : x ≠ y := disjoint_iff_ne.mp h x hx y hy
  simp only [orderedPair, pairs, mem_filter, mem_univ, true_and]
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) hne.symm

omit [Fintype V] in
theorem avoid_bridges [LinearOrder V] {A B : Finset V} {g : Finset (V × V)}
    (h : apart (linked g) A B) : Disjoint g (bridges A B) := by
  rw [disjoint_left]
  rintro e he he'
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp he'
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  apply h.2 x hx y hy
  unfold orderedPair at he
  split at he
  · exact Or.inl he
  · exact Or.inr he

variable {D : Type}

noncomputable def mean (s : Finset D) (p : ℝ) (F : Finset D → ℝ) : ℝ :=
  ∑ a ∈ s.powerset, p^a.card * (1-p)^(s.card - a.card) * F a

noncomputable def chance (s : Finset D) (p : ℝ) (P : Finset D → Prop) : ℝ :=
  mean s p (fun g => if P g then 1 else 0)

theorem mean_eq {s : Finset D} {p : ℝ} {F G : Finset D → ℝ}
    (h : ∀ a ⊆ s, F a = G a) : mean s p F = mean s p G :=
  sum_congr rfl (fun a ha => by rw [h a (mem_powerset.mp ha)])

theorem mean_le {s : Finset D} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {F G : Finset D → ℝ}
    (h : ∀ a ⊆ s, F a ≤ G a) : mean s p F ≤ mean s p G := by
  apply sum_le_sum
  intro a ha
  exact mul_le_mul_of_nonneg_left (h a (mem_powerset.mp ha))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))

theorem mean_add (s : Finset D) (p : ℝ) (F G : Finset D → ℝ) :
    mean s p (fun g => F g + G g) = mean s p F + mean s p G := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (s : Finset D) (p : ℝ) (F G : Finset D → ℝ) :
    mean s p (fun g => F g - G g) = mean s p F - mean s p G := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_scale (s : Finset D) (p c : ℝ) (F : Finset D → ℝ) :
    mean s p (fun g => c * F g) = c * mean s p F := by
  simp only [mean, mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem mean_sum {I : Type} (s : Finset D) (p : ℝ) (I₀ : Finset I)
    (F : I → Finset D → ℝ) : mean s p (fun g => ∑ i ∈ I₀, F i g) =
    ∑ i ∈ I₀, mean s p (F i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

theorem binomialSum (s : Finset D) (x y : ℝ) :
    ∑ a ∈ s.powerset, x^a.card * y^(s.card - a.card) = (x+y)^s.card := by
  have h := prod_add (fun _ : D => x) (fun _ => y) s
  simp only [prod_const] at h
  rw [h]
  exact sum_congr rfl fun a ha => by rw [card_sdiff_of_subset (mem_powerset.mp ha)]

theorem mean_const (s : Finset D) (p b : ℝ) : mean s p (fun _ => b) = b := by
  unfold mean
  rw [← sum_mul, binomialSum, show p+(1-p) = 1 by ring, one_pow, one_mul]

theorem mean_insert {s : Finset D} {x : D} (hx : x ∉ s) (p : ℝ) (F : Finset D → ℝ) :
    mean (insert x s) p F = (1-p)*mean s p F + p*mean s p (fun a => F (insert x a)) := by
  unfold mean
  rw [sum_powerset_insert hx, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro a ha
    have h := card_le_card (mem_powerset.mp ha)
    rw [card_insert_of_notMem hx, show s.card+1-a.card=s.card-a.card+1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro a ha
    have h : x ∉ a := fun z => hx (mem_powerset.mp ha z)
    rw [card_insert_of_notMem hx, card_insert_of_notMem h, Nat.add_sub_add_right, pow_succ]
    ring

theorem moments (s : Finset D) (p : ℝ) :
    mean s p (fun a => (a.card : ℝ)) = s.card*p ∧
    mean s p (fun a => (a.card : ℝ)^2) = (s.card*p)^2 + s.card*p*(1-p) := by
  induction s using Finset.induction_on with
  | empty => simp [mean]
  | @insert x s hx ih =>
    have plus : mean s p (fun a => ((insert x a).card : ℝ)) =
        mean s p (fun a => (a.card : ℝ) + 1) := by
      apply mean_eq
      intro a ha
      rw [card_insert_of_notMem (show x ∉ a from fun h => hx (ha h))]
      push_cast
      rfl
    have sq : mean s p (fun a => ((insert x a).card : ℝ)^2) =
        mean s p (fun a => (a.card : ℝ)^2 + 2*a.card + 1) := by
      apply mean_eq
      intro a ha
      rw [card_insert_of_notMem (show x ∉ a from fun h => hx (ha h))]
      push_cast
      ring
    constructor
    · rw [mean_insert hx, plus, mean_add, mean_const, ih.1, card_insert_of_notMem hx]
      push_cast
      ring
    · rw [mean_insert hx, sq, mean_add, mean_add, mean_scale, mean_const, ih.1, ih.2,
          card_insert_of_notMem hx]
      push_cast
      ring

theorem variance (s : Finset D) (p : ℝ) :
    mean s p (fun a => ((a.card : ℝ) - s.card*p)^2) = s.card*p*(1-p) := by
  have h : mean s p (fun a => ((a.card : ℝ) - s.card*p)^2) =
      mean s p (fun a => (a.card : ℝ)^2 - 2*(s.card*p)*a.card + (s.card*p)^2) := by
    apply mean_eq
    intros
    ring
  rw [h, mean_add, mean_sub, mean_scale, mean_const, (moments s p).1, (moments s p).2]
  ring

theorem avoid_exact {s b : Finset D} (p : ℝ) (hb : b ⊆ s) :
    chance s p (fun g => Disjoint g b) = (1-p)^b.card := by
  have hr : s.powerset.filter (fun g => Disjoint g b) = (s \ b).powerset := by
    ext g
    simp only [mem_filter, mem_powerset, subset_sdiff]
  unfold chance mean
  simp only [mul_ite, mul_one, mul_zero]
  have hc₁ : (p + (1-p))^(s \ b).card = 1 := by rw [show p + (1-p) = 1 by ring, one_pow]
  rw [← sum_filter, hr, ← mul_one ((1-p)^b.card)]
  conv_rhs => rhs; rw [← hc₁, ← binomialSum]
  rw [mul_sum]
  apply sum_congr rfl
  intro g hg
  have hin := card_le_card (mem_powerset.mp hg)
  have hc := card_sdiff_add_card_eq_card hb
  rw [show s.card-g.card=b.card+((s \ b).card-g.card) by omega, pow_add]
  ring

theorem chance_compl (s : Finset D) (p : ℝ) (P : Finset D → Prop) :
    chance s p (fun a => ¬ P a) = 1 - chance s p P := by
  unfold chance
  conv_rhs => lhs; rw [← mean_const s p 1]
  rw [← mean_sub]
  apply mean_eq
  intro g _
  by_cases h : P g <;> simp [h]

theorem chance_le {s : Finset D} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {P Q : Finset D → Prop} (h : ∀ g ⊆ s, P g → Q g) : chance s p P ≤ chance s p Q := by
  apply mean_le hp hp'
  intro g hg
  by_cases a : P g
  · simp [a, h g hg a]
  · simp [a]
    split <;> norm_num

theorem chance_nonneg (s : Finset D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : Finset D → Prop) : 0 ≤ chance s p P := by
  rw [← mean_const s p 0]
  apply mean_le hp hp'
  intros
  split <;> norm_num

theorem chance_union (s : Finset D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P Q : Finset D → Prop) :
    chance s p (fun a => P a ∨ Q a) ≤ chance s p P + chance s p Q := by
  unfold chance
  rw [← mean_add]
  apply mean_le hp hp'
  intro a _
  by_cases h : P a <;> by_cases h' : Q a <;> norm_num [h,h']

theorem chance_markov (s : Finset D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : Finset D → Prop) (F : Finset D → ℝ) (b : ℝ)
    (nonneg : ∀ g ⊆ s, 0 ≤ F g) (hit : ∀ g ⊆ s, P g → b ≤ F g) :
    b * chance s p P ≤ mean s p F := by
  unfold chance
  rw [← mean_scale]
  apply mean_le hp hp'
  intro g hg
  by_cases h : P g
  · simpa [h] using hit g hg h
  · simpa [h] using nonneg g hg

theorem chance_chebyshev (s : Finset D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    chance s p (fun a => t ≤ |(a.card : ℝ) - s.card*p|) ≤ s.card*p*(1-p)/t^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht), mul_comm, ← variance]
  apply chance_markov _ hp hp'
  · exact fun _ _ => sq_nonneg _
  · intro g _ hg
    exact le_trans (pow_le_pow_left₀ ht.le hg 2) (sq_abs _).le

noncomputable def countMiss [LinearOrder V] (k : ℕ) (g : Finset (V × V)) : ℝ :=
  ∑ A ∈ (univ : Finset V).powersetCard k,
    ∑ B ∈ (univ \ A).powersetCard k, if Disjoint g (bridges A B) then (1 : ℝ) else 0

theorem missed_pairs [LinearOrder V] (k : ℕ) (p : ℝ) :
    mean (pairs V) p (countMiss k) =
      ((Fintype.card V).choose k : ℝ) * ((Fintype.card V-k).choose k : ℝ) *
        (1-p)^(k*k) := by
  unfold countMiss
  rw [mean_sum, mul_assoc, ← card_univ (α := V), ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro A ha
  have hA := (mem_powersetCard.mp ha).2
  rw [mean_sum, ← show (univ \ A).card = (univ : Finset V).card-k by
      rw [card_sdiff_of_subset (subset_univ A), hA],
    ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro B hb
  obtain ⟨hb', hB⟩ := mem_powersetCard.mp hb
  have h := (subset_sdiff.mp hb').2.symm
  refine Eq.trans ?_ ((avoid_exact p (bridges_sub h)).trans (by rw [count_bridges h, hA, hB]))
  apply mean_eq
  intro g _
  by_cases hg : Disjoint g (bridges A B) <;> simp [hg]

theorem countPos [LinearOrder V] (k : ℕ) (g : Finset (V × V)) : 0 ≤ countMiss k g := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem gapPositive [LinearOrder V] {k : ℕ} {g : Finset (V × V)} (h : gap (linked g) k) :
    1 ≤ countMiss k g := by
  obtain ⟨A,B,ha,hb,h⟩ := h
  have hA : A ∈ (univ : Finset V).powersetCard k :=
    mem_powersetCard.mpr ⟨subset_univ _,ha⟩
  have hB : B ∈ (univ \ A).powersetCard k :=
    mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ _,h.1.symm⟩,hb⟩
  unfold countMiss
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num) hA)
  refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> norm_num) hB)
  simp [avoid_bridges h]

theorem chooseTerm (N k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (N.choose k : ℝ) * (x^k * y^(N-k)) ≤ (x+y)^N := by
  let s := (univ : Finset (Fin N))
  have hs : s.card = N := by simp [s]
  have sub : s.powersetCard k ⊆ s.powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  calc
    _ = ∑ a ∈ s.powersetCard k, x^a.card * y^(s.card-a.card) := by
      rw [sum_powersetCard k s (fun i => x^i * y^(s.card-i)), hs, nsmul_eq_mul]
    _ ≤ ∑ a ∈ s.powerset, x^a.card * y^(s.card-a.card) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = _ := by rw [binomialSum, hs]

theorem chooseTwo (N k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (N.choose k : ℝ) * ((N-k).choose k : ℝ) * x^(2*k) ≤ (1+2*x)^N := by
  have h := chooseTerm (N-k) k hx (by norm_num : (0 : ℝ) ≤ 1)
  rw [one_pow,mul_one] at h
  calc
    _ = ((N.choose k : ℝ) * x^k) * (((N-k).choose k : ℝ) * x^k) := by
      rw [two_mul, pow_add]; ring
    _ ≤ (N.choose k : ℝ) * x^k * (x+1)^(N-k) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, show 1+2*x = x+(x+1) by ring]
      exact chooseTerm N k hx (by positivity)

theorem noHitBound (N k : ℕ) {p x a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 < x) (ha : 1+2*x ≤ Real.exp a) (hb : x⁻¹ ≤ Real.exp b) :
    chance (pairs (Fin N)) p (fun g => gap (linked g) k) ≤
      Real.exp ((N:ℝ)*a + (2*k : ℕ)*b - p*k^2) := by
  have h₁ : (N.choose k : ℝ) * ((N-k).choose k : ℝ) ≤ (1+2*x)^N * (x⁻¹)^(2*k) := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact chooseTwo N k hx.le
  have h₂ : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc
    _ ≤ mean (pairs (Fin N)) p (countMiss k) := by
      simpa only [one_mul] using chance_markov (pairs (Fin N)) hp hp'
        (fun g => gap (linked g) k) (countMiss k) 1
        (fun g _ => countPos _ g) (fun _ _ hg => gapPositive hg)
    _ = (N.choose k : ℝ) * ((N-k).choose k : ℝ) * (1-p)^(k*k) := by
      rw [missed_pairs,Fintype.card_fin]
    _ ≤ (Real.exp a ^ N * Real.exp b ^ (2*k)) * Real.exp (-p) ^ (k*k) := by
      refine mul_le_mul (h₁.trans ?_) (pow_le_pow_left₀ (by linarith) h₂ _)
        (pow_nonneg (by linarith) _) (by positivity)
      exact mul_le_mul_of_nonneg (pow_le_pow_left₀ (by positivity) ha _)
        (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

noncomputable def ratioX : ℝ := 143/686

theorem certA : 1+2*ratioX < Real.exp (0.3485) := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.3485) 6)
  norm_num [ratioX, sum_range_succ, Nat.factorial]

theorem certB : ratioX⁻¹ < Real.exp (1.56806) := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.56806) 10)
  norm_num [ratioX, sum_range_succ, Nat.factorial]

noncomputable def edgeMean (n : ℕ) : ℝ := n * (7.29:ℝ)^2 * 5.14 / 2

def rounding (N k : ℕ → ℕ) : Prop :=
  ∀ n, |(N n:ℝ) - 7.29*n| ≤ 1 ∧ |(k n:ℝ) - (7.29-3)*n/4| ≤ 1

noncomputable def graphProb (N : ℕ) (p : ℝ) (P : Finset (Fin N × Fin N) → Prop) :=
  chance (pairs (Fin N)) p P

def favourable {N : ℕ} (n k : ℕ) (ε : ℝ) (g : Finset (Fin N × Fin N)) : Prop :=
  |(g.card:ℝ) - edgeMean n| < ε * edgeMean n ∧ g.card < 137*n ∧ ¬ gap (linked g) k

def roundedJoint : Prop :=
  ∀ N k : ℕ → ℕ, rounding N k → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => graphProb (N n) (5.14/n) (favourable n (k n) ε)) atTop (𝓝 1)

theorem mean_offset (n N : ℕ) (hn : 1 ≤ (n:ℝ)) (hN : |(N:ℝ) - 7.29*n| ≤ 1) :
    |((pairs (Fin N)).card : ℝ) * (5.14/n) - edgeMean n| ≤ 60 := by
  have hc := twice_pairs (Fin N)
  rw [Fintype.card_fin] at hc
  have he : 2*((pairs (Fin N)).card : ℝ) + N = (N:ℝ) * N := by exact_mod_cast hc
  obtain ⟨l,r⟩ := abs_le.mp hN
  rw [abs_le]
  have hn' : 0 < (n:ℝ) := by linarith
  have h₁ : (7.29*n-1:ℝ)^2 ≤ (N:ℝ)^2 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h₂ : (N:ℝ)^2 ≤ (7.29*n+1:ℝ)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  unfold edgeMean
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem exponent_bound (n N k : ℕ) (hn : 1 ≤ (n:ℝ))
    (hN : |(N:ℝ) - 7.29*n| ≤ 1) (hk : |(k:ℝ) - (7.29-3)*n/4| ≤ 1) :
    (N:ℝ)*0.3485 + (2*k : ℕ)*(1.56806:ℝ) - (5.14/n)*k^2 ≤ 16 - 0.008*n := by
  obtain ⟨l,r⟩ := abs_le.mp hN
  obtain ⟨l',r'⟩ := abs_le.mp hk
  have hn' : 0 < (n:ℝ) := by linarith
  have tan : 5.14*(2*1.0725*k-1.0725^2*n) ≤ (5.14/(n:ℝ))*k^2 := by
    field_simp
    nlinarith [sq_nonneg ((k : ℝ)-1.0725*n)]
  push_cast
  linarith

theorem chance_at_most_one (s : Finset D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : Finset D → Prop) : chance s p P ≤ 1 := by
  have h := chance_nonneg s hp hp' (fun a => ¬ P a)
  rw [chance_compl] at h
  linarith

theorem chance_one {N : ℕ → ℕ} {p : ℕ → ℝ}
    {good : ∀ n : ℕ, Finset (Fin (N n) × Fin (N n)) → Prop} {b : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ n in atTop,
      graphProb (N n) (p n) (fun g => ¬ good n g) ≤ b n) :
    Tendsto (fun n => graphProb (N n) (p n) (good n)) atTop (𝓝 1) := by
  have low : Tendsto (fun n => 1-b n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [h] with n hn
    unfold graphProb at *
    rw [chance_compl] at hn
    linarith
  · filter_upwards [hp] with n hn
    exact chance_at_most_one _ hn.1 hn.2 _

theorem event_mono {N : ℕ → ℕ} {p : ℕ → ℝ}
    {P Q : ∀ n : ℕ, Finset (Fin (N n) × Fin (N n)) → Prop}
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (h : Tendsto (fun n => graphProb (N n) (p n) (P n)) atTop (𝓝 1))
    (sub : ∀ᶠ n in atTop, ∀ g ⊆ pairs (Fin (N n)), P n g → Q n g) :
    Tendsto (fun n => graphProb (N n) (p n) (Q n)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [hp,sub] with n hn hs
    exact chance_le hn.1 hn.2 hs
  · filter_upwards [hp] with n hn
    exact chance_at_most_one _ hn.1 hn.2 _

theorem parameter_valid : ∀ᶠ n : ℕ in atTop, 0 ≤ (5.14:ℝ)/n ∧ (5.14:ℝ)/n ≤ 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 6)] with n hn
  exact ⟨by positivity, (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith)⟩

theorem complement_bound (N k n : ℕ) (ε δ : ℝ) (hd : 0 < δ) (he : δ ≤ ε)
    (hd' : δ ≤ 1/10) (hn : 60 ≤ (n:ℝ)) (ht : 60 ≤ δ*n)
    (hN : |(N:ℝ) - 7.29*n| ≤ 1) (hk : |(k:ℝ) - (7.29-3)*n/4| ≤ 1) :
    graphProb N (5.14/n) (fun g => ¬ favourable n k ε g) ≤
    138/(δ^2*n) + Real.exp (16 - 0.008*n) := by
  let s := pairs (Fin N)
  let p : ℝ := 5.14/n
  let M : ℝ := s.card*p
  have hn' : 0 < (n:ℝ) := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_iff₀ hn').mpr (by linarith)
  have hm : 0 ≤ M := mul_nonneg (by positivity) hp
  have hmn : |M - edgeMean n| ≤ 60 := mean_offset n N (by linarith) hN
  have hedge : edgeMean n = 136.580337*n := by unfold edgeMean; ring
  have hbad : ∀ g ⊆ s, ¬ favourable n k ε g →
      δ*n ≤ |(g.card:ℝ)-M| ∨ gap (linked g) k := by
    intro g _ h
    by_contra! fail
    apply h
    have dist := abs_sub_le (g.card:ℝ) M (edgeMean n)
    have hc : |(g.card:ℝ)-edgeMean n| < 2*δ*n := by linarith [fail.1]
    refine ⟨?_, ?_, fail.2⟩
    · rw [hedge] at *
      nlinarith [mul_le_mul_of_nonneg_right he hn'.le, mul_pos hd hn']
    · have hlow := (abs_lt.mp hc).2
      have : (g.card:ℝ) < 137*n := by
        nlinarith [mul_le_mul_of_nonneg_right hd' hn'.le]
      exact_mod_cast this
  apply (chance_le hp hp' hbad).trans
  apply (chance_union s hp hp' _ _).trans
  apply add_le_add
  · apply (chance_chebyshev s hp hp' (mul_pos hd hn')).trans
    change M*(1-p)/(δ*(n:ℝ))^2 ≤ _
    have htop : M*(1-p) ≤ 138*n := by
      nlinarith [(abs_le.mp hmn).2, mul_nonneg hm hp]
    apply (div_le_div_of_nonneg_right htop (sq_nonneg _)).trans
    exact le_of_eq (by field_simp)
  · exact (noHitBound N k hp hp' (show 0 < ratioX by norm_num [ratioX])
      certA.le certB.le).trans (Real.exp_le_exp.mpr (exponent_bound n N k (by linarith) hN hk))

theorem decay_exp (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.exp (a-b*n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => a-b*n) atTop atBot := by
    refine tendsto_atBot.2 (fun x => ?_)
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hb).eventually
        (eventually_ge_atTop (a-x))] with n hn
    linarith
  exact Real.tendsto_exp_atBot.comp h

theorem establish_roundedJoint : roundedJoint := by
  intro N k rounded ε he
  let δ := min ε (1/10)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ : Tendsto (fun n : ℕ => (138:ℝ)/(δ^2*n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hc.const_mul_atTop (sq_pos_of_pos hd))
  have h₂ := decay_exp 16 0.008 (by norm_num)
  have hsum := h₁.add h₂
  rw [zero_add] at hsum
  refine chance_one (N := N) (good := fun n => favourable n (k n) ε) parameter_valid hsum ?_
  filter_upwards [hc.eventually (eventually_ge_atTop 60),
    (hc.const_mul_atTop hd).eventually (eventually_ge_atTop 60)] with n hn ht
  exact complement_bound (N n) (k n) n ε δ hd (min_le_left _ _) (min_le_right _ _) hn ht
    (rounded n).1 (rounded n).2

noncomputable def cutSize (n : ℕ) := ⌈((7.29:ℝ)-3)*n/4⌉₊

theorem both_roundings {N : ℕ → ℕ} (hN : ∀ n, |(N n:ℝ)-7.29*n| ≤ 1) :
    rounding N cutSize ∧ ∀ n, 4*cutSize n + 3*n ≤ N n + 5 := by
  have hs (n : ℕ) := Nat.le_ceil (((7.29:ℝ)-3)*n/4)
  have ht (n : ℕ) := Nat.ceil_lt_add_one
    (show (0:ℝ) ≤ (7.29-3)*n/4 by
      have : (0:ℝ) ≤ 7.29-3 := by norm_num
      positivity)
  constructor
  · intro n
    exact ⟨hN n, abs_le.mpr (by unfold cutSize; constructor <;> linarith [hs n, ht n])⟩
  · intro n
    have h : 4*(cutSize n:ℝ) + 3*n ≤ (N n:ℝ) + 5 := by
      unfold cutSize
      linarith [ht n, (abs_le.mp (hN n)).1]
    exact_mod_cast h

theorem high_probability {N : ℕ → ℕ} (hN : ∀ n, |(N n:ℝ)-7.29*n| ≤ 1) :
    Tendsto (fun n : ℕ => graphProb (N n) (5.14/n)
      (fun g => arrows g n ∧ g.card < 137*n)) atTop (𝓝 1) := by
  obtain ⟨r,s⟩ := both_roundings hN
  have h := establish_roundedJoint N cutSize r 1 zero_lt_one
  refine event_mono (N := N) (P := fun n => favourable n (cutSize n) 1)
    parameter_valid h (.of_forall fun n g _ hg => ?_)
  exact ⟨arrow_of_expansion (by rw [Fintype.card_fin]; exact s n) hg.2.2, hg.2.1⟩

theorem witness_positive {s : Finset D} {p : ℝ} {P : Finset D → Prop}
    (h : 0 < chance s p P) : ∃ a ⊆ s, P a := by
  unfold chance mean at h
  obtain ⟨a,ha,ne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  refine ⟨a, mem_powerset.mp ha, ?_⟩
  by_contra hn
  simp [hn] at ne

theorem minimum_bound {n N : ℕ} {g : Finset (Fin N × Fin N)}
    (hg : g ⊆ pairs (Fin N)) (ha : arrows g n) : ∃ m, leastEdges n m ∧ m ≤ g.card := by
  have hp : possible n g.card := ⟨N,g,hg,rfl,ha⟩
  have hall : ∃ j, possible n j := ⟨_,hp⟩
  exact ⟨Nat.find hall, ⟨Nat.find_spec hall, fun _ hk => Nat.find_min' hall hk⟩,
    Nat.find_min' hall hp⟩

omit [Fintype V] in
theorem full_bipartite (R : V → V → Prop) (sym : ∀ u v, R u v → R v u) (n : ℕ)
    (A B : Finset V) (sep : Disjoint A B) (complete : ∀ a ∈ A, ∀ b ∈ B, R a b)
    (sa : n ≤ 2*A.card) (sb : n ≤ 2*B.card + 1) :
    ∃ l : List V, l.Nodup ∧ l.IsChain R ∧ l.length = n ∧ (∀ v ∈ l, v ∈ A ∨ v ∈ B) ∧
      (∀ x t, l = x::t → x ∈ A) := by
  induction n generalizing A B with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    have hs := card_erase_add_one ha
    obtain ⟨l,hl,hc,hn,hall,head⟩ := ih B (A.erase a) (sep.symm.mono_right (erase_subset _ _))
      (fun v hv u hu => sym _ _ (complete u (mem_of_mem_erase hu) v hv)) (by omega) (by omega)
    have no : a ∉ l := by
      intro t
      exact (hall _ t).elim (disjoint_left.mp sep ha) (notMem_erase _ _)
    refine ⟨a::l,List.nodup_cons.mpr ⟨no,hl⟩,?_,by simp [hn],?_,?_⟩
    · cases l with
      | nil => simp
      | cons x t => exact .cons_cons (complete a ha x (head x t rfl)) hc
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | t
      · exact Or.inl ha
      · exact (hall _ t).elim Or.inr (fun h => Or.inl (mem_of_mem_erase h))
    · intro x t h
      exact (List.cons.inj h).1 ▸ ha

def complete_graph_property : Prop := ∀ n : ℕ, arrows (pairs (Fin (2*n))) n

theorem complete_graph_arrows : complete_graph_property := by
  intro n blue _
  by_cases h : pathOn (linked blue) n
  · exact Or.inl h
  right
  obtain ⟨A,B,eq,sz,sep⟩ := balanced h
  rw [Fintype.card_fin] at sz
  let red := pairs (Fin (2*n)) \ blue
  have hred : ∀ a ∈ A, ∀ b ∈ B, linked red a b := by
    intro a ha b hb
    have ne := disjoint_iff_ne.mp sep.1 a ha b hb
    have missing := sep.2 a ha b hb
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt⟩,fun e => missing (Or.inl e)⟩)
    · exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,gt⟩,fun e => missing (Or.inr e)⟩)
  obtain ⟨l,hl,c,len,_⟩ := full_bipartite (linked red) (fun _ _ e => linked_swap e)
    n A B sep.1 hred (by omega) (by omega)
  refine ⟨l,hl,?_,len⟩
  convert c using 1
  congr 1
  unfold red
  congr!

theorem minimum_exists (n : ℕ) : ∃ m, leastEdges n m := by
  obtain ⟨m,hm,_⟩ := minimum_bound (Subset.refl _) (complete_graph_arrows n)
  exact ⟨m,hm⟩

noncomputable def sizeRamsey (n : ℕ) := (minimum_exists n).choose

theorem sizeRamsey_spec (n : ℕ) : leastEdges n (sizeRamsey n) := (minimum_exists n).choose_spec

abbrev Divergence17 := Tendsto (fun n : ℕ => (sizeRamsey n:ℝ)/n) atTop atTop
abbrev Subquadratic17 := Tendsto (fun n : ℕ => (sizeRamsey n:ℝ)/n^2) atTop (𝓝 0)

theorem linear17 : ∀ᶠ n : ℕ in atTop, (sizeRamsey n : ℝ) / n ≤ 137 := by
  let N : ℕ → ℕ := fun n => ⌊(7.29:ℝ)*n⌋₊
  have hN : ∀ n, |(N n:ℝ)-7.29*n| ≤ 1 := by
    intro n
    dsimp [N]
    have h₁ := Nat.lt_floor_add_one ((7.29:ℝ)*n)
    have h₂ := Nat.floor_le (show (0:ℝ) ≤ 7.29*n by positivity)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  filter_upwards [(high_probability hN).eventually (lt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0] with n hn pos
  obtain ⟨g,hg,ha,he⟩ := witness_positive hn
  have lt : sizeRamsey n < 137 * n := lt_of_le_of_lt ((sizeRamsey_spec n).2
    (show possible n g.card from ⟨N n,g,hg,rfl,ha⟩)) he
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n)]
  exact_mod_cast lt.le

theorem conclusion17 : (¬ Divergence17) ∧ Subquadratic17 := by
  constructor
  · intro h
    obtain ⟨n,up,lo⟩ := (linear17.and (tendsto_atTop.mp h 138)).exists
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (137:ℝ)) ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [linear17] with n hn
  rw [sq,← div_div]
  exact div_le_div_of_nonneg_right hn (by positivity)

-- For each positive n the minimum ranges over edge counts in finite simple graphs.
-- The two limits are asked about, not asserted by the authors. The positive
-- conjunction printed in the question is retained as erdosQuestion.
def sizeSequence (r : ℕ → ℕ) : Prop := ∀ n, 0 < n → leastEdges n (r n)

def firstLimit (r : ℕ → ℕ) : Prop := Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop atTop

def secondLimit (r : ℕ → ℕ) : Prop := Tendsto (fun n : ℕ => (r n : ℝ) / n^2) atTop (𝓝 0)

def erdosQuestion (r : ℕ → ℕ) : Prop := firstLimit r ∧ secondLimit r

-- [REPAIR] The introduction requests proof or disproof. State the answer
-- to the printed conjunction and also decide each limit separately, using
-- the proved eventual linear bound. The sequence exists and the answers
-- hold for every sequence realizing the minimum, independently of r 0.
def claim_1 : Prop :=
  (∃ r : ℕ → ℕ, sizeSequence r) ∧
  ∀ r : ℕ → ℕ, sizeSequence r →
    (¬ erdosQuestion r) ∧ (¬ firstLimit r) ∧ secondLimit r

theorem prove_claim_1 : claim_1 := by
  refine ⟨⟨sizeRamsey, fun n _ => sizeRamsey_spec n⟩, ?_⟩
  intro r hr
  have eqn : ∀ᶠ n : ℕ in atTop, r n = sizeRamsey n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hr n hn).unique (sizeRamsey_spec n)
  have h₁ : ¬ firstLimit r := by
    intro h
    apply conclusion17.1
    exact Tendsto.congr' (by
      filter_upwards [eqn] with n he
      simp only [he]) (show Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop atTop from h)
  have h₂ : secondLimit r := by
    unfold secondLimit
    exact Tendsto.congr' (by
      filter_upwards [eqn] with n he
      simp only [he]) conclusion17.2
  exact ⟨fun h => h₁ h.1, h₁, h₂⟩

end Audit.A9828
