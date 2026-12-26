import Mathlib
import Audit.A6964

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9813

open Audit.A6964

/- A witness may be constructed in any order. Subperm puts its terms back in
   their original positions, preserving both the sum and all multiplicities. -/
lemma realise {n x : ℕ} {s u : List ℕ} (hx : x ∈ s)
    (hsub : u.Subperm s) (he : u.count x = s.count x) (hz : (u.sum : ZMod n) = 0) :
    fullMultiplicityZeroSum n s := by
  obtain ⟨t, hp, ht⟩ := hsub
  have hpos := List.count_pos_iff.mpr hx
  have htx := (hp.count_eq x).trans he
  refine ⟨t, ht, ?_, ?_, x, hpos, htx⟩
  · intro h
    subst t
    simp at htx
    omega
  · rw [hp.sum_eq]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)

lemma filter_bad {n : ℕ} {s : List ℕ} (p : ℕ → Bool)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s) :
    weakRegular n (s.filter p) ∧ ¬fullMultiplicityZeroSum n (s.filter p) := by
  have hs : (s.filter p).Sublist s := List.filter_sublist
  refine ⟨⟨fun x hx => hw.1 x (hs.subset hx),
    fun x hx => (hs.count_le x).trans (hw.2 x hx)⟩, ?_⟩
  rintro ⟨t, ht, hne, hz, x, hx, he⟩
  have hp := (List.mem_filter.mp (List.count_pos_iff.mp hx)).2
  have heq : (s.filter p).count x = s.count x := List.count_filter hp
  exact hb ⟨t, ht.trans hs, hne, hz, x, heq ▸ hx, he.trans heq⟩

def omitTerm (s : List ℕ) (x : ℕ) := s.filter fun y => !(y == x)

lemma omit_length (s : List ℕ) (x : ℕ) :
    s.count x + (omitTerm s x).length = s.length := by
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  simpa only [List.length_append, omitTerm] using
    (List.filter_append_perm (fun y => y == x) s).length_eq

lemma join_all {n x : ℕ} {s t : List ℕ} (hx : x ∈ s)
    (ht : t.Sublist (omitTerm s x)) (hz : (t.sum : ZMod n) = -((s.count x : ZMod n) * x)) :
    fullMultiplicityZeroSum n s := by
  have htx : t.count x = 0 := List.count_eq_zero_of_not_mem fun h => by
    have := ht.subset h
    simp [omitTerm] at this
  apply realise (u := List.replicate (s.count x) x ++ t) hx
  · apply List.subperm_iff_count.mpr
    intro y
    by_cases h : x = y
    · subst y
      simp [htx]
    · simpa [List.count_replicate, h] using (ht.trans List.filter_sublist).count_le y
  · simp [htx]
  · simp only [List.sum_append, List.sum_replicate, smul_eq_mul, Nat.cast_add, Nat.cast_mul, hz]
    exact add_neg_cancel _

lemma smaller_order {n x : ℕ} [NeZero n] {s : List ℕ} (hx : x ∈ s)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s) :
    s.count x < n / n.gcd x := by
  refine lt_of_le_of_ne (hw.2 x (hw.1 x hx)) ?_
  intro he
  apply hb
  apply join_all hx (List.nil_sublist _)
  rw [he, ← ZMod.addOrderOf_coe x (NeZero.ne n), ← nsmul_eq_mul,
    addOrderOf_nsmul_eq_zero]
  simp

/- Subsequence sums from a finite set of starting points. -/
def spread {n : ℕ} (P : Finset (ZMod n)) : List ℕ → Finset (ZMod n)
  | [] => P
  | x :: t =>
    let B := spread P t
    B ∪ B.image (fun z => z + (x : ZMod n))

lemma spread_iff {n : ℕ} {P : Finset (ZMod n)} {z : ZMod n} {s : List ℕ} :
    z ∈ spread P s ↔ ∃ p ∈ P, ∃ t : List ℕ, t.Sublist s ∧ z = p + t.sum := by
  induction s generalizing z with
  | nil => simp [spread]
  | cons x s ih =>
    rw [spread, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · obtain ⟨p, hp, t, ht, hz⟩ := ih.mp h
        exact ⟨p, hp, t, ht.cons x, hz⟩
      · obtain ⟨p, hp, t, ht, rfl⟩ := ih.mp hy
        refine ⟨p, hp, x :: t, ht.cons_cons x, ?_⟩
        rw [List.sum_cons, Nat.cast_add]
        ac_rfl
    · rintro ⟨p, hp, u, hu, rfl⟩
      rcases List.sublist_cons_iff.mp hu with h | ⟨t, rfl, ht⟩
      · exact Or.inl (ih.mpr ⟨p, hp, u, h, rfl⟩)
      · refine Or.inr ⟨p + t.sum, ih.mpr ⟨p, hp, t, ht, rfl⟩, ?_⟩
        rw [List.sum_cons, Nat.cast_add]
        ac_rfl

def StableAt {n : ℕ} (A : Finset (ZMod n)) (h : ZMod n) : Prop :=
  ∀ y ∈ A, y + h ∈ A

def AddClosed {n : ℕ} (K : Finset (ZMod n)) : Prop :=
  0 ∈ K ∧ ∀ x ∈ K, ∀ y ∈ K, x+y ∈ K

lemma times_mem {n : ℕ} {K : Finset (ZMod n)} {x : ZMod n}
    (hk : AddClosed K) (hx : x ∈ K) (m : ℕ) : m • x ∈ K := by
  induction m with
  | zero => simpa using hk.1
  | succ m ih =>
    rw [succ_nsmul]
    exact hk.2 _ ih _ hx

lemma opposite_mem {n : ℕ} [NeZero n] {K : Finset (ZMod n)} {x : ZMod n}
    (hk : AddClosed K) (hx : x ∈ K) : -x ∈ K := by
  have he : (n-1) • x = -x := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel (NeZero.pos n),
      nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact he ▸ times_mem hk hx (n-1)

lemma count_bound {n x : ℕ} [NeZero n] {s : List ℕ} {K : Finset (ZMod n)}
    (hw : weakRegular n s) (hx : x ∈ s) (hk : AddClosed K) (h₁ : (x : ZMod n) ∈ K) :
    s.count x ≤ K.card := by
  have ho := hw.2 x (hw.1 x hx)
  rw [← ZMod.addOrderOf_coe x (NeZero.ne n)] at ho
  rw [← Finset.card_range (s.count x)]
  apply Finset.card_le_card_of_injOn (fun i : ℕ => i • (x : ZMod n))
  · exact fun i _ => times_mem hk h₁ i
  · exact nsmul_injOn_Iio_addOrderOf.mono fun _ hi => lt_of_lt_of_le (Finset.mem_range.mp hi) ho

lemma stable_cons {n : ℕ} {H : Finset (ZMod n)} {s : List ℕ} {h : ZMod n}
    (x : ℕ) (hst : StableAt (spread H s) h) : StableAt (spread H (x :: s)) h := by
  intro z hz
  rw [spread] at hz ⊢
  rcases Finset.mem_union.mp hz with hz | hz
  · exact Finset.mem_union_left _ (hst _ hz)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨y+h, hst y hy, add_right_comm _ _ _⟩)

/- Each term outside H contributes at least one new sum. Otherwise the
   translation preserving this tail would also preserve the sums after all remaining terms are added. -/
lemma growth {n : ℕ} {K H : Finset (ZMod n)} {s : List ℕ}
    (hs : ∀ x ∈ s, (x : ZMod n) ∈ K)
    (hp : ∀ h ∈ K, StableAt (spread H s) h → h ∈ H) :
    H.card + (s.filter fun y : ℕ => !(decide ((y : ZMod n) ∈ H))).length ≤ (spread H s).card := by
  induction s with
  | nil => simp [spread]
  | cons x s ih =>
    have h₀ := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      (fun h hk hst => hp h hk (stable_cons x hst))
    have sub : spread H s ⊆ spread H (x :: s) := by
      rw [spread]
      exact Finset.subset_union_left
    by_cases hx : (x : ZMod n) ∈ H
    · simpa [hx] using h₀.trans (Finset.card_le_card sub)
    · have ss : spread H s ⊂ spread H (x :: s) := by
        refine ⟨sub, fun h => hx (hp _ (hs x List.mem_cons_self) ?_)⟩
        intro y hy
        rw [spread]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (h hy))
      have hl := Finset.card_lt_card ss
      simp [hx]
      omega

lemma spread_subset {n : ℕ} {K : Finset (ZMod n)} {s : List ℕ}
    (hk : AddClosed K) (hs : ∀ x ∈ s, (x : ZMod n) ∈ K) :
    spread {0} s ⊆ K := by
  induction s with
  | nil => simpa [spread] using hk.1
  | cons x s ih =>
    have h := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
    rw [spread]
    intro z hz
    rcases Finset.mem_union.mp hz with hm | hm
    · exact h hm
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
      exact hk.2 y (h hy) _ (hs x List.mem_cons_self)

lemma extend_by_stable {n : ℕ} {H : Finset (ZMod n)} {s : List ℕ}
    (h₀ : 0 ∈ H) (hst : ∀ h ∈ H, StableAt (spread {0} s) h) :
    spread H s = spread {0} s := by
  ext z
  constructor
  · intro h
    obtain ⟨p, hp, t, ht, rfl⟩ := spread_iff.mp h
    rw [add_comm]
    exact hst p hp _ (spread_iff.mpr ⟨0, Finset.mem_singleton_self _, t, ht, (zero_add _).symm⟩)
  · intro h
    obtain ⟨p, hp, t, ht, rfl⟩ := spread_iff.mp h
    rw [Finset.mem_singleton] at hp
    subst p
    exact spread_iff.mpr ⟨0, h₀, t, ht, rfl⟩

/- A missing sum a excludes the entire translate a-H. -/
lemma gap {n : ℕ} [NeZero n] {H K A : Finset (ZMod n)} {a : ZMod n}
    (hk : AddClosed K) (hu : H ⊆ K) (hv : A ⊆ K) (ha : a ∈ K) (hm : a ∉ A)
    (hst : ∀ h ∈ H, StableAt A h) : A.card + H.card ≤ K.card := by
  let f : ZMod n → ZMod n := fun h => a - h
  have hj : Function.Injective f := fun _ _ h => sub_right_injective h
  have hd : Disjoint A (H.image f) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    exact hm (by simpa only [f, sub_add_cancel] using hst y hy _ hx)
  have he : A ∪ H.image f ⊆ K := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hv h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      simpa only [f, sub_eq_add_neg] using hk.2 _ ha _ (opposite_mem hk (hu hy))
  have h := Finset.card_le_card he
  rwa [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective H hj] at h

lemma many_inside {n : ℕ} [NeZero n] {K : Finset (ZMod n)} {s : List ℕ} {a : ZMod n}
    (hk : AddClosed K) (hs : ∀ x ∈ s, (x : ZMod n) ∈ K)
    (ha : a ∈ K) (hm : a ∉ spread {0} s) (hlen : K.card ≤ s.length + 1) :
    ∃ H : Finset (ZMod n), AddClosed H ∧
      2 * H.card ≤ (s.filter fun y : ℕ => decide ((y : ZMod n) ∈ H)).length + 1 := by
  classical
  let A := spread ({0} : Finset (ZMod n)) s
  let H := K.filter (StableAt A)
  have hchar (h : ZMod n) : h ∈ H ↔ h ∈ K ∧ StableAt A h := Finset.mem_filter
  have hv : ∀ h ∈ H, StableAt A h := fun h hh => ((hchar h).mp hh).2
  have hu : H ⊆ K := Finset.filter_subset _ K
  have hc : AddClosed H := by
    constructor
    · exact (hchar _).mpr ⟨hk.1, fun y hy => by simpa using hy⟩
    · intro x hx y hy
      refine (hchar _).mpr ⟨hk.2 x (hu hx) y (hu hy), ?_⟩
      intro z hz
      rw [← add_assoc]
      exact hv y hy _ (hv x hx z hz)
  refine ⟨H, hc, ?_⟩
  have hgap := gap hk hu (spread_subset hk hs) ha hm hv
  have he : spread H s = A := extend_by_stable hc.1 hv
  have hlow := growth (H := H) hs (fun h hg ht =>
    (hchar h).mpr ⟨hg, by rwa [he] at ht⟩)
  rw [he] at hlow
  have hsum := (List.filter_append_perm (fun y : ℕ => decide ((y : ZMod n) ∈ H)) s).length_eq
  rw [List.length_append] at hsum
  change A.card + H.card ≤ K.card at hgap
  omega

/- Saturation for a bad weak-regular sequence in any subgroup.
   The period subgroup of its sums either gives all required sums directly
   or contains so many terms that deleting one entire multiplicity permits
   induction in the period subgroup. -/
lemma saturated {n : ℕ} [NeZero n] {K : Finset (ZMod n)} {s : List ℕ}
    (hk : AddClosed K) (hs : ∀ x ∈ s, (x : ZMod n) ∈ K)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s)
    (hlen : K.card ≤ s.length + 1) (a : ZMod n) (ha : a ∈ K) :
    ∃ t : List ℕ, t.Sublist s ∧ (t.sum : ZMod n) = a := by
  suffices a ∈ spread {0} s by
    obtain ⟨p, hp, t, ht, he⟩ := spread_iff.mp this
    rw [Finset.mem_singleton] at hp
    exact ⟨t, ht, by simpa [hp] using he.symm⟩
  by_contra hm
  obtain ⟨H, hH, hmany⟩ := many_inside hk hs ha hm hlen
  let f := fun y : ℕ => decide ((y : ZMod n) ∈ H)
  let u := s.filter f
  change 2 * H.card ≤ u.length + 1 at hmany
  have hpos := Finset.card_pos.mpr (show H.Nonempty from ⟨0, hH.1⟩)
  have hu : ∀ x ∈ u, (x : ZMod n) ∈ H :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil u (show u ≠ [] from by
    intro h
    rw [h, List.length_nil] at hmany
    omega)
  obtain ⟨hwu, hbu⟩ := filter_bad f hw hb
  have hc : u.count x ≤ H.card := count_bound hwu hx hH (hu x hx)
  have hcx := List.count_pos_iff.mpr hx
  have he := omit_length u x
  have hlt : (omitTerm u x).length < s.length := by
    have hle : u.length ≤ s.length := List.length_filter_le f s
    omega
  obtain ⟨hwt, hbt⟩ := filter_bad (fun y => !(y == x)) hwu hbu
  have hsub : (omitTerm u x).Sublist u := List.filter_sublist
  have hae : -((u.count x : ZMod n) * x) ∈ H := by
    rw [← nsmul_eq_mul]
    exact opposite_mem hH (times_mem hH (hu x hx) _)
  obtain ⟨t, ht, hz⟩ := saturated (s := omitTerm u x) hH
    (fun y hy => hu y (hsub.subset hy)) hwt hbt (by omega) _ hae
  exact hbu (join_all hx ht hz)
termination_by s.length

lemma numerous {n x : ℕ} [NeZero n] {s : List ℕ} (hx : x ∈ s)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s) :
    s.length + 2 ≤ n + s.count x := by
  by_contra! h
  obtain ⟨hw', hb'⟩ := filter_bad (fun y => !(y == x)) hw hb
  have hlen : (Finset.univ : Finset (ZMod n)).card ≤ (omitTerm s x).length + 1 := by
    rw [Finset.card_univ, ZMod.card]
    have := omit_length s x
    omega
  obtain ⟨t, ht, hz⟩ := saturated (s := omitTerm s x)
    ⟨Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _⟩
    (fun _ _ => Finset.mem_univ _) hw' hb' hlen
    (-((s.count x : ZMod n) * x)) (Finset.mem_univ _)
  exact hb (join_all hx ht hz)

/- Elementary consequences of the ceiling, with no real-number rounding. -/
lemma below_ceiling {m k : ℕ} (hk : k < ceilTwiceSqrt m) : k*k < 4*m := by
  unfold ceilTwiceSqrt at hk
  dsimp only at hk
  split at hk
  · have := Nat.sqrt_le (4*m)
    exact lt_of_lt_of_le (Nat.mul_self_lt_mul_self hk) this
  · rename_i h
    have hle : k ≤ Nat.sqrt (4*m) := by omega
    exact lt_of_le_of_lt (Nat.mul_self_le_mul_self hle)
      (lt_of_le_of_ne (Nat.sqrt_le _) h)

lemma ceiling_estimate (n : ℕ) : 2 * ceilTwiceSqrt (n+1) ≤ n + 6 := by
  by_contra! hn
  let C := ceilTwiceSqrt (n+1)
  change n+6 < 2*C at hn
  have hsm := below_ceiling (m := n+1) (k := C-1) (by change C-1 < C; omega)
  have hle := Nat.mul_self_le_mul_self (show n+5 ≤ 2*(C-1) by omega)
  nlinarith [sq_nonneg ((n : ℤ)-3)]

lemma small_product {n a b : ℕ} (h : a+b < ceilTwiceSqrt (n+1)) : a*b ≤ n := by
  have hsm := below_ceiling h
  rcases le_total a b with hab | hba
  · have ht : a + (b-a) = b := Nat.add_sub_of_le hab
    rw [← ht] at hsm ⊢
    nlinarith
  · have ht : b + (a-b) = a := Nat.add_sub_of_le hba
    rw [← ht] at hsm ⊢
    nlinarith

lemma long_generator {n x : ℕ} [NeZero n] {s : List ℕ} (hx : x ∈ s)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s)
    (hl : 3*n ≤ 2*s.length+4) :
    Nat.Coprime x n ∧ s.count x < n := by
  have hlarge := numerous hx hw hb
  have hs := smaller_order hx hw hb
  have hdiv := Nat.div_mul_le_self n (n.gcd x)
  have hg : 0 < n.gcd x := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
  have hg1 : n.gcd x = 1 := by
    by_contra h
    have : 2 ≤ n.gcd x := by omega
    have := Nat.mul_le_mul_left (n / n.gcd x) this
    omega
  rw [hg1, Nat.div_one] at hs
  exact ⟨Nat.coprime_iff_gcd_eq_one.mpr ((Nat.gcd_comm x n).trans hg1), hs⟩

lemma at_most_two {n : ℕ} [NeZero n] {s : List ℕ}
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s)
    (hl : 3*n ≤ 2*s.length+4)
    {x y z : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (h : x ≠ y) :
    z = x ∨ z = y := by
  by_contra! hn
  have hey : (omitTerm s x).count y = s.count y := List.count_filter (by simp [Ne.symm h])
  have hez : (omitTerm (omitTerm s x) y).count z = s.count z := by
    unfold omitTerm
    rw [List.count_filter (by simp [hn.2]), List.count_filter (by simp [hn.1])]
  have hzle : (omitTerm (omitTerm s x) y).count z ≤ (omitTerm (omitTerm s x) y).length :=
    List.count_le_length
  have h₁ := omit_length s x
  have h₂ := omit_length (omitTerm s x) y
  have ha := numerous hx hw hb
  have hb' := numerous hy hw hb
  have hc := numerous hz hw hb
  omega

lemma two_terms {n : ℕ} [NeZero n] {s : List ℕ} (hn : 3 ≤ n)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s)
    (hl : 3*n ≤ 2*s.length+4) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ s.length ≤ s.count x + s.count y := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s (by intro h; simp [h] at hl; omega)
  have hv := (long_generator hx hw hb hl).2
  have hlen := omit_length s x
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (omitTerm s x) (by
    intro h
    rw [h, List.length_nil] at hlen
    omega)
  simp [omitTerm] at hy
  have h : x ≠ y := Ne.symm hy.2
  refine ⟨x, hx, y, hy.1, h, ?_⟩
  have hsub : s.Subperm (List.replicate (s.count x) x ++ List.replicate (s.count y) y) := by
    apply List.subperm_ext_iff.mpr
    intro z hz
    rcases at_most_two hw hb hl hx hy.1 hz h with rfl | rfl <;> simp [List.count_replicate]
  simpa using hsub.length_le

lemma forbidden_multiple {n x y m : ℕ} {s : List ℕ} (hx : x ∈ s)
    (hxy : x ≠ y) (hb : ¬fullMultiplicityZeroSum n s) (hm : m < n)
    (he : (m : ZMod n) * y = (s.count x : ZMod n) * x) : m < n - s.count y := by
  by_contra! h
  apply hb
  apply join_all (t := List.replicate (n-m) y) hx
  · have hp : (List.replicate (n-m) y).Subperm (omitTerm s x) := by
      apply List.subperm_iff_count.mpr
      intro z
      by_cases hzy : y = z
      · subst z
        have hc : (omitTerm s x).count y = s.count y :=
          List.count_filter (by simp [Ne.symm hxy])
        rw [hc]
        simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte]
        omega
      · simp [List.count_replicate, hzy]
    obtain ⟨t, ht, hs⟩ := hp
    rwa [List.perm_replicate.mp ht] at hs
  · rw [List.sum_replicate, smul_eq_mul, Nat.cast_mul, Nat.cast_sub hm.le, ZMod.natCast_self,
      zero_sub, neg_mul, he]

lemma small_multiple {n x y : ℕ} [NeZero n] {s : List ℕ} (hx : x ∈ s)
    (hxy : x ≠ y) (hb : ¬fullMultiplicityZeroSum n s) (hcy : y.Coprime n) :
    ∃ m < n - s.count y, (m : ZMod n) * y = (s.count x : ZMod n) * x := by
  let v := ZMod.unitOfCoprime y hcy
  let t := ((s.count x : ZMod n) * x) * (↑v⁻¹ : ZMod n)
  have he : (t.val : ZMod n) * y = (s.count x : ZMod n) * x := by
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime y hcy]
    change ((s.count x : ZMod n) * x) * (↑v⁻¹ : ZMod n) * ↑v = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  exact ⟨t.val, forbidden_multiple hx hxy hb (ZMod.val_lt _) he, he⟩

lemma determinant {n x y a b m c : ℕ} (hu : IsUnit (x : ZMod n)) (hv : IsUnit (y : ZMod n))
    (h₁ : (m : ZMod n) * y = -(a : ZMod n) * x)
    (h₂ : (c : ZMod n) * x = -(b : ZMod n) * y) :
    n ∣ a*b - m*c := by
  have he : (a : ZMod n) * b = (m : ZMod n) * c := by
    apply (hu.mul hv).mul_right_cancel
    calc
      _ = (-(a : ZMod n)*x) * (-(b : ZMod n)*y) := by ring
      _ = ((m : ZMod n)*y) * ((c : ZMod n)*x) := by rw [h₁, h₂]
      _ = _ := by ring
  by_cases h : m*c ≤ a*b
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_mul, he, sub_self]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    exact dvd_zero _

lemma coefficient {n x y a m : ℕ} (hv : IsUnit (y : ZMod n))
    (hs : (m : ZMod n) * y = -(a : ZMod n) * x) (h : m = 1) : a.Coprime n := by
  rw [h, Nat.cast_one, one_mul] at hs
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hv
  rw [hs, mul_assoc] at hu
  apply (ZMod.isUnit_iff_coprime _ _).mp
  exact (IsUnit.neg_iff _).mp (IsUnit.of_mul_eq_one _ hu)

lemma positive_coeff {n x y m k : ℕ} (hu : IsUnit (x : ZMod n)) (hk : 0 < k) (hkn : k < n)
    (he : (m : ZMod n)*y = (k : ZMod n)*x) : 0 < m := by
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at he
  have hz := hu.mul_right_cancel (show (k : ZMod n) * x = 0 * (x : ZMod n) by simpa using he.symm)
  exact (not_le.mpr hkn) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).mp hz))

/- The determinant restricts every sufficiently long bad sequence. The final
   two implications retain the information needed at the exceptional orders. -/
lemma obstruction {n : ℕ} [NeZero n] {s : List ℕ} (hn : 3 ≤ n)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s)
    (hl : 3*n ≤ 2*s.length+4) :
    ∃ a b m c : ℕ, a+b+s.length ≤ 2*n ∧ 0 < m ∧ 0 < c ∧ n+m*c ≤ a*b ∧
      (m=1 → a.Coprime n) ∧ (c=1 → b.Coprime n) := by
  obtain ⟨x, hx, y, hy, hxy, hsum⟩ := two_terms hn hw hb hl
  obtain ⟨hxU, hxlt⟩ := long_generator hx hw hb hl
  obtain ⟨hyU, hylt⟩ := long_generator hy hw hb hl
  obtain ⟨m, hm, hm'⟩ := small_multiple hx hxy hb hyU
  obtain ⟨c, hc, hc'⟩ := small_multiple hy (Ne.symm hxy) hb hxU
  let a := n - s.count x
  let b := n - s.count y
  have hlt : m*c < a*b := by
    rw [mul_comm a]
    exact Nat.mul_lt_mul_of_lt_of_lt hm hc
  have hu := (ZMod.isUnit_iff_coprime x n).mpr hxU
  have hv := (ZMod.isUnit_iff_coprime y n).mpr hyU
  have hm₁ := positive_coeff hu (List.count_pos_iff.mpr hx) hxlt hm'
  have hc₁ := positive_coeff hv (List.count_pos_iff.mpr hy) hylt hc'
  have he₁ : (m : ZMod n) * y = -(a : ZMod n)*x := by
    rw [hm', show a = n - s.count x from rfl, Nat.cast_sub hxlt.le,
      ZMod.natCast_self, zero_sub, neg_neg]
  have he₂ : (c : ZMod n) * x = -(b : ZMod n)*y := by
    rw [hc', show b = n - s.count y from rfl, Nat.cast_sub hylt.le,
      ZMod.natCast_self, zero_sub, neg_neg]
  have hp := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (determinant hu hv he₁ he₂)
  exact ⟨a, b, m, c, by unfold a b; omega, hm₁, hc₁, by omega,
    coefficient hv he₁, coefficient hu he₂⟩

/- This proves the upper bound (1.2) for all cyclic groups, independently
   of the cited result. -/
lemma cyclic_upper (n : ℕ) (hn : 3 ≤ n) :
    invariantBound n (2*n-ceilTwiceSqrt (n+1)+1) := by
  let _ : NeZero n := ⟨by omega⟩
  intro s hl hw
  by_contra hb
  have he := ceiling_estimate n
  obtain ⟨a, b, m, c, hsum, hm, hc, hle, _, _⟩ := obstruction hn hw hb (by omega)
  have hprod := small_product (show a+b < ceilTwiceSqrt (n+1) by omega)
  have := Nat.mul_pos hm hc
  omega

/- Bézout construction in the residue ring. -/
lemma bezout_mod {a b : ℕ} (n : ℕ) (h : a.gcd b = 1) :
    ∃ u v : ZMod n, u*a + v*b = 1 := by
  have hz : IsCoprime (a : ℤ) (b : ℤ) := (Nat.coprime_iff_gcd_eq_one.mpr h).isCoprime
  change IsCoprime (a : ZMod n) (b : ZMod n)
  simpa using hz.map (Int.castRingHom (ZMod n))

lemma short_nonzero {n a : ℕ} (ha : 0 < a) (hl : a < n) : (a : ZMod n) ≠ 0 :=
  fun h => not_le.mpr hl (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp h))

lemma make_generator {n a b i j : ℕ} [NeZero n]
    (he : a*b = n+i*j) (hi : 0 < i) (hlt : b+i < n)
    (hai : a.gcd i = 1) (hbj : b.gcd j = 1) :
    ∃ z : ℕ, z < n ∧ z ≠ 1 ∧ z.Coprime n ∧
      (b : ZMod n)*z = -(i : ZMod n) ∧ (j : ZMod n)*z = -(a : ZMod n) := by
  have hab : (a : ZMod n) * b = (i : ZMod n) * j := by
    simpa only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add] using
      congrArg (fun r : ℕ => (r : ZMod n)) he
  obtain ⟨u, v, huv⟩ := bezout_mod n hbj
  let z : ZMod n := -u*i - v*a
  have hb : b*z = -(i : ZMod n) := by
    dsimp only [z]
    linear_combination -v * hab - i * huv
  have hj : j*z = -(a : ZMod n) := by
    dsimp only [z]
    linear_combination u * hab - a * huv
  have hne : z ≠ 1 := by
    intro hz
    rw [hz, mul_one] at hb
    exact short_nonzero (by omega) hlt (by rw [Nat.cast_add, hb, neg_add_cancel])
  have hu : IsUnit z := by
    obtain ⟨r, s, hrs⟩ := bezout_mod n hai
    apply IsUnit.of_mul_eq_one_right (-(r*j + s*b))
    linear_combination hrs - r*hj - s*hb
  refine ⟨z.val, z.val_lt, ?_, ?_, ?_, ?_⟩
  · intro h; exact hne (by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_one])
  · exact (ZMod.isUnit_iff_coprime _ _).mp (by rwa [ZMod.natCast_zmod_val])
  · rwa [ZMod.natCast_zmod_val]
  · rwa [ZMod.natCast_zmod_val]

def pairList (p q z : ℕ) : List ℕ := List.replicate p 1 ++ List.replicate q z

lemma pair_count (p q z x : ℕ) :
    (pairList p q z).count x = (if 1 = x then p else 0) + (if z = x then q else 0) := by
  simp [pairList, List.count_replicate]

lemma pair_regular {p q n z : ℕ} (hn : 1 < n) (hp : p ≤ n) (hq : q ≤ n)
    (hz : z < n) (hne : z ≠ 1) (hu : z.Coprime n) :
    weakRegular n (pairList p q z) := by
  constructor
  · intro x hx
    have h := List.count_pos_iff.mpr hx
    rw [pair_count] at h
    split_ifs at h <;> omega
  · intro x _
    rw [pair_count]
    by_cases h : x = 1
    · subst x
      simpa [hne] using hp
    · by_cases h' : x = z
      · subst x
        simpa [Ne.symm hne, hu.symm.gcd_eq_one] using hq
      · simp [Ne.symm h, Ne.symm h']

lemma pair_witness {p q n z : ℕ} (_hne : z ≠ 1) (h : fullMultiplicityZeroSum n (pairList p q z)) :
    ∃ x ≤ p, ∃ y ≤ q, (x = p ∨ y = q) ∧ (x : ZMod n) + y*z = 0 := by
  obtain ⟨t, ht, _, hz, u, hu, he⟩ := h
  obtain ⟨l, r, rfl, hl, hr⟩ := List.sublist_append_iff.mp ht
  obtain ⟨x, hx, rfl⟩ := List.sublist_replicate_iff.mp hl
  obtain ⟨y, hy, rfl⟩ := List.sublist_replicate_iff.mp hr
  refine ⟨x, hx, y, hy, ?_, ?_⟩
  · change (pairList x y z).count u = _ at he
    rw [pair_count, pair_count] at he
    rw [pair_count] at hu
    split_ifs at * <;> omega
  · have hcast := (ZMod.natCast_eq_zero_iff _ n).mpr (Nat.dvd_of_mod_eq_zero hz)
    simpa [List.sum_replicate, smul_eq_mul] using hcast

lemma pair_lower {n a b i j : ℕ} (hn : 3 ≤ n) (hi : 0 < i) (hj : 0 < j)
    (he : a*b = n+i*j) (hia : i < a) (han : a < n) (hjb : j < b) (hbn : b < n)
    (hbi : b+i < n) (hai : a.gcd i = 1) (hbj : b.gcd j = 1) :
    ∀ l ≤ 2*n-(a+b), ¬invariantBound n l := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨z, hz, hne, hu, hb, hja⟩ := make_generator he hi hbi hai hbj
  intro l hl hf
  have hl' : l ≤ (pairList (n-a) (n-b) z).length := by
    simp only [pairList, List.length_append, List.length_replicate]
    omega
  obtain ⟨x, hx, y, hy, hs, hsum⟩ :=
    pair_witness hne (hf _ hl' (pair_regular (by omega) (by omega) (by omega) hz hne hu))
  rcases hs with rfl | rfl
  · rw [Nat.cast_sub han.le, ZMod.natCast_self] at hsum
    apply short_nonzero (a := y+j) (n := n) (by omega) (by omega)
    apply ((ZMod.isUnit_iff_coprime _ _).mpr hu).mul_right_cancel
    rw [Nat.cast_add, add_mul, hja, zero_mul]
    linear_combination hsum
  · rw [Nat.cast_sub hbn.le, ZMod.natCast_self] at hsum
    apply short_nonzero (a := x+i) (n := n) (by omega) (by omega)
    rw [Nat.cast_add]
    linear_combination hsum + hb

theorem prove_claim_2 : Audit.A6964.claim_2 := by
  intro n a b i j hn _ _ hi hj hsum he hia han hjb hbn hbi hai hbj
  refine ⟨cyclic_upper n hn, fun l hl => ?_⟩
  exact pair_lower hn hi hj he hia han hjb hbn hbi hai hbj l (by omega)

/- The ceiling and the product criterion used for the main theorem. -/
lemma ceiling_square (m : ℕ) : 4*m ≤ ceilTwiceSqrt m * ceilTwiceSqrt m := by
  unfold ceilTwiceSqrt
  dsimp only
  split
  · rename_i h
    exact h.ge
  · exact (Nat.lt_succ_sqrt (4*m)).le

lemma ceiling_exact {m k : ℕ} (hk : 0 < k) (h₁ : (k-1)*(k-1) < 4*m)
    (h₂ : 4*m ≤ k*k) : ceilTwiceSqrt m = k := by
  apply le_antisymm
  · by_contra! h; exact not_le.mpr (below_ceiling h) h₂
  · by_contra! h
    have hle := Nat.mul_self_le_mul_self (show ceilTwiceSqrt m ≤ k-1 by omega)
    exact not_le.mpr h₁ ((ceiling_square m).trans hle)

lemma prod_gap (a b : ℕ) : 4*(a*b) ≤ (a+b)*(a+b) := by
  rcases le_total a b with hab | hba
  · have ht : a + (b-a) = b := Nat.add_sub_of_le hab
    rw [← ht]; nlinarith
  · have ht : b + (a-b) = a := Nat.add_sub_of_le hba
    rw [← ht]; nlinarith

lemma sum_tight {a b d : ℕ} (hd : 3 ≤ d) (hs : a+b ≤ 2*d)
    (hp : d*d ≤ a*b+2) :
    (a = d ∧ b = d) ∨ (a+1 = d ∧ b = d+1) ∨ (a = d+1 ∧ b+1 = d) := by
  have he : a+b = 2*d := by
    by_contra h
    have h₁ := (prod_gap a b).trans (Nat.mul_self_le_mul_self (show a+b ≤ 2*d-1 by omega))
    have h₂ : 2*d-1+1 = 2*d := by omega
    nlinarith [congrArg (fun t : ℕ => t*t) h₂]
  by_contra! h
  have ht : a+4 ≤ b ∨ b+4 ≤ a := by omega
  rcases ht with h₁ | h₁
  · have h₂ := Nat.mul_self_le_mul_self (show 4 ≤ b-a by omega)
    have h₃ := congrArg (fun t : ℕ => t*t) (show a+(b-a) = b by omega)
    have h₄ := congrArg (fun t : ℕ => t*t) he
    nlinarith [Nat.mul_sub_left_distrib a b a]
  · have h₂ := Nat.mul_self_le_mul_self (show 4 ≤ a-b by omega)
    have h₃ := congrArg (fun t : ℕ => t*t) (show b+(a-b) = a by omega)
    have h₄ := congrArg (fun t : ℕ => t*t) he
    nlinarith [Nat.mul_sub_left_distrib b a b]

lemma special_ceiling {n d : ℕ} (hd : 3 ≤ d) (he : d*d = n+3) :
    ceilTwiceSqrt (n+1) = 2*d := by
  apply ceiling_exact (by omega)
  · have h := congrArg (fun t : ℕ => t*t) (show 2*d-1+1 = 2*d by omega)
    nlinarith
  · nlinarith

lemma no_common {a n p : ℕ} (hp : 1 < p) (ha : p ∣ a) (hn : p ∣ n) : ¬a.Coprime n := by
  intro hc
  have h := Nat.dvd_gcd ha hn
  rw [hc.gcd_eq_one] at h
  exact (not_le.mpr hp) (Nat.le_of_dvd Nat.one_pos h)

lemma special_upper {n d : ℕ} (hd : 9 ≤ d) (he : d*d = n+3)
    (h₃ : 3 ∣ d) (h₂ : d%2 = 1) :
    invariantBound n (2*n-2*d) := by
  have h₀ : 4*d ≤ n+4 := by nlinarith
  have hn : 3 ≤ n := by omega
  let _ : NeZero n := ⟨by omega⟩
  intro s hl hw
  by_contra hb
  obtain ⟨a, b, m, c, hsum, hm, hc, hle, ha, hb'⟩ := obstruction hn hw hb (by omega)
  have hpos := Nat.mul_pos hm hc
  have hpair := sum_tight (d := d) (a := a) (b := b) (by omega) (by omega) (by omega)
  have hab : a*b ≤ d*d := by
    have hu := (prod_gap a b).trans (Nat.mul_self_le_mul_self (show a+b ≤ 2*d by omega))
    nlinarith
  have hsmall : m=1 ∨ c=1 := by
    by_contra! h
    have := Nat.mul_le_mul (show 2 ≤ m by omega) (show 2 ≤ c by omega)
    omega
  have hn₃ : 3 ∣ n := by have := dvd_mul_of_dvd_left h₃ d; omega
  have hn₂ : 2 ∣ n := by
    have hmod : (d*d)%2 = 1 := by rw [Nat.mul_mod, h₂]
    omega
  rcases hpair with ⟨rfl, rfl⟩ | hpair
  · rcases hsmall with h | h
    · exact no_common (by decide : 1 < 3) h₃ hn₃ (ha h)
    · exact no_common (by decide : 1 < 3) h₃ hn₃ (hb' h)
  · rcases hsmall with h | h
    · exact no_common (by decide : 1 < 2) (by omega) hn₂ (ha h)
    · exact no_common (by decide : 1 < 2) (by omega) hn₂ (hb' h)

/- The boundary order 6 needs its own argument: an element of order 3
   may still occur twice. Opposite residues cannot both occur. -/
lemma six_options {s : List ℕ} (hw : weakRegular 6 s)
    (hb : ¬fullMultiplicityZeroSum 6 s) (hl : 6 ≤ s.length) {x : ℕ} (hx : x ∈ s) :
    2 ≤ s.count x ∧ s.count x < 6 ∧
    (x=1 ∨ x=5 ∨ ((x=2 ∨ x=4) ∧ s.count x=2)) := by
  have hx' := hw.1 x hx
  have h₁ := numerous hx hw hb
  have h₂ := smaller_order hx hw hb
  interval_cases x <;> norm_num at h₂ ⊢ <;> omega

lemma no_opposite {s : List ℕ} (hb : ¬fullMultiplicityZeroSum 6 s)
    {x y : ℕ} (hx : x ∈ s) (hne : x ≠ y) (h : x+y=6) (hc : s.count x ≤ s.count y) :
    False := by
  apply hb
  apply join_all (t := List.replicate (s.count x) y) hx
  · have hp : (List.replicate (s.count x) y).Subperm (omitTerm s x) := by
      apply List.subperm_iff_count.mpr
      intro z
      by_cases hzy : y = z
      · subst z
        have he : (omitTerm s x).count y = s.count y :=
          List.count_filter (by simp [Ne.symm hne])
        rwa [List.count_replicate_self, he]
      · simp [List.count_replicate, hzy]
    obtain ⟨t, ht, hs⟩ := hp
    rwa [List.perm_replicate.mp ht] at hs
  · have he : (x : ZMod 6)+y=0 := by rw [← Nat.cast_add, h, ZMod.natCast_self]
    rw [List.sum_replicate, smul_eq_mul, Nat.cast_mul, eq_neg_iff_add_eq_zero,
      ← mul_add, add_comm (y : ZMod 6), he, mul_zero]

lemma even_six {s : List ℕ} (hb : ¬fullMultiplicityZeroSum 6 s)
    {x y : ℕ} (hx : x ∈ s) (h : x=2 ∨ x=4) (h' : y=1 ∨ y=5)
    (hc : s.count x = 2) (hd : 4 ≤ s.count y) : False := by
  have hcp : y.Coprime 6 := by rcases h' with rfl | rfl <;> decide
  obtain ⟨m, hm, he⟩ := small_multiple hx (show x ≠ y by omega) hb hcp
  rw [hc] at he
  have h₁ : m=0 ∨ m=1 := by omega
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> rcases h₁ with rfl | rfl <;>
    exact (by decide : ¬_) he

lemma six_upper : invariantBound 6 6 := by
  intro s hl hw
  by_contra hb
  have opt := fun x hx => @six_options s hw hb hl x hx
  have opp : ∀ x ∈ s, ∀ y ∈ s, x+y ≠ 6 := by
    intro x hx y hy h
    have hx' := opt x hx
    have hne : x ≠ y := by omega
    rcases le_total (s.count x) (s.count y) with h₁ | h₁
    · exact no_opposite hb hx hne h h₁
    · exact no_opposite hb hy (Ne.symm hne) (by omega) h₁
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s (by intro h; simp [h] at hl)
  have hx' := opt x hx
  have he := omit_length s x
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (omitTerm s x) (by
    intro h; rw [h, List.length_nil] at he; omega)
  simp [omitTerm] at hy
  have hy' := opt y hy.1
  have hxy := opp x hx y hy.1
  have hsub : s.Subperm (List.replicate (s.count x) x ++ List.replicate (s.count y) y) := by
    apply List.subperm_ext_iff.mpr
    intro z hz
    have hz' := opt z hz
    have hxz := opp x hx z hz
    have hyz := opp y hy.1 z hz
    have : z = x ∨ z = y := by omega
    rcases this with rfl | rfl <;> simp [List.count_replicate]
  have hs : s.length ≤ s.count x + s.count y := by simpa using hsub.length_le
  by_cases h : x=2 ∨ x=4
  · exact even_six (y := y) hb hx h (by omega) (by omega) (by omega)
  · exact even_six (y := x) hb hy.1 (by omega) (by omega) (by omega) (by omega)

/- Split the excess by moving a prime common to a and D to the second
   factor at each step. This includes all powers of each such prime. -/
lemma factor_excess {a b D : ℕ} (hD : 0 < D) (hg : (a.gcd b).Coprime D) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ D = i*j ∧ a.Coprime i ∧ b.Coprime j := by
  by_cases hc : a.Coprime D
  · exact ⟨D, 1, hD, by decide, (mul_one _).symm, hc, Nat.coprime_one_right _⟩
  obtain ⟨p, hp, hpa, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hpb : b.Coprime p := by
    apply Nat.Coprime.symm
    exact hp.coprime_iff_not_dvd.mpr fun h =>
      no_common hp.one_lt (Nat.dvd_gcd hpa h) hpd hg
  have hmul := Nat.mul_div_cancel' hpd
  have hpos := Nat.div_pos (Nat.le_of_dvd hD hpd) hp.pos
  have hlt := Nat.div_lt_self hD hp.one_lt
  obtain ⟨i, j, hi, hj, he, h₁, h₂⟩ :=
    factor_excess (D := D/p) hpos (hg.of_dvd_right (Nat.div_dvd_of_dvd hpd))
  refine ⟨i, p*j, hi, Nat.mul_pos hp.pos hj, ?_, h₁, hpb.mul_right h₂⟩
  rw [he] at hmul
  rw [← hmul]
  ac_rfl
termination_by D

lemma one_kind {n : ℕ} (hn : 3 ≤ n) (l : ℕ) (hl : l < n) : ¬invariantBound n l := by
  intro h
  have hlen : l ≤ (pairList (n-1) 0 0).length := by simp [pairList]; omega
  have hw : weakRegular n (pairList (n-1) 0 0) := by
    constructor
    · intro x hx
      simp [pairList] at hx
      omega
    · intro x _
      rw [pair_count]
      by_cases he : 1 = x
      · subst x
        simp
      · simp [he]
  obtain ⟨t, ht, hne, hz, _⟩ := h _ hlen hw
  simp only [pairList, List.replicate_zero, List.append_nil] at ht
  obtain ⟨u, hu, rfl⟩ := List.sublist_replicate_iff.mp ht
  simp [List.sum_replicate, smul_eq_mul, Nat.mod_eq_of_lt (show u < n by omega)] at hz
  exact hne (by rw [hz, List.replicate_zero])

lemma special_lower {n d : ℕ} (hd : 9 ≤ d) (he : d*d = n+3)
    (h₃ : 3 ∣ d) (h₂ : d%2 = 1) :
    ∀ l < 2*n-2*d, ¬invariantBound n l := by
  have hn : 2*d+1 ≤ n := by nlinarith
  have hg : (d.gcd (d+1)).Coprime (d+3) := by simp
  obtain ⟨i, j, hi, hj, hij, hai, hbj⟩ := factor_excess (by omega) hg
  have hi₂ : 2 ≤ i := by
    by_contra! h
    have : i=1 := by omega
    rw [this, one_mul] at hij
    exact no_common (by decide : 1 < 2) (by omega) (by omega) hbj
  have hj₂ : 2 ≤ j := by
    by_contra! h
    have : j=1 := by omega
    rw [this, mul_one] at hij
    exact no_common (by decide : 1 < 3) h₃ (by omega) hai
  have hil := Nat.mul_le_mul_left i hj₂
  have hjl := Nat.mul_le_mul_right j hi₂
  intro l hl
  exact pair_lower (a := d) (b := d+1) (by omega) hi hj (by nlinarith)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hai.gcd_eq_one hbj.gcd_eq_one l (by omega)

lemma special_value {n : ℕ} (hs : specialOrder n) :
    invariantEquals n (2*n-ceilTwiceSqrt (n+1)) := by
  obtain ⟨t, ht, he⟩ := hs
  let d := 6*t-3
  have h₃ : 3 ∣ d := by unfold d; omega
  have h₂ : d%2 = 1 := by unfold d; omega
  have hd : 3 ≤ d := by unfold d; omega
  have ht' : d*d = n+3 := by
    change n = d^2-3 at he
    rw [pow_two] at he
    have := Nat.mul_self_le_mul_self hd
    omega
  rw [special_ceiling hd ht']
  by_cases h : d=3
  · rw [h] at ht' ⊢
    have : n=6 := by omega
    rw [this]
    exact ⟨six_upper, one_kind (n := 6) (by decide)⟩
  · have hbig : 9 ≤ d := by unfold d at *; omega
    exact ⟨special_upper hbig ht' h₃ h₂, special_lower hbig ht' h₃ h₂⟩

lemma small_factor {n a b D i : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hs : a+b = ceilTwiceSqrt (n+1)) (he : a*b = n+D)
    (hi : i ≤ D) (hc : a.Coprime i) : i < a := by
  have hsmall := small_product (show a+(b-1) < ceilTwiceSqrt (n+1) by omega)
  have hsub : a*(b-1) + a = a*b := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  by_contra! h
  have heq : i = a := by omega
  rw [heq] at hc
  exact ne_of_gt ha ((Nat.coprime_self a).mp hc)

lemma good_pair {n a b D : ℕ} (hn : 5 ≤ n)
    (hs : a+b = ceilTwiceSqrt (n+1)) (he : a*b = n+D) (hD : 0 < D)
    (hg : (a.gcd b).Coprime D) :
    invariantEquals n (2*n-ceilTwiceSqrt (n+1)+1) := by
  have hbound := ceiling_estimate n
  have ha : 1 < a := by
    by_contra! h
    have := Nat.mul_le_mul_right b h
    omega
  have hb : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    omega
  obtain ⟨i, j, hi, hj, hij, h₁, h₂⟩ := factor_excess hD hg
  have hia := small_factor ha hb hs he (show i ≤ D by
    rw [hij]; exact Nat.le_mul_of_pos_right _ hj) h₁
  have hjb := small_factor hb ha (by rwa [add_comm]) (by rwa [mul_comm])
    (show j ≤ D by rw [hij]; exact Nat.le_mul_of_pos_left _ hi) h₂
  exact prove_claim_2 n a b i j (by omega) (by omega) (by omega) hi hj hs
    (by omega) hia (by omega) hjb (by omega) (by omega) h₁.gcd_eq_one h₂.gcd_eq_one

lemma shift_coprime {a b D r : ℕ} (h : b-a = r) (hc : a.Coprime r ∨ D.Coprime r) :
    (a.gcd b).Coprime D := by
  have hd : a.gcd b ∣ r := h ▸ Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
  rcases hc with ha | hD
  · have hg := (ha.of_dvd_left (Nat.gcd_dvd_left a b)).eq_one_of_dvd hd
    rw [hg]
    exact Nat.coprime_one_left D
  · exact hD.symm.of_dvd_left hd

/- Choose a pair of minimum sum already admitting the required split.
   When the central pair fails, shifting by one or two suffices. -/
lemma even_value {n d : ℕ} (hn : 5 ≤ n) (hns : ¬specialOrder n)
    (hs : 2*d = ceilTwiceSqrt (n+1)) :
    invariantEquals n (2*n-ceilTwiceSqrt (n+1)+1) := by
  have hsq := ceiling_square (n+1)
  rw [← hs] at hsq
  have hp : n+1 ≤ d*d := by nlinarith
  have hd : 3 ≤ d := by
    by_contra! h
    have := Nat.mul_self_le_mul_self (show d ≤ 2 by omega)
    omega
  let D := d*d-n
  have he : d*d = n+D := by unfold D; omega
  have hD : 0 < D := by omega
  by_cases hc : d.Coprime D
  · exact good_pair hn (by omega : d+d = _) he hD (by simpa using hc)
  have hD₂ : 2 ≤ D := by
    by_contra! h
    have : D=1 := by omega
    rw [this] at hc
    exact hc (Nat.coprime_one_right d)
  by_cases h : d%2=0 ∨ D%2=0
  · have hmul : (d-1)*(d+1) = n+(D-1) := by
      have := congrArg (fun t : ℕ => t*(d+1)) (show d-1+1=d by omega)
      nlinarith [show D-1+1 = D by omega]
    apply good_pair hn (by omega : d-1+(d+1)=_) hmul (by omega)
    apply shift_coprime (r := 2) (by omega)
    rcases h with h | h
    · exact Or.inl (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    · exact Or.inr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  · have hD₅ : 5 ≤ D := by
      by_contra! hsmall
      have hD₃ : D=3 := by omega
      have hd₃ : 3 ∣ d := by
        rw [hD₃, Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd] at hc
        exact not_not.mp hc
      apply hns
      refine ⟨(d+3)/6, by omega, ?_⟩
      rw [show 6*((d+3)/6)-3 = d by omega, pow_two]
      omega
    have hmul : (d-2)*(d+2) = n+(D-4) := by
      have := congrArg (fun t : ℕ => t*(d+2)) (show d-2+2=d by omega)
      nlinarith [show D-4+4 = D by omega]
    apply good_pair hn (by omega : d-2+(d+2)=_) hmul (by omega)
    apply shift_coprime (r := 4) (by omega)
    have hu : (d-2).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    exact Or.inl (hu.mul_right hu)

lemma ordinary_value {n : ℕ} (hn : 3 ≤ n) (hns : ¬specialOrder n) :
    invariantEquals n (2*n-ceilTwiceSqrt (n+1)+1) := by
  by_cases hsmall : n < 5
  · have he : ceilTwiceSqrt (n+1) = n+1 := by
      apply ceiling_exact (by omega) <;> interval_cases n <;> decide
    exact ⟨cyclic_upper n hn, fun l hl => one_kind hn l (by omega)⟩
  let d := (ceilTwiceSqrt (n+1)+1)/2
  have hd : 2*d = ceilTwiceSqrt (n+1) ∨ 2*d = ceilTwiceSqrt (n+1)+1 := by
    unfold d; omega
  rcases hd with hd | hd
  · exact even_value (by omega) hns hd
  · have hsq := ceiling_square (n+1)
    have hd' : 0 < d := by omega
    have hprod : n < (d-1)*d := by
      have h₁ := congrArg (fun t : ℕ => t*t) hd
      have h₂ := congrArg (fun t : ℕ => t*d) (show d-1+1=d by omega)
      nlinarith
    have hc : ((d-1).gcd d).Coprime ((d-1)*d-n) := by
      apply shift_coprime (r := 1) (by omega)
      exact Or.inl (Nat.coprime_one_right _)
    exact good_pair (by omega) (by omega : d-1+d = _)
      (show (d-1)*d = n+((d-1)*d-n) by omega) (by omega) hc

theorem prove_claim_1 : Audit.A6964.claim_1 := by
  intro n hn
  exact ⟨special_value, ordinary_value hn⟩

end Sub.S9813
