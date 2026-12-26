import Mathlib
import Audit.A8662

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9850

def aux671Dot {k : ℕ} (a x : Fin (k + 1) → ZMod 2) : ZMod 2 :=
  ∑ i, a i * x i

theorem aux671_dot_zero_right {k : ℕ} (a : Fin (k + 1) → ZMod 2) :
    aux671Dot a 0 = 0 := by
  simp [aux671Dot]

theorem aux671_dot_add_right {k : ℕ} (a x y : Fin (k + 1) → ZMod 2) :
    aux671Dot a (x + y) = aux671Dot a x + aux671Dot a y := by
  simp [aux671Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem aux671_dot_smul_right {k : ℕ} (c : ZMod 2)
    (a x : Fin (k + 1) → ZMod 2) :
    aux671Dot a (c • x) = c * aux671Dot a x := by
  unfold aux671Dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.smul_apply, smul_eq_mul]
  ring

theorem aux671_dot_single_right {k : ℕ} (a : Fin (k + 1) → ZMod 2)
    (i : Fin (k + 1)) :
    aux671Dot a (Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2) = a i := by
  unfold aux671Dot
  simp [Pi.single_apply]

theorem aux671_dot_single_left {k : ℕ} (x : Fin (k + 1) → ZMod 2)
    (i : Fin (k + 1)) :
    aux671Dot (Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2) x = x i := by
  unfold aux671Dot
  simp [Pi.single_apply]

theorem aux671_pow_ge {k : ℕ} (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h := Nat.lt_two_pow_self (n := m)
  have h2 : 2 ^ (m + 2) = 4 * 2 ^ m := by
    rw [pow_add]
    norm_num
    ring
  omega

theorem aux671_card_fun {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι] :
    Fintype.card (ι → β) = (Fintype.card β) ^ (Fintype.card ι) := by
  simp [Fintype.card_pi]

theorem aux671_even_card {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  have hsum : ∑ _x ∈ s, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => f x) ?_ ?_ ?_ ?_
    · intro x _
      decide
    · intro x hx _
      exact hne x hx
    · intro x hx
      exact hmem x hx
    · intro x hx
      exact hinv x hx
  have hcast : (s.card : ZMod 2) = 0 := by
    simpa using hsum
  rw [even_iff_two_dvd]
  exact (CharP.cast_eq_zero_iff (ZMod 2) 2 s.card).mp hcast

theorem aux671_kernel {k : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → (Fin (k + 1) → ZMod 2)) (h : Fintype.card ι ≤ k) :
    ∃ v, v ≠ 0 ∧ ∀ i, aux671Dot (a i) v = 0 := by
  let L : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun x i => aux671Dot (a i) x
      map_add' := fun x y => funext fun i => aux671_dot_add_right (a i) x y
      map_smul' := fun c x => funext fun i => by
        simp [Pi.smul_apply, smul_eq_mul, aux671_dot_smul_right] }
  have hker : L.ker ≠ ⊥ := by
    intro hk
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hk
    have hle := LinearMap.finrank_le_finrank_of_injective (f := L) hinj
    rw [Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hle
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff L.ker).mp hker
  refine ⟨v, hv0, fun i => ?_⟩
  have hvL : L v = 0 := hv
  have hi := congrFun hvL i
  simpa [L] using hi

theorem aux671_mem_inter {n : ℕ} (S : Finset (Finset (Fin n)))
    (y : Fin n) :
    y ∈ Audit.A8662.interSet S ↔ ∀ B ∈ S, y ∈ B := by
  simp [Audit.A8662.interSet]

def aux671Member {k p r : ℕ}
    (q : (Fin (k + 1) → ZMod 2) × ZMod 2 × (Fin p → Bool)) :
    Finset ((Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r) :=
  ((Finset.univ.filter fun x => aux671Dot q.1 x = q.2.1).image Sum.inl) ∪
    ((Finset.univ.filter fun z : Fin p × Bool =>
      q.2.2 z.1 = true).image fun z => Sum.inr (Sum.inl z))

theorem aux671_mem_member {k p r : ℕ}
    (q : (Fin (k + 1) → ZMod 2) × ZMod 2 × (Fin p → Bool))
    (y : (Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r) :
    y ∈ aux671Member q ↔
      (∃ x, y = Sum.inl x ∧ aux671Dot q.1 x = q.2.1) ∨
        (∃ i b, y = Sum.inr (Sum.inl (i, b)) ∧ q.2.2 i = true) := by
  constructor
  · intro hy
    simp only [aux671Member, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨x, hx, rfl⟩ | ⟨⟨i, b⟩, hi, rfl⟩
    · exact Or.inl ⟨x, rfl, hx⟩
    · exact Or.inr ⟨i, b, rfl, hi⟩
  · rintro (⟨x, rfl, hx⟩ | ⟨i, b, rfl, hi⟩)
    · refine Finset.mem_union_left _ ?_
      refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_image.mpr ⟨(i, b), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ (i, b), hi⟩

theorem aux671_member_pair_mem {k p r : ℕ}
    (q : (Fin (k + 1) → ZMod 2) × ZMod 2 × (Fin p → Bool))
    (i : Fin p) :
    (Sum.inr (Sum.inl (i, true)) :
      (Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r) ∈
        aux671Member q ↔ q.2.2 i = true := by
  rw [aux671_mem_member]
  constructor
  · rintro (⟨x, hx, -⟩ | ⟨i', b, hi, htrue⟩)
    · cases hx
    · have hii : i' = i := by
        have h1 := Sum.inr.inj hi
        have h2 := Sum.inl.inj h1
        exact (Prod.mk.inj h2).1.symm
      rw [← hii]
      exact htrue
  · intro hi
    exact Or.inr ⟨i, true, rfl, hi⟩

theorem aux671_member_zero_mem {k p r : ℕ}
    (q : (Fin (k + 1) → ZMod 2) × ZMod 2 × (Fin p → Bool)) :
    (Sum.inl (0 : Fin (k + 1) → ZMod 2) :
      (Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r) ∈
        aux671Member q ↔ q.2.1 = 0 := by
  rw [aux671_mem_member]
  constructor
  · rintro (⟨x, hx, hdot⟩ | ⟨i, b, hi, -⟩)
    · have hx0 : x = 0 := (Sum.inl.inj hx).symm
      rw [hx0, aux671_dot_zero_right] at hdot
      exact hdot.symm
    · cases hi
  · intro hc
    refine Or.inl ⟨0, rfl, ?_⟩
    rw [aux671_dot_zero_right, hc]

theorem aux671_member_single_mem {k p r : ℕ}
    (q : (Fin (k + 1) → ZMod 2) × ZMod 2 × (Fin p → Bool))
    (i : Fin (k + 1)) :
    (Sum.inl (Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2) :
      (Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r) ∈
        aux671Member q ↔ q.1 i = q.2.1 := by
  rw [aux671_mem_member]
  constructor
  · rintro (⟨x, hx, hdot⟩ | ⟨j, b, hi, -⟩)
    · have hxi : x = Pi.single i (1 : ZMod 2) := (Sum.inl.inj hx).symm
      rw [hxi, aux671_dot_single_right] at hdot
      exact hdot
    · cases hi
  · intro hi
    refine Or.inl ⟨Pi.single i (1 : ZMod 2), rfl, ?_⟩
    rw [aux671_dot_single_right]
    exact hi

theorem aux671_member_injective {k p r : ℕ} :
    Function.Injective
      (aux671Member (k := k) (p := p) (r := r)) := by
  intro q q' h
  have hmem : ∀ y, y ∈ aux671Member q ↔ y ∈ aux671Member q' :=
    fun y => by rw [h]
  have hc : q.2.1 = q'.2.1 := by
    have h0 := hmem (Sum.inl (0 : Fin (k + 1) → ZMod 2))
    rw [aux671_member_zero_mem, aux671_member_zero_mem] at h0
    have hdec : ∀ u v : ZMod 2, (u = 0 ↔ v = 0) → u = v := by decide
    exact hdec _ _ h0
  have ha : q.1 = q'.1 := by
    funext i
    have hi := hmem
      (Sum.inl (Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2))
    rw [aux671_member_single_mem, aux671_member_single_mem, hc] at hi
    have hdec : ∀ u v c : ZMod 2, (u = c ↔ v = c) → u = v := by decide
    exact hdec _ _ _ hi
  have ht : q.2.2 = q'.2.2 := by
    funext i
    have hi := hmem (Sum.inr (Sum.inl (i, true)))
    rw [aux671_member_pair_mem, aux671_member_pair_mem] at hi
    cases h1 : q.2.2 i <;> cases h2 : q'.2.2 i <;> simp_all
  obtain ⟨a, c, t⟩ := q
  obtain ⟨a', c', t'⟩ := q'
  simp only [] at ha hc ht
  rw [ha, hc, ht]

def aux671Inv {k p r : ℕ} (v : Fin (k + 1) → ZMod 2) :
    ((Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r) →
      ((Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r)
  | Sum.inl x => Sum.inl (x + v)
  | Sum.inr (Sum.inl (i, b)) => Sum.inr (Sum.inl (i, !b))
  | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)

theorem aux671_inv_mem_member {k p r : ℕ} (v : Fin (k + 1) → ZMod 2)
    (q : (Fin (k + 1) → ZMod 2) × ZMod 2 × (Fin p → Bool))
    (hv : aux671Dot q.1 v = 0)
    (y : (Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r)
    (hy : y ∈ aux671Member q) :
    aux671Inv v y ∈ aux671Member q := by
  rw [aux671_mem_member] at hy ⊢
  rcases hy with ⟨x, rfl, hx⟩ | ⟨i, b, rfl, hi⟩
  · refine Or.inl ⟨x + v, rfl, ?_⟩
    rw [aux671_dot_add_right, hx, hv, add_zero]
  · exact Or.inr ⟨i, !b, rfl, hi⟩

theorem aux671_inv_inv {k p r : ℕ} (v : Fin (k + 1) → ZMod 2)
    (y : (Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r) :
    aux671Inv v (aux671Inv v y) = y := by
  cases y with
  | inl x =>
      show Sum.inl (x + v + v) = Sum.inl x
      congr 1
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  | inr y =>
      cases y with
      | inl z =>
          obtain ⟨i, b⟩ := z
          show Sum.inr (Sum.inl (i, !!b)) = Sum.inr (Sum.inl (i, b))
          rw [Bool.not_not]
      | inr j => rfl

theorem aux671_inv_ne_of_mem {k p r : ℕ} (v : Fin (k + 1) → ZMod 2)
    (hv : v ≠ 0)
    (q : (Fin (k + 1) → ZMod 2) × ZMod 2 × (Fin p → Bool))
    (y : (Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r)
    (hy : y ∈ aux671Member q) :
    aux671Inv v y ≠ y := by
  rw [aux671_mem_member] at hy
  rcases hy with ⟨x, rfl, -⟩ | ⟨i, b, rfl, -⟩
  · intro h
    have h1 : x + v = x := Sum.inl.inj h
    exact hv (add_eq_left.mp h1)
  · intro h
    have h1 := Sum.inr.inj h
    have h2 := Sum.inl.inj h1
    have h3 : (!b) = b := (Prod.mk.inj h2).2
    exact Bool.not_ne_self b h3

def aux671Member0 {k : ℕ} (a : Fin (k + 1) → ZMod 2) :
    Finset {x : Fin (k + 1) → ZMod 2 // x ≠ 0} :=
  Finset.univ.filter fun x => aux671Dot a x.val = 1

theorem aux671_member0_injective {k : ℕ} :
    Function.Injective (aux671Member0 (k := k)) := by
  intro a a' h
  funext i
  have hsingle :
      (Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2) ≠ 0 := by
    intro hz
    have hi := congrFun hz i
    simp at hi
  have hmem :
      (⟨Pi.single i (1 : ZMod 2), hsingle⟩ :
        {x : Fin (k + 1) → ZMod 2 // x ≠ 0}) ∈ aux671Member0 a ↔
      (⟨Pi.single i (1 : ZMod 2), hsingle⟩ :
        {x : Fin (k + 1) → ZMod 2 // x ≠ 0}) ∈ aux671Member0 a' := by
    rw [h]
  simp only [aux671Member0, Finset.mem_filter, Finset.mem_univ, true_and,
    aux671_dot_single_right] at hmem
  have hdec : ∀ u v : ZMod 2, (u = 1 ↔ v = 1) → u = v := by decide
  exact hdec _ _ hmem

def aux671Inv0 {k : ℕ} (v : Fin (k + 1) → ZMod 2)
    (x : {x : Fin (k + 1) → ZMod 2 // x ≠ 0}) :
    {x : Fin (k + 1) → ZMod 2 // x ≠ 0} :=
  if h : x.val = v then x
  else ⟨x.val + v, by
    intro hz
    apply h
    funext i
    have hi := congrFun hz i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    have hdec : ∀ u w : ZMod 2, u + w = 0 → u = w := by decide
    exact hdec _ _ hi⟩

theorem aux671_inv0_val_of_ne {k : ℕ} (v : Fin (k + 1) → ZMod 2)
    (x : {x : Fin (k + 1) → ZMod 2 // x ≠ 0}) (hx : x.val ≠ v) :
    (aux671Inv0 v x).val = x.val + v := by
  unfold aux671Inv0
  rw [dif_neg hx]

theorem aux671_inv0_mem {k : ℕ} (v a : Fin (k + 1) → ZMod 2)
    (hv : aux671Dot a v = 0)
    (x : {x : Fin (k + 1) → ZMod 2 // x ≠ 0})
    (hx : x ∈ aux671Member0 a) :
    aux671Inv0 v x ∈ aux671Member0 a := by
  have hdot : aux671Dot a x.val = 1 := by
    simpa [aux671Member0] using hx
  have hne : x.val ≠ v := by
    intro heq
    rw [heq, hv] at hdot
    exact one_ne_zero hdot.symm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [aux671_inv0_val_of_ne v x hne, aux671_dot_add_right, hdot, hv,
    add_zero]

theorem aux671_inv0_inv0_of_mem {k : ℕ} (v a : Fin (k + 1) → ZMod 2)
    (hv : aux671Dot a v = 0)
    (x : {x : Fin (k + 1) → ZMod 2 // x ≠ 0})
    (hx : x ∈ aux671Member0 a) :
    aux671Inv0 v (aux671Inv0 v x) = x := by
  have hdot : aux671Dot a x.val = 1 := by
    simpa [aux671Member0] using hx
  have hne : x.val ≠ v := by
    intro heq
    rw [heq, hv] at hdot
    exact one_ne_zero hdot.symm
  have hne2 : (aux671Inv0 v x).val ≠ v := by
    rw [aux671_inv0_val_of_ne v x hne]
    intro heq
    apply x.property
    have h1 : x.val + v = 0 + v := by rw [heq, zero_add]
    exact add_right_cancel h1
  apply Subtype.ext
  rw [aux671_inv0_val_of_ne v (aux671Inv0 v x) hne2,
    aux671_inv0_val_of_ne v x hne, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

theorem aux671_inv0_ne_of_mem {k : ℕ} (v a : Fin (k + 1) → ZMod 2)
    (hv0 : v ≠ 0) (hv : aux671Dot a v = 0)
    (x : {x : Fin (k + 1) → ZMod 2 // x ≠ 0})
    (hx : x ∈ aux671Member0 a) :
    aux671Inv0 v x ≠ x := by
  have hdot : aux671Dot a x.val = 1 := by
    simpa [aux671Member0] using hx
  have hne : x.val ≠ v := by
    intro heq
    rw [heq, hv] at hdot
    exact one_ne_zero hdot.symm
  intro heq
  have hval := congrArg Subtype.val heq
  rw [aux671_inv0_val_of_ne v x hne] at hval
  exact hv0 (add_eq_left.mp hval)

theorem aux671_main {n k : ℕ} (hk : 2 ≤ k) (hn : 2 ^ (k + 1) ≤ n) :
    ∃ A : Finset (Finset (Fin n)),
      Audit.A8662.strongKwiseEven n k A ∧
        ¬ Audit.A8662.kwiseEven n (k + 1) A ∧
          A.card = 2 ^ (n / 2 - (2 ^ k - k - 2)) := by
  set p := n / 2 - 2 ^ k with hp
  set r := n - 2 ^ (k + 1) - 2 * p with hr
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have hm : 2 ^ k ≤ n / 2 := by omega
  have hcardV : Fintype.card (Fin (k + 1) → ZMod 2) = 2 ^ (k + 1) := by
    simp [aux671_card_fun]
  have hcardX :
      Fintype.card ((Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r) = n := by
    simp [Fintype.card_sum, Fintype.card_prod, hcardV]
    omega
  let e : ((Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r) ≃ Fin n :=
    Fintype.equivOfCardEq (by rw [hcardX, Fintype.card_fin])
  have hinjA : Function.Injective
      (fun q : (Fin (k + 1) → ZMod 2) × ZMod 2 × (Fin p → Bool) =>
        (aux671Member (r := r) q).image e) :=
    fun q q' h => aux671_member_injective
      (Finset.image_injective e.injective h)
  refine ⟨Finset.univ.image
    (fun q : (Fin (k + 1) → ZMod 2) × ZMod 2 × (Fin p → Bool) =>
      (aux671Member (r := r) q).image e), ?_, ?_, ?_⟩
  · intro j hj1 hjk S hS hScard
    have hchoice : ∀ B : {B // B ∈ S},
        ∃ q, (aux671Member (r := r) q).image e = B.val := by
      intro B
      have hB := hS B.property
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hB
      exact hB
    choose qof hqof using hchoice
    have hcardι : Fintype.card {B // B ∈ S} ≤ k := by
      rw [Fintype.card_coe, hScard]
      exact hjk
    obtain ⟨v, hv0, hvdot⟩ :=
      aux671_kernel (fun B : {B // B ∈ S} => (qof B).1) hcardι
    have hzmem : ∀ (B : Finset (Fin n)) (hB : B ∈ S) (y : Fin n),
        y ∈ B → e.symm y ∈ aux671Member (r := r) (qof ⟨B, hB⟩) := by
      intro B hB y hy
      have hq : (aux671Member (r := r) (qof ⟨B, hB⟩)).image e = B :=
        hqof ⟨B, hB⟩
      rw [← hq] at hy
      simp only [Finset.mem_image] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have hzz : e.symm y = z := by
        rw [← hzy]
        simp
      rwa [hzz]
    let f : Fin n → Fin n := fun y => e (aux671Inv v (e.symm y))
    refine aux671_even_card (Audit.A8662.interSet S) f ?_ ?_ ?_
    · intro y hy
      rw [aux671_mem_inter] at hy ⊢
      intro B hB
      have hz := hzmem B hB y (hy B hB)
      have hinv := aux671_inv_mem_member v (qof ⟨B, hB⟩)
        (hvdot ⟨B, hB⟩) (e.symm y) hz
      show f y ∈ B
      have hq : (aux671Member (r := r) (qof ⟨B, hB⟩)).image e = B :=
        hqof ⟨B, hB⟩
      rw [← hq]
      exact Finset.mem_image.mpr ⟨aux671Inv v (e.symm y), hinv, rfl⟩
    · intro y _
      show f (f y) = y
      simp [f, aux671_inv_inv]
    · intro y hy hfy
      rw [aux671_mem_inter] at hy
      have hSne : S.Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨B0, hB0⟩ := hSne
      have hz := hzmem B0 hB0 y (hy B0 hB0)
      have hne := aux671_inv_ne_of_mem v hv0 (qof ⟨B0, hB0⟩)
        (e.symm y) hz
      apply hne
      have h2 := congrArg e.symm hfy
      simpa [f] using h2
  · intro hbad
    set S0 := Finset.univ.image
      (fun i : Fin (k + 1) =>
        (aux671Member (r := r)
          ((Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2), 0,
            fun _ => false)).image e) with hS0
    have hsub : S0 ⊆ Finset.univ.image
        (fun q : (Fin (k + 1) → ZMod 2) × ZMod 2 × (Fin p → Bool) =>
          (aux671Member (r := r) q).image e) := by
      intro B hB
      rw [hS0] at hB
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hB ⊢
      obtain ⟨i, rfl⟩ := hB
      exact ⟨(Pi.single i (1 : ZMod 2), 0, fun _ => false), rfl⟩
    have hcardS0 : S0.card = k + 1 := by
      rw [hS0, Finset.card_image_of_injective]
      · simp
      · intro i i' h
        have hparam := aux671_member_injective
          (Finset.image_injective e.injective h)
        have hsingle :
            (Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2) =
              Pi.single i' (1 : ZMod 2) :=
          congrArg Prod.fst hparam
        by_contra hne
        have hi := congrFun hsingle i
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi
        exact one_ne_zero hi
    have heven := hbad S0 hsub hcardS0
    have hzmem : ∀ (i : Fin (k + 1)) (y : Fin n),
        y ∈ Audit.A8662.interSet S0 →
          e.symm y ∈ aux671Member (r := r)
            ((Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2), 0,
              fun _ => false) := by
      intro i y hy
      rw [aux671_mem_inter] at hy
      have hyi := hy _ (by
        rw [hS0]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      simp only [Finset.mem_image] at hyi
      obtain ⟨z, hz, hzy⟩ := hyi
      have hzz : e.symm y = z := by
        rw [← hzy]
        simp
      rwa [hzz]
    have hinter : Audit.A8662.interSet S0 =
        {e (Sum.inl (0 : Fin (k + 1) → ZMod 2))} := by
      ext y
      constructor
      · intro hy
        have hz0 : e.symm y =
            Sum.inl (0 : Fin (k + 1) → ZMod 2) := by
          have hmem0 := hzmem ⟨0, by omega⟩ y hy
          rw [aux671_mem_member] at hmem0
          rcases hmem0 with ⟨x, hx, -⟩ | ⟨j, b, hj, hfalse⟩
          · rw [hx]
            congr 1
            funext i
            have hmem_i := hzmem i y hy
            rw [aux671_mem_member] at hmem_i
            rcases hmem_i with ⟨x', hx', hdot⟩ | ⟨j, b, hj, hfalse⟩
            · have hxx : x' = x := by
                have h1 : (Sum.inl x' :
                    (Fin (k + 1) → ZMod 2) ⊕ (Fin p × Bool) ⊕ Fin r) =
                    Sum.inl x := by rw [← hx', ← hx]
                exact Sum.inl.inj h1
              rw [hxx, aux671_dot_single_left] at hdot
              simpa using hdot
            · simp at hfalse
          · simp at hfalse
        have hy_eq : y = e (Sum.inl (0 : Fin (k + 1) → ZMod 2)) := by
          rw [← hz0]
          simp
        simp [hy_eq]
      · intro hy
        simp only [Finset.mem_singleton] at hy
        rw [hy, aux671_mem_inter]
        intro B hB
        rw [hS0] at hB
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hB
        obtain ⟨i, rfl⟩ := hB
        refine Finset.mem_image.mpr
          ⟨Sum.inl (0 : Fin (k + 1) → ZMod 2), ?_, rfl⟩
        rw [aux671_mem_member]
        exact Or.inl ⟨0, rfl, aux671_dot_zero_right _⟩
    rw [hinter] at heven
    simp only [Finset.card_singleton] at heven
    obtain ⟨t, ht⟩ := heven
    omega
  · rw [Finset.card_image_of_injective _ hinjA, Finset.card_univ]
    have hcardP :
        Fintype.card ((Fin (k + 1) → ZMod 2) × ZMod 2 ×
          (Fin p → Bool)) = 2 ^ (k + 2 + p) := by
      have h1 : Fintype.card ((Fin (k + 1) → ZMod 2) × ZMod 2 ×
          (Fin p → Bool)) = 2 ^ (k + 1) * 2 * 2 ^ p := by
        simp [Fintype.card_prod, aux671_card_fun, mul_assoc]
      rw [h1, ← pow_succ, ← pow_add]
    rw [hcardP]
    congr 1
    have hge := aux671_pow_ge hk
    omega

theorem aux671_boundary {n k : ℕ} (hk : 2 ≤ k)
    (hn : n = 2 ^ (k + 1) - 1) :
    ∃ A : Finset (Finset (Fin n)),
      Audit.A8662.strongKwiseEven n k A ∧
        ¬ Audit.A8662.kwiseEven n (k + 1) A ∧
          A.card = 2 ^ (n / 2 - (2 ^ k - k - 2)) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have hcardV : Fintype.card (Fin (k + 1) → ZMod 2) = 2 ^ (k + 1) := by
    simp [aux671_card_fun]
  have hcardX :
      Fintype.card {x : Fin (k + 1) → ZMod 2 // x ≠ 0} = n := by
    rw [Fintype.card_subtype]
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k + 1) → ZMod 2)))
      (p := fun x => x ≠ 0)
    have hnot : (Finset.univ.filter
        fun x : Fin (k + 1) → ZMod 2 => ¬x ≠ 0) = {0} := by
      ext x
      simp
    rw [hnot] at h
    simp only [Finset.card_singleton, Finset.card_univ, hcardV] at h
    omega
  let e : {x : Fin (k + 1) → ZMod 2 // x ≠ 0} ≃ Fin n :=
    Fintype.equivOfCardEq (by rw [hcardX, Fintype.card_fin])
  have hinjA : Function.Injective
      (fun a : Fin (k + 1) → ZMod 2 => (aux671Member0 a).image e) :=
    fun a a' h => aux671_member0_injective
      (Finset.image_injective e.injective h)
  refine ⟨Finset.univ.image
    (fun a : Fin (k + 1) → ZMod 2 => (aux671Member0 a).image e),
    ?_, ?_, ?_⟩
  · intro j hj1 hjk S hS hScard
    have hchoice : ∀ B : {B // B ∈ S},
        ∃ a, (aux671Member0 a).image e = B.val := by
      intro B
      have hB := hS B.property
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hB
      exact hB
    choose aof haof using hchoice
    have hcardι : Fintype.card {B // B ∈ S} ≤ k := by
      rw [Fintype.card_coe, hScard]
      exact hjk
    obtain ⟨v, hv0, hvdot⟩ := aux671_kernel aof hcardι
    have hzmem : ∀ (B : Finset (Fin n)) (hB : B ∈ S) (y : Fin n),
        y ∈ B → e.symm y ∈ aux671Member0 (aof ⟨B, hB⟩) := by
      intro B hB y hy
      have ha : (aux671Member0 (aof ⟨B, hB⟩)).image e = B :=
        haof ⟨B, hB⟩
      rw [← ha] at hy
      simp only [Finset.mem_image] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have hzz : e.symm y = z := by
        rw [← hzy]
        simp
      rwa [hzz]
    let f : Fin n → Fin n := fun y => e (aux671Inv0 v (e.symm y))
    refine aux671_even_card (Audit.A8662.interSet S) f ?_ ?_ ?_
    · intro y hy
      rw [aux671_mem_inter] at hy ⊢
      intro B hB
      have hz := hzmem B hB y (hy B hB)
      have hinv := aux671_inv0_mem v (aof ⟨B, hB⟩) (hvdot ⟨B, hB⟩)
        (e.symm y) hz
      show f y ∈ B
      have ha : (aux671Member0 (aof ⟨B, hB⟩)).image e = B :=
        haof ⟨B, hB⟩
      rw [← ha]
      exact Finset.mem_image.mpr ⟨aux671Inv0 v (e.symm y), hinv, rfl⟩
    · intro y hy
      rw [aux671_mem_inter] at hy
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨B0, hB0⟩ := hSne
      have hz := hzmem B0 hB0 y (hy B0 hB0)
      show f (f y) = y
      have h1 : aux671Inv0 v (aux671Inv0 v (e.symm y)) = e.symm y :=
        aux671_inv0_inv0_of_mem v (aof ⟨B0, hB0⟩) (hvdot ⟨B0, hB0⟩)
          (e.symm y) hz
      simp [f, h1]
    · intro y hy hfy
      rw [aux671_mem_inter] at hy
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨B0, hB0⟩ := hSne
      have hz := hzmem B0 hB0 y (hy B0 hB0)
      have hne := aux671_inv0_ne_of_mem v (aof ⟨B0, hB0⟩) hv0
        (hvdot ⟨B0, hB0⟩) (e.symm y) hz
      apply hne
      have h2 := congrArg e.symm hfy
      simpa [f] using h2
  · intro hbad
    set S0 := Finset.univ.image
      (fun i : Fin (k + 1) =>
        (aux671Member0
          (Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2)).image e)
      with hS0
    have hsub : S0 ⊆ Finset.univ.image
        (fun a : Fin (k + 1) → ZMod 2 => (aux671Member0 a).image e) := by
      intro B hB
      rw [hS0] at hB
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hB ⊢
      obtain ⟨i, rfl⟩ := hB
      exact ⟨Pi.single i (1 : ZMod 2), rfl⟩
    have hcardS0 : S0.card = k + 1 := by
      rw [hS0, Finset.card_image_of_injective]
      · simp
      · intro i i' h
        have hsingle :
            (Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2) =
              Pi.single i' (1 : ZMod 2) :=
          aux671_member0_injective
            (Finset.image_injective e.injective h)
        by_contra hne
        have hi := congrFun hsingle i
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi
        exact one_ne_zero hi
    have heven := hbad S0 hsub hcardS0
    have hone_ne :
        (fun _ : Fin (k + 1) => (1 : ZMod 2)) ≠ 0 := by
      intro hz
      have hi := congrFun hz ⟨0, by omega⟩
      simp at hi
    have hzmem : ∀ (i : Fin (k + 1)) (y : Fin n),
        y ∈ Audit.A8662.interSet S0 →
          e.symm y ∈ aux671Member0
            (Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2) := by
      intro i y hy
      rw [aux671_mem_inter] at hy
      have hyi := hy _ (by
        rw [hS0]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      simp only [Finset.mem_image] at hyi
      obtain ⟨z, hz, hzy⟩ := hyi
      have hzz : e.symm y = z := by
        rw [← hzy]
        simp
      rwa [hzz]
    have hinter : Audit.A8662.interSet S0 =
        {e ⟨fun _ : Fin (k + 1) => (1 : ZMod 2), hone_ne⟩} := by
      ext y
      constructor
      · intro hy
        have hz0 : e.symm y =
            ⟨fun _ : Fin (k + 1) => (1 : ZMod 2), hone_ne⟩ := by
          apply Subtype.ext
          funext i
          have hmem_i := hzmem i y hy
          have hdot : aux671Dot
              (Pi.single i (1 : ZMod 2) : Fin (k + 1) → ZMod 2)
              (e.symm y).val = 1 := by
            simpa [aux671Member0] using hmem_i
          rw [aux671_dot_single_left] at hdot
          simpa using hdot
        have hy_eq : y =
            e ⟨fun _ : Fin (k + 1) => (1 : ZMod 2), hone_ne⟩ := by
          rw [← hz0]
          simp
        simp [hy_eq]
      · intro hy
        simp only [Finset.mem_singleton] at hy
        rw [hy, aux671_mem_inter]
        intro B hB
        rw [hS0] at hB
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hB
        obtain ⟨i, rfl⟩ := hB
        refine Finset.mem_image.mpr
          ⟨⟨fun _ : Fin (k + 1) => (1 : ZMod 2), hone_ne⟩, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [aux671_dot_single_left]
    rw [hinter] at heven
    simp only [Finset.card_singleton] at heven
    obtain ⟨t, ht⟩ := heven
    omega
  · rw [Finset.card_image_of_injective _ hinjA, Finset.card_univ, hcardV]
    congr 1
    have hge := aux671_pow_ge hk
    have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
    omega

theorem prove_claim_5 : Audit.A8662.claim_5 := by
  intro n k hk hn
  by_cases h : 2 ^ (k + 1) ≤ n
  · exact aux671_main hk h
  · have hn2 : n = 2 ^ (k + 1) - 1 := by omega
    exact aux671_boundary hk hn2

end Sub.S9850
