import Mathlib
import Audit.A6913

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7615

open Audit.A6913



open scoped Pointwise

/-!
Core definitions and proofs for Morey-Villarreal (arXiv:1012.5329).
-/

/-- A clutter on a finite vertex type `V` with nonempty pairwise incomparable edges. -/
lemma Clutter.mem_ofGraph_edges_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Finset V) :
    e ∈ (Clutter.ofGraph G).edges ↔ ∃ u v, G.Adj u v ∧ e = {u, v} := by
  simp only [Clutter.ofGraph, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨u, v, huv, rfl⟩; exact ⟨u, v, huv, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩; exact ⟨u, v, huv, rfl⟩

noncomputable def monomialIdeal {V : Type*} (K : Type*) [Field K] (S : Set (V →₀ ℕ)) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun a => MvPolynomial.monomial a (1 : K)) '' S)

/-- An ideal of `MvPolynomial V K` is a monomial ideal. -/
noncomputable def finsetExp {V : Type*} [DecidableEq V] (e : Finset V) : V →₀ ℕ :=
  ∑ v ∈ e, Finsupp.single v 1

lemma finsetExp_apply {V : Type*} [DecidableEq V] (e : Finset V) (v : V) :
    finsetExp e v = if v ∈ e then 1 else 0 := by
  unfold finsetExp
  induction e using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hv : v = a
    · subst hv; simp [ha]
    · simp [Ne.symm hv, hv]

lemma finsetExp_le_iff {V : Type*} [DecidableEq V] (e : Finset V) (d : V →₀ ℕ) :
    finsetExp e ≤ d ↔ ∀ v ∈ e, 1 ≤ d v := by
  constructor
  · intro h v hv
    have := h v
    rw [finsetExp_apply, if_pos hv] at this
    exact this
  · intro h v
    rw [finsetExp_apply]
    split_ifs with hv
    · exact h v hv
    · exact Nat.zero_le _

lemma prod_X_eq_monomial_finsetExp {V : Type*} [DecidableEq V] (K : Type*) [Field K] (e : Finset V) :
    (∏ v ∈ e, (MvPolynomial.X v : MvPolynomial V K)) = MvPolynomial.monomial (finsetExp e) 1 := by
  induction e using Finset.induction_on with
  | empty => simp [finsetExp]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    congr 1
    unfold finsetExp
    rw [Finset.sum_insert ha]

/-- Edge ideal `I(C)` of a clutter `C` in `K[V]`. -/
lemma edgeIdeal_eq_monomialIdeal {V : Type*} [DecidableEq V] (K : Type*) [Field K] (C : Clutter V) :
    edgeIdeal K C = monomialIdeal K (finsetExp '' (C.edges : Set (Finset V))) := by
  unfold edgeIdeal monomialIdeal
  congr 1
  ext f
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨finsetExp e, ⟨e, he, rfl⟩, (prod_X_eq_monomial_finsetExp K e).symm⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, prod_X_eq_monomial_finsetExp K e⟩

/-- Edge ideal `I(G)` of a simple graph `G` in `K[V]`. -/
lemma varPrime_eq_monomialIdeal {V : Type*} (K : Type*) [Field K] (A : Finset V) :
    varPrime K A = monomialIdeal K ((fun v : V => Finsupp.single v 1) '' (A : Set V)) := by
  unfold varPrime monomialIdeal
  congr 1
  ext f
  simp only [Set.mem_image, Finset.mem_coe, MvPolynomial.X]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨Finsupp.single v 1, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩

/-- Maximal homogeneous ideal `m = (x_1, ..., x_n)` in `K[V]`. -/
lemma mem_monomialIdeal_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (f : MvPolynomial V K) :
    f ∈ monomialIdeal K S ↔ ∀ d ∈ f.support, ∃ a ∈ S, a ≤ d := by
  classical
  constructor
  · intro hf
    let J : Ideal (MvPolynomial V K) := {
      carrier := { g | ∀ d ∈ g.support, ∃ a ∈ S, a ≤ d }
      add_mem' := fun {g₁ g₂} h₁ h₂ d hd => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
        · exact h₁ d h
        · exact h₂ d h
      zero_mem' := fun d hd => by simp at hd
      smul_mem' := fun r {g} hg d hd => by
        obtain ⟨d₁, _, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r g hd)
        obtain ⟨a, haS, had₂⟩ := hg d₂ hd₂
        exact ⟨a, haS, had₂.trans le_add_self⟩
    }
    have hle : monomialIdeal K S ≤ J := by
      rw [monomialIdeal, Ideal.span_le]
      rintro _ ⟨a, haS, rfl⟩ d hd
      have hda : d = a := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      rw [hda]
      exact ⟨a, haS, le_refl a⟩
    exact hle hf
  · intro hf
    rw [f.as_sum]
    apply Ideal.sum_mem
    intro d hd
    obtain ⟨a, haS, had⟩ := hf d hd
    have hdecomp : MvPolynomial.monomial d (f.coeff d) =
        MvPolynomial.monomial (d - a) (f.coeff d) * MvPolynomial.monomial a 1 := by
      rw [MvPolynomial.monomial_mul, mul_one, tsub_add_cancel_of_le had]
    rw [hdecomp]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, haS, rfl⟩)

lemma monomial_mem_monomialIdeal_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (d : V →₀ ℕ) :
    MvPolynomial.monomial d (1 : K) ∈ monomialIdeal K S ↔ ∃ a ∈ S, a ≤ d := by
  rw [mem_monomialIdeal_iff]
  simp [MvPolynomial.support_monomial]

lemma monomial_mem_monomialIdeal_of_le {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    {S : Set (V →₀ ℕ)} {d₁ d₂ : V →₀ ℕ} (h : d₁ ≤ d₂)
    (h1 : MvPolynomial.monomial d₁ (1 : K) ∈ monomialIdeal K S) :
    MvPolynomial.monomial d₂ (1 : K) ∈ monomialIdeal K S := by
  rw [monomial_mem_monomialIdeal_iff] at h1 ⊢
  obtain ⟨a, haS, had⟩ := h1
  exact ⟨a, haS, had.trans h⟩

lemma mem_varPrime_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K] (A : Finset V) (f : MvPolynomial V K) :
    f ∈ varPrime K A ↔ ∀ d ∈ f.support, ∃ v ∈ A, 1 ≤ d v := by
  rw [varPrime_eq_monomialIdeal, mem_monomialIdeal_iff]
  constructor
  · intro h d hd
    obtain ⟨_, ⟨v, hvA, rfl⟩, hle⟩ := h d hd
    exact ⟨v, hvA, by simpa using hle v⟩
  · intro h d hd
    obtain ⟨v, hvA, hdv⟩ := h d hd
    refine ⟨Finsupp.single v 1, ⟨v, hvA, rfl⟩, ?_⟩
    intro w
    by_cases hvw : w = v
    · subst hvw; simpa using hdv
    · simp [Finsupp.single_apply, Ne.symm hvw]

lemma varPrime_isPrime {V : Type*} [DecidableEq V] (K : Type*) [Field K] (A : Finset V) :
    (varPrime K A).IsPrime := by
  let φ : MvPolynomial V K →ₐ[K] MvPolynomial V K :=
    MvPolynomial.aeval (fun v : V => if v ∈ A then (0 : MvPolynomial V K) else MvPolynomial.X v)
  have hker : RingHom.ker φ.toRingHom = varPrime K A := by
    ext f
    rw [RingHom.mem_ker, mem_varPrime_iff]
    change φ f = 0 ↔ _
    constructor
    · intro hf d hd
      by_contra hno
      push_neg at hno
      have hcoeff : (φ f).coeff d = f.coeff d := by
        have hsum : φ f = ∑ e ∈ f.support, MvPolynomial.C (f.coeff e) * ∏ v ∈ e.support, (if v ∈ A then (0 : MvPolynomial V K) else MvPolynomial.X v) ^ (e v) := by
          conv_lhs => rw [f.as_sum]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro e _
          rw [MvPolynomial.monomial_eq, map_mul]
          congr 1
          · exact MvPolynomial.aeval_C _ _
          · rw [Finsupp.prod, map_prod]
            apply Finset.prod_congr rfl
            intro v _
            rw [map_pow]
            congr 1
            exact MvPolynomial.aeval_X _ _
        rw [hsum, MvPolynomial.coeff_sum]
        have hterm : ∀ e ∈ f.support,
            (MvPolynomial.C (f.coeff e) * ∏ v ∈ e.support, (if v ∈ A then (0 : MvPolynomial V K) else MvPolynomial.X v) ^ (e v)).coeff d =
            if e = d then f.coeff d else 0 := by
          intro e _
          by_cases hA : ∃ v ∈ A, 1 ≤ e v
          · obtain ⟨v, hvA, hev⟩ := hA
            have hvsupp : v ∈ e.support := Finsupp.mem_support_iff.mpr (by omega)
            have hprod0 : (∏ u ∈ e.support, (if u ∈ A then (0 : MvPolynomial V K) else MvPolynomial.X u) ^ (e u)) = 0 := by
              apply Finset.prod_eq_zero hvsupp
              rw [if_pos hvA, zero_pow (by omega)]
            rw [hprod0, mul_zero, MvPolynomial.coeff_zero]
            have hne : e ≠ d := by
              intro heq; subst heq; exact absurd hev (not_le.mpr (hno v hvA))
            simp [hne]
          · push Not at hA
            have hprod : (∏ u ∈ e.support, (if u ∈ A then (0 : MvPolynomial V K) else MvPolynomial.X u) ^ (e u)) =
                MvPolynomial.monomial e 1 := by
              rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
              apply Finset.prod_congr rfl
              intro u hu
              have huA : u ∉ A := by
                intro hmem
                have := hA u hmem
                have := Finsupp.mem_support_iff.mp hu
                omega
              rw [if_neg huA]
            rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
            split_ifs with hed
            · subst hed; rfl
            · rfl
        rw [Finset.sum_congr rfl hterm]
        simp [hd]
      rw [hf, MvPolynomial.coeff_zero] at hcoeff
      exact (MvPolynomial.mem_support_iff.mp hd) hcoeff.symm
    · intro hf
      rw [f.as_sum, map_sum]
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨v, hvA, hdv⟩ := hf d hd
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      have hprod0 : (∏ u ∈ d.support, φ ((MvPolynomial.X u) ^ (d u))) = 0 := by
        have hv_mem : v ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
        apply Finset.prod_eq_zero hv_mem
        rw [map_pow]
        have hX : φ (MvPolynomial.X v) = 0 := by simp [φ, hvA]
        rw [hX, zero_pow (by omega)]
      rw [hprod0, mul_zero]
  rw [← hker]
  exact RingHom.ker_isPrime φ.toRingHom

lemma monomialIdeal_pow {V : Type*} [DecidableEq V] {K : Type*} [Field K] (S : Set (V →₀ ℕ)) (t : ℕ) :
    (monomialIdeal K S) ^ t =
      monomialIdeal K { b : V →₀ ℕ | ∃ l : List (V →₀ ℕ), l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by
  classical
  induction t with
  | zero =>
    rw [pow_zero]
    ext f
    rw [mem_monomialIdeal_iff, Ideal.one_eq_top]
    simp only [Submodule.mem_top, true_iff]
    intro d _
    exact ⟨0, ⟨[], rfl, (by simp), rfl⟩, fun _ => Nat.zero_le _⟩
  | succ t ih =>
    rw [pow_succ, ih]
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro f hf g hg
      rw [mem_monomialIdeal_iff] at hf hg ⊢
      intro d hd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hd)
      obtain ⟨b, ⟨l, hlen, hlS, rfl⟩, hbd₁⟩ := hf d₁ hd₁
      obtain ⟨a, haS, had₂⟩ := hg d₂ hd₂
      refine ⟨a + l.sum, ⟨a :: l, by simp [hlen], ?_, by simp⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact haS
        · exact hlS x hx'
      · rw [add_comm]
        exact add_le_add hbd₁ had₂
    · rw [monomialIdeal, Ideal.span_le]
      rintro _ ⟨b, ⟨l, hlen, hlS, rfl⟩, rfl⟩
      cases l with
      | nil => simp at hlen
      | cons a l' =>
        simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hlen ⊢
        rw [add_comm, ← mul_one (1 : K), ← MvPolynomial.monomial_mul]
        apply Ideal.mul_mem_mul
        · rw [monomial_mem_monomialIdeal_iff]
          exact ⟨l'.sum, ⟨l', hlen, fun x hx => hlS x (List.mem_cons_of_mem a hx), rfl⟩, le_refl _⟩
        · rw [monomial_mem_monomialIdeal_iff]
          exact ⟨a, hlS a List.mem_cons_self, le_refl _⟩

lemma monomial_mem_monomialIdeal_pow_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (t : ℕ) (d : V →₀ ℕ) :
    MvPolynomial.monomial d (1 : K) ∈ (monomialIdeal K S) ^ t ↔
      ∃ l : List (V →₀ ℕ), l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum ≤ d := by
  rw [monomialIdeal_pow, monomial_mem_monomialIdeal_iff]
  constructor
  · rintro ⟨_, ⟨l, hlen, hlS, rfl⟩, hle⟩; exact ⟨l, hlen, hlS, hle⟩
  · rintro ⟨l, hlen, hlS, hle⟩; exact ⟨l.sum, ⟨l, hlen, hlS, rfl⟩, hle⟩

lemma mem_colon_monomial_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (d : V →₀ ℕ) (r : MvPolynomial V K) :
    r ∈ (monomialIdeal K S).colon {MvPolynomial.monomial d (1 : K)} ↔
      ∀ e ∈ r.support, MvPolynomial.monomial (e + d) (1 : K) ∈ monomialIdeal K S := by
  classical
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_monomialIdeal_iff]
  constructor
  · intro h e he
    rw [monomial_mem_monomialIdeal_iff]
    have hcoeff : (r * MvPolynomial.monomial d (1 : K)).coeff (e + d) = r.coeff e := by
      rw [MvPolynomial.coeff_mul_monomial', if_pos le_add_self, add_tsub_cancel_right, mul_one]
    have hsupp : e + d ∈ (r * MvPolynomial.monomial d (1 : K)).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact MvPolynomial.mem_support_iff.mp he
    exact h (e + d) hsupp
  · intro h u hu
    obtain ⟨e, he, d', hd', rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r _ hu)
    have hd'eq : d' = d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
    rw [hd'eq]
    exact (monomial_mem_monomialIdeal_iff S (e + d)).mp (h e he)

lemma colon_monomial_eq_varPrime_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (d : V →₀ ℕ) (A : Finset V) :
    (monomialIdeal K S).colon {MvPolynomial.monomial d (1 : K)} = varPrime K A ↔
      (∀ v ∈ A, MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) ∈ monomialIdeal K S) ∧
      (∀ e : V →₀ ℕ, (∀ v ∈ A, e v = 0) → MvPolynomial.monomial (d + e) (1 : K) ∉ monomialIdeal K S) := by
  constructor
  · intro heq
    constructor
    · intro v hvA
      have hXv : (MvPolynomial.X v : MvPolynomial V K) ∈ varPrime K A :=
        Ideal.subset_span ⟨v, hvA, rfl⟩
      rw [← heq, Submodule.mem_colon_singleton, smul_eq_mul] at hXv
      have hmul : (MvPolynomial.X v : MvPolynomial V K) * MvPolynomial.monomial d 1 =
          MvPolynomial.monomial (d + Finsupp.single v 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
      rwa [hmul] at hXv
    · intro e heA hmem
      have h1 : MvPolynomial.monomial e (1 : K) ∈ (monomialIdeal K S).colon {MvPolynomial.monomial d 1} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul, one_mul, add_comm]
        exact hmem
      rw [heq, mem_varPrime_iff] at h1
      have hesupp : e ∈ (MvPolynomial.monomial e (1 : K)).support := by simp
      obtain ⟨v, hvA, hge⟩ := h1 e hesupp
      have := heA v hvA
      omega
  · rintro ⟨h1, h2⟩
    ext r
    rw [mem_colon_monomial_iff, mem_varPrime_iff]
    constructor
    · intro hr e he
      by_contra hno
      push_neg at hno
      have he0 : ∀ v ∈ A, e v = 0 := fun v hvA => Nat.lt_one_iff.mp (hno v hvA)
      have hm := hr e he
      rw [add_comm] at hm
      exact h2 e he0 hm
    · intro hr e he
      obtain ⟨v, hvA, hge⟩ := hr e he
      have hle : d + Finsupp.single v 1 ≤ e + d := by
        intro w
        rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hw : v = w
        · subst hw; simp; omega
        · simp [hw]
      exact monomial_mem_monomialIdeal_of_le hle (h1 v hvA)

lemma mem_associatedPrimes_quotient_iff {R : Type*} [CommRing R] [IsNoetherianRing R]
    (J p : Ideal R) :
    p ∈ associatedPrimes R (R ⧸ J) ↔ p.IsPrime ∧ ∃ f : R, p = J.colon {f} := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  constructor
  · rintro ⟨hp, x, hx⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨hp, f, ?_⟩
    rw [hx]
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    have hsmul : r • Ideal.Quotient.mk J f = Ideal.Quotient.mk J (r * f) := by
      rw [Algebra.smul_def, map_mul]; rfl
    rw [hsmul, Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨hp, f, hf⟩
    refine ⟨hp, Ideal.Quotient.mk J f, ?_⟩
    rw [hf]
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    have hsmul : r • Ideal.Quotient.mk J f = Ideal.Quotient.mk J (r * f) := by
      rw [Algebra.smul_def, map_mul]; rfl
    rw [hsmul, Ideal.Quotient.eq_zero_iff_mem]

/-- Helper: Lexicographic order on `V ->0 Nat` via an equivalence `V ≃ Fin n`. -/
theorem prove_claim_1 : Audit.A6913.claim_1 := by
  intro V _ _ K _ G _ t P ht _ _ _ Ia _ Pa N1 P1 N2 I1 d hd_supp hd_deg hcolon x hxP1 P1' P2' hP2'sub hP2'min
  set R := MvPolynomial V K
  set I := graphEdgeIdeal K G
  set P' := P1' ∪ P2'
  -- Step 1: Find y ∈ Pa adjacent to x
  have hxy_ex : ∃ y ∈ Pa, G.Adj x y := by
    rcases Finset.mem_union.mp hxP1 with hxPa | hxN1
    · obtain ⟨hxP, y, hyP, hxy⟩ := (Finset.mem_filter.mp hxPa).2
      have hyPa : y ∈ Pa := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyP, x, hxP, hxy.symm⟩
      exact ⟨y, hyPa, hxy⟩
    · obtain ⟨y, hyPa, hyx⟩ := (Finset.mem_filter.mp hxN1).2
      exact ⟨y, hyPa, hyx.symm⟩
  obtain ⟨y, hyPa, hxy⟩ := hxy_ex
  have hyP1 : y ∈ P1 := Finset.mem_union_left N1 hyPa
  -- Step 2: Notice I1 ≤ I
  have hI1_le_I : I1 ≤ I := by
    dsimp only [I1, I, graphEdgeIdeal]
    rw [edgeIdeal, edgeIdeal, Ideal.span_le]
    rintro _ ⟨e, he, rfl⟩
    exact Ideal.subset_span ⟨e, (Finset.mem_filter.mp he).1, rfl⟩
  have hI1pow_le_all : ∀ k : ℕ, I1 ^ k ≤ I ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Submodule.mul_le]
      intro r hr s hs
      exact Ideal.mul_mem_mul (ih hr) (hI1_le_I hs)
  have hI1pow_le : I1 ^ t ≤ I ^ t := hI1pow_le_all t
  -- Step 3: For every u ∈ P1, monomial (d + single u 1) 1 ∈ I^t
  have hdu_mem : ∀ u ∈ P1, MvPolynomial.monomial (d + Finsupp.single u 1) (1 : K) ∈ I ^ t := by
    intro u huP1
    have hXu : (MvPolynomial.X u : R) ∈ varPrime K P1 := Ideal.subset_span ⟨u, huP1, rfl⟩
    rw [← hcolon, Submodule.mem_colon_singleton, smul_eq_mul] at hXu
    have hmul : (MvPolynomial.X u : R) * MvPolynomial.monomial d (1 : K) =
        MvPolynomial.monomial (d + Finsupp.single u 1) (1 : K) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
    rw [hmul] at hXu
    exact hI1pow_le hXu
  -- Step 4: For every edge u-v of G, monomial (single u 1 + single v 1) 1 ∈ I
  have hedge_mem : ∀ u v : V, G.Adj u v →
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : K) ∈ I := by
    intro u v huv
    have hpair : ({u, v} : Finset V) ∈ (Clutter.ofGraph G).edges :=
      (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨u, v, huv, rfl⟩
    have h1 : MvPolynomial.monomial (finsetExp ({u, v} : Finset V)) (1 : K) ∈ I := by
      rw [← prod_X_eq_monomial_finsetExp K ({u, v} : Finset V)]
      exact Ideal.subset_span ⟨{u, v}, hpair, rfl⟩
    have hexp : finsetExp ({u, v} : Finset V) = Finsupp.single u 1 + Finsupp.single v 1 := by
      rw [finsetExp, Finset.sum_pair (G.ne_of_adj huv)]
    rwa [hexp] at h1
  -- Step 5: Construct witness monomial c'' = d + single x 1 + single y 1 + finsetExp (univ \ P')
  set M := finsetExp (Finset.univ \ P')
  set d'' := d + Finsupp.single x 1 + Finsupp.single y 1 + M
  set S : Set (V →₀ ℕ) := finsetExp '' ((Clutter.ofGraph G).edges : Set (Finset V))
  have hIS : I = monomialIdeal K S := edgeIdeal_eq_monomialIdeal K (Clutter.ofGraph G)
  have hIpow : I ^ (t + 1) = monomialIdeal K { b | ∃ l : List (V →₀ ℕ),
      l.length = t + 1 ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by
    rw [hIS, monomialIdeal_pow]
  rw [mem_associatedPrimes_quotient_iff]
  refine ⟨varPrime_isPrime K P', MvPolynomial.monomial d'' (1 : K), ?_⟩
  rw [hIpow, eq_comm, colon_monomial_eq_varPrime_iff]
  constructor
  · -- Show for every v ∈ P', monomial (d'' + single v 1) 1 ∈ I^(t+1)
    intro v hvP'
    rw [← hIpow]
    rcases Finset.mem_union.mp hvP' with hvP1' | hvP2'
    · rcases Finset.mem_union.mp hvP1' with hvP1 | hvNx
      · -- v ∈ P1: (d + single v 1) ∈ I^t, (single x 1 + single y 1) ∈ I
        have h1 : MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) *
            MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y 1) (1 : K) ∈ I ^ (t + 1) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul (hdu_mem v hvP1) (hedge_mem x y hxy)
        rw [MvPolynomial.monomial_mul_monomial, mul_one] at h1
        have hle : (d + Finsupp.single v 1) + (Finsupp.single x 1 + Finsupp.single y 1) ≤ d'' + Finsupp.single v 1 := by
          intro w
          simp only [d'', Finsupp.add_apply]
          omega
        rw [hIpow] at h1 ⊢
        exact monomial_mem_monomialIdeal_of_le hle h1
      · -- v ∈ N(x): (d + single y 1) ∈ I^t, (single x 1 + single v 1) ∈ I
        have hxv : G.Adj x v := (Finset.mem_filter.mp hvNx).2
        have h1 : MvPolynomial.monomial (d + Finsupp.single y 1) (1 : K) *
            MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single v 1) (1 : K) ∈ I ^ (t + 1) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul (hdu_mem y hyP1) (hedge_mem x v hxv)
        rw [MvPolynomial.monomial_mul_monomial, mul_one] at h1
        have hle : (d + Finsupp.single y 1) + (Finsupp.single x 1 + Finsupp.single v 1) ≤ d'' + Finsupp.single v 1 := by
          intro w
          simp only [d'', Finsupp.add_apply]
          omega
        rw [hIpow] at h1 ⊢
        exact monomial_mem_monomialIdeal_of_le hle h1
    · -- v ∈ P2': since P2' is a MINIMAL vertex cover of G[V \ P1'], v has a neighbor w ∈ V \ P'
      have hnotvc : ¬ (inducedSubgraphClutter G (Finset.univ \ P1')).IsVertexCover (P2'.erase v) := by
        intro hvc
        have heq := hP2'min.2 (P2'.erase v) hvc (Finset.erase_subset v P2')
        have hv_in : v ∈ P2'.erase v := heq.symm ▸ hvP2'
        exact (Finset.mem_erase.mp hv_in).1 rfl
      unfold Clutter.IsVertexCover at hnotvc
      push Not at hnotvc
      obtain ⟨e, he, hdisj⟩ := hnotvc
      have heG := (Finset.mem_filter.mp he).1
      have hesub := (Finset.mem_filter.mp he).2
      obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G e).mp heG
      have hvc_e := hP2'min.1 {u, w} he
      obtain ⟨z, hz⟩ := hvc_e
      rw [Finset.mem_inter] at hz
      have hzv : z = v := by
        by_contra hne
        have : z ∈ P2'.erase v ∩ {u, w} := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hz.1⟩, hz.2⟩
        rw [hdisj] at this
        exact Finset.notMem_empty z this
      rw [hzv] at hz
      -- The other endpoint of {u, w} is adjacent to v, lies in V \ P1', and is NOT in P2'
      have hother : ∃ w' ∈ Finset.univ \ P', G.Adj v w' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.2 with hvu | hvw
        · refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwP' => ?_⟩, hvu ▸ huw⟩
          rcases Finset.mem_union.mp hwP' with hwP1' | hwP2'
          · exact (Finset.mem_sdiff.mp (hesub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))).2 hwP1'
          · have hne : w ≠ v := (G.ne_of_adj (hvu ▸ huw)).symm
            have : w ∈ P2'.erase v ∩ {u, w} := Finset.mem_inter.mpr
              ⟨Finset.mem_erase.mpr ⟨hne, hwP2'⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩
            rw [hdisj] at this
            exact Finset.notMem_empty w this
        · refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huP' => ?_⟩, (hvw ▸ huw).symm⟩
          rcases Finset.mem_union.mp huP' with huP1' | huP2'
          · exact (Finset.mem_sdiff.mp (hesub (Finset.mem_insert_self u {w}))).2 huP1'
          · have hne : u ≠ v := G.ne_of_adj (hvw ▸ huw)
            have : u ∈ P2'.erase v ∩ {u, w} := Finset.mem_inter.mpr
              ⟨Finset.mem_erase.mpr ⟨hne, huP2'⟩, Finset.mem_insert_self u {w}⟩
            rw [hdisj] at this
            exact Finset.notMem_empty u this
      obtain ⟨w', hw'compl, hvw'⟩ := hother
      have h1 : MvPolynomial.monomial (d + Finsupp.single y 1) (1 : K) *
          MvPolynomial.monomial (Finsupp.single v 1 + Finsupp.single w' 1) (1 : K) ∈ I ^ (t + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (hdu_mem y hyP1) (hedge_mem v w' hvw')
      rw [MvPolynomial.monomial_mul_monomial, mul_one] at h1
      have hle : (d + Finsupp.single y 1) + (Finsupp.single v 1 + Finsupp.single w' 1) ≤ d'' + Finsupp.single v 1 := by
        intro a
        simp only [d'', M, Finsupp.add_apply, finsetExp_apply, Finsupp.single_apply]
        by_cases ha : w' = a
        · subst ha; simp [hw'compl]; omega
        · simp [ha]; omega
      rw [hIpow] at h1 ⊢
      exact monomial_mem_monomialIdeal_of_le hle h1
  · -- Show for every e supported outside P', monomial (d'' + e) 1 ∉ I^(t+1)
    intro e heP' hmem
    rw [← hIpow, hIS, monomial_mem_monomialIdeal_pow_iff] at hmem
    obtain ⟨l, hlen, hlS, hle⟩ := hmem
    -- Every edge in l must be contained in P'
    have hl_in_P' : ∀ a ∈ l, ∀ v : V, v ∉ P' → a v = 0 := by
      intro a hal v hvnotP'
      obtain ⟨edge, hedge, rfl⟩ := hlS a hal
      obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G edge).mp hedge
      by_contra hne0
      have hv_mem : v ∈ ({u, w} : Finset V) := by
        by_contra hnot
        rw [finsetExp_apply, if_neg hnot] at hne0
        exact hne0 rfl
      -- The other vertex z of {u, w} is adjacent to v and has 1 <= (d'' + e) z
      have hother : ∃ z : V, G.Adj v z ∧ 1 ≤ (d'' + e) z := by
        have ha_le : finsetExp ({u, w} : Finset V) ≤ d'' + e := by
          have hl_ge : ∀ L : List (V →₀ ℕ), ∀ b ∈ L, b ≤ L.sum := by
            intro L
            induction L with
            | nil => intro _ h; simp at h
            | cons x xs ih =>
              intro b hb
              rw [List.sum_cons]
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact le_self_add
              · exact (ih b hb').trans le_add_self
          exact (hl_ge l _ hal).trans hle
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with hvu | hvw
        · have hw_in : w ∈ ({u, w} : Finset V) := by simp
          exact ⟨w, hvu ▸ huw, (finsetExp_le_iff ({u, w} : Finset V) (d'' + e)).mp ha_le w hw_in⟩
        · have hu_in : u ∈ ({u, w} : Finset V) := by simp
          exact ⟨u, (hvw ▸ huw).symm, (finsetExp_le_iff ({u, w} : Finset V) (d'' + e)).mp ha_le u hu_in⟩
      obtain ⟨z, hvz, hzpos⟩ := hother
      -- If z ∉ P', then {v, z} is an edge in V \ P1' not covered by P2', contradiction!
      by_cases hzP' : z ∈ P'
      · -- z ∈ P' ⇒ e z = 0 and M z = 0, so z ∈ Pa ∪ {x, y} = Pa ∪ {x}
        have hez : e z = 0 := heP' z hzP'
        have hMz : M z = 0 := by simp [M, finsetExp_apply, hzP']
        have hsum_z : (d'' + e) z = d z + (Finsupp.single x 1) z + (Finsupp.single y 1) z := by
          simp only [d'', Finsupp.add_apply, hez, hMz, add_zero]
        have hz_cases : z ∈ Pa ∨ z = x := by
          by_cases hdz : d z ≠ 0
          · exact Or.inl (hd_supp z hdz)
          · push Not at hdz
            rw [hdz, zero_add] at hsum_z
            by_cases hzx : z = x
            · exact Or.inr hzx
            · by_cases hzy : z = y
              · exact Or.inl (hzy ▸ hyPa)
              · simp only [Finsupp.single_apply, Ne.symm hzx, Ne.symm hzy, ↓reduceIte, add_zero] at hsum_z
                omega
        rcases hz_cases with hzPa | hzx
        · -- z ∈ Pa ⇒ v ∈ N1 ⊆ P1 ⊆ P1' ⊆ P'
          have hvN1 : v ∈ N1 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, z, hzPa, hvz.symm⟩
          exact hvnotP' (Finset.mem_union_left P2' (Finset.mem_union_left _ (Finset.mem_union_right Pa hvN1)))
        · -- z = x ⇒ v ∈ N(x) ⊆ P1' ⊆ P'
          have hvNx : v ∈ Finset.univ.filter (fun w => G.Adj x w) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hzx ▸ hvz.symm⟩
          exact hvnotP' (Finset.mem_union_left P2' (Finset.mem_union_right P1 hvNx))
      · -- Both v and z are outside P', so both are outside P1' and outside P2'
        have hv_not_P1' : v ∉ P1' := fun h => hvnotP' (Finset.mem_union_left P2' h)
        have hz_not_P1' : z ∉ P1' := fun h => hzP' (Finset.mem_union_left P2' h)
        have hvz_edge : ({v, z} : Finset V) ∈ (inducedSubgraphClutter G (Finset.univ \ P1')).edges := by
          refine Finset.mem_filter.mpr ⟨(Clutter.mem_ofGraph_edges_iff G _).mpr ⟨v, z, hvz, rfl⟩, ?_⟩
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_not_P1'⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_not_P1'⟩
        obtain ⟨q, hq⟩ := hP2'min.1 {v, z} hvz_edge
        rw [Finset.mem_inter] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq.2 with rfl | rfl
        · exact hvnotP' (Finset.mem_union_right P1' hq.1)
        · exact hzP' (Finset.mem_union_right P1' hq.1)
    -- Sum coordinates over P': LHS = 2 * (t + 1), RHS <= (2 * t - 1) + 2 = 2 * t + 1
    have hlhs : ∑ v ∈ P', l.sum v = 2 * (t + 1) := by
      have hsum_list : ∀ L : List (V →₀ ℕ),
          (∀ a ∈ L, a ∈ S) → (∀ a ∈ L, ∀ v, v ∉ P' → a v = 0) →
          ∑ v ∈ P', L.sum v = 2 * L.length := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons a as ihas =>
          intro haS ha0
          rw [List.sum_cons, List.length_cons]
          have hsplit : ∑ v ∈ P', (a + as.sum) v = (∑ v ∈ P', a v) + ∑ v ∈ P', as.sum v := by
            simp_rw [Finsupp.add_apply]; rw [Finset.sum_add_distrib]
          rw [hsplit, ihas (fun b hb => haS b (List.mem_cons_of_mem a hb))
            (fun b hb => ha0 b (List.mem_cons_of_mem a hb))]
          obtain ⟨edge, hedge, rfl⟩ := haS a List.mem_cons_self
          obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G edge).mp hedge
          have huP' : u ∈ P' := by
            by_contra hnot
            have := ha0 _ List.mem_cons_self u hnot
            simp [finsetExp_apply] at this
          have hwP' : w ∈ P' := by
            by_contra hnot
            have := ha0 _ List.mem_cons_self w hnot
            simp [finsetExp_apply] at this
          have ha_sum : ∑ v ∈ P', finsetExp ({u, w} : Finset V) v = 2 := by
            simp_rw [finsetExp_apply]
            rw [Finset.sum_boole, Nat.cast_id]
            have hfilt : P'.filter (fun v => v ∈ ({u, w} : Finset V)) = {u, w} := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · exact fun h => h.2
              · rintro (rfl | rfl) <;> simp [huP', hwP']
            rw [hfilt, Finset.card_pair (G.ne_of_adj huw)]
          omega
      rw [hsum_list l hlS hl_in_P', hlen]
    have hrhs : ∑ v ∈ P', l.sum v ≤ 2 * t + 1 := by
      have h1 : ∑ v ∈ P', l.sum v ≤ ∑ v ∈ P', (d'' + e) v := Finset.sum_le_sum fun v _ => hle v
      have h2 : ∑ v ∈ P', (d'' + e) v =
          (∑ v ∈ P', d v) + (∑ v ∈ P', Finsupp.single x 1 v) + (∑ v ∈ P', Finsupp.single y 1 v) := by
        have hterm : ∀ v ∈ P', (d'' + e) v = d v + Finsupp.single x 1 v + Finsupp.single y 1 v := by
          intro v hvP'
          have hMz : M v = 0 := by simp [M, finsetExp_apply, hvP']
          have hez : e v = 0 := heP' v hvP'
          simp [d'', Finsupp.add_apply, hMz, hez]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hd_sum : ∑ v ∈ P', d v ≤ ∑ v : V, d v := Finset.sum_le_sum_of_subset (Finset.subset_univ P')
      have hx_sum : ∑ v ∈ P', Finsupp.single x 1 v ≤ 1 := by
        calc ∑ v ∈ P', Finsupp.single x 1 v ≤ ∑ v : V, Finsupp.single x 1 v :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ P')
          _ = 1 := by simp [Finsupp.single_apply]
      have hy_sum : ∑ v ∈ P', Finsupp.single y 1 v ≤ 1 := by
        calc ∑ v ∈ P', Finsupp.single y 1 v ≤ ∑ v : V, Finsupp.single y 1 v :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ P')
          _ = 1 := by simp [Finsupp.single_apply]
      omega
    omega

end Sub.S7615
