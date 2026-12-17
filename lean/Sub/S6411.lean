import Audit.A4037
import Audit.A4037s109

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6411

private def c109_elemEquiv : Audit.A4037.GcFour ≃ Audit.A4037s109.GF4 :=
  (QuadraticAlgebra.equivProd (1 : ZMod 2) 1).symm

private lemma c109_elemEquiv_eq_zero (p : Audit.A4037.GcFour) :
    c109_elemEquiv p = 0 ↔ p = 0 := by
  rcases p with ⟨a, b⟩
  constructor
  · intro h
    have hre : a = 0 := congrArg QuadraticAlgebra.re h
    have him : b = 0 := congrArg QuadraticAlgebra.im h
    exact Prod.ext hre him
  · intro h
    rw [h]
    rfl

private def c109_wordMap {m : ℕ} (w : Audit.A4037.GcWord (Audit.A4037.gcBinaryWord m)) :
    (Fin m → ZMod 2) → Audit.A4037s109.GF4 :=
  fun v => c109_elemEquiv (w v)

private lemma c109_wordMap_inj {m : ℕ} :
    Function.Injective (c109_wordMap (m := m)) := by
  intro w₁ w₂ h
  funext v
  exact c109_elemEquiv.injective (congrFun h v)

private lemma c109_weight_eq {m : ℕ} (w : Audit.A4037.GcWord (Audit.A4037.gcBinaryWord m)) :
    Audit.A4037s109.hammingWeight (c109_wordMap w) = Audit.A4037.gcWeight w := by
  unfold Audit.A4037s109.hammingWeight Audit.A4037.gcWeight Audit.A4037.gcSupport
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, c109_wordMap, ne_eq,
    c109_elemEquiv_eq_zero]

private def c109_addToLin {m : ℕ}
    (f : Audit.A4037.gcBinaryWord m ≃+ Audit.A4037.gcBinaryWord m) :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun := f
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv
  map_add' := f.map_add
  map_smul' := by
    intro r x
    fin_cases r
    · change f (0 • x) = (0 : ZMod 2) • f x
      rw [zero_smul, zero_smul, map_zero]
    · change f (1 • x) = (1 : ZMod 2) • f x
      rw [one_smul, one_smul]

private lemma c109_gm_formula (x y : ZMod 2) (c : Audit.A4037s109.GF4) :
    Audit.A4037s109.embed2 x + Audit.A4037s109.omega4 * Audit.A4037s109.embed2 y + c =
      ⟨x + c.re, y + c.im⟩ := by
  revert x y c
  decide

private lemma c109_gmVec_eq {m : ℕ}
    (f : Audit.A4037.gcBinaryWord m ≃+ Audit.A4037.gcBinaryWord m)
    (a : Fin m → ZMod 2) (c : Audit.A4037s109.GF4) :
    Audit.A4037s109.gmVec (c109_addToLin f) a c =
      c109_wordMap (Audit.A4037.qfrSimplexForm f a c.re c.im) := by
  funext v
  exact c109_gm_formula (Audit.A4037.gcBinaryDot a v) (Audit.A4037.gcBinaryDot (f a) v) c

private lemma c109_gmCode_eq_image {m : ℕ}
    (f : Audit.A4037.gcBinaryWord m ≃+ Audit.A4037.gcBinaryWord m) :
    Audit.A4037s109.gmCode (c109_addToLin f) =
      (Audit.A4037.qfrSimplexEnumerated f).image c109_wordMap := by
  ext u
  simp only [Audit.A4037s109.gmCode, Finset.mem_image, Audit.A4037.qfrSimplexEnumerated,
    Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨a, c⟩, _, rfl⟩
    refine ⟨Audit.A4037.qfrSimplexPacked f (a, (c.re, c.im)), ⟨(a, (c.re, c.im)), rfl⟩, ?_⟩
    exact (c109_gmVec_eq f a c).symm
  · rintro ⟨w, ⟨⟨a, s, t⟩, rfl⟩, rfl⟩
    refine ⟨(a, ⟨s, t⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    exact c109_gmVec_eq f a ⟨s, t⟩

private noncomputable def c109_ev (x y : ℚ) : MvPolynomial (Fin 2) ℕ →+* ℚ :=
  MvPolynomial.eval₂Hom (Nat.castRingHom ℚ) ![x, y]

private lemma c109_ev_weightEnum {m : ℕ}
    (f : Audit.A4037.gcBinaryWord m ≃+ Audit.A4037.gcBinaryWord m) (x y : ℚ) :
    c109_ev x y (Audit.A4037s109.weightEnum (Audit.A4037s109.gmCode (c109_addToLin f))) =
      ∑ w ∈ Audit.A4037.qfrSimplexEnumerated f,
        x ^ (2 ^ m - Audit.A4037.gcWeight w) * y ^ Audit.A4037.gcWeight w := by
  unfold Audit.A4037s109.weightEnum
  rw [map_sum, c109_gmCode_eq_image f, Finset.sum_image (fun a _ b _ h => c109_wordMap_inj h)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
    simp [ZMod.card]
  rw [hcard, c109_weight_eq w]
  simp [c109_ev]

private lemma c109_ev_rhs (m : ℕ) (x y : ℚ) :
    c109_ev x y
      (MvPolynomial.X 0 ^ (2 ^ m) +
        MvPolynomial.C (4 * (2 ^ m - 1)) *
          MvPolynomial.X 0 ^ (2 ^ (m - 2)) * MvPolynomial.X 1 ^ (3 * 2 ^ (m - 2)) +
        MvPolynomial.C 3 * MvPolynomial.X 1 ^ (2 ^ m)) =
      x ^ (2 ^ m) + 4 * (2 ^ m - 1) * x ^ (2 ^ (m - 2)) * y ^ (3 * 2 ^ (m - 2)) +
        3 * y ^ (2 ^ m) := by
  have h1 : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
  simp only [c109_ev, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  change x ^ 2 ^ m +
      ((4 : ℕ) : ℚ) * (((2 ^ m - 1 : ℕ) : ℚ)) * x ^ 2 ^ (m - 2) * y ^ (3 * 2 ^ (m - 2)) +
      ((3 : ℕ) : ℚ) * y ^ 2 ^ m = _
  rw [Nat.cast_sub h1]
  push_cast
  rfl

theorem solution : Audit.A4037.claim_109 ↔ Audit.A4037s109.claim_1 := by
  constructor
  · intro h m hm fL hf
    have h0 : 0 < m := by omega
    have hf' : ∀ a : Audit.A4037.gcBinaryWord m, fL.toAddEquiv a = a → a = 0 := by
      intro a ha
      by_contra hne
      exact hf a hne ha
    have hlin : c109_addToLin fL.toAddEquiv = fL := by
      ext v
      rfl
    have hq : ∀ x y : ℚ,
        c109_ev x y (Audit.A4037s109.weightEnum (Audit.A4037s109.gmCode fL)) =
          c109_ev x y
            (MvPolynomial.X 0 ^ (2 ^ m) +
              MvPolynomial.C (4 * (2 ^ m - 1)) *
                MvPolynomial.X 0 ^ (2 ^ (m - 2)) * MvPolynomial.X 1 ^ (3 * 2 ^ (m - 2)) +
              MvPolynomial.C 3 * MvPolynomial.X 1 ^ (2 ^ m)) := by
      intro x y
      rw [← hlin, c109_ev_weightEnum, c109_ev_rhs]
      exact h m fL.toAddEquiv h0 hf' x y
    apply MvPolynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective
    apply MvPolynomial.funext
    intro v
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    simpa [c109_ev, MvPolynomial.eval_map] using hq (v 0) (v 1)
  · intro h m f hm hf x y
    have hm2 : 2 ≤ m := Audit.A4037.qfrMinSimplexLength f hm hf
    have hf' : ∀ a : Fin m → ZMod 2, a ≠ 0 → c109_addToLin f a ≠ a := by
      intro a hne ha
      exact hne (hf a ha)
    have hpoly := h m hm2 (c109_addToLin f) hf'
    have hev := congrArg (c109_ev x y) hpoly
    rw [c109_ev_weightEnum, c109_ev_rhs] at hev
    exact hev

end Sub.S6411
