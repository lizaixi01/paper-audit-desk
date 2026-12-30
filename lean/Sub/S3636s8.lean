import Mathlib
import Audit.A3636
import Audit.A3636s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s8

open Audit.A3636 Audit.A3636s8

private lemma re_label {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    (B : Matrix W W ℂ) (z : W → ℂ) :
    hasEigenvalues (Matrix.reindex e.symm e.symm B) (fun i => z (e i)) ↔ rdRoots B z := by
  unfold hasEigenvalues rdRoots
  rw [Matrix.charpoly_reindex]
  rw [e.prod_comp (fun w => Polynomial.X - Polynomial.C (z w))]

private lemma transfer {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    {A : Matrix V V ℂ} {B : Matrix W W ℂ} {y : V → ℂ} {z : W → ℂ}
    (hm : ∀ a b, A a b = B (e a) (e b)) (hy : ∀ a, y a = z (e a))
    (h : hasEigenvalues A y) : rdRoots B z := by
  refine (re_label e B z).mp ?_
  have ma : A = Matrix.reindex e.symm e.symm B := Matrix.ext hm
  rwa [← ma, ← show y = (fun i => z (e i)) from funext hy]

private lemma relabel_pow {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (B : Matrix W W ℂ) (n : ℕ) (a b : V) :
    (Matrix.reindex e.symm e.symm B ^ n) a b = (B ^ n) (e a) (e b) := by
  change ((Matrix.reindexAlgEquiv ℂ ℂ e.symm B) ^ n) a b = _
  rw [← map_pow]
  rfl

private lemma roots_empty {W : Type} [Fintype W] [DecidableEq W] [IsEmpty W]
    (B : Matrix W W ℂ) (z : W → ℂ) : rdRoots B z := by
  have h : B = 0 := Subsingleton.elim _ _
  simp [rdRoots, h]

private lemma from_finite (h : Audit.A3636s8.claim_1) (I : Type)
    [Fintype I] [DecidableEq I] [Nonempty I] (X : I → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    (M : ∀ i, Matrix (X i) (X i) ℂ) (z : ∀ i, X i → ℂ)
    (hz : ∀ i, rdRoots (M i) (z i)) :
    (∀ k, rdRoots (rdMon M k) (fun u => ∏ i, z i (u i) ^ k i)) ∧
    ∀ (q : ℕ) (p : Fin q → I → ℕ),
      rdRoots (∑ a, rdMon M (p a)) (fun u => ∑ a, ∏ i, z i (u i) ^ p a i) := by
  let t := Fintype.card I
  let e : Fin t ≃ I := (Fintype.equivFin I).symm
  let n := fun i => Fintype.card (X (e i))
  let b : ∀ i : Fin t, Fin (n i) ≃ X (e i) := fun i => (Fintype.equivFin _).symm
  let E : (∀ i, Fin (n i)) ≃ (∀ j, X j) := Equiv.piCongr e b
  let A := fun i => Matrix.reindex (b i).symm (b i).symm (M (e i))
  let y := fun i x => z (e i) (b i x)
  have eig : ∀ i, hasEigenvalues (A i) (y i) :=
    fun i => (re_label (b i) (M (e i)) (z (e i))).mpr (hz _)
  obtain ⟨one,many⟩ := h t Fintype.card_pos n (fun i => Fintype.card_pos) A y eig
  have me (k : I → ℕ) (u v : ∀ i, Fin (n i)) :
      multiKronecker (fun i => A i ^ k (e i)) u v = rdMon M k (E u) (E v) := by
    unfold multiKronecker rdMon
    simp only [Matrix.of_apply]
    apply Fintype.prod_equiv e
    intro i
    simp only [A, E, Equiv.piCongr_apply_apply, relabel_pow]
  have ze (k : I → ℕ) (u : ∀ i, Fin (n i)) :
      (∏ i, y i (u i) ^ k (e i)) = ∏ j, z j (E u j) ^ k j := by
    apply Fintype.prod_equiv e
    intro i
    simp only [y, E, Equiv.piCongr_apply_apply]
  constructor
  · intro k
    exact transfer E (me k) (ze k) (one (fun i => k (e i)))
  · intro q p
    by_cases hq : q = 0
    · subst q
      simp [rdRoots, Matrix.charpoly_zero]
    refine transfer E ?_ ?_ (many q (Nat.pos_of_ne_zero hq) (fun a i => p a (e i)))
    · intro u v
      simp only [Matrix.sum_apply]
      exact Finset.sum_congr rfl (fun a _ => me (p a) u v)
    · intro u
      exact Finset.sum_congr rfl (fun a _ => ze (p a) u)

theorem solution : Audit.A3636.claim_8 ↔ Audit.A3636s8.claim_1 := by
  constructor
  · intro h t ht n _ A z hz
    let : NeZero t := ⟨Nat.ne_of_gt ht⟩
    obtain ⟨one,many⟩ := h (Fin t) (fun i => Fin (n i)) A z hz
    exact ⟨one, fun q _ p => many q p⟩
  · intro h I _ _ _ X _ _ M z hz
    by_cases hh : ∀ i, Nonempty (X i)
    · let : ∀ i, Nonempty (X i) := hh
      exact from_finite h I X M z hz
    · have : IsEmpty (∀ i, X i) := ⟨fun u => hh (fun i => ⟨u i⟩)⟩
      exact ⟨fun _ => roots_empty _ _, fun _ _ => roots_empty _ _⟩

end Sub.S3636s8
