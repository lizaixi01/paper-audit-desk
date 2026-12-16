import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s4

noncomputable def maxMinT1 (n k : ℕ) (hkn : k + 1 ≤ n) (T : Finset (Fin n)) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun i : Fin (k + 1) => ⟨i.val, by omega⟩ ∈ T)

noncomputable def maxMinT2 (n k : ℕ) (hkn : k + 1 ≤ n) (T : Finset (Fin n)) :
    Finset (Fin (n - k - 1)) :=
  Finset.univ.filter (fun j : Fin (n - k - 1) => ⟨k + 1 + j.val, by omega⟩ ∈ T)

noncomputable def submatrixMinor {m₁ n₁ : ℕ} {E : Type} [CommRing E]
    (M : Matrix (Fin m₁) (Fin n₁) E) (I : Finset (Fin m₁)) (J : Finset (Fin n₁)) : E :=
  if h : I.card = J.card then
    (M.submatrix (fun idx : Fin I.card => (I.orderIsoOfFin rfl idx).1)
                 (fun jdx : Fin I.card => (J.orderIsoOfFin h.symm jdx).1)).det
  else 0

noncomputable def maxMinMatrix {F : Type} [Field F] {E : Type} [Field E] [Algebra F E]
    {m n k r : ℕ} (hkn : k + 1 ≤ n) (b : Module.Basis (Fin m) F E)
    (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) E)
    (σ : Finset (Fin (n - k - 1)) → Finset (Fin (n - k - 1)) → ℤ) :
    Matrix ({ J : Finset (Fin (n - k - 1)) // J.card = r } × Fin m)
           { T : Finset (Fin n) // T.card = r } F :=
  fun row col =>
    let J := row.1.1
    let i := row.2
    let T := col.1
    let T₁ := maxMinT1 n k hkn T
    let T₂ := maxMinT2 n k hkn T
    if T₂ ⊆ J then
      b.repr (((-1 : E) ^ (σ T₂ J)) * submatrixMinor R T₁ (J \ T₂)) i
    else 0

def initSubset (n r : ℕ) (hrn : r ≤ n) : { T : Finset (Fin n) // T.card = r } :=
  ⟨Finset.univ.map ⟨Fin.castLE hrn, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩,
   by simp⟩

def swapSubset (n r : ℕ) (hrn : r ≤ n) (i : Fin r) (j : Fin (n - r)) :
    { T : Finset (Fin n) // T.card = r } :=
  let i' : Fin n := ⟨i.val, by omega⟩
  let j' : Fin n := ⟨r + j.val, by omega⟩
  ⟨insert j' ((initSubset n r hrn).1.erase i'), by
    have hi : i' ∈ (initSubset n r hrn).1 := by
      simp only [initSubset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and]
      exact ⟨i, Fin.ext rfl⟩
    have hj : j' ∉ (initSubset n r hrn).1.erase i' := by
      intro hmem
      have hj0 := Finset.mem_of_mem_erase hmem
      simp only [initSubset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and] at hj0
      rcases hj0 with ⟨a, ha⟩
      have hval : a.val = r + j.val := congrArg Fin.val ha
      have ha_lt : a.val < r := a.isLt
      omega
    rw [Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hi, (initSubset n r hrn).2]
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i))⟩

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (E : Type) [Field E] [Algebra F E]
    (m n k r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) (hrn : r ≤ n) (hkn : k + 1 ≤ n)
    (α : E) (b : Module.Basis (Fin m) F E) (hb : ∀ i : Fin m, b i = α ^ (i : ℕ))
    (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) E)
    (σ : Finset (Fin (n - k - 1)) → Finset (Fin (n - k - 1)) → ℤ),
    let MaxMin := maxMinMatrix hkn b R σ
    MaxMin.rank = Nat.choose n r - 1 →
    ∃! v : { T : Finset (Fin n) // T.card = r } → F,
      MaxMin.mulVec v = 0 ∧
      v (initSubset n r hrn) = 1 ∧
      ∃! C : Matrix (Fin r) (Fin (n - r)) F,
        ∀ (i : Fin r) (j : Fin (n - r)),
          C i j = (-1 : F) ^ (r + i.val + 1) * v (swapSubset n r hrn i j)

end Audit.A3137s4
