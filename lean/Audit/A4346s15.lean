import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s15

abbrev paVertex (n : ℕ) := Fin n → Bool

def paFlip (n : ℕ) (i : Fin n) (x : paVertex n) : paVertex n :=
  fun j => if j = i then ! (x j) else x j

def paChar (n : ℕ) (S : Finset (Fin n)) (x : paVertex n) : ℝ :=
  (-1 : ℝ) ^ (S.filter (fun i => x i = true)).card

noncomputable def paFourier (n : ℕ) (f : paVertex n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : paVertex n, f x * paChar n S x) / (2 : ℝ) ^ n

noncomputable def paLevelWeight (n : ℕ) (f : paVertex n → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (paFourier n f S) ^ 2

noncomputable def paInflPlus (n : ℕ) (f : paVertex n → ℝ) (i : Fin n) : ℝ :=
  (2 : ℝ) * ((((Finset.univ : Finset (paVertex n)).filter (fun x => x i = false ∧ f x = 1 ∧ f (paFlip n i x) = -1)).card : ℝ) / (2 : ℝ) ^ n)

noncomputable def paInflMinus (n : ℕ) (f : paVertex n → ℝ) (i : Fin n) : ℝ :=
  (2 : ℝ) * ((((Finset.univ : Finset (paVertex n)).filter (fun x => x i = false ∧ f x = -1 ∧ f (paFlip n i x) = 1)).card : ℝ) / (2 : ℝ) ^ n)

noncomputable def paInflAt (n : ℕ) (f : paVertex n → ℝ) (i : Fin n) : ℝ :=
  paInflPlus n f i + paInflMinus n f i

noncomputable def paPosInfluence (n : ℕ) (f : paVertex n → ℝ) : ℝ :=
  ∑ i : Fin n, paInflPlus n f i

noncomputable def paNegInfluence (n : ℕ) (f : paVertex n → ℝ) : ℝ :=
  ∑ i : Fin n, paInflMinus n f i

noncomputable def paInfluence (n : ℕ) (f : paVertex n → ℝ) : ℝ :=
  paPosInfluence n f + paNegInfluence n f

def paBoolean (n : ℕ) (f : paVertex n → ℝ) : Prop :=
  ∀ x : paVertex n, f x = -1 ∨ f x = 1

def paSimplyRootedFn (n : ℕ) (f : paVertex n → ℝ) : Prop :=
  ∀ x : paVertex n, f x = -1 → ∃ i : Fin n, x i = true ∧
    ∀ y : paVertex n, y i = true → (∀ j : Fin n, y j = true → x j = true) → f y = -1

def paUnionClosed {n : ℕ} (G : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G

def paRooted {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∈ A ∧ ∀ B : Finset (Fin n), i ∈ B → B ⊆ A → B ∈ F

def paSimplyRooted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∃ i : Fin n, paRooted F A i

def paDegree {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (F.filter (fun A => i ∈ A)).card

def paUpperShadow (n : ℕ) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.biUnion (fun A => (Finset.univ \ A).image (fun i => insert i A))

def paLowerShadow {n : ℕ} (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  A.image (fun i => A.erase i)

def paC (n k : ℕ) (x : paVertex n) : ℝ :=
  if ∃ i : Fin n, i.val < k ∧ x i = true then -1 else 1

def paAdj (n : ℕ) (x y : paVertex n) : Prop :=
  ∃ i : Fin n, y = paFlip n i x

def paConnected (n : ℕ) (C : Finset (paVertex n)) : Prop :=
  C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C,
    Relation.ReflTransGen (fun a b => paAdj n a b ∧ a ∈ C ∧ b ∈ C) x y

def paIsComponent (n : ℕ) (V C : Finset (paVertex n)) : Prop :=
  C ⊆ V ∧ paConnected n C ∧
    ∀ D : Finset (paVertex n), C ⊆ D → D ⊆ V → paConnected n D → D = C

def claim_1 : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ (f : paVertex n → ℝ),
    paBoolean n f →
      let W : ℕ → ℝ := fun i => paLevelWeight n f i;
      paInfluence n f = ∑ i ∈ Finset.range (n + 1), (i : ℝ) * W i ∧
      (∑ i ∈ Finset.range (n + 1), (i : ℝ) * W i) ≥
        (∑ i ∈ Finset.range k, W i) +
          ∑ i ∈ (Finset.range (n + 1)).filter (fun i => k ≤ i), (k : ℝ) * W i ∧
      (∑ i ∈ Finset.range k, W i) +
          ∑ i ∈ (Finset.range (n + 1)).filter (fun i => k ≤ i), (k : ℝ) * W i =
        (k : ℝ) * (∑ i ∈ Finset.range (n + 1), W i) -
          ∑ i ∈ Finset.range k, ((k : ℝ) - (i : ℝ)) * W i ∧
      (k : ℝ) * (∑ i ∈ Finset.range (n + 1), W i) -
          ∑ i ∈ Finset.range k, ((k : ℝ) - (i : ℝ)) * W i =
        (k : ℝ) - ∑ i ∈ Finset.range k, ((k : ℝ) - (i : ℝ)) * W i

end Audit.A4346s15
