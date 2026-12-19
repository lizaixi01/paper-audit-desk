import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7734

open SimpleGraph Filter

abbrev Complete (m : ℕ) : SimpleGraph (Fin m) := ⊤
abbrev Bip (s t : ℕ) := completeBipartiteGraph (Fin s) (Fin t)
abbrev Gr (t : ℕ) := SimpleGraph (Fin t)

def admissible {t : ℕ} (G : Gr t) : Prop :=
  0 < t ∧ ∀ x, ∃ y, G.Adj x y

-- Unlabelled, not necessarily induced subgraphs, as in the introduction.
noncomputable def extremal {A B : Type} (T : SimpleGraph A) (H : SimpleGraph B)
    (n : ℕ) : ℝ :=
  ((sSup {m : ℕ | ∃ G : Gr n, H.Free G ∧ G.copyCount T = m} : ℕ) : ℝ)

def lowerOrder (f : ℕ → ℝ) (d : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ d ≤ f n

def sameOrder (f : ℕ → ℝ) (d : ℝ) : Prop :=
  lowerOrder f d ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ d

def upperLeading (f : ℕ → ℝ) (c d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ (c + ε) * (n : ℝ) ^ d

def lowerLeading (f : ℕ → ℝ) (c d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (c - ε) * (n : ℝ) ^ d ≤ f n

def leading (f : ℕ → ℝ) (c d : ℝ) : Prop :=
  upperLeading f c d ∧ lowerLeading f c d

def friends (k : ℕ) : SimpleGraph (Option (Fin k × Bool)) :=
  fromRel fun x y => x = none ∨ ∃ i b d, x = some (i,b) ∧ y = some (i,d)

def twoInside {t : ℕ} (G : Gr t) (S : Set (Fin t)) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ G.Adj x y ∧ G.Adj x z

def extended {t : ℕ} (G : Gr t) : Prop :=
  ∃ S, twoInside G S ∧ (∀ U, twoInside G U → U ⊆ S) ∧
    (S = ∅ ∨ ∃ k : ℕ, 0 < k ∧ Nonempty (SimpleGraph.Iso (G.induce S) (friends k)))

def book (s : ℕ) : SimpleGraph (Bool ⊕ Fin s) :=
  fromRel fun x _ => x.isLeft = true

-- Fixed vertices have tag none. All other vertices have one tag per copy.
abbrev Tagged {t : ℕ} (U : Set (Fin t)) (h : ℕ) :=
  {v : Fin t × Option (Fin h) // (v.1 ∈ U ↔ v.2 = none)}

def expand {t : ℕ} (T : Gr t) (U : Set (Fin t)) (h : ℕ) : SimpleGraph (Tagged U h) :=
  fromRel fun x y => T.Adj x.val.1 y.val.1 ∧
    (x.val.1 ∈ U ∨ y.val.1 ∈ U ∨ x.val.2 = y.val.2)

noncomputable def parts {t : ℕ} (T : Gr t) (U : Set (Fin t)) : ℕ :=
  Nat.card (T.induce Uᶜ).ConnectedComponent

def possiblePowers {t h : ℕ} (T : Gr t) (H : Gr h) : Set ℕ :=
  {m | ∃ U, H.Free (expand T U h) ∧ parts T U = m}

def covers {t : ℕ} (T : Gr t) (D : Finset (Sym2 (Fin t))) : Prop :=
  (↑D : Set (Sym2 (Fin t))) ⊆ T.edgeSet ∧ ∀ v : Fin t, ∃ e ∈ D, v ∈ e

def leastCover {t : ℕ} (T : Gr t) (D : Finset (Sym2 (Fin t))) : Prop :=
  covers T D ∧ ∀ E, covers T E → D.card ≤ E.card

def coverChoice {t h : ℕ} (T : Gr t) (H : Gr h) (D : Finset (Sym2 (Fin t))) : Prop :=
  ∃ U, H.Free (expand T U h) ∧ parts T U = D.card ∧
    ∀ C : (T.induce Uᶜ).ConnectedComponent, ∃! e, e ∈ D ∧
      ∃ x ∈ C.supp, x.val ∈ (e : Sym2 (Fin t))

def fullBlow {t : ℕ} (T : Gr t) (s : ℕ) : SimpleGraph (Fin t × Fin s) :=
  T.comap Prod.fst

noncomputable def lost (m s : ℕ) : ℝ := (m.choose 2 : ℝ) / s
noncomputable def powerK (m s : ℕ) : ℝ := (m : ℝ) - lost m s

def claim_1 : Prop :=
  ∀ (h : ℕ) (H : Gr h), admissible H →
    ((∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, extremal (Complete 3) H n ≤ c * n) ↔
      ∃ (q : ℕ) (G : Gr q), extended G ∧ H.IsContained G)

def claim_2 : Prop :=
  upperLeading (extremal (Complete 3) (cycleGraph 5)) (Real.sqrt 3 / 2) (3/2) ∧
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
    extremal (Complete 3) (cycleGraph (2*k+1)) n ≤
      (16 * ((k:ℝ)-1) / 3) * extremal (Complete 2) (cycleGraph (2*k)) ((n+1)/2)

def claim_3 : Prop :=
  ∀ s t : ℕ, 2 ≤ s → s ≤ t → (s-1).factorial + 1 ≤ t →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 2 ≤ m → 2*m-2 ≤ s →
      ∀ᶠ n : ℕ in atTop,
        c * (n:ℝ) ^ powerK m s ≤ extremal (Complete m) (Bip s t) n ∧
        extremal (Complete m) (Bip s t) n ≤ C * (n:ℝ) ^ powerK m s

def claim_4 : Prop :=
  ∀ t h : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (T : Gr t) (H : Gr h), admissible T → admissible H → T.IsTree → H.IsTree →
      ∀ m : ℕ, IsGreatest (possiblePowers T H) m →
        ∀ᶠ n : ℕ in atTop,
          c * (n:ℝ) ^ m ≤ extremal T H n ∧ extremal T H n ≤ C * (n:ℝ) ^ m

def claim_5 : Prop :=
  ∀ (t h : ℕ) (T : Gr t) (H : Gr h), admissible T → admissible H →
    T.IsBipartite → H.IsTree →
    let P := sameOrder (extremal T H) T.indepNum
    (P ↔ ∀ D, leastCover T D → coverChoice T H D) ∧
    (P ↔ ∃ D, leastCover T D ∧ coverChoice T H D)

def claim_6 : Prop :=
  ∀ (t h : ℕ) (T : Gr t) (H : Gr h), admissible T → admissible H →
    let B := ∃ s : ℕ, 0 < s ∧ H.IsContained (fullBlow T s)
    (lowerOrder (extremal T H) t ↔ ¬ B) ∧
    (B → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, extremal T H n ≤ (n:ℝ)^((t:ℝ)-ε))

def claim_7 : Prop :=
  ∀ (t h : ℕ) (H : Gr h), 2 ≤ t → admissible H →
    (lowerOrder (extremal (Complete t) H) t ↔ (t : ℕ∞) < H.chromaticNumber) ∧
    ∀ k : ℕ, H.chromaticNumber = k → t < k →
      leading (extremal (Complete t) H) (((k-1).choose t : ℝ) / ((k:ℝ)-1)^t) t

def claim_8 : Prop :=
  ∀ c : ℕ, 0 < c → ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) (G : Gr q), q ≤ n →
    (9 * (c:ℝ) - 15) * ((c:ℝ)+1) * n ≤ (G.copyCount (Complete 3) : ℝ) →
    (friends c).IsContained G

def claim_9 : Prop :=
  ∀ k : ℕ, 3 < k → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ G : Gr n,
    a * (n:ℝ) ^ (1 + 1 / ((k:ℝ)-1)) ≤ (G.copyCount (Complete 3) : ℝ) ∧
    ∀ i : ℕ, 4 ≤ i → i ≤ k → (cycleGraph i).Free G

def claim_10 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (n:ℝ) ^ (2 - ε) ≤ extremal (Complete 3) (book s) n ∧
    extremal (Complete 3) (book s) n ≤ ε * (n:ℝ)^2

def claim_11 : Prop :=
  ∀ m s t : ℕ, 2 ≤ m → m-1 ≤ s → s ≤ t →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      extremal (Complete m) (Bip s t) n ≤
        (1 / (m.factorial : ℝ) + ε) * ((t:ℝ)-1) ^ lost m s * (n:ℝ) ^ powerK m s

def claim_12 : Prop :=
  ∀ m s t : ℕ, 2 ≤ m → 2*m-2 ≤ s → (s-1).factorial + 1 ≤ t →
    lowerLeading (extremal (Complete m) (Bip s t)) (1 / (m.factorial : ℝ)) (powerK m s)

def claim_13 : Prop :=
  ∀ s t : ℕ, 2 ≤ s → (s-1).factorial + 1 ≤ t →
    sameOrder (extremal (Complete 3) (Bip s t)) (3 - 3 / (s:ℝ))

-- The printed factorial and binomial use the natural argument m-s.
def claim_14 : Prop :=
  ∀ m s t : ℕ, 2 ≤ m → 1 ≤ s → s ≤ t → m < t+s → s ≤ m →
    upperLeading (extremal (Complete m) (Bip s t))
      (((m-s).factorial : ℝ) * ((t:ℝ)-1)^(((s:ℝ)-1)/2) / m.factorial *
        ((t-1).choose (m-s) : ℝ))
      (((s:ℝ)+1)/2)

def claim_15 : Prop :=
  ∀ m t : ℕ, 1 < m-2 → m-2 < t → ∀ᶠ n : ℕ in atTop,
    (1/4:ℝ) * (m:ℝ) ^ (-4*(m:ℝ)/3) * (n:ℝ) ^ (4/3:ℝ) ≤
      extremal (Complete m) (Bip 2 t) n

def claim_16 : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    leading (extremal (Complete 3) (Bip 2 t)) ((1/6:ℝ) * ((t:ℝ)-1)^(3/2:ℝ)) (3/2)

noncomputable def bipPower (a b s : ℕ) : ℝ := (a:ℝ) + b - (a:ℝ) * b / s

noncomputable def bipFactor (a b s t : ℕ) : ℝ :=
  (((t-1).choose b : ℝ) ^ ((a:ℝ)/s)) /
    ((a.factorial:ℝ) * (b.factorial:ℝ) ^ (1 - (a:ℝ)/s))

def claim_17 : Prop :=
  (∀ a b s t : ℕ, 0 < a → a ≤ s → s ≤ t → a ≤ b → b < t →
    upperLeading (extremal (Bip a b) (Bip s t))
      (if a = b then bipFactor a b s t / 2 else bipFactor a b s t) (bipPower a b s)) ∧
  (∀ a b s t : ℕ, 0 < a → (a-1).factorial + 1 ≤ b → 2*b < s+1 → s ≤ t →
    sameOrder (extremal (Bip a b) (Bip s t)) (bipPower a b s))

-- It suffices to test vertex-induced subgraphs for degeneracy.
def sparseGraph {n : ℕ} (G : Gr n) (d : ℕ) : Prop :=
  ∀ S : Set (Fin n), S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d

-- A role map is the indexed partition. A proper copy has just one role-preserving labelling.
noncomputable def properCount {t n : ℕ} (T : Gr t) (G : Gr n) (p : Fin n → Fin t) : ℕ :=
  {f : T.Copy G | ∀ x, p (f x) = x}.ncard

def claim_18 : Prop :=
  ∀ t h d m : ℕ, 0 < t → 0 < h → 0 < d → 0 < m →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (T : Gr t) (G : Gr n) (p : Fin n → Fin t),
      0 < n → T.IsTree → sparseGraph G d →
      C * (n:ℝ) ^ (m-1) ≤ (properCount T G p : ℝ) →
      ∃ U, parts T U = m ∧ ∃ f : (expand T U h).Copy G, ∀ x, p (f x) = x.val.1

def claim_19 : Prop :=
  ∀ (t : ℕ) (T : Gr t), T.IsBipartite → (∀ x, ∃ y, T.Adj x y) →
    ∀ D, leastCover T D → T.indepNum = D.card

-- Binary words, finite stack alphabets, polynomial-time many-one reductions.
abbrev Bits := List Bool

def polynomialMap (f : Bits → Bits) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime id id f, ∀ k, Finite (M.tm.Γ k)

def delimit (x y : Bits) : Bits := List.replicate x.length true ++ [false] ++ x ++ y

def complementNP (L : Set Bits) : Prop :=
  ∃ (b : Polynomial ℕ) (v : Bits → Bool), polynomialMap (fun w => [v w]) ∧
    ∀ x, x ∉ L ↔ ∃ y : Bits, y.length ≤ b.eval x.length ∧ v (delimit x y) = true

noncomputable def graphBits {t : ℕ} (T : Gr t) : Bits := by
  classical
  exact List.replicate t true ++ [false] ++
    (List.ofFn fun i : Fin t => List.ofFn fun j : Fin t => decide (T.Adj i j)).flatten

def claim_20 : Prop :=
  ∀ L : Set Bits, complementNP L → ∃ r : Bits → Bits, polynomialMap r ∧
    ∀ x, ∃ (t h : ℕ) (T : Gr t) (H : Gr h),
      admissible T ∧ admissible H ∧ T.IsBipartite ∧ H.IsTree ∧
      r x = graphBits T ++ graphBits H ∧
      (x ∈ L ↔ sameOrder (extremal T H) T.indepNum)

-- This example works beyond every proposed large-n threshold.
theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  obtain ⟨n, hu, hn⟩ := ((h 1 (by decide)).and (eventually_ge_atTop 2)).exists
  obtain ⟨f⟩ := hu 2 (Complete 2) hn (by
    apply le_trans _ (Nat.cast_nonneg _)
    norm_num)
  have hh := Fintype.card_le_of_injective _ f.injective
  norm_num at hh

end Audit.A7734
