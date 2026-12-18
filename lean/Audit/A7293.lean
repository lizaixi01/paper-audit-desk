import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7293

open Polynomial

noncomputable def pa_rootsDesc (f : ℝ[X]) : List ℝ := (f.roots.sort (· ≤ ·)).reverse

def pa_chainGe : List ℝ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b ≤ a ∧ pa_chainGe (b :: t)

def pa_zipAlt : List ℝ → List ℝ → List ℝ
  | [], v => v
  | u, [] => u
  | u1 :: us, v1 :: vs => u1 :: v1 :: pa_zipAlt us vs

noncomputable def pa_Interlaces (g f : ℝ[X]) : Prop :=
  (g = 0 ∧ f.Splits) ∨ (f = 0 ∧ g.Splits) ∨
    (g ≠ 0 ∧ f ≠ 0 ∧ f.Splits ∧ g.Splits ∧ 0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
      ((pa_rootsDesc g).length = (pa_rootsDesc f).length ∨
        (pa_rootsDesc g).length + 1 = (pa_rootsDesc f).length) ∧
      pa_chainGe (pa_zipAlt (pa_rootsDesc f) (pa_rootsDesc g)))

noncomputable def pa_InterlacingFam {q : ℕ} (f : Fin q → ℝ[X]) : Prop :=
  ∀ i j : Fin q, i < j → pa_Interlaces (f i) (f j)

noncomputable def pa_InterlacingSeq (f : ℕ → ℝ[X]) (N : ℕ) : Prop :=
  pa_InterlacingFam (fun k : Fin N => f k)

noncomputable def pa_toReal (p : ℕ[X]) : ℝ[X] := p.map (Nat.castRingHom ℝ)

noncomputable def pa_RealRooted (p : ℝ[X]) : Prop := p.Splits

def pa_augVal {m : ℕ} {s : ℕ → ℕ} (e : (i : Fin m) → Fin (s (i + 1))) : Fin (m + 1) → ℕ :=
  Fin.cons 0 (fun i => (e i : ℕ))

def pa_augSize (s : ℕ → ℕ) (m : ℕ) : Fin (m + 1) → ℕ :=
  Fin.cons 1 (fun i : Fin m => s (i + 1))

def pa_ratio {m : ℕ} {s : ℕ → ℕ} (e : (i : Fin m) → Fin (s (i + 1))) (i : Fin (m + 1)) : ℚ :=
  (pa_augVal e i : ℚ) / (pa_augSize s m i : ℚ)

def pa_ascCount {m : ℕ} {s : ℕ → ℕ} (e : (i : Fin m) → Fin (s (i + 1))) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => pa_ratio e i.castSucc < pa_ratio e i.succ)).card

def pa_colCount {m : ℕ} {s : ℕ → ℕ} (e : (i : Fin m) → Fin (s (i + 1))) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => pa_ratio e i.castSucc = pa_ratio e i.succ)).card

def pa_last {m : ℕ} {s : ℕ → ℕ} (e : (i : Fin m) → Fin (s (i + 1))) : ℕ :=
  if h : m = 0 then 0 else (e ⟨m - 1, by omega⟩ : ℕ)

noncomputable def pa_p (s : ℕ → ℕ) (m k : ℕ) : ℕ[X] := by
  classical
  exact (Finset.univ : Finset ((i : Fin m) → Fin (s (i + 1)))).sum (fun e =>
    if pa_last e = k then (1 + X) ^ pa_colCount e * X ^ pa_ascCount e else 0)

noncomputable def pa_ETilde (s : ℕ → ℕ) (n : ℕ) : ℕ[X] := by
  classical
  exact (Finset.univ : Finset ((i : Fin n) → Fin (s (i + 1)))).sum (fun e =>
    (1 + X) ^ (pa_colCount e + if pa_last e = 0 then 1 else 0) * X ^ pa_ascCount e)

def claim_1 : Prop :=
  ∀ (s : ℕ → ℕ) (n : ℕ), (∀ i, 1 ≤ i → i ≤ n → 0 < s i) → 1 ≤ n →
    (∀ m, 1 ≤ m → m ≤ n → pa_InterlacingSeq (fun k => pa_toReal (pa_p s m k)) (s m)) ∧
    pa_RealRooted (pa_toReal (pa_ETilde s n))

def claim_2 : Prop :=
  ∀ (s : ℕ → ℕ) (n : ℕ), 1 ≤ n → s 0 = 1 → (∀ i, 1 ≤ i → i ≤ n → 0 < s i) →
    pa_p s 1 0 = 1 + X ∧
    (∀ k, 1 ≤ k → k < s 1 → pa_p s 1 k = X) ∧
    (∀ m k, 1 ≤ m → m ≤ n → k < s m →
      (let t := (k * s (m - 1) + (s m - 1)) / s m
       (s m ∣ k * s (m - 1) →
          pa_p s m k = X * (∑ i ∈ Finset.range t, pa_p s (m - 1) i) + (1 + X) * pa_p s (m - 1) t +
                        ∑ i ∈ Finset.Ico (t + 1) (s n), pa_p s (m - 1) i) ∧
       (¬ s m ∣ k * s (m - 1) →
          pa_p s m k = X * (∑ i ∈ Finset.range t, pa_p s (m - 1) i) +
                        ∑ i ∈ Finset.Ico t (s m), pa_p s (m - 1) i)))
def claim_3 : Prop :=
  ∀ (p q : ℕ) (f : Fin q → ℝ[X]) (t : Fin p → ℕ) (a : Fin p → ℝ[X]),
    (ht : ∀ i, 1 ≤ t i ∧ t i ≤ q) →
    (∀ i j, i < j → t i ≤ t j) →
    (∀ i, a i = 1 ∨ a i = 1 + X) →
    (∀ i j, i < j → t i = t j → ¬ (a i = 1 + X ∧ a j = 1)) →
    (∀ j d, 0 ≤ (f j).coeff d) →
    pa_InterlacingFam f →
    pa_InterlacingFam (fun i : Fin p =>
      X * (∑ j ∈ Finset.univ.filter (fun j : Fin q => (j : ℕ) < t i - 1), f j) +
      a i * f ⟨t i - 1, by have h := ht i; omega⟩ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin q => t i ≤ (j : ℕ)), f j)
noncomputable def pa_permDes {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n =>
    if h : (i : ℕ) + 1 < n then π i > π ⟨(i : ℕ) + 1, h⟩ else False)).card

noncomputable def pa_eulerian (m : ℕ) : ℕ[X] :=
  ∑ π : Equiv.Perm (Fin m), X ^ pa_permDes π

noncomputable def pa_binomEulerian (n : ℕ) : ℕ[X] :=
  1 + X * ∑ m ∈ Finset.Ico 1 (n + 1), C (n.choose m) * pa_eulerian m

def claim_4 : Prop := ∀ n, 1 ≤ n → pa_RealRooted (pa_toReal (pa_binomEulerian n))
abbrev pa_ColPerm (n r : ℕ) : Type := Equiv.Perm (Fin n) × (Fin n → Fin r)

def pa_colVal {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin (n + 1)) : ℕ :=
  if h : (i : ℕ) < n then (π ⟨i, h⟩ : ℕ) else n

def pa_colColor {n r : ℕ} (c : Fin n → Fin r) (i : Fin (n + 1)) : ℕ :=
  if h : (i : ℕ) < n then (c ⟨i, h⟩ : ℕ) else 0

noncomputable def pa_colDes {n r : ℕ} (w : pa_ColPerm n r) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n =>
    pa_colColor w.2 i.succ > pa_colColor w.2 i.castSucc ∨
    (pa_colColor w.2 i.succ = pa_colColor w.2 i.castSucc ∧
      pa_colVal w.1 i.succ > pa_colVal w.1 i.castSucc))).card

noncomputable def pa_colExc {n r : ℕ} (w : pa_ColPerm n r) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n =>
    (i : ℕ) < (w.1 i : ℕ) ∨ (w.1 i = i ∧ (w.2 i : ℕ) ≠ 0))).card

def pa_isDer {n r : ℕ} (w : pa_ColPerm n r) : Prop := ∀ i : Fin n, ¬ (w.1 i = i ∧ (w.2 i : ℕ) = 0)

noncomputable def pa_AColored (n r : ℕ) : ℕ[X] := by
  classical
  exact ∑ w : pa_ColPerm n r, X ^ pa_colDes w

noncomputable def pa_dColored (n r : ℕ) : ℕ[X] := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w : pa_ColPerm n r => pa_isDer w), X ^ pa_colExc w

def pa_lastColor {n r : ℕ} (c : Fin n → Fin r) : ℕ :=
  if h : n = 0 then 0 else (c ⟨n - 1, by omega⟩ : ℕ)

def pa_valAt {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < n then (π ⟨k, h⟩ : ℕ) else 0

def pa_colAt {n r : ℕ} (c : Fin n → Fin r) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < n then (c ⟨k, h⟩ : ℕ) else 0

def pa_isBad {n r : ℕ} (w : pa_ColPerm n r) (i : Fin n) : Prop :=
  let j : ℕ := (w.1.symm i : ℕ) + 1
  (∀ k : ℕ, j < k → k ≤ n → pa_valAt w.1 j < pa_valAt w.1 k) ∧
  (∀ k : ℕ, j - 1 < k → k ≤ n → pa_valAt w.1 (j - 1) < pa_valAt w.1 k) ∧
  pa_colAt w.2 j = pa_colAt w.2 (j - 1)

noncomputable def pa_badCount {n r : ℕ} (w : pa_ColPerm n r) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => pa_isBad w i)).card
noncomputable def pa_dPlus (n r : ℕ) : ℕ[X] := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w : pa_ColPerm n r => pa_lastColor w.2 = 0 ∧ ∀ i, ¬ pa_isBad w i),
    X ^ pa_colDes w

noncomputable def pa_dMinus (n r : ℕ) : ℕ[X] := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w : pa_ColPerm n r => pa_lastColor w.2 ≠ 0 ∧ ∀ i, ¬ pa_isBad w i),
    X ^ pa_colDes w

noncomputable def pa_ATildePlus (n r : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (n.choose k) * (1 + X) ^ (n - k) * pa_dPlus k r

noncomputable def pa_ATildeMinus (n r : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (n.choose k) * (1 + X) ^ (n - k) * pa_dMinus k r

noncomputable def pa_ATildeColored (n r : ℕ) : ℕ[X] :=
  ∑ m ∈ Finset.range (n + 1), C (n.choose m) * X ^ (n - m) * pa_AColored m r

def claim_5 : Prop :=
  ∀ n r, 1 ≤ n → 2 ≤ r →
    pa_Interlaces (pa_toReal (pa_ATildePlus n r)) (pa_toReal (pa_ATildeMinus n r)) ∧
    pa_toReal (pa_ATildeColored n r) = pa_toReal (pa_ATildePlus n r) + pa_toReal (pa_ATildeMinus n r) ∧
    pa_RealRooted (pa_toReal (pa_ATildeColored n r))

def claim_6 : Prop :=
  ∀ n r, 1 ≤ n → 1 ≤ r →
    pa_ATildePlus n r =
      ∑ w ∈ Finset.univ.filter (fun w : pa_ColPerm n r => pa_lastColor w.2 = 0),
        (1 + X) ^ pa_badCount w * X ^ pa_colDes w ∧
    pa_ATildeMinus n r =
      ∑ w ∈ Finset.univ.filter (fun w : pa_ColPerm n r => pa_lastColor w.2 ≠ 0),
        (1 + X) ^ pa_badCount w * X ^ pa_colDes w

def pa_sColored (n r : ℕ) : ℕ → ℕ := fun i => if i = 0 then 1 else (n - i + 1) * r

def claim_7 : Prop :=
  ∀ n r, 1 ≤ n → 1 ≤ r →
    pa_ATildePlus n r = pa_p (pa_sColored n r) n 0 ∧
    pa_ATildeMinus n r = ∑ k ∈ Finset.Ico 1 r, pa_p (pa_sColored n r) n k ∧
    pa_ATildePlus n r = pa_ETilde (fun i => if i = 0 then 1 else (n - i + 1) * r) (n - 1)
noncomputable def pa_part (r i : ℕ) (p : ℝ[X]) : ℝ[X] :=
  p.sum fun m a => if m % r = i then monomial (m / r) a else 0

def claim_8 : Prop :=
  ∀ (r : ℕ) (f g : ℝ[X]), 1 ≤ r →
    (∀ d, 0 ≤ f.coeff d) → (∀ d, 0 ≤ g.coeff d) →
    (∑ j ∈ Finset.range (r + 1), X ^ j) * f = g →
    pa_InterlacingFam (fun i : Fin r => pa_part r (r - 1 - (i : ℕ)) f) →
    pa_InterlacingFam (fun i : Fin r => pa_part r (r - 1 - (i : ℕ)) g)

end Audit.A7293
