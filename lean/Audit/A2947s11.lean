import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s11

abbrev PaperBaseRing := MvPolynomial (Fin 4) ℚ
abbrev PaperField := FractionRing PaperBaseRing

noncomputable def paperCoord (i : Fin 4) : PaperField :=
  algebraMap PaperBaseRing PaperField (MvPolynomial.X i)

noncomputable def paperP1 : PaperField := paperCoord (0 : Fin 4)
noncomputable def paperP2 : PaperField := paperCoord (1 : Fin 4)
noncomputable def paperQ1 : PaperField := paperCoord (2 : Fin 4)
noncomputable def paperQ2 : PaperField := paperCoord (3 : Fin 4)

noncomputable def paperQInt (n : ℕ) : PaperField :=
  Finset.sum (Finset.range n) (fun i : ℕ =>
    paperQ1 ^ (n - 1 - i) * paperQ2 ^ i)

noncomputable def paperQFact (n : ℕ) : PaperField :=
  Finset.prod (Finset.range n) (fun i : ℕ => paperQInt (i + 1))

noncomputable def paperQBinom (n : ℕ) (k : Fin (n + 1)) : PaperField :=
  paperQFact n / (paperQFact (k.val) * paperQFact (n - k.val))

def paperStatS1 (n : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun ab : Fin n × Fin n =>
    ab.1 < ab.2 ∧ π (ab.1) < π (ab.2) ∧
      (Finset.univ.filter (fun c : Fin n =>
        ab.1 < c ∧ c < ab.2 ∧ π (ab.2) < π (c))).card = 0)).card

def paperStatS2 (n : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun ab : Fin n × Fin n =>
    ab.1 < ab.2 ∧ π (ab.2) < π (ab.1) ∧
      (Finset.univ.filter (fun c : Fin n =>
        ab.1 < c ∧ c < ab.2 ∧ π (ab.1) < π (c))).card = 0)).card

def paperStatT1 (n : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun abc : Fin n × (Fin n × Fin n) =>
    let a := abc.1
    let b := abc.2.1
    let c := abc.2.2
    a < b ∧ b < c ∧ π (a) < π (c) ∧ π (c) < π (b) ∧
      (Finset.univ.filter (fun d : Fin n =>
        ((a < d ∧ d < b) ∨ (b < d ∧ d < c)) ∧ π (b) < π (d))).card = 0)).card

def paperStatT2 (n : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun abc : Fin n × (Fin n × Fin n) =>
    let a := abc.1
    let b := abc.2.1
    let c := abc.2.2
    a < b ∧ b < c ∧ π (c) < π (a) ∧ π (a) < π (b) ∧
      (Finset.univ.filter (fun d : Fin n =>
        ((a < d ∧ d < b) ∨ (b < d ∧ d < c)) ∧ π (b) < π (d))).card = 0)).card

noncomputable def paperF (n : ℕ) : PaperField :=
  Finset.univ.sum (fun π : Equiv.Perm (Fin n) =>
    paperP1 ^ (paperStatS1 n π) * paperP2 ^ (paperStatS2 n π) *
      paperQ1 ^ (paperStatT1 n π) * paperQ2 ^ (paperStatT2 n π))

abbrev PaperSeries := ℕ → PaperField

noncomputable def paperScaleSeries (a : PaperField) (f : PaperSeries) : PaperSeries :=
  fun n : ℕ => a ^ n * f n

noncomputable def paperMulSeries (f g : PaperSeries) : PaperSeries :=
  fun n : ℕ => Finset.sum (Finset.range (n + 1)) (fun i : ℕ => f i * g (n - i))

noncomputable def paperQDerivSeries (f : PaperSeries) : PaperSeries :=
  fun n : ℕ => f (n + 1) * (paperQ1 ^ (n + 1) - paperQ2 ^ (n + 1)) / (paperQ1 - paperQ2)

noncomputable def paperGF : PaperSeries :=
  fun n : ℕ => paperF n / paperQFact n

def claim_1 : Prop :=
  (∀ n : ℕ, paperF (n + 1) =
    Finset.univ.sum (fun k : Fin (n + 1) =>
      paperQBinom n k * paperP1 ^ (k.val) * paperP2 ^ (n - k.val) *
        paperF (k.val) * paperF (n - k.val))) ∧
  paperQDerivSeries paperGF =
    paperMulSeries (paperScaleSeries paperP1 paperGF)
      (paperScaleSeries paperP2 paperGF)

end Audit.A2947s11
