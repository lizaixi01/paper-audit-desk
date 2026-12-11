import Mathlib

set_option autoImplicit false

namespace Audit.A1985

open Classical

noncomputable instance galoisFieldFintype (p n : ℕ) [Fact p.Prime] :
    Fintype (GaloisField p n) := Fintype.ofFinite _

noncomputable def quadraticCharacter {F : Type*} [Field F] [Fintype F] (x : F) : ℤ :=
  if x = 0 then 0 else if IsSquare x then 1 else -1

noncomputable def nessHelleseth (p n : ℕ) [Fact p.Prime] (u x : GaloisField p n) : GaloisField p n :=
  u * x ^ ((p ^ n - 1) / 2 - 1) + x ^ (p ^ n - 2)

noncomputable def u10 (p n : ℕ) [Fact p.Prime] (u : GaloisField p n) : Prop :=
  quadraticCharacter (u + 1) = quadraticCharacter (u - 1) ∧
  quadraticCharacter (u + 1) = -quadraticCharacter (5 * u + 3)

noncomputable def u11 (p n : ℕ) [Fact p.Prime] (u : GaloisField p n) : Prop :=
  quadraticCharacter (u + 1) = quadraticCharacter (u - 1) ∧
  quadraticCharacter (u + 1) = -quadraticCharacter (5 * u - 3)

noncomputable def t1 (p n : ℕ) [Fact p.Prime] (u : GaloisField p n) : ℕ :=
  Nat.card {z : GaloisField p n // z ≠ 0 ∧
    quadraticCharacter ((u + 1) * z) = -1 ∧
    quadraticCharacter (z ^ 2 - 4 * (u + 1) * z) = 1 ∧
    quadraticCharacter (z ^ 2 - 4 * z + 4 * u ^ 2) = 1}

noncomputable def t2 (p n : ℕ) [Fact p.Prime] (u : GaloisField p n) : ℕ :=
  Nat.card {z : GaloisField p n // z ≠ 0 ∧
    quadraticCharacter ((u + 1) * z) = 1 ∧
    quadraticCharacter (z ^ 2 + 4 * (u - 1) * z) = 1 ∧
    quadraticCharacter (z ^ 2 - 4 * z + 4 * u ^ 2) = 1}

noncomputable def totalT (p n : ℕ) [Fact p.Prime] (u : GaloisField p n) : ℕ :=
  t1 p n u + t2 p n u

noncomputable def derivative {F : Type*} [Field F] [Fintype F]
    (f : F → F) (a x : F) : F := f (x + a) - f x

noncomputable def differentialValue {F : Type*} [Field F] [Fintype F]
    (f : F → F) (a b : F) : ℕ :=
  Nat.card {x : F // derivative f a x = b}

noncomputable def differentialUniformity {F : Type*} [Field F] [Fintype F]
    (f : F → F) : ℕ :=
  Finset.univ.sup (fun ab : {a : F // a ≠ 0} × F => differentialValue f ab.1 ab.2)

noncomputable def differentialOmega {F : Type*} [Field F] [Fintype F]
    (f : F → F) (i : ℕ) : ℕ :=
  Nat.card {ab : {a : F // a ≠ 0} × F // differentialValue f ab.1 ab.2 = i}

def claim_1 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 2 < p → 0 < n →
    p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u : GaloisField p n,
      u10 p n u ∨ u11 p n u →
      let f := nessHelleseth p n u
      let q := p ^ n
      differentialUniformity f = 2 ∧
        ∀ i : ℕ, i ≤ 2 →
          (differentialOmega f i : ℤ) =
            match i with
            | 0 => ((q - 1 : ℕ) : ℤ) * (totalT p n u : ℤ)
            | 1 => ((q - 1 : ℕ) : ℤ) *
                ((q : ℤ) - 2 * (totalT p n u : ℤ))
            | 2 => ((q - 1 : ℕ) : ℤ) * (totalT p n u : ℤ)
            | _ => 0

end Audit.A1985
