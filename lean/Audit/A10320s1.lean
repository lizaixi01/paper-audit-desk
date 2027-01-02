import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10320s1

def isFinSimpleGraph (V : Finset ℕ) (E : Finset (Sym2 ℕ)) : Prop :=
  ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ V

def toSimpleGraph (V : Finset ℕ) (E : Finset (Sym2 ℕ)) : SimpleGraph ↥V where
  Adj u v := u ≠ v ∧ s(u.1, v.1) ∈ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def piGraph (V : Finset ℕ) (S : Finset (Sym2 ℕ)) : Multiset ℕ :=
  open Classical in
  (Finset.univ : Finset (toSimpleGraph V S).ConnectedComponent).val.map
    (fun c =>
      (Finset.univ.filter (fun v : ↥V => (toSimpleGraph V S).connectedComponentMk v = c)).card)

noncomputable def thetaF (VF : Finset ℕ) (EF S : Finset (Sym2 ℕ)) : Multiset ℕ :=
  piGraph VF (EF \ S)

noncomputable def properColorings (V : Finset ℕ) (E : Finset (Sym2 ℕ)) (k : ℕ) :
    Finset (↥V → Fin k) :=
  open Classical in
  Finset.univ.filter (fun kap =>
    ∀ u v : ↥V, (toSimpleGraph V E).Adj u v → kap u ≠ kap v)

noncomputable def chromPolyK (V : Finset ℕ) (E : Finset (Sym2 ℕ)) (k : ℕ) :
    MvPolynomial (Fin k) ℤ :=
  ∑ kap ∈ properColorings V E k, ∏ v : ↥V, MvPolynomial.X (kap v)

def claim_1 : Prop :=
  ∀ (VF VH : Finset ℕ) (EF EH : Finset (Sym2 ℕ)),
    isFinSimpleGraph VF EF → isFinSimpleGraph VH EH →
    (toSimpleGraph VF EF).IsAcyclic → (toSimpleGraph VH EH).IsAcyclic →
    ((∀ k : ℕ, chromPolyK VF EF k = chromPolyK VH EH k) ↔
      ∀ lam : Multiset ℕ, (∀ a ∈ lam, 0 < a) → lam.sum = VF.card →
        (open Classical in (EF.powerset.filter (fun S => piGraph VF (EF \ S) = lam)).card) =
        (open Classical in (EH.powerset.filter (fun S => piGraph VF (EF \ S) = lam)).card))

end Audit.A10320s1
