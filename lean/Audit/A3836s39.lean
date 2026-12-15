import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3836s39

noncomputable def wt {F : Type*} [Field F] {k : ℕ} (v : Fin k → F) : ℕ :=
  (Function.support v).ncard

noncomputable def Loc {F : Type*} [Field F] {k : ℕ}
    (C : Finset (Fin k → F)) (v : Fin k → F) : ℕ :=
  sInf {r : ℕ | ∃ R : Finset (Fin k → F), R ⊆ C ∧ R.card = r ∧
    ∃ lam : (Fin k → F) → F, v = ∑ j ∈ R, lam j • j}

def claim_1 : Prop := by
  classical
  exact ∀ (q : ℕ) (hq : ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ q = p ^ m)
    (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = q)
    (n k r d : ℕ) (hd : 2 ≤ d) (hdr : d < r + 3) (hrk : r < k) (hrd : r ∣ k)
    (hn : n = k + k / r + d - 2)
    (C : Finset (Fin k → F)) (hCcard : C.card = n)
    (hspan : Submodule.span F (↑C : Set (Fin k → F)) = ⊤)
    (hdist : ∀ S : Finset (Fin k → F), S ⊆ C →
      Module.finrank F (Submodule.span F (↑S : Set (Fin k → F))) ≤ k - 1 →
      S.card ≤ n - d)
    (I C' C'' : Finset (Fin k → F))
    (hpart : C = I ∪ C' ∪ C'')
    (hdisj : Disjoint I C' ∧ Disjoint I C'' ∧ Disjoint C' C'')
    (hI : I = Finset.image (fun i : Fin k => Pi.single i 1) Finset.univ)
    (hC'card : C'.card = k / r)
    (hC'wt : ∀ v ∈ C', wt v = r)
    (hC'supp : ∀ v ∈ C', ∀ w ∈ C', v ≠ w →
      Disjoint (Function.support v) (Function.support w))
    (hC'cover : ⋃ v ∈ C', Function.support v = Set.univ)
    (hC''card : C''.card = d - 2)
    (hC''wt : ∀ v ∈ C'', wt v = k)
    (v : Fin k → F) (hv : v ∈ C''),
    ∃ L : Finset (Fin k → F), L ⊆ C ∧ L.card = Loc C v ∧
      v = ∑ i ∈ L, i

end Audit.A3836s39
