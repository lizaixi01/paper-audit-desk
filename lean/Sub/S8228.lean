import Mathlib
import Audit.A1891

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8228

open Audit.A1891

open Finset

-- Count pairs (E,B) with E disjoint from the fixed i-set I,
-- |E|=r-i and I ∪ E ⊆ B. The exact quotient counts blocks through I.
theorem countThrough {n q r lam i : ℕ} (D : Finset (Finset (Fin n)))
    (ir : i ≤ r)
    (size : ∀ B∈D, B.card=q)
    (regular : ∀ R : Finset (Fin n), R.card=r → (D.filter (R ⊆ ·)).card=lam)
    (I : Finset (Fin n)) (hi : I.card=i) :
    lam*(n-i).choose (r-i) = (q-i).choose (r-i)*(D.filter (I ⊆ ·)).card := by
  let X := (univ \ I).powersetCard (r-i)
  let Y := D.filter (I ⊆ ·)
  have rows (E : Finset (Fin n)) (he : E∈X) : ∑ B∈Y, (if E ⊆ B then 1 else 0 : ℕ) = lam := by
    obtain ⟨sub,cnt⟩ := mem_powersetCard.mp he
    have dis : Disjoint I E := disjoint_left.mpr (fun _ hI hE => (mem_sdiff.mp (sub hE)).2 hI)
    have len : (I ∪ E).card=r := by rw [card_union_of_disjoint dis,hi,cnt];omega
    have eq : Y.filter (E ⊆ ·) = D.filter (I ∪ E ⊆ ·) := by
      ext B
      simp [Y,union_subset_iff,and_assoc]
    rw [←sum_filter,eq,sum_const,regular _ len]
    simp
  have cols (B : Finset (Fin n)) (hb : B∈Y) :
      ∑ E∈X, (if E ⊆ B then 1 else 0 : ℕ) = (q-i).choose (r-i) := by
    obtain ⟨inD,sub⟩ := mem_filter.mp hb
    have eq : X.filter (· ⊆ B) = (B \ I).powersetCard (r-i) := by
      ext E
      simp only [X,mem_filter,mem_powersetCard,subset_iff,mem_sdiff,mem_univ,true_and]
      aesop
    rw [←sum_filter,eq,sum_const,card_powersetCard,card_sdiff_of_subset sub,size _ inD,hi]
    simp
  have hx : X.card = (n-i).choose (r-i) := by
    rw [show X=(univ \ I).powersetCard (r-i) from rfl,card_powersetCard,
      card_sdiff_of_subset (subset_univ I),hi,card_univ,Fintype.card_fin]
  have count := Finset.sum_comm (s:=X) (t:=Y)
    (f:=fun E B => if E ⊆ B then (1:ℕ) else 0)
  rw [sum_congr rfl rows,sum_congr rfl cols,sum_const,sum_const,hx,nsmul_eq_mul,nsmul_eq_mul] at count
  exact (mul_comm _ _).trans (count.trans (mul_comm _ _))

theorem prove_claim_1 : Audit.A1891.claim_1 := by
  intro n q r lam i D rq qn ir size regular
  have le : i ≤ (univ : Finset (Fin n)).card := by simp;omega
  obtain ⟨I,_,hi⟩ := exists_subset_card_eq le
  exact ⟨_,countThrough D ir.le size regular I hi⟩

end Sub.S8228
