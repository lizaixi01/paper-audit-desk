import Audit.A3111

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6510

-- Proof of Audit.A3111.claim_15 (Signless Laplacian Matrix-Tree Theorem via Cauchy-Binet)

private lemma simpleN_val_zero_or_one {n m : ℕ} {N : Audit.A3111.GM n m}
    (hN : Audit.A3111.SimpleN N) (i : Fin n) (j : Fin m) :
    N i j = 0 ∨ N i j = 1 := by
  obtain ⟨a, b, _, hj⟩ := hN.1 j
  rw [hj i]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma simpleN_ne_zero_iff {n m : ℕ} {N : Audit.A3111.GM n m}
    (hN : Audit.A3111.SimpleN N) (i : Fin n) (j : Fin m) :
    N i j ≠ 0 ↔ N i j = 1 := by
  rcases simpleN_val_zero_or_one hN i j with h | h <;> simp [h]

private lemma simpleN_other_endpoint {n m : ℕ} {N : Audit.A3111.GM n m}
    (hN : Audit.A3111.SimpleN N) {u : Fin n} {j : Fin m} (huj : N u j = 1) :
    ∃! v : Fin n, v ≠ u ∧ N v j = 1 := by
  obtain ⟨a, b, hab, hj⟩ := hN.1 j
  have hu : u = a ∨ u = b := by
    by_contra h; simp [hj u, h] at huj
  rcases hu with rfl | rfl
  · refine ⟨b, ⟨hab.symm, by simp [hj b]⟩, fun v ⟨hvu, hvj⟩ => ?_⟩
    have hv : v = u ∨ v = b := by by_contra h; simp [hj v, h] at hvj
    rcases hv with rfl | rfl
    · exact absurd rfl hvu
    · rfl
  · refine ⟨a, ⟨hab, by simp [hj a]⟩, fun v ⟨hvu, hvj⟩ => ?_⟩
    have hv : v = a ∨ v = u := by by_contra h; simp [hj v, h] at hvj
    rcases hv with rfl | rfl
    · rfl
    · exact absurd rfl hvu

private lemma simpleN_edge_unique {n m : ℕ} {N : Audit.A3111.GM n m}
    (hN : Audit.A3111.SimpleN N) {u v : Fin n} (huv : u ≠ v)
    {j₁ j₂ : Fin m} (hu1 : N u j₁ = 1) (hv1 : N v j₁ = 1)
    (hu2 : N u j₂ = 1) (hv2 : N v j₂ = 1) : j₁ = j₂ := by
  apply hN.2
  funext i
  obtain ⟨a₁, b₁, _, hj₁⟩ := hN.1 j₁
  obtain ⟨a₂, b₂, _, hj₂⟩ := hN.1 j₂
  have hiff : ∀ (j : Fin m) (a b : Fin n),
      (∀ x, N x j = if x = a ∨ x = b then 1 else 0) →
      N u j = 1 → N v j = 1 → ∀ x, (x = a ∨ x = b) ↔ (x = u ∨ x = v) := by
    intro j a b hj hu hv x
    have hua : u = a ∨ u = b := by by_contra h; simp [hj u, h] at hu
    have hva : v = a ∨ v = b := by by_contra h; simp [hj v, h] at hv
    rcases hua with rfl | rfl <;> rcases hva with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · exact or_comm
    · exact absurd rfl huv
  simp only [Matrix.col_apply, hj₁ i, hj₂ i, hiff j₁ a₁ b₁ hj₁ hu1 hv1 i, hiff j₂ a₂ b₂ hj₂ hu2 hv2 i]

private lemma simpleN_pickN {n m k : ℕ} {N : Audit.A3111.GM n m}
    (hN : Audit.A3111.SimpleN N) (S : Audit.A3111.Picks m k) :
    Audit.A3111.SimpleN (Audit.A3111.pickN N S) := by
  refine ⟨fun j => hN.1 (S.val.orderIsoOfFin S.property j : Fin m), fun j₁ j₂ hcol => ?_⟩
  exact (S.val.orderIsoOfFin S.property).injective (Subtype.ext (hN.2 hcol))

private lemma pickN_dropN_eq {n m k : ℕ} (N : Audit.A3111.GM (n + 1) m)
    (i : Fin (n + 1)) (S : Audit.A3111.Picks m k) :
    Audit.A3111.pickN (Audit.A3111.dropN N i) S =
      Audit.A3111.dropN (Audit.A3111.pickN N S) i := rfl

private noncomputable def incEdges {n m : ℕ} (N : Audit.A3111.GM n m) (u : Fin n) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j => N u j = 1

private noncomputable def degN_card {n m : ℕ} (N : Audit.A3111.GM n m) (u : Fin n) : ℕ :=
  (incEdges N u).card

private lemma mem_incEdges {n m : ℕ} (N : Audit.A3111.GM n m) (u : Fin n) (j : Fin m) :
    j ∈ incEdges N u ↔ N u j = 1 := by
  classical
  simp [incEdges]

private lemma leaf_unique_edge {n m : ℕ} {N : Audit.A3111.GM n m}
    (hN : Audit.A3111.SimpleN N) {u : Fin n} (hdu : degN_card N u = 1) :
    ∃ e : Fin m, N u e = 1 ∧ ∀ j : Fin m, j ≠ e → N u j = 0 := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdu
  refine ⟨e, (mem_incEdges N u e).mp (by rw [he]; simp), fun j hje => ?_⟩
  rcases simpleN_val_zero_or_one hN u j with h0 | h1
  · exact h0
  · have hjmem : j ∈ incEdges N u := (mem_incEdges N u j).mpr h1
    rw [he, Finset.mem_singleton] at hjmem
    exact absurd hjmem hje

private lemma handshaking {n m : ℕ} {N : Audit.A3111.GM n m}
    (hN : Audit.A3111.SimpleN N) :
    ∑ u : Fin n, degN_card N u = 2 * m := by
  classical
  unfold degN_card incEdges
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hcol : ∀ j : Fin m, (∑ u : Fin n, if N u j = 1 then (1 : ℕ) else 0) = 2 := by
    intro j
    obtain ⟨a, b, hab, hj⟩ := hN.1 j
    have hcond : ∀ u : Fin n, (N u j = 1) ↔ (u = a ∨ u = b) := fun u => by
      rw [hj u]; split_ifs with h <;> simp [h]
    simp_rw [hcond, ← Finset.card_filter]
    have hset : Finset.univ.filter (fun u : Fin n => u = a ∨ u = b) = {a, b} := by ext u; simp
    rw [hset, Finset.card_pair hab]
  simp_rw [hcol]
  simp [mul_comm]

private lemma linkedN_symm {n m : ℕ} {N : Audit.A3111.GM n m} {u v : Fin n}
    (h : Audit.A3111.linkedN N u v) : Audit.A3111.linkedN N v u :=
  ⟨h.1.symm, h.2.imp fun _ hj => ⟨hj.2, hj.1⟩⟩

private def reachN {n m : ℕ} (N : Audit.A3111.GM n m) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (Audit.A3111.linkedN N)

private lemma reachN_refl {n m : ℕ} (N : Audit.A3111.GM n m) (u : Fin n) :
    reachN N u u := Relation.ReflTransGen.refl

private lemma reachN_symm {n m : ℕ} {N : Audit.A3111.GM n m} {u v : Fin n}
    (h : reachN N u v) : reachN N v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (linkedN_symm hstep) ih

private lemma reachN_trans {n m : ℕ} {N : Audit.A3111.GM n m} {u v w : Fin n}
    (h1 : reachN N u v) (h2 : reachN N v w) : reachN N u w :=
  Relation.ReflTransGen.trans h1 h2

private lemma deg_pos_of_connN {n m : ℕ} {N : Audit.A3111.GM n m}
    (hc : Audit.A3111.connN N) (hn : 2 ≤ n) (u : Fin n) :
    1 ≤ degN_card N u := by
  classical
  have hex : ∃ v : Fin n, v ≠ u := by
    by_cases hu : u.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp only at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp only at this; omega⟩
  obtain ⟨v, hvu⟩ := hex
  have hreach : reachN N u v :=
    hc (fun k => reachN N u k) (fun _ _ hab ha => Relation.ReflTransGen.tail ha hab) u
      (reachN_refl N u) v
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hvu
  | head hstep _ =>
    obtain ⟨_, j, huj, _⟩ := hstep
    exact Finset.card_pos.mpr ⟨j, (mem_incEdges N u j).mpr huj⟩

private noncomputable def compV {n m : ℕ} (N : Audit.A3111.GM n m) (u : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => reachN N u v

private noncomputable def compE {n m : ℕ} (N : Audit.A3111.GM n m) (u : Fin n) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j => ∃ v ∈ compV N u, N v j = 1

private lemma mem_compV {n m : ℕ} (N : Audit.A3111.GM n m) (u v : Fin n) :
    v ∈ compV N u ↔ reachN N u v := by classical simp [compV]

private lemma mem_compE {n m : ℕ} (N : Audit.A3111.GM n m) (u : Fin n) (j : Fin m) :
    j ∈ compE N u ↔ ∃ v ∈ compV N u, N v j = 1 := by classical simp [compE]

private lemma compN_compOf {n m : ℕ} {N : Audit.A3111.GM n m}
    (hN : Audit.A3111.SimpleN N) (u : Fin n) :
    Audit.A3111.compN N (compV N u) (compE N u) := by
  refine ⟨⟨u, (mem_compV N u u).mpr (reachN_refl N u)⟩, ?_, ?_⟩
  · intro i j hij
    have hij1 : N i j = 1 := (simpleN_ne_zero_iff hN i j).mp hij
    rw [mem_compE]
    refine ⟨fun hi => ⟨i, hi, hij1⟩, fun ⟨v, hv, hvj⟩ => ?_⟩
    rw [mem_compV] at hv ⊢
    by_cases hiv : v = i
    · exact hiv ▸ hv
    · exact Relation.ReflTransGen.tail hv ⟨hiv, j, hvj, hij1⟩
  · intro U hU a ha hUa b hb
    have hab : reachN N a b :=
      reachN_trans (reachN_symm ((mem_compV N u a).mp ha)) ((mem_compV N u b).mp hb)
    have haux : ∀ {x y : Fin n}, reachN N x y → x ∈ compV N u → U x → U y := by
      intro x y hxy hx hUx
      induction hxy with
      | refl => exact hUx
      | tail hxz hzy ih =>
        have hz : _ ∈ compV N u := (mem_compV N u _).mpr (reachN_trans ((mem_compV N u x).mp hx) hxz)
        have hy : _ ∈ compV N u :=
          (mem_compV N u _).mpr (Relation.ReflTransGen.tail ((mem_compV N u _).mp hz) hzy)
        exact hU _ hz _ hy hzy ih
    exact haux hab ha hUa

private lemma compN_eq_compOf {n m : ℕ} {N : Audit.A3111.GM n m}
    (hN : Audit.A3111.SimpleN N) {P : Finset (Fin n)} {C : Finset (Fin m)}
    (hc : Audit.A3111.compN N P C) {u : Fin n} (hu : u ∈ P) :
    P = compV N u ∧ C = compE N u := by
  have hP : P = compV N u := by
    ext v
    rw [mem_compV]
    constructor
    · intro hv
      exact hc.2.2 (fun k => reachN N u k)
        (fun _ _ _ _ hab ha => Relation.ReflTransGen.tail ha hab) u hu (reachN_refl N u) v hv
    · intro huv
      induction huv with
      | refl => exact hu
      | tail _ hstep ih =>
        obtain ⟨_, j, h1, h2⟩ := hstep
        exact (hc.2.1 _ j (by simp [h2])).mpr ((hc.2.1 _ j (by simp [h1])).mp ih)
  refine ⟨hP, ?_⟩
  ext j
  rw [mem_compE, ← hP]
  constructor
  · intro hjC
    obtain ⟨a, _, _, hj⟩ := hN.1 j
    have ha1 : N a j = 1 := by simp [hj a]
    exact ⟨a, (hc.2.1 a j (by simp [ha1])).mpr hjC, ha1⟩
  · rintro ⟨v, hv, hvj⟩
    exact (hc.2.1 v j (by simp [hvj])).mp hv

private lemma compN_disjoint_or_eq {n m : ℕ} {N : Audit.A3111.GM n m}
    (hN : Audit.A3111.SimpleN N) {P₁ P₂ : Finset (Fin n)} {C₁ C₂ : Finset (Fin m)}
    (h1 : Audit.A3111.compN N P₁ C₁) (h2 : Audit.A3111.compN N P₂ C₂) :
    (P₁ = P₂ ∧ C₁ = C₂) ∨ (Disjoint P₁ P₂ ∧ Disjoint C₁ C₂) := by
  by_cases h : (P₁ ∩ P₂).Nonempty
  · obtain ⟨u, hu⟩ := h
    rw [Finset.mem_inter] at hu
    have e1 := compN_eq_compOf hN h1 hu.1
    have e2 := compN_eq_compOf hN h2 hu.2
    exact Or.inl ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
  · right
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hdisjP : Disjoint P₁ P₂ := Finset.disjoint_iff_inter_eq_empty.mpr h
    refine ⟨hdisjP, Finset.disjoint_left.mpr fun j hj1 hj2 => ?_⟩
    obtain ⟨a, _, _, hj⟩ := hN.1 j
    have ha1 : N a j = 1 := by simp [hj a]
    exact Finset.disjoint_left.mp hdisjP ((h1.2.1 a j (by simp [ha1])).mpr hj1)
      ((h2.2.1 a j (by simp [ha1])).mpr hj2)

-- Order-embedding helpers for closed blocks

private noncomputable def embOf {n r : ℕ} (P : Finset (Fin n)) (hP : P.card = r) : Fin r ↪ Fin n :=
  (P.orderEmbOfFin hP).toEmbedding

private lemma embOf_mem {n r : ℕ} (P : Finset (Fin n)) (hP : P.card = r) (a : Fin r) :
    embOf P hP a ∈ P := P.orderEmbOfFin_mem hP a

private noncomputable def invOf {n r : ℕ} (P : Finset (Fin n)) (hP : P.card = r)
    (x : Fin n) (hx : x ∈ P) : Fin r :=
  (P.orderIsoOfFin hP).symm ⟨x, hx⟩

private lemma embOf_invOf {n r : ℕ} (P : Finset (Fin n)) (hP : P.card = r)
    (x : Fin n) (hx : x ∈ P) : embOf P hP (invOf P hP x hx) = x := by
  change ((P.orderIsoOfFin hP) ((P.orderIsoOfFin hP).symm ⟨x, hx⟩) : Fin n) = x
  simp

private lemma invOf_embOf {n r : ℕ} (P : Finset (Fin n)) (hP : P.card = r) (a : Fin r) :
    invOf P hP (embOf P hP a) (embOf_mem P hP a) = a := by
  apply (embOf P hP).injective
  exact embOf_invOf P hP (embOf P hP a) (embOf_mem P hP a)

private lemma perm_of_same_range {k : ℕ} {α : Type*} (f g : Fin k → α)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : ∀ a, ∃ b, f b = g a) :
    ∃ π : Equiv.Perm (Fin k), ∀ a, f (π a) = g a := by
  let h : Fin k → Fin k := fun a => Classical.choose (hr a)
  have hspec : ∀ a, f (h a) = g a := fun a => Classical.choose_spec (hr a)
  have hinj : Function.Injective h := fun a₁ a₂ heq => hg ((hspec a₁).symm.trans (by rw [heq]; exact hspec a₂))
  exact ⟨Equiv.ofBijective h hinj.bijective_of_finite, hspec⟩

private lemma det_sq_submatrix_equiv {n k : ℕ} (M : Audit.A3111.GM n n)
    (e₁ e₂ : Fin k ≃ Fin n) : (M.submatrix e₁ e₂).det ^ 2 = M.det ^ 2 := by
  have hk : k = n := by simpa using Fintype.card_congr e₁
  subst hk
  exact Audit.A3111.perm_sq M e₁ e₂

private lemma closedN_compl {n m : ℕ} {M : Audit.A3111.GM n m}
    {P : Finset (Fin n)} {C : Finset (Fin m)} (h : Audit.A3111.closedN M P C) :
    Audit.A3111.closedN M Pᶜ Cᶜ := by
  intro i j hij
  simp only [Finset.mem_compl]
  exact not_congr (h i j hij)

private noncomputable def subBlock {n m r c : ℕ} (M : Audit.A3111.GM n m)
    (P : Finset (Fin n)) (C : Finset (Fin m)) (hP : P.card = r) (hC : C.card = c) :
    Audit.A3111.GM r c :=
  M.submatrix (embOf P hP) (embOf C hC)

private noncomputable def splitEquiv {n r s : ℕ} (P : Finset (Fin n))
    (hP : P.card = r) (hPc : Pᶜ.card = s) : Fin (r + s) ≃ Fin n := by
  classical
  refine finSumFinEquiv.symm.trans
    { toFun := fun x => match x with
        | Sum.inl a => embOf P hP a
        | Sum.inr b => embOf Pᶜ hPc b
      invFun := fun y =>
        if hy : y ∈ P then Sum.inl (invOf P hP y hy)
        else Sum.inr (invOf Pᶜ hPc y (Finset.mem_compl.mpr hy))
      left_inv := fun x => by
        cases x with
        | inl a =>
          have hm : embOf P hP a ∈ P := embOf_mem P hP a
          dsimp only; rw [dif_pos hm, invOf_embOf]
        | inr b =>
          have hm : embOf Pᶜ hPc b ∉ P := Finset.mem_compl.mp (embOf_mem Pᶜ hPc b)
          dsimp only; rw [dif_neg hm, invOf_embOf]
      right_inv := fun y => by
        by_cases hy : y ∈ P
        · dsimp only; rw [dif_pos hy]; exact embOf_invOf P hP y hy
        · dsimp only; rw [dif_neg hy]; exact embOf_invOf Pᶜ hPc y (Finset.mem_compl.mpr hy) }

private lemma det_sq_block_split {n r s : ℕ} {M : Audit.A3111.GM n n}
    {P C : Finset (Fin n)} (hcl : Audit.A3111.closedN M P C)
    (hP : P.card = r) (hC : C.card = r) (hPc : Pᶜ.card = s) (hCc : Cᶜ.card = s) :
    M.det ^ 2 = (subBlock M P C hP hC).det ^ 2 * (subBlock M Pᶜ Cᶜ hPc hCc).det ^ 2 := by
  let eV := splitEquiv P hP hPc
  let eE := splitEquiv C hC hCc
  have hmat : M.submatrix eV eE =
      Audit.A3111.blockN (subBlock M P C hP hC) 0 (subBlock M Pᶜ Cᶜ hPc hCc) := by
    ext i j
    simp only [Matrix.submatrix_apply, Audit.A3111.blockN, Matrix.reindex_apply,
      eV, eE, splitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    cases finSumFinEquiv.symm i with
    | inl a =>
      cases finSumFinEquiv.symm j with
      | inl b => simp [Matrix.fromBlocks_apply₁₁, subBlock]
      | inr b =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        by_contra hne
        exact (Finset.mem_compl.mp (embOf_mem Cᶜ hCc b)) ((hcl _ _ hne).mp (embOf_mem P hP a))
    | inr a =>
      cases finSumFinEquiv.symm j with
      | inl b =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        by_contra hne
        exact (Finset.mem_compl.mp (embOf_mem Pᶜ hPc a)) ((hcl _ _ hne).mpr (embOf_mem C hC b))
      | inr b => simp [Matrix.fromBlocks_apply₂₂, subBlock]
  rw [← det_sq_submatrix_equiv M eV eE, hmat, Audit.A3111.blockDetN, mul_pow]

private lemma simpleN_subBlock {n m r c : ℕ} {M : Audit.A3111.GM n m}
    (hM : Audit.A3111.SimpleN M) {P : Finset (Fin n)} {C : Finset (Fin m)}
    (hcl : Audit.A3111.closedN M P C) (hP : P.card = r) (hC : C.card = c) :
    Audit.A3111.SimpleN (subBlock M P C hP hC) := by
  constructor
  · intro j
    let j0 := embOf C hC j
    obtain ⟨a, b, hab, hj⟩ := hM.1 j0
    have haP : a ∈ P := (hcl a j0 (by simp [hj a])).mpr (embOf_mem C hC j)
    have hbP : b ∈ P := (hcl b j0 (by simp [hj b])).mpr (embOf_mem C hC j)
    let a' := invOf P hP a haP
    let b' := invOf P hP b hbP
    refine ⟨a', b', fun h => hab ?_, fun i => ?_⟩
    · have := congrArg (embOf P hP) h
      rwa [embOf_invOf, embOf_invOf] at this
    · change M (embOf P hP i) j0 = _
      rw [hj]
      have hae : embOf P hP i = a ↔ i = a' :=
        ⟨fun h => (embOf P hP).injective (h.trans (embOf_invOf P hP a haP).symm),
         fun h => h ▸ embOf_invOf P hP a haP⟩
      have hbe : embOf P hP i = b ↔ i = b' :=
        ⟨fun h => (embOf P hP).injective (h.trans (embOf_invOf P hP b hbP).symm),
         fun h => h ▸ embOf_invOf P hP b hbP⟩
      simp only [hae, hbe]
  · intro j₁ j₂ hcol
    apply (embOf C hC).injective
    apply hM.2
    funext i
    by_cases hi : i ∈ P
    · have h := congrFun hcol (invOf P hP i hi)
      change M (embOf P hP (invOf P hP i hi)) (embOf C hC j₁) =
        M (embOf P hP (invOf P hP i hi)) (embOf C hC j₂) at h
      rwa [embOf_invOf] at h
    · have h1 : M i (embOf C hC j₁) = 0 := by
        by_contra hne; exact hi ((hcl i _ hne).mpr (embOf_mem C hC j₁))
      have h2 : M i (embOf C hC j₂) = 0 := by
        by_contra hne; exact hi ((hcl i _ hne).mpr (embOf_mem C hC j₂))
      change M i (embOf C hC j₁) = M i (embOf C hC j₂)
      rw [h1, h2]

private lemma connN_subBlock {n m r c : ℕ} {M : Audit.A3111.GM n m}
    {P : Finset (Fin n)} {C : Finset (Fin m)}
    (hc : Audit.A3111.compN M P C) (hP : P.card = r) (hC : C.card = c) :
    Audit.A3111.connN (subBlock M P C hP hC) := by
  intro U hU a hUa b
  let U0 : Fin n → Prop := fun x => ∃ hx : x ∈ P, U (invOf P hP x hx)
  have hclU : ∀ x ∈ P, ∀ y ∈ P, Audit.A3111.linkedN M x y → U0 x → U0 y := by
    rintro x hx y hy ⟨hxy, j, hxj, hyj⟩ ⟨_, hUx⟩
    have hjC : j ∈ C := (hc.2.1 x j (by simp [hxj])).mp hx
    let x' := invOf P hP x hx
    let y' := invOf P hP y hy
    let j' := invOf C hC j hjC
    have hlink : Audit.A3111.linkedN (subBlock M P C hP hC) x' y' := by
      refine ⟨fun h => hxy ?_, j', ?_, ?_⟩
      · have := congrArg (embOf P hP) h; rwa [embOf_invOf, embOf_invOf] at this
      · change M (embOf P hP x') (embOf C hC j') = 1; rwa [embOf_invOf, embOf_invOf]
      · change M (embOf P hP y') (embOf C hC j') = 1; rwa [embOf_invOf, embOf_invOf]
    exact ⟨hy, hU x' y' hlink hUx⟩
  have hUa0 : U0 (embOf P hP a) := ⟨embOf_mem P hP a, by rwa [invOf_embOf]⟩
  obtain ⟨_, hUb⟩ := hc.2.2 U0 hclU _ (embOf_mem P hP a) hUa0 _ (embOf_mem P hP b)
  rwa [invOf_embOf] at hUb

private lemma compN_subBlock_iff {n m r c : ℕ} {M : Audit.A3111.GM n m}
    {P : Finset (Fin n)} {C : Finset (Fin m)}
    (hcl : Audit.A3111.closedN M P C) (hP : P.card = r) (hC : C.card = c)
    (Q : Finset (Fin r)) (D : Finset (Fin c)) :
    Audit.A3111.compN (subBlock M P C hP hC) Q D ↔
      Audit.A3111.compN M (Q.image (embOf P hP)) (D.image (embOf C hC)) := by
  let fV := embOf P hP
  let fE := embOf C hC
  constructor
  · rintro ⟨⟨a, ha⟩, hclQ, hconnQ⟩
    refine ⟨⟨fV a, Finset.mem_image_of_mem fV ha⟩, ?_, ?_⟩
    · intro i j hij
      have hiff := hcl i j hij
      constructor
      · intro hi
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hi
        have hjC : j ∈ C := hiff.mp (embOf_mem P hP a')
        let b' := invOf C hC j hjC
        have hij' : subBlock M P C hP hC a' b' ≠ 0 := by
          change M (embOf P hP a') (embOf C hC b') ≠ 0
          rwa [embOf_invOf]
        exact Finset.mem_image.mpr ⟨b', (hclQ a' b' hij').mp ha', embOf_invOf C hC j hjC⟩
      · intro hj
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hj
        have hiP : i ∈ P := hiff.mpr (embOf_mem C hC b')
        let a' := invOf P hP i hiP
        have hij' : subBlock M P C hP hC a' b' ≠ 0 := by
          change M (embOf P hP a') (embOf C hC b') ≠ 0
          rwa [embOf_invOf]
        exact Finset.mem_image.mpr ⟨a', (hclQ a' b' hij').mpr hb', embOf_invOf P hP i hiP⟩
    · intro U hU x hx hUx y hy
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hy
      apply hconnQ (fun t => U (fV t)) _ a' ha' hUx b' hb'
      rintro s hs t ht ⟨hst, j', hsj, htj⟩ hUs
      exact hU (fV s) (Finset.mem_image_of_mem fV hs) (fV t) (Finset.mem_image_of_mem fV ht)
        ⟨fun h => hst (fV.injective h), fE j', hsj, htj⟩ hUs
  · rintro ⟨⟨x, hx⟩, hclM, hconnM⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨a, ha⟩, ?_, ?_⟩
    · intro a' b' hab'
      have h := hclM (fV a') (fE b') hab'
      have h1 : fV a' ∈ Q.image fV ↔ a' ∈ Q :=
        ⟨fun hm => by obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hm; rwa [← fV.injective hxeq],
         Finset.mem_image_of_mem fV⟩
      have h2 : fE b' ∈ D.image fE ↔ b' ∈ D :=
        ⟨fun hm => by obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hm; rwa [← fE.injective hyeq],
         Finset.mem_image_of_mem fE⟩
      exact h1.symm.trans (h.trans h2)
    · intro U hU a' ha' hUa' b' hb'
      let U0 : Fin n → Prop := fun z => ∃ t, fV t = z ∧ U t
      have hres := hconnM U0 (by
        rintro x hx y hy ⟨hxy, j, hxj, hyj⟩ ⟨s, rfl, hUs⟩
        obtain ⟨s', hs', hs'eq⟩ := Finset.mem_image.mp hx
        have hs : s' = s := fV.injective hs'eq
        subst hs
        obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hy
        have hjC : j ∈ C := (hcl (fV s') j (by simp [hxj])).mp (embOf_mem P hP s')
        let j' := invOf C hC j hjC
        have hlink : Audit.A3111.linkedN (subBlock M P C hP hC) s' t' := by
          refine ⟨fun h => hxy (congrArg fV h), j', ?_, ?_⟩
          · change M (fV s') (embOf C hC j') = 1; rwa [embOf_invOf]
          · change M (fV t') (embOf C hC j') = 1; rwa [embOf_invOf]
        exact ⟨t', rfl, hU s' hs' t' ht' hlink hUs⟩)
        (fV a') (Finset.mem_image_of_mem fV ha') ⟨a', rfl, hUa'⟩
        (fV b') (Finset.mem_image_of_mem fV hb')
      obtain ⟨t, ht, hUt⟩ := hres
      rw [← fV.injective ht]
      exact hUt

private lemma pullback_comp_subBlock {n m r c : ℕ} {M : Audit.A3111.GM n m}
    {P : Finset (Fin n)} {C : Finset (Fin m)}
    (hcl : Audit.A3111.closedN M P C) (hP : P.card = r) (hC : C.card = c)
    {Q : Finset (Fin n)} {D : Finset (Fin m)} (hcQ : Audit.A3111.compN M Q D)
    (hsubP : Q ⊆ P) (hsubC : D ⊆ C) :
    ∃ Q' D', Audit.A3111.compN (subBlock M P C hP hC) Q' D' ∧
      Q'.image (embOf P hP) = Q ∧ D'.image (embOf C hC) = D ∧
      Q'.card = Q.card ∧ D'.card = D.card := by
  classical
  let Q' : Finset (Fin r) := Finset.univ.filter fun a => embOf P hP a ∈ Q
  let D' : Finset (Fin c) := Finset.univ.filter fun b => embOf C hC b ∈ D
  have hQ' : Q'.image (embOf P hP) = Q := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Q']
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx =>
      ⟨invOf P hP x (hsubP hx), by rwa [embOf_invOf], embOf_invOf P hP x (hsubP hx)⟩⟩
  have hD' : D'.image (embOf C hC) = D := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, D']
    exact ⟨fun ⟨b, hb, h⟩ => h ▸ hb, fun hy =>
      ⟨invOf C hC y (hsubC hy), by rwa [embOf_invOf], embOf_invOf C hC y (hsubC hy)⟩⟩
  refine ⟨Q', D', ?_, hQ', hD', ?_, ?_⟩
  · rw [compN_subBlock_iff hcl hP hC Q' D', hQ', hD']; exact hcQ
  · rw [← hQ', Finset.card_image_of_injective _ (embOf P hP).injective]
  · rw [← hD', Finset.card_image_of_injective _ (embOf C hC).injective]

private lemma exists_comp_lt_of_lt {a : ℕ} :
    ∀ {b : ℕ} (M : Audit.A3111.GM a b), Audit.A3111.SimpleN M → a < b →
      ∃ P C, Audit.A3111.compN M P C ∧ P.card < C.card := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b M hM hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain ⟨v, _, _, _⟩ := hM.1 ⟨0, hab⟩
      exact Fin.elim0 v
    · let u0 : Fin a := ⟨0, ha⟩
      let P := compV M u0
      let C := compE M u0
      have hc : Audit.A3111.compN M P C := compN_compOf hM u0
      by_cases hlt : P.card < C.card
      · exact ⟨P, C, hc, hlt⟩
      · have hPpos : 0 < P.card := Finset.card_pos.mpr hc.1
        have hPa : P.card ≤ a := by simpa using Finset.card_le_univ P
        have hCb : C.card ≤ b := by simpa using Finset.card_le_univ C
        let a' := Pᶜ.card; let b' := Cᶜ.card
        have ha' : a' = a - P.card := by simp [a', Finset.card_compl]
        have hb' : b' = b - C.card := by simp [b', Finset.card_compl]
        have hcl' : Audit.A3111.closedN M Pᶜ Cᶜ := closedN_compl hc.2.1
        obtain ⟨Q, D, hcQ, hQD⟩ := ih a' (by omega) (subBlock M Pᶜ Cᶜ rfl rfl)
          (simpleN_subBlock hM hcl' rfl rfl) (by omega)
        refine ⟨Q.image (embOf Pᶜ rfl), D.image (embOf Cᶜ rfl),
          (compN_subBlock_iff hcl' rfl rfl Q D).mp hcQ, ?_⟩
        rw [Finset.card_image_of_injective _ (embOf Pᶜ rfl).injective,
          Finset.card_image_of_injective _ (embOf Cᶜ rfl).injective]
        exact hQD

-- Cycle entry helpers

private lemma cycleEntry_deg_two {r : ℕ} (i : Fin (r + 3)) :
    ∃ j₁ j₂ : Fin (r + 3), j₁ ≠ j₂ ∧
      Audit.A3111.cycleEntry (r + 3) i j₁ = 1 ∧
      Audit.A3111.cycleEntry (r + 3) i j₂ = 1 := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · refine ⟨i, ⟨r + 2, by omega⟩, fun h => by have := congrArg Fin.val h; simp only at this; omega, by simp [Audit.A3111.cycleEntry], ?_⟩
    unfold Audit.A3111.cycleEntry
    split_ifs with h
    · rfl
    · exfalso; exact h (Or.inr (Or.inr ⟨rfl, h0⟩))
  · refine ⟨i, ⟨i.val - 1, by omega⟩, fun h => by have := congrArg Fin.val h; simp only at this; omega, by simp [Audit.A3111.cycleEntry], ?_⟩
    unfold Audit.A3111.cycleEntry
    split_ifs with h
    · rfl
    · exfalso; exact h (Or.inr (Or.inl ⟨by simp only; omega, by simp only; omega⟩))

private lemma cycleEntry_edge_ends {r : ℕ} (j : Fin (r + 3)) :
    ∃ i₁ i₂ : Fin (r + 3), i₁ ≠ i₂ ∧
      Audit.A3111.cycleEntry (r + 3) i₁ j = 1 ∧
      Audit.A3111.cycleEntry (r + 3) i₂ j = 1 := by
  have hj := j.isLt
  by_cases hlt : j.val + 1 < r + 3
  · refine ⟨j, ⟨j.val + 1, hlt⟩, fun h => by have := congrArg Fin.val h; simp only at this; omega, by simp [Audit.A3111.cycleEntry], ?_⟩
    unfold Audit.A3111.cycleEntry
    exact ite_eq_left_iff.mpr fun h => absurd (Or.inr (Or.inl ⟨rfl, hlt⟩)) h
  · refine ⟨j, ⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp only at this; omega, by simp [Audit.A3111.cycleEntry], ?_⟩
    unfold Audit.A3111.cycleEntry
    exact ite_eq_left_iff.mpr fun h => absurd (Or.inr (Or.inr ⟨by omega, rfl⟩)) h

private lemma cyclicEdges_connected {n m r : ℕ} {M : Audit.A3111.GM n m}
    {S : Finset (Fin m)} {V : Finset (Fin n)}
    (hcy : Audit.A3111.cyclicEdges M S V r) :
    ∀ x ∈ V, ∀ y ∈ V, reachN M x y := by
  obtain ⟨v, e, rfl, _, hve⟩ := hcy
  have hstep : ∀ k : ℕ, (hk : k + 1 < r + 3) →
      Audit.A3111.linkedN M (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) := by
    intro k hk
    refine ⟨fun h => ?_, e ⟨k, by omega⟩, ?_, ?_⟩
    · have := congrArg Fin.val (v.injective h); simp only at this; omega
    · rw [hve]; simp [Audit.A3111.cycleEntry]
    · rw [hve]; simp [Audit.A3111.cycleEntry, hk]
  have h0 : ∀ t : Fin (r + 3), reachN M (v 0) (v t) := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact reachN_refl M _
    | succ k ih => exact Relation.ReflTransGen.tail (ih (by omega)) (hstep k hk)
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact reachN_trans (reachN_symm (h0 i)) (h0 j)

private lemma evenIn_subBlock_split {n m r c r' c' : ℕ} {M : Audit.A3111.GM n m}
    {P : Finset (Fin n)} {C : Finset (Fin m)} (hcl : Audit.A3111.closedN M P C)
    (hP : P.card = r) (hC : C.card = c) (hPc : Pᶜ.card = r') (hCc : Cᶜ.card = c') :
    Audit.A3111.evenIn M ↔
      Audit.A3111.evenIn (subBlock M P C hP hC) ∨
      Audit.A3111.evenIn (subBlock M Pᶜ Cᶜ hPc hCc) := by
  constructor
  · rintro ⟨S, V, k, hcy, hev⟩
    obtain ⟨v, e, hV, hS, hve⟩ := hcy
    have hconn := cyclicEdges_connected ⟨v, e, hV, hS, hve⟩
    have hreach_mem : ∀ x y, reachN M x y → (x ∈ P ↔ y ∈ P) := by
      intro x y hxy
      induction hxy with
      | refl => rfl
      | @tail b c _ hstep ih =>
        obtain ⟨_, j, h1, h2⟩ := hstep
        have h1' := hcl b j (by simp [h1])
        have h2' := hcl c j (by simp [h2])
        tauto
    by_cases h0 : v 0 ∈ P
    · left
      have hvP : ∀ i : Fin (k + 3), v i ∈ P := fun i =>
        (hreach_mem (v 0) (v i) (hconn (v 0) (by rw [hV]; exact Finset.mem_image_of_mem v (Finset.mem_univ 0))
          (v i) (by rw [hV]; exact Finset.mem_image_of_mem v (Finset.mem_univ i)))).mp h0
      have heC : ∀ j : Fin (k + 3), e j ∈ C := fun j =>
        (hcl (v j) (e j) (by rw [hve]; simp [Audit.A3111.cycleEntry])).mp (hvP j)
      let v' : Fin (k + 3) ↪ Fin r :=
        ⟨fun i => invOf P hP (v i) (hvP i), fun i₁ i₂ h => by
          have := congrArg (embOf P hP) h
          rw [embOf_invOf, embOf_invOf] at this
          exact v.injective this⟩
      let e' : Fin (k + 3) ↪ Fin c :=
        ⟨fun j => invOf C hC (e j) (heC j), fun j₁ j₂ h => by
          have := congrArg (embOf C hC) h
          rw [embOf_invOf, embOf_invOf] at this
          exact e.injective this⟩
      refine ⟨Finset.univ.image e', Finset.univ.image v', k, ⟨v', e', rfl, rfl, fun i j => ?_⟩, hev⟩
      change M (embOf P hP (invOf P hP (v i) (hvP i))) (embOf C hC (invOf C hC (e j) (heC j))) = _
      rw [embOf_invOf, embOf_invOf]; exact hve i j
    · right
      have hvPc : ∀ i : Fin (k + 3), v i ∈ Pᶜ := fun i =>
        Finset.mem_compl.mpr (mt (hreach_mem (v 0) (v i)
          (hconn (v 0) (by rw [hV]; exact Finset.mem_image_of_mem v (Finset.mem_univ 0))
            (v i) (by rw [hV]; exact Finset.mem_image_of_mem v (Finset.mem_univ i)))).mpr h0)
      have heCc : ∀ j : Fin (k + 3), e j ∈ Cᶜ := fun j =>
        (closedN_compl hcl (v j) (e j) (by rw [hve]; simp [Audit.A3111.cycleEntry])).mp (hvPc j)
      let v' : Fin (k + 3) ↪ Fin r' :=
        ⟨fun i => invOf Pᶜ hPc (v i) (hvPc i), fun i₁ i₂ h => by
          have := congrArg (embOf Pᶜ hPc) h
          rw [embOf_invOf, embOf_invOf] at this
          exact v.injective this⟩
      let e' : Fin (k + 3) ↪ Fin c' :=
        ⟨fun j => invOf Cᶜ hCc (e j) (heCc j), fun j₁ j₂ h => by
          have := congrArg (embOf Cᶜ hCc) h
          rw [embOf_invOf, embOf_invOf] at this
          exact e.injective this⟩
      refine ⟨Finset.univ.image e', Finset.univ.image v', k, ⟨v', e', rfl, rfl, fun i j => ?_⟩, hev⟩
      change M (embOf Pᶜ hPc (invOf Pᶜ hPc (v i) (hvPc i))) (embOf Cᶜ hCc (invOf Cᶜ hCc (e j) (heCc j))) = _
      rw [embOf_invOf, embOf_invOf]; exact hve i j
  · rintro (⟨_, _, k, ⟨v, e, _, _, hve⟩, hev⟩ | ⟨_, _, k, ⟨v, e, _, _, hve⟩, hev⟩)
    · exact ⟨Finset.univ.image (e.trans (embOf C hC)), Finset.univ.image (v.trans (embOf P hP)), k,
        ⟨v.trans (embOf P hP), e.trans (embOf C hC), rfl, rfl, fun i j => hve i j⟩, hev⟩
    · exact ⟨Finset.univ.image (e.trans (embOf Cᶜ hCc)), Finset.univ.image (v.trans (embOf Pᶜ hPc)), k,
        ⟨v.trans (embOf Pᶜ hPc), e.trans (embOf Cᶜ hCc), rfl, rfl, fun i j => hve i j⟩, hev⟩

-- Leaf peeling helpers

private noncomputable def peelMat {k m : ℕ} (N : Audit.A3111.GM (k + 1) (m + 1))
    (u : Fin (k + 1)) (e : Fin (m + 1)) : Audit.A3111.GM k m :=
  N.submatrix u.succAbove e.succAbove

private lemma peel_simpleN {k m : ℕ} {N : Audit.A3111.GM (k + 1) (m + 1)}
    (hN : Audit.A3111.SimpleN N) {u : Fin (k + 1)} {e : Fin (m + 1)}
    (huz : ∀ j : Fin (m + 1), j ≠ e → N u j = 0) :
    Audit.A3111.SimpleN (peelMat N u e) := by
  constructor
  · intro j
    obtain ⟨a, b, hab, hj⟩ := hN.1 (e.succAbove j)
    have hne := e.succAbove_ne j
    have hau : a ≠ u := by
      intro h; subst h
      have h1 : N a (e.succAbove j) = 1 := by simp [hj a]
      rw [huz _ hne] at h1; norm_num at h1
    have hbu : b ≠ u := by
      intro h; subst h
      have h1 : N b (e.succAbove j) = 1 := by simp [hj b]
      rw [huz _ hne] at h1; norm_num at h1
    obtain ⟨a', rfl⟩ : a ∈ Set.range u.succAbove := by rw [Fin.range_succAbove]; exact hau
    obtain ⟨b', rfl⟩ : b ∈ Set.range u.succAbove := by rw [Fin.range_succAbove]; exact hbu
    refine ⟨a', b', fun h => hab (congrArg u.succAbove h), fun i => ?_⟩
    simp only [peelMat, Matrix.submatrix_apply, hj, u.succAbove_right_injective.eq_iff]
  · intro j₁ j₂ hcol
    apply e.succAbove_right_injective
    apply hN.2
    funext i
    by_cases hi : i = u
    · subst hi
      simp [Matrix.col_apply, huz _ (e.succAbove_ne j₁), huz _ (e.succAbove_ne j₂)]
    · obtain ⟨i', rfl⟩ : i ∈ Set.range u.succAbove := by rw [Fin.range_succAbove]; exact hi
      exact congrFun hcol i'

private lemma peel_connN {k m : ℕ} {N : Audit.A3111.GM (k + 1) (m + 1)}
    (hN : Audit.A3111.SimpleN N) (hc : Audit.A3111.connN N)
    {u : Fin (k + 1)} {e : Fin (m + 1)}
    (hue : N u e = 1) (huz : ∀ j : Fin (m + 1), j ≠ e → N u j = 0) :
    Audit.A3111.connN (peelMat N u e) := by
  obtain ⟨w, ⟨hwu, hwe⟩, _⟩ := simpleN_other_endpoint hN hue
  obtain ⟨w', rfl⟩ : w ∈ Set.range u.succAbove := by rw [Fin.range_succAbove]; exact hwu
  intro P hP a hPa b
  let Q : Fin (k + 1) → Prop := fun x =>
    (∃ t : Fin k, u.succAbove t = x ∧ P t) ∨ (x = u ∧ P w')
  have hQcl : ∀ x y, Audit.A3111.linkedN N x y → Q x → Q y := by
    rintro x y ⟨hxy, j, hxj, hyj⟩ hQx
    by_cases hje : j = e
    · subst hje
      have hxuw : x = u ∨ x = u.succAbove w' := by
        by_cases hxu : x = u
        · exact Or.inl hxu
        · obtain ⟨_, _, huniq⟩ := simpleN_other_endpoint hN hue
          exact Or.inr ((huniq x ⟨hxu, hxj⟩).trans (huniq _ ⟨hwu, hwe⟩).symm)
      have hyuw : y = u ∨ y = u.succAbove w' := by
        by_cases hyu : y = u
        · exact Or.inl hyu
        · obtain ⟨_, _, huniq⟩ := simpleN_other_endpoint hN hue
          exact Or.inr ((huniq y ⟨hyu, hyj⟩).trans (huniq _ ⟨hwu, hwe⟩).symm)
      rcases hxuw with rfl | rfl <;> rcases hyuw with rfl | rfl
      · exact absurd rfl hxy
      · rcases hQx with ⟨t, ht, _⟩ | ⟨_, hPw⟩
        · exact absurd ht (Fin.succAbove_ne _ t)
        · exact Or.inl ⟨w', rfl, hPw⟩
      · rcases hQx with ⟨t, ht, hPt⟩ | ⟨hcon, _⟩
        · rw [Fin.succAbove_right_injective ht] at hPt; exact Or.inr ⟨rfl, hPt⟩
        · exact absurd hcon (Fin.succAbove_ne _ w')
      · exact absurd rfl hxy
    · have hxu : x ≠ u := fun h => by subst h; rw [huz j hje] at hxj; norm_num at hxj
      have hyu : y ≠ u := fun h => by subst h; rw [huz j hje] at hyj; norm_num at hyj
      obtain ⟨x', rfl⟩ : x ∈ Set.range u.succAbove := by rw [Fin.range_succAbove]; exact hxu
      obtain ⟨y', rfl⟩ : y ∈ Set.range u.succAbove := by rw [Fin.range_succAbove]; exact hyu
      obtain ⟨j', rfl⟩ : j ∈ Set.range e.succAbove := by rw [Fin.range_succAbove]; exact hje
      rcases hQx with ⟨t, ht, hPt⟩ | ⟨hcon, _⟩
      · rw [u.succAbove_right_injective ht] at hPt
        exact Or.inl ⟨y', rfl, hP x' y' ⟨fun h => hxy (congrArg u.succAbove h), j', hxj, hyj⟩ hPt⟩
      · exact absurd hcon (u.succAbove_ne x')
  have hQb := hc Q hQcl (u.succAbove a) (Or.inl ⟨a, rfl, hPa⟩) (u.succAbove b)
  rcases hQb with ⟨t, ht, hPt⟩ | ⟨hcon, _⟩
  · rwa [← u.succAbove_right_injective ht]
  · exact absurd hcon (u.succAbove_ne b)

private lemma peel_evenIn_iff {k m : ℕ} {N : Audit.A3111.GM (k + 1) (m + 1)}
    (hN : Audit.A3111.SimpleN N) {u : Fin (k + 1)} {e : Fin (m + 1)}
    (hue : N u e = 1) (huz : ∀ j : Fin (m + 1), j ≠ e → N u j = 0) :
    Audit.A3111.evenIn N ↔ Audit.A3111.evenIn (peelMat N u e) := by
  constructor
  · rintro ⟨_, _, r, ⟨v, eg, _, _, hve⟩, hev⟩
    have hvu : ∀ i : Fin (r + 3), v i ≠ u := by
      intro i hvi
      obtain ⟨j₁, j₂, hne, h1, h2⟩ := cycleEntry_deg_two i
      have he1 : N u (eg j₁) = 1 := by rw [← hvi, hve]; exact h1
      have he2 : N u (eg j₂) = 1 := by rw [← hvi, hve]; exact h2
      have h1e : eg j₁ = e := by by_contra h; rw [huz _ h] at he1; norm_num at he1
      have h2e : eg j₂ = e := by by_contra h; rw [huz _ h] at he2; norm_num at he2
      exact hne (eg.injective (h1e.trans h2e.symm))
    have hee : ∀ j : Fin (r + 3), eg j ≠ e := by
      intro j hje
      obtain ⟨i₁, i₂, hi12, h1, h2⟩ := cycleEntry_edge_ends j
      have he1 : N (v i₁) e = 1 := by rw [← hje, hve]; exact h1
      have he2 : N (v i₂) e = 1 := by rw [← hje, hve]; exact h2
      obtain ⟨w, _, huniq⟩ := simpleN_other_endpoint hN hue
      exact hi12 (v.injective ((huniq (v i₁) ⟨hvu i₁, he1⟩).trans (huniq (v i₂) ⟨hvu i₂, he2⟩).symm))
    have hv_ex : ∀ i, ∃ a : Fin k, u.succAbove a = v i := fun i => by
      have : v i ∈ Set.range u.succAbove := by rw [Fin.range_succAbove]; exact hvu i
      exact this
    have he_ex : ∀ j, ∃ b : Fin m, e.succAbove b = eg j := fun j => by
      have : eg j ∈ Set.range e.succAbove := by rw [Fin.range_succAbove]; exact hee j
      exact this
    let v' : Fin (r + 3) ↪ Fin k :=
      ⟨fun i => Classical.choose (hv_ex i), fun i₁ i₂ h => by
        apply v.injective
        have h1 := Classical.choose_spec (hv_ex i₁)
        have h2 := Classical.choose_spec (hv_ex i₂)
        rw [← h1, ← h2]
        exact congrArg u.succAbove h⟩
    let e' : Fin (r + 3) ↪ Fin m :=
      ⟨fun j => Classical.choose (he_ex j), fun j₁ j₂ h => by
        apply eg.injective
        have h1 := Classical.choose_spec (he_ex j₁)
        have h2 := Classical.choose_spec (he_ex j₂)
        rw [← h1, ← h2]
        exact congrArg e.succAbove h⟩
    refine ⟨Finset.univ.image e', Finset.univ.image v', r, ⟨v', e', rfl, rfl, fun i j => ?_⟩, hev⟩
    have hv' : u.succAbove (v' i) = v i := Classical.choose_spec (hv_ex i)
    have he' : e.succAbove (e' j) = eg j := Classical.choose_spec (he_ex j)
    change N (u.succAbove (v' i)) (e.succAbove (e' j)) = _
    rw [hv', he']; exact hve i j
  · rintro ⟨_, _, r, ⟨v', e', _, _, hve⟩, hev⟩
    let fv : Fin k ↪ Fin (k + 1) := ⟨u.succAbove, u.succAbove_right_injective⟩
    let fe : Fin m ↪ Fin (m + 1) := ⟨e.succAbove, e.succAbove_right_injective⟩
    exact ⟨Finset.univ.image (e'.trans fe), Finset.univ.image (v'.trans fv), r,
      ⟨v'.trans fv, e'.trans fe, rfl, rfl, fun i j => hve i j⟩, hev⟩

private noncomputable def consPerm {k : ℕ} (u : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (Fin.cons u u.succAbove)
    (Function.Injective.bijective_of_finite (by
      intro a b hab
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at hab
        exact absurd hab.symm (u.succAbove_ne b')
      · simp only [Fin.cons_zero, Fin.cons_succ] at hab
        exact absurd hab (u.succAbove_ne a')
      · simp only [Fin.cons_succ] at hab
        exact congrArg Fin.succ (u.succAbove_right_injective hab)))

private lemma det_sq_peel {k : ℕ} (M : Audit.A3111.GM (k + 1) (k + 1))
    {u e : Fin (k + 1)} (hue : M u e = 1) (huz : ∀ j : Fin (k + 1), j ≠ e → M u j = 0) :
    M.det ^ 2 = (peelMat M u e).det ^ 2 := by
  let p := consPerm u
  let q := consPerm e
  have hp0 : p 0 = u := by simp [p, consPerm]
  have hps : ∀ i : Fin k, p i.succ = u.succAbove i := fun i => by simp [p, consPerm]
  have hq0 : q 0 = e := by simp [q, consPerm]
  have hqs : ∀ j : Fin k, q j.succ = e.succAbove j := fun j => by simp [q, consPerm]
  let A := M.submatrix p q
  have hdet : A.det = (peelMat M u e).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hzero : ∑ j : Fin k, (-1 : ℝ) ^ ((j.succ : Fin (k + 1)) : ℕ) * A 0 j.succ *
        (A.submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0j : A 0 j.succ = 0 := by
        show M (p 0) (q j.succ) = 0; rw [hp0, hqs]; exact huz _ (e.succAbove_ne j)
      simp [h0j]
    rw [hzero, add_zero]
    have h00 : A 0 0 = 1 := by show M (p 0) (q 0) = 1; rw [hp0, hq0]; exact hue
    have hsub : A.submatrix Fin.succ (0 : Fin (k + 1)).succAbove = peelMat M u e := by
      ext i j; simp only [A, Matrix.submatrix_apply, Fin.succAbove_zero, hps, hqs, peelMat]
    rw [h00, hsub]; simp
  rw [← Audit.A3111.perm_sq M p q, hdet]

private lemma tree_dropN_det_sq_and_no_even {k : ℕ} :
    ∀ (N : Audit.A3111.GM (k + 1) k), Audit.A3111.SimpleN N → Audit.A3111.connN N →
      (∀ i : Fin (k + 1), (Audit.A3111.dropN N i).det ^ 2 = 1) ∧ ¬ Audit.A3111.evenIn N := by
  induction k with
  | zero =>
    intro N _ _
    refine ⟨fun i => by simp [Audit.A3111.dropN], ?_⟩
    rintro ⟨_, _, r, ⟨v, _, _, _, _⟩, _⟩
    have := Fintype.card_le_of_injective v v.injective; simp at this
  | succ k ih =>
    intro N hN hc
    have hdeg_pos : ∀ v : Fin (k + 2), 1 ≤ degN_card N v := deg_pos_of_connN hc (by omega)
    have hhs : ∑ v : Fin (k + 2), degN_card N v = 2 * (k + 1) := handshaking hN
    have hex_leaf : ∀ i : Fin (k + 2), ∃ u : Fin (k + 2), u ≠ i ∧ degN_card N u = 1 := by
      intro i
      by_contra hall
      push Not at hall
      have hge2 : ∀ v ∈ Finset.univ.erase i, 2 ≤ degN_card N v := fun v hv => by
        have h1 := hdeg_pos v; have hne1 := hall v (Finset.mem_erase.mp hv).1; omega
      have hsum_erase : 2 * (k + 1) ≤ ∑ v ∈ Finset.univ.erase i, degN_card N v := by
        have h1 := Finset.sum_le_sum hge2
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul] at h1
        omega
      have hadd : degN_card N i + ∑ v ∈ Finset.univ.erase i, degN_card N v = 2 * (k + 1) := by
        rw [Finset.add_sum_erase Finset.univ (fun v => degN_card N v) (Finset.mem_univ i), hhs]
      have hi1 := hdeg_pos i
      omega
    have hdet : ∀ i : Fin (k + 2), (Audit.A3111.dropN N i).det ^ 2 = 1 := by
      intro i
      obtain ⟨u, hui, hdu⟩ := hex_leaf i
      obtain ⟨e, hue, huz⟩ := leaf_unique_edge hN hdu
      let N' := peelMat N u e
      obtain ⟨i', hi'⟩ : i ∈ Set.range u.succAbove := by rw [Fin.range_succAbove]; exact hui.symm
      obtain ⟨u', hu'⟩ : u ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hui
      have hdrop_peel : (Audit.A3111.dropN N i).det ^ 2 = (peelMat (Audit.A3111.dropN N i) u' e).det ^ 2 :=
        det_sq_peel (Audit.A3111.dropN N i) (by show N (i.succAbove u') e = 1; rw [hu']; exact hue)
          (fun j hje => by show N (i.succAbove u') j = 0; rw [hu']; exact huz j hje)
      obtain ⟨π, hπ⟩ := perm_of_same_range
        (fun b : Fin k => i.succAbove (u'.succAbove b))
        (fun a : Fin k => u.succAbove (i'.succAbove a))
        (i.succAbove_right_injective.comp u'.succAbove_right_injective)
        (u.succAbove_right_injective.comp i'.succAbove_right_injective)
        (fun a => by
          have hne_i : u.succAbove (i'.succAbove a) ≠ i := fun h =>
            i'.succAbove_ne a (u.succAbove_right_injective (h.trans hi'.symm))
          obtain ⟨t, ht⟩ : u.succAbove (i'.succAbove a) ∈ Set.range i.succAbove := by
            rw [Fin.range_succAbove]; exact hne_i
          have hne_u' : t ≠ u' := fun h => by subst h; rw [hu'] at ht; exact u.succAbove_ne _ ht.symm
          obtain ⟨b, rfl⟩ : t ∈ Set.range u'.succAbove := by rw [Fin.range_succAbove]; exact hne_u'
          exact ⟨b, ht⟩)
      have hsub_eq : (peelMat (Audit.A3111.dropN N i) u' e).submatrix π id = Audit.A3111.dropN N' i' := by
        ext a b
        show N (i.succAbove (u'.succAbove (π a))) (e.succAbove b) =
          N (u.succAbove (i'.succAbove a)) (e.succAbove b)
        rw [hπ a]
      rw [hdrop_peel, ← Audit.A3111.perm_sq _ π 1]
      change ((peelMat (Audit.A3111.dropN N i) u' e).submatrix π id).det ^ 2 = 1
      rw [hsub_eq]
      exact (ih N' (peel_simpleN hN huz) (peel_connN hN hc hue huz)).1 i'
    refine ⟨hdet, ?_⟩
    obtain ⟨u, _, hdu⟩ := hex_leaf 0
    obtain ⟨e, hue, huz⟩ := leaf_unique_edge hN hdu
    rw [peel_evenIn_iff hN hue huz]
    exact (ih (peelMat N u e) (peel_simpleN hN huz) (peel_connN hN hc hue huz)).2

-- Connected 2-regular simple graph is a single cycle

private lemma two_reg_other_edge {n m : ℕ} {N : Audit.A3111.GM n m}
    (hdeg : ∀ u, degN_card N u = 2) {u : Fin n} {j : Fin m} (huj : N u j = 1) :
    ∃! j' : Fin m, j' ≠ j ∧ N u j' = 1 := by
  have hjmem : j ∈ incEdges N u := (mem_incEdges N u j).mpr huj
  have hcard : ((incEdges N u).erase j).card = 1 := by
    rw [Finset.card_erase_of_mem hjmem, show (incEdges N u).card = degN_card N u from rfl, hdeg u]
  obtain ⟨j', hj'⟩ := Finset.card_eq_one.mp hcard
  refine ⟨j', ?_, fun j2 ⟨hne, h2⟩ => ?_⟩
  · have hmem : j' ∈ (incEdges N u).erase j := by rw [hj']; simp
    exact ⟨(Finset.mem_erase.mp hmem).1, (mem_incEdges N u j').mp (Finset.mem_erase.mp hmem).2⟩
  · have hmem : j2 ∈ (incEdges N u).erase j := Finset.mem_erase.mpr ⟨hne, (mem_incEdges N u j2).mpr h2⟩
    rw [hj', Finset.mem_singleton] at hmem; exact hmem

private lemma two_reg_conn_cycle {r : ℕ} {N : Audit.A3111.GM (r + 3) (r + 3)}
    (hN : Audit.A3111.SimpleN N) (hc : Audit.A3111.connN N)
    (hdeg : ∀ u : Fin (r + 3), degN_card N u = 2) :
    Audit.A3111.relabelN N (Audit.A3111.cycleN r) ∧ (Audit.A3111.evenIn N ↔ Even (r + 3)) := by
  classical
  have h0pos : (incEdges N 0).Nonempty := Finset.card_pos.mp (by rw [show (incEdges N 0).card = degN_card N 0 from rfl, hdeg 0]; omega)
  let e0 : Fin (r + 3) := Classical.choose h0pos
  have he0 : N 0 e0 = 1 := (mem_incEdges N 0 e0).mp (Classical.choose_spec h0pos)
  let nextStep : {p : Fin (r + 3) × Fin (r + 3) // N p.1 p.2 = 1} →
      {p : Fin (r + 3) × Fin (r + 3) // N p.1 p.2 = 1} := fun ⟨⟨u, j⟩, huj⟩ =>
    let u' := Classical.choose (simpleN_other_endpoint hN huj)
    have hu' : u' ≠ u ∧ N u' j = 1 := (Classical.choose_spec (simpleN_other_endpoint hN huj)).1
    let j' := Classical.choose (two_reg_other_edge hdeg hu'.2)
    have hj' : j' ≠ j ∧ N u' j' = 1 := (Classical.choose_spec (two_reg_other_edge hdeg hu'.2)).1
    ⟨(u', j'), hj'.2⟩
  let walk : ℕ → {p : Fin (r + 3) × Fin (r + 3) // N p.1 p.2 = 1} :=
    Nat.rec ⟨(0, e0), he0⟩ (fun _ cur => nextStep cur)
  let v : ℕ → Fin (r + 3) := fun t => (walk t).1.1
  let e : ℕ → Fin (r + 3) := fun t => (walk t).1.2
  have hv_inc : ∀ t, N (v t) (e t) = 1 := fun t => (walk t).2
  have hv_next_ne : ∀ t, v (t + 1) ≠ v t := fun t =>
    (Classical.choose_spec (simpleN_other_endpoint hN (walk t).2)).1.1
  have hv_next_inc : ∀ t, N (v (t + 1)) (e t) = 1 := fun t =>
    (Classical.choose_spec (simpleN_other_endpoint hN (walk t).2)).1.2
  have he_next_ne : ∀ t, e (t + 1) ≠ e t := fun t =>
    (Classical.choose_spec (two_reg_other_edge hdeg (hv_next_inc t))).1.1
  have hex_rep : ∃ m : ℕ, 0 < m ∧ ∃ a < m, v a = v m := by
    have hcard : Fintype.card (Fin (r + 3)) < Fintype.card (Fin (r + 4)) := by simp
    obtain ⟨x, y, hxy, hvxy⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (r + 4) => v i.val) hcard
    rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with hlt | hgt
    · exact ⟨y.val, by omega, x.val, hlt, hvxy⟩
    · exact ⟨x.val, by omega, y.val, hgt, hvxy.symm⟩
  let m := Nat.find hex_rep
  have hm_spec : 0 < m ∧ ∃ a < m, v a = v m := Nat.find_spec hex_rep
  have hm_min : ∀ k < m, ∀ b < k, v b ≠ v k := fun k hk b hbk hvbk =>
    Nat.find_min hex_rep hk ⟨by omega, b, hbk, hvbk⟩
  obtain ⟨a, ham, hva⟩ := hm_spec.2
  have ha0 : a = 0 := by
    by_contra hane
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hane
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_spec.1)
    rw [hm'] at hva ham
    have he_inc1 : N (v (a' + 1)) (e a') = 1 := hv_next_inc a'
    have he_inc2 : N (v (a' + 1)) (e (a' + 1)) = 1 := hv_inc (a' + 1)
    have he_inc3 : N (v (a' + 1)) (e m') = 1 := by rw [hva]; exact hv_next_inc m'
    obtain ⟨j', _, huniq⟩ := two_reg_other_edge hdeg he_inc1
    have hj'_eq : j' = e (a' + 1) := (huniq (e (a' + 1)) ⟨he_next_ne a', he_inc2⟩).symm
    by_cases hmeq : e m' = e a'
    · obtain ⟨w, _, hwuniq⟩ := simpleN_other_endpoint hN he_inc1
      have h1 : v a' = w := hwuniq (v a') ⟨(hv_next_ne a').symm, hv_inc a'⟩
      have h2 : v m' = w := hwuniq (v m') ⟨by rw [hva]; exact (hv_next_ne m').symm, by rw [← hmeq]; exact hv_inc m'⟩
      exact hm_min m' (by omega) a' (by omega) (h1.trans h2.symm)
    · have hmeq2 : e m' = e (a' + 1) := (huniq (e m') ⟨hmeq, he_inc3⟩).trans hj'_eq
      obtain ⟨w, _, hwuniq⟩ := simpleN_other_endpoint hN he_inc2
      have h1 : v (a' + 2) = w := hwuniq (v (a' + 2)) ⟨hv_next_ne (a' + 1), hv_next_inc (a' + 1)⟩
      have h2 : v m' = w := hwuniq (v m') ⟨by rw [hva]; exact (hv_next_ne m').symm, by rw [← hmeq2]; exact hv_inc m'⟩
      have heq_vm : v m' = v (a' + 2) := h2.trans h1.symm
      by_cases hcmp : a' + 2 < m'
      · exact hm_min m' (by omega) (a' + 2) hcmp heq_vm.symm
      · by_cases hcmp2 : a' + 2 = m'
        · subst hcmp2; exact he_next_ne (a' + 1) hmeq2
        · have hcmpeq : m' = a' + 1 := by omega
          rw [hcmpeq] at hva; exact hv_next_ne (a' + 1) hva.symm
  subst ha0
  have hm3 : 3 ≤ m := by
    have hm1 : m ≠ 1 := fun h => by rw [h] at hva; exact hv_next_ne 0 hva.symm
    have hm2 : m ≠ 2 := fun h => by
      rw [h] at hva
      exact he_next_ne 0 (simpleN_edge_unique hN (hv_next_ne 0) (hv_next_inc 0) (hv_inc 0)
        (hv_inc 1) (by rw [hva]; exact hv_next_inc 1)).symm
    omega
  have he_wrap_ne : e (m - 1) ≠ e 0 := by
    intro heq
    obtain ⟨w, _, hwuniq⟩ := simpleN_other_endpoint hN (hv_inc 0)
    have h1 : v 1 = w := hwuniq (v 1) ⟨hv_next_ne 0, hv_next_inc 0⟩
    have h2 : v (m - 1) = w := hwuniq (v (m - 1))
      ⟨by rw [hva, show m = (m - 1) + 1 by omega]; exact (hv_next_ne (m - 1)).symm,
       by rw [← heq]; exact hv_inc (m - 1)⟩
    exact hm_min (m - 1) (by omega) 1 (by omega) (h1.trans h2.symm)
  let Vset : Finset (Fin (r + 3)) := (Finset.range m).image v
  have hVcl : ∀ x y, Audit.A3111.linkedN N x y → x ∈ Vset → y ∈ Vset := by
    rintro x y ⟨hxy, j, hxj, hyj⟩ hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at ht
    let prev : ℕ := if t = 0 then m - 1 else t - 1
    have hprev_lt : prev < m := by simp only [prev]; split_ifs <;> omega
    have hprev_succ : v (prev + 1) = v t := by
      simp only [prev]; split_ifs with ht0
      · subst ht0; rw [show m - 1 + 1 = m by omega]; exact hva.symm
      · rw [show t - 1 + 1 = t by omega]
    have hprev_inc : N (v t) (e prev) = 1 := by rw [← hprev_succ]; exact hv_next_inc prev
    have hne_ep : e prev ≠ e t := by
      simp only [prev]; split_ifs with ht0
      · subst ht0; exact he_wrap_ne
      · intro h; exact he_next_ne (t - 1) (by rw [show t - 1 + 1 = t by omega]; exact h.symm)
    obtain ⟨j', _, huniq⟩ := two_reg_other_edge hdeg (hv_inc t)
    have hj'_eq : j' = e prev := (huniq (e prev) ⟨hne_ep, hprev_inc⟩).symm
    by_cases hjet : j = e t
    · subst hjet
      obtain ⟨w, _, hwuniq⟩ := simpleN_other_endpoint hN (hv_inc t)
      have hy_eq : y = v (t + 1) := (hwuniq y ⟨hxy.symm, hyj⟩).trans
        (hwuniq (v (t + 1)) ⟨hv_next_ne t, hv_next_inc t⟩).symm
      rw [hy_eq]
      by_cases htm : t + 1 < m
      · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr htm, rfl⟩
      · rw [show t + 1 = m by omega, ← hva]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    · have hjep : j = e prev := (huniq j ⟨hjet, hxj⟩).trans hj'_eq
      subst hjep
      obtain ⟨w, _, hwuniq⟩ := simpleN_other_endpoint hN hprev_inc
      have hy_eq : y = v prev := (hwuniq y ⟨hxy.symm, hyj⟩).trans
        (hwuniq (v prev) ⟨by rw [← hprev_succ]; exact (hv_next_ne prev).symm, hv_inc prev⟩).symm
      rw [hy_eq]; exact Finset.mem_image.mpr ⟨prev, Finset.mem_range.mpr hprev_lt, rfl⟩
  have hVuniv : Vset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true]
    exact hc (fun z => z ∈ Vset) hVcl (v 0)
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩) x
  have hv_inj_range : Set.InjOn v (Finset.range m) := by
    intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hm_min y hy x hlt hxy
    · exact hm_min x hx y hgt hxy.symm
  have hm_eq : m = r + 3 := by
    have h1 : Vset.card = m := by rw [Finset.card_image_of_injOn hv_inj_range, Finset.card_range]
    rw [hVuniv, Finset.card_univ, Fintype.card_fin] at h1; exact h1.symm
  let pFun : Fin (r + 3) → Fin (r + 3) := fun i => v i.val
  have hp_inj : Function.Injective pFun := fun i j hij =>
    Fin.ext (hv_inj_range (by simp [hm_eq]) (by simp [hm_eq]) hij)
  let qFun : Fin (r + 3) → Fin (r + 3) := fun j => e j.val
  have hq_inj : Function.Injective qFun := by
    intro i j hij
    by_contra hne
    have hsym : ∀ a b : Fin (r + 3), a.val < b.val → e a.val = e b.val → False := by
      intro a b hab heab
      obtain ⟨w, _, hwuniq⟩ := simpleN_other_endpoint hN (hv_inc a.val)
      have ha_mem : v b.val = v a.val ∨ v b.val = v (a.val + 1) := by
        by_cases hba : v b.val = v a.val
        · exact Or.inl hba
        · exact Or.inr ((hwuniq (v b.val) ⟨hba, by rw [heab]; exact hv_inc b.val⟩).trans
            (hwuniq (v (a.val + 1)) ⟨hv_next_ne a.val, hv_next_inc a.val⟩).symm)
      rcases ha_mem with hba | hba
      · exact hm_min b.val (by omega) a.val hab hba.symm
      · have hba_eq : b.val = a.val + 1 := by
          by_contra hne1; exact hm_min b.val (by omega) (a.val + 1) (by omega) hba.symm
        rw [hba_eq] at heab; exact he_next_ne a.val heab.symm
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hsym i j hlt hij
    · exact hsym j i hgt hij.symm
  let p : Equiv.Perm (Fin (r + 3)) := Equiv.ofBijective pFun hp_inj.bijective_of_finite
  let q : Equiv.Perm (Fin (r + 3)) := Equiv.ofBijective qFun hq_inj.bijective_of_finite
  have hrel : N.submatrix p q = Audit.A3111.cycleN r := by
    ext i j
    simp only [Matrix.submatrix_apply, Audit.A3111.cycleN, Matrix.of_apply,
      Audit.A3111.cycleEntry, p, q, Equiv.ofBijective_apply, pFun, qFun]
    have hj_inc : N (v j.val) (e j.val) = 1 := hv_inc j.val
    obtain ⟨w, _, hwuniq⟩ := simpleN_other_endpoint hN hj_inc
    have hw_eq : w = v (j.val + 1) := (hwuniq (v (j.val + 1)) ⟨hv_next_ne j.val, hv_next_inc j.val⟩).symm
    split_ifs with hcond
    · rcases hcond with h1 | ⟨h2, _⟩ | ⟨h3, h4⟩
      · rw [h1]; exact hj_inc
      · rw [h2]; exact hv_next_inc j.val
      · have hjm : j.val + 1 = m := h3.trans hm_eq.symm
        rw [h4, hva, ← hjm]; exact hv_next_inc j.val
    · rcases simpleN_val_zero_or_one hN (v i.val) (e j.val) with h0 | h1
      · exact h0
      · exfalso
        by_cases hij : v i.val = v j.val
        · exact hcond (Or.inl (congrArg Fin.val (hp_inj hij)))
        · have hvw : v i.val = v (j.val + 1) := (hwuniq (v i.val) ⟨hij, h1⟩).trans hw_eq
          by_cases hlt : j.val + 1 < r + 3
          · exact hcond (Or.inr (Or.inl ⟨hv_inj_range (by simp [hm_eq]) (by simp [hm_eq, hlt]) hvw, hlt⟩))
          · have hj3 : j.val + 1 = r + 3 := by omega
            have hjm : j.val + 1 = m := hj3.trans hm_eq.symm
            rw [hjm, ← hva] at hvw
            exact hcond (Or.inr (Or.inr ⟨hj3, hv_inj_range (by simp [hm_eq]) (by simp [hm_eq]) hvw⟩))
  refine ⟨⟨p, q, hrel⟩, ?_⟩
  constructor
  · rintro ⟨_, V, r', ⟨v', e', hV, _, hve'⟩, hev'⟩
    have hVcl' : ∀ x y, Audit.A3111.linkedN N x y → x ∈ V → y ∈ V := by
      rintro x y ⟨hxy, j, hxj, hyj⟩ hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hV ▸ hx)
      obtain ⟨j₁, j₂, hne12, h1, h2⟩ := cycleEntry_deg_two i
      have hinc1 : N (v' i) (e' j₁) = 1 := by rw [hve']; exact h1
      have hinc2 : N (v' i) (e' j₂) = 1 := by rw [hve']; exact h2
      obtain ⟨j'', _, hjuniq⟩ := two_reg_other_edge hdeg hinc1
      have hj''eq : j'' = e' j₂ := (hjuniq (e' j₂) ⟨fun h => hne12 (e'.injective h.symm), hinc2⟩).symm
      have hj_in : j = e' j₁ ∨ j = e' j₂ := by
        by_cases hje1 : j = e' j₁
        · exact Or.inl hje1
        · exact Or.inr ((hjuniq j ⟨hje1, hxj⟩).trans hj''eq)
      have hend_in : ∀ t : Fin (r' + 3), N y (e' t) = 1 → y ∈ V := by
        intro t hyt
        obtain ⟨s₁, s₂, hsne, hs1, hs2⟩ := cycleEntry_edge_ends t
        have hns1 : N (v' s₁) (e' t) = 1 := by rw [hve']; exact hs1
        have hns2 : N (v' s₂) (e' t) = 1 := by rw [hve']; exact hs2
        by_cases hy1 : y = v' s₁
        · rw [hy1, hV]; exact Finset.mem_image_of_mem v' (Finset.mem_univ s₁)
        · obtain ⟨w, _, hwuniq⟩ := simpleN_other_endpoint hN hns1
          have hy2 : y = v' s₂ := (hwuniq y ⟨hy1, hyt⟩).trans
            (hwuniq (v' s₂) ⟨fun h => hsne (v'.injective h.symm), hns2⟩).symm
          rw [hy2, hV]; exact Finset.mem_image_of_mem v' (Finset.mem_univ s₂)
      rcases hj_in with rfl | rfl
      · exact hend_in j₁ hyj
      · exact hend_in j₂ hyj
    have hVuniv' : V = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      exact hc (fun z => z ∈ V) hVcl' (v' 0)
        (by rw [hV]; exact Finset.mem_image_of_mem v' (Finset.mem_univ 0)) x
    have hcard : r' + 3 = r + 3 := by
      have h1 : V.card = r' + 3 := by
        rw [hV, Finset.card_image_of_injective _ v'.injective, Finset.card_univ, Fintype.card_fin]
      rw [hVuniv', Finset.card_univ, Fintype.card_fin] at h1; exact h1.symm
    rwa [← hcard]
  · intro hev
    refine ⟨Finset.univ, Finset.univ, r, ⟨p.toEmbedding, q.toEmbedding, ?_, ?_, fun i j => ?_⟩, hev⟩
    · ext x; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]; exact ⟨p.symm x, by simp⟩
    · ext y; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]; exact ⟨q.symm y, by simp⟩
    · have := congrFun (congrFun hrel i) j; simpa [Audit.A3111.cycleN] using this

private lemma conn_unicyclic_det_sq :
    ∀ {k : ℕ} (_ : 0 < k) (N : Audit.A3111.GM k k),
      Audit.A3111.SimpleN N → Audit.A3111.connN N →
      (Audit.A3111.evenIn N → N.det ^ 2 = 0) ∧ (¬ Audit.A3111.evenIn N → N.det ^ 2 = 4) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ N hN hc
    have hk3 : 3 ≤ k + 1 := by
      by_contra hlt
      have hk12 : k = 0 ∨ k = 1 := by omega
      rcases hk12 with rfl | rfl
      · obtain ⟨a, b, hab, _⟩ := hN.1 0; fin_cases a; fin_cases b; exact hab rfl
      · have hcol : ∀ j : Fin 2, N.col j = fun _ => 1 := by
          intro j; obtain ⟨a, b, hab, hj⟩ := hN.1 j; funext i
          simp only [Matrix.col_apply, hj i]
          have : i = a ∨ i = b := by fin_cases i <;> fin_cases a <;> fin_cases b <;> simp at hab ⊢
          simp [this]
        exact absurd (hN.2 ((hcol 0).trans (hcol 1).symm)) (by decide)
    have hdeg_pos : ∀ v : Fin (k + 1), 1 ≤ degN_card N v := deg_pos_of_connN hc (by omega)
    have hhs : ∑ v : Fin (k + 1), degN_card N v = 2 * (k + 1) := handshaking hN
    by_cases hleaf : ∃ u : Fin (k + 1), degN_card N u = 1
    · obtain ⟨u, hdu⟩ := hleaf
      obtain ⟨e, hue, huz⟩ := leaf_unique_edge hN hdu
      rw [det_sq_peel N hue huz, peel_evenIn_iff hN hue huz]
      exact ih (by omega) (peelMat N u e) (peel_simpleN hN huz) (peel_connN hN hc hue huz)
    · push Not at hleaf
      have hge2 : ∀ v : Fin (k + 1), 2 ≤ degN_card N v := fun v => by
        have := hdeg_pos v; have := hleaf v; omega
      have hdeg2 : ∀ v : Fin (k + 1), degN_card N v = 2 := fun v => by
        have hsum_eq : ∑ u : Fin (k + 1), (degN_card N u - 2) = 0 := by
          have : ∑ u : Fin (k + 1), (degN_card N u - 2 + 2) = ∑ u : Fin (k + 1), degN_card N u :=
            Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hge2 u)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, hhs] at this
          omega
        have hv0 := Finset.sum_eq_zero_iff.mp hsum_eq v (Finset.mem_univ v)
        have := hge2 v; omega
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      obtain ⟨hrel, hev⟩ := two_reg_conn_cycle hN hc hdeg2
      have hsq : N.det ^ 2 = if Even (r + 3) then 0 else 4 := by
        rw [Audit.A3111.relabelSq hrel, Audit.A3111.cycleSq]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hsq, ite_eq_left_iff]; intro hno; exact absurd (hev.mp h) hno
      · rw [hsq, ite_eq_right_iff]; intro hyes; exact absurd (hev.mpr hyes) h

-- Square matrix strong induction

private lemma countUni_split_of_comp {n m r s : ℕ} {M : Audit.A3111.GM n m}
    (hM : Audit.A3111.SimpleN M) {P : Finset (Fin n)} {C : Finset (Fin m)}
    (hc : Audit.A3111.compN M P C) (hPc : Pᶜ.card = r) (hCc : Cᶜ.card = s) :
    Audit.A3111.countUni M =
      Audit.A3111.countUni (subBlock M Pᶜ Cᶜ hPc hCc) + (if P.card = C.card then 1 else 0) := by
  classical
  let fV := embOf Pᶜ hPc
  let fE := embOf Cᶜ hCc
  let g : Finset (Fin r) → Finset (Fin n) := fun Q => Q.image fV
  have hginj : Function.Injective g := fun Q₁ Q₂ hQ => by
    ext a
    have := Finset.ext_iff.mp hQ (fV a)
    simpa [g, Finset.mem_image, fV.injective.eq_iff] using this
  let S_sub : Set (Finset (Fin r)) :=
    {Q | ∃ D, Audit.A3111.compN (subBlock M Pᶜ Cᶜ hPc hCc) Q D ∧ Q.card = D.card}
  let S_all : Set (Finset (Fin n)) :=
    {Q | ∃ D, Audit.A3111.compN M Q D ∧ Q.card = D.card}
  have hP_not_img : P ∉ g '' S_sub := by
    rintro ⟨Q, _, hQ⟩
    obtain ⟨x, hx⟩ := hc.1
    change Q.image fV = P at hQ
    have hx' : x ∈ Q.image fV := hQ ▸ hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
    exact (Finset.mem_compl.mp (embOf_mem Pᶜ hPc a)) hx
  have hmem_img : ∀ Q, Q ∈ g '' S_sub ↔ ∃ D, Audit.A3111.compN M Q D ∧ Q.card = D.card ∧ Q ≠ P := by
    intro Q
    constructor
    · rintro ⟨Q', ⟨D', hc', hcd'⟩, rfl⟩
      refine ⟨D'.image fE, (compN_subBlock_iff (closedN_compl hc.2.1) hPc hCc Q' D').mp hc', ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ fV.injective,
          Finset.card_image_of_injective _ fE.injective, hcd']
      · intro heq
        obtain ⟨a, ha⟩ := hc'.1
        change Q'.image fV = P at heq
        have hm : fV a ∈ P := heq ▸ Finset.mem_image_of_mem fV ha
        exact (Finset.mem_compl.mp (embOf_mem Pᶜ hPc a)) hm
    · rintro ⟨D, hcQ, hcdQ, hQP⟩
      rcases compN_disjoint_or_eq hM hcQ hc with ⟨h1, _⟩ | ⟨hdisjP, hdisjC⟩
      · exact absurd h1 hQP
      · obtain ⟨Q', D', hcQ', hQ'img, _, hQc, hDc⟩ := pullback_comp_subBlock (closedN_compl hc.2.1)
          hPc hCc hcQ (Finset.subset_compl_iff_disjoint_right.mpr hdisjP)
          (Finset.subset_compl_iff_disjoint_right.mpr hdisjC)
        exact ⟨Q', ⟨D', hcQ', by omega⟩, hQ'img⟩
  have hS_eq : S_all = (if P.card = C.card then insert P (g '' S_sub) else g '' S_sub) := by
    ext Q
    split_ifs with hPC
    · simp only [Set.mem_insert_iff, hmem_img, S_all, Set.mem_setOf_eq]
      refine ⟨fun ⟨D, hcQ, hcd⟩ => if hQP : Q = P then Or.inl hQP else Or.inr ⟨D, hcQ, hcd, hQP⟩,
        fun h => by rcases h with rfl | ⟨D, hcQ, hcd, _⟩; exact ⟨C, hc, hPC⟩; exact ⟨D, hcQ, hcd⟩⟩
    · simp only [hmem_img, S_all, Set.mem_setOf_eq]
      refine ⟨fun ⟨D, hcQ, hcd⟩ => ⟨D, hcQ, hcd, fun hQP => ?_⟩, fun ⟨D, hcQ, hcd, _⟩ => ⟨D, hcQ, hcd⟩⟩
      subst hQP
      obtain ⟨x, hx⟩ := hc.1
      have heq := (compN_eq_compOf hM hcQ hx).2.trans (compN_eq_compOf hM hc hx).2.symm
      exact hPC (heq ▸ hcd)
  unfold Audit.A3111.countUni
  change S_all.ncard = S_sub.ncard + _
  rw [hS_eq]
  split_ifs with hPC
  · rw [Set.ncard_insert_of_notMem hP_not_img (Set.toFinite _), Set.ncard_image_of_injective _ hginj]
  · rw [Set.ncard_image_of_injective _ hginj, add_zero]

private lemma square_det_sq :
    ∀ {s : ℕ} (B : Audit.A3111.GM s s), Audit.A3111.SimpleN B →
      ((¬ Audit.A3111.evenIn B ∧ ∀ P C, Audit.A3111.compN B P C → P.card = C.card) →
        B.det ^ 2 = (4 : ℝ) ^ Audit.A3111.countUni B) ∧
      (¬ (¬ Audit.A3111.evenIn B ∧ ∀ P C, Audit.A3111.compN B P C → P.card = C.card) →
        B.det ^ 2 = 0) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro B hB
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have hno_ev : ¬ Audit.A3111.evenIn B := fun ⟨_, _, _, ⟨v, _, _, _, _⟩, _⟩ => Fin.elim0 (v 0)
      have hno_comp : ∀ P C, Audit.A3111.compN B P C → P.card = C.card := fun _ _ h => by
        obtain ⟨x, _⟩ := h.1; exact Fin.elim0 x
      have hcnt : Audit.A3111.countUni B = 0 := by
        unfold Audit.A3111.countUni
        have hempty : {P : Finset (Fin 0) | ∃ C, Audit.A3111.compN B P C ∧ P.card = C.card} = ∅ := by
          ext P; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, h, _⟩; obtain ⟨x, _⟩ := h.1; exact Fin.elim0 x
        rw [hempty, Set.ncard_empty]
      exact ⟨fun _ => by simp [hcnt], fun h => absurd ⟨hno_ev, hno_comp⟩ h⟩
    · let u0 : Fin s := ⟨0, hs⟩
      let P := compV B u0
      let C := compE B u0
      have hc : Audit.A3111.compN B P C := compN_compOf hB u0
      by_cases hPC : P.card = C.card
      · have hPpos : 0 < P.card := Finset.card_pos.mpr hc.1
        let s' := Pᶜ.card
        have hs' : s' = s - P.card := by simp [s', Finset.card_compl]
        have hCc : Cᶜ.card = s' := by simp [s', Finset.card_compl, hPC]
        let A := subBlock B P C rfl hPC.symm
        let B' := subBlock B Pᶜ Cᶜ rfl hCc
        have hdet_split := det_sq_block_split hc.2.1 rfl hPC.symm rfl hCc
        have hA_det := conn_unicyclic_det_sq hPpos A
          (simpleN_subBlock hB hc.2.1 rfl hPC.symm) (connN_subBlock hc rfl hPC.symm)
        have hB'_det := ih s' (by omega) B' (simpleN_subBlock hB (closedN_compl hc.2.1) rfl hCc)
        have hev_iff := evenIn_subBlock_split hc.2.1 rfl hPC.symm rfl hCc
        have hcnt := countUni_split_of_comp hB hc rfl hCc
        rw [ite_eq_left_iff.mpr (fun h => absurd hPC h)] at hcnt
        have hbal_iff : (∀ Q D, Audit.A3111.compN B Q D → Q.card = D.card) ↔
            (∀ Q' D', Audit.A3111.compN B' Q' D' → Q'.card = D'.card) := by
          constructor
          · intro hall Q' D' hcQ'
            have hcd := hall _ _ ((compN_subBlock_iff (closedN_compl hc.2.1) rfl hCc Q' D').mp hcQ')
            rw [Finset.card_image_of_injective _ (embOf Pᶜ rfl).injective,
              Finset.card_image_of_injective _ (embOf Cᶜ hCc).injective] at hcd
            exact hcd
          · intro hall Q D hcQ
            rcases compN_disjoint_or_eq hB hcQ hc with ⟨rfl, rfl⟩ | ⟨hdisjP, hdisjC⟩
            · exact hPC
            · obtain ⟨Q', D', hcQ', _, _, hQc, hDc⟩ := pullback_comp_subBlock (closedN_compl hc.2.1)
                rfl hCc hcQ (Finset.subset_compl_iff_disjoint_right.mpr hdisjP)
                (Finset.subset_compl_iff_disjoint_right.mpr hdisjC)
              have := hall Q' D' hcQ'; omega
        constructor
        · rintro ⟨hnoev, hbal⟩
          have hA_noev : ¬ Audit.A3111.evenIn A := fun h => hnoev (hev_iff.mpr (Or.inl h))
          have hB'_noev : ¬ Audit.A3111.evenIn B' := fun h => hnoev (hev_iff.mpr (Or.inr h))
          rw [hdet_split, hA_det.2 hA_noev, hB'_det.1 ⟨hB'_noev, hbal_iff.mp hbal⟩, hcnt, pow_succ, mul_comm]
        · intro hbad
          rw [hdet_split]
          by_cases hAev : Audit.A3111.evenIn A
          · rw [hA_det.1 hAev, zero_mul]
          · have hB'_bad : ¬ (¬ Audit.A3111.evenIn B' ∧ ∀ Q' D', Audit.A3111.compN B' Q' D' → Q'.card = D'.card) := by
              rintro ⟨hB'_noev, hB'_bal⟩
              exact hbad ⟨fun h => (hev_iff.mp h).elim hAev hB'_noev, hbal_iff.mpr hB'_bal⟩
            rw [hB'_det.2 hB'_bad, mul_zero]
      · have hdet0 : B.det = 0 := by
          rcases lt_or_gt_of_ne hPC with hlt | hgt
          · apply Audit.A3111.det_eq_zero_of_row_support B Pᶜ Cᶜ
            · have hPs : P.card ≤ s := by simpa using Finset.card_le_univ P
              have hCs : C.card ≤ s := by simpa using Finset.card_le_univ C
              simp only [Finset.card_compl, Fintype.card_fin]; omega
            · intro i hi j hj; by_contra hne; exact hj ((closedN_compl hc.2.1 i j hne).mp hi)
          · apply Audit.A3111.det_eq_zero_of_row_support B P C hgt
            intro i hi j hj; by_contra hne; exact hj ((hc.2.1 i j hne).mp hi)
        exact ⟨fun h => absurd (h.2 P C hc) hPC, fun _ => by rw [hdet0]; ring⟩

-- Main reduction for (n + 1) x n incidence matrix H with vertex i deleted

private lemma dropN_det_sq {n : ℕ} (H : Audit.A3111.GM (n + 1) n)
    (hH : Audit.A3111.SimpleN H) (i : Fin (n + 1)) :
    (Audit.A3111.goodTU H ∧ Audit.A3111.treeAt H i →
      (Audit.A3111.dropN H i).det ^ 2 = (4 : ℝ) ^ Audit.A3111.countUni H) ∧
    (¬ (Audit.A3111.goodTU H ∧ Audit.A3111.treeAt H i) →
      (Audit.A3111.dropN H i).det ^ 2 = 0) := by
  classical
  let P₀ := compV H i
  let C₀ := compE H i
  have hc₀ : Audit.A3111.compN H P₀ C₀ := compN_compOf hH i
  have hiP₀ : i ∈ P₀ := (mem_compV H i i).mpr (reachN_refl H i)
  let R₀ : Finset (Fin n) := Finset.univ.filter fun a => i.succAbove a ∈ P₀
  have hR₀_card : R₀.card + 1 = P₀.card := by
    have hbij : R₀.card = (P₀.erase i).card := by
      apply Finset.card_bij (fun a _ => i.succAbove a)
      · intro a ha; exact Finset.mem_erase.mpr ⟨i.succAbove_ne a, (Finset.mem_filter.mp ha).2⟩
      · intro _ _ _ _ h; exact i.succAbove_right_injective h
      · intro b hb
        obtain ⟨hbi, hbP⟩ := Finset.mem_erase.mp hb
        obtain ⟨a, rfl⟩ : b ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hbi
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbP⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem hiP₀]
    have hpos : 1 ≤ P₀.card := Finset.card_pos.mpr ⟨i, hiP₀⟩
    omega
  have hcl_drop : Audit.A3111.closedN (Audit.A3111.dropN H i) R₀ C₀ := by
    intro a j haj; simpa [R₀] using hc₀.2.1 (i.succAbove a) j haj
  have htreeAt_iff : Audit.A3111.treeAt H i ↔ P₀.card = C₀.card + 1 := by
    constructor
    · rintro ⟨P, C, ⟨hcP, hcd⟩, hiP⟩
      obtain ⟨hP, hC⟩ := compN_eq_compOf hH hcP hiP
      exact (congrArg Finset.card hP).symm.trans (hcd.trans (congrArg (· + 1) (congrArg Finset.card hC)))
    · intro hcd; exact ⟨P₀, C₀, ⟨hc₀, hcd⟩, hiP₀⟩
  by_cases hbal : P₀.card = C₀.card + 1
  · have hR₀C₀ : R₀.card = C₀.card := by omega
    let r := C₀.card
    let s := P₀ᶜ.card
    have hR₀c_card : R₀ᶜ.card = s := by simp only [Finset.card_compl, Fintype.card_fin, s]; omega
    have hC₀c_card : C₀ᶜ.card = s := by simp only [Finset.card_compl, Fintype.card_fin, s]; omega
    have hdet_split := det_sq_block_split hcl_drop hR₀C₀ rfl hR₀c_card hC₀c_card
    let T := subBlock H P₀ C₀ hbal rfl
    let i₀ : Fin (r + 1) := invOf P₀ hbal i hiP₀
    have hT_det : (subBlock (Audit.A3111.dropN H i) R₀ C₀ hR₀C₀ rfl).det ^ 2 = 1 := by
      obtain ⟨π, hπ⟩ := perm_of_same_range
        (fun b : Fin r => i.succAbove (embOf R₀ hR₀C₀ b))
        (fun a : Fin r => embOf P₀ hbal (i₀.succAbove a))
        (i.succAbove_right_injective.comp (embOf R₀ hR₀C₀).injective)
        ((embOf P₀ hbal).injective.comp i₀.succAbove_right_injective)
        (fun a => by
          have hne : embOf P₀ hbal (i₀.succAbove a) ≠ i := fun h =>
            i₀.succAbove_ne a ((embOf P₀ hbal).injective (h.trans (embOf_invOf P₀ hbal i hiP₀).symm))
          obtain ⟨t, ht⟩ : embOf P₀ hbal (i₀.succAbove a) ∈ Set.range i.succAbove := by
            rw [Fin.range_succAbove]; exact hne
          have htR : t ∈ R₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht ▸ embOf_mem P₀ hbal _⟩
          exact ⟨invOf R₀ hR₀C₀ t htR, by rw [embOf_invOf]; exact ht⟩)
      have hsub : (subBlock (Audit.A3111.dropN H i) R₀ C₀ hR₀C₀ rfl).submatrix π id =
          Audit.A3111.dropN T i₀ := by
        ext a b
        show H (i.succAbove (embOf R₀ hR₀C₀ (π a))) (embOf C₀ rfl b) =
          H (embOf P₀ hbal (i₀.succAbove a)) (embOf C₀ rfl b)
        rw [hπ a]
      rw [← Audit.A3111.perm_sq _ π 1]
      change ((subBlock (Audit.A3111.dropN H i) R₀ C₀ hR₀C₀ rfl).submatrix π id).det ^ 2 = 1
      rw [hsub]
      exact (tree_dropN_det_sq_and_no_even T (simpleN_subBlock hH hc₀.2.1 hbal rfl)
        (connN_subBlock hc₀ hbal rfl)).1 i₀
    let B := subBlock H P₀ᶜ C₀ᶜ rfl hC₀c_card
    have hB_det_eq : (subBlock (Audit.A3111.dropN H i) R₀ᶜ C₀ᶜ hR₀c_card hC₀c_card).det ^ 2 = B.det ^ 2 := by
      obtain ⟨π, hπ⟩ := perm_of_same_range
        (fun b : Fin s => i.succAbove (embOf R₀ᶜ hR₀c_card b))
        (fun a : Fin s => embOf P₀ᶜ rfl a)
        (i.succAbove_right_injective.comp (embOf R₀ᶜ hR₀c_card).injective)
        (embOf P₀ᶜ rfl).injective
        (fun a => by
          have hne : embOf P₀ᶜ rfl a ≠ i := fun h =>
            (Finset.mem_compl.mp (embOf_mem P₀ᶜ rfl a)) (h ▸ hiP₀)
          obtain ⟨t, ht⟩ : embOf P₀ᶜ rfl a ∈ Set.range i.succAbove := by
            rw [Fin.range_succAbove]; exact hne
          have htRc : t ∈ R₀ᶜ := by
            simp only [R₀, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [ht]; exact Finset.mem_compl.mp (embOf_mem P₀ᶜ rfl a)
          exact ⟨invOf R₀ᶜ hR₀c_card t htRc, by rw [embOf_invOf]; exact ht⟩)
      have hsub : (subBlock (Audit.A3111.dropN H i) R₀ᶜ C₀ᶜ hR₀c_card hC₀c_card).submatrix π id = B := by
        ext a b
        show H (i.succAbove (embOf R₀ᶜ hR₀c_card (π a))) (embOf C₀ᶜ hC₀c_card b) =
          H (embOf P₀ᶜ rfl a) (embOf C₀ᶜ hC₀c_card b)
        rw [hπ a]
      rw [← Audit.A3111.perm_sq _ π 1]
      change ((subBlock (Audit.A3111.dropN H i) R₀ᶜ C₀ᶜ hR₀c_card hC₀c_card).submatrix π id).det ^ 2 = B.det ^ 2
      rw [hsub]
    have hB_simple : Audit.A3111.SimpleN B := simpleN_subBlock hH (closedN_compl hc₀.2.1) rfl hC₀c_card
    have hT_no_ev : ¬ Audit.A3111.evenIn T :=
      (tree_dropN_det_sq_and_no_even T (simpleN_subBlock hH hc₀.2.1 hbal rfl)
        (connN_subBlock hc₀ hbal rfl)).2
    have hev_H : Audit.A3111.evenIn H ↔ Audit.A3111.evenIn B := by
      rw [evenIn_subBlock_split hc₀.2.1 hbal rfl rfl hC₀c_card]
      simp [T, B, hT_no_ev]
    have hcnt : Audit.A3111.countUni H = Audit.A3111.countUni B := by
      have h := countUni_split_of_comp hH hc₀ rfl hC₀c_card
      rw [ite_eq_right_iff.mpr (fun heq => by omega), add_zero] at h
      exact h
    have hgood_iff : (Audit.A3111.goodTU H ∧ Audit.A3111.treeAt H i) ↔
        (¬ Audit.A3111.evenIn B ∧ ∀ Q' D', Audit.A3111.compN B Q' D' → Q'.card = D'.card) := by
      rw [htreeAt_iff]
      simp only [hbal, and_true, Audit.A3111.goodTU, hev_H]
      refine and_congr Iff.rfl ⟨fun hall Q' D' hcQ' => ?_, fun hall Q D hcQ => ?_⟩
      · have hcd := hall _ _ ((compN_subBlock_iff (closedN_compl hc₀.2.1) rfl hC₀c_card Q' D').mp hcQ')
        rw [Finset.card_image_of_injective _ (embOf P₀ᶜ rfl).injective,
          Finset.card_image_of_injective _ (embOf C₀ᶜ hC₀c_card).injective] at hcd
        rcases hcd with h1 | h2
        · exfalso
          have hlt : Q'ᶜ.card < D'ᶜ.card := by
            have hQle : Q'.card ≤ P₀ᶜ.card := by simpa using Finset.card_le_univ Q'
            have hQ : Q'ᶜ.card = P₀ᶜ.card - Q'.card := by rw [Finset.card_compl, Fintype.card_fin]
            have hD : D'ᶜ.card = P₀ᶜ.card - D'.card := by rw [Finset.card_compl, Fintype.card_fin]
            rw [hQ, hD]
            exact Nat.sub_lt_sub_left (by omega) (by omega)
          obtain ⟨Q2, D2, hc2, hlt2⟩ := exists_comp_lt_of_lt (subBlock B Q'ᶜ D'ᶜ rfl rfl)
            (simpleN_subBlock hB_simple (closedN_compl hcQ'.2.1) rfl rfl) hlt
          have hc2H := (compN_subBlock_iff (closedN_compl hc₀.2.1) rfl hC₀c_card _ _).mp
            ((compN_subBlock_iff (closedN_compl hcQ'.2.1) rfl rfl Q2 D2).mp hc2)
          have hcd2 := hall _ _ hc2H
          rw [Finset.card_image_of_injective _ (embOf P₀ᶜ rfl).injective,
            Finset.card_image_of_injective _ (embOf C₀ᶜ hC₀c_card).injective,
            Finset.card_image_of_injective _ (embOf Q'ᶜ rfl).injective,
            Finset.card_image_of_injective _ (embOf D'ᶜ rfl).injective] at hcd2
          omega
        · exact h2
      · rcases compN_disjoint_or_eq hH hcQ hc₀ with ⟨rfl, rfl⟩ | ⟨hdisjP, hdisjC⟩
        · exact Or.inl hbal
        · obtain ⟨Q', D', hcQ', _, _, hQc, hDc⟩ := pullback_comp_subBlock (closedN_compl hc₀.2.1)
            rfl hC₀c_card hcQ (Finset.subset_compl_iff_disjoint_right.mpr hdisjP)
            (Finset.subset_compl_iff_disjoint_right.mpr hdisjC)
          have := hall Q' D' hcQ'; exact Or.inr (by omega)
    have hsqB := square_det_sq B hB_simple
    refine ⟨fun hg => ?_, fun hng => ?_⟩
    · rw [hdet_split, hT_det, one_mul, hB_det_eq, hcnt, hsqB.1 (hgood_iff.mp hg)]
    · rw [hdet_split, hT_det, one_mul, hB_det_eq, hsqB.2 (mt hgood_iff.mpr hng)]
  · have hdet0 : (Audit.A3111.dropN H i).det = 0 := by
      have hne : R₀.card ≠ C₀.card := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply Audit.A3111.det_eq_zero_of_row_support (Audit.A3111.dropN H i) R₀ᶜ C₀ᶜ
        · have hRle : R₀.card ≤ n := by simpa using Finset.card_le_univ R₀
          have hCle : C₀.card ≤ n := by simpa using Finset.card_le_univ C₀
          simp only [Finset.card_compl, Fintype.card_fin]; omega
        · intro a ha j hj; by_contra hne'; exact hj ((closedN_compl hcl_drop a j hne').mp ha)
      · apply Audit.A3111.det_eq_zero_of_row_support (Audit.A3111.dropN H i) R₀ C₀ hgt
        intro a ha j hj; by_contra hne'; exact hj ((hcl_drop a j hne').mp ha)
    exact ⟨fun ⟨_, ht⟩ => absurd (htreeAt_iff.mp ht) hbal, fun _ => by rw [hdet0]; ring⟩

theorem solution : Audit.A3111.claim_15 := by
  classical
  intro n m _ N hN _ i
  have hminor : Audit.A3111.minorN (Audit.A3111.qN N) i =
      Audit.A3111.dropN N i * (Audit.A3111.dropN N i).transpose := by
    rw [Audit.A3111.qprod hN]
    exact Matrix.submatrix_mul _ _ _ id _ Function.bijective_id
  rw [hminor, Audit.A3111.squaresN]
  have hterm : ∀ S : Audit.A3111.Picks m n,
      (Audit.A3111.pickN (Audit.A3111.dropN N i) S).det ^ 2 =
        if Audit.A3111.goodTU (Audit.A3111.pickN N S) ∧ Audit.A3111.treeAt (Audit.A3111.pickN N S) i
        then (4 : ℝ) ^ Audit.A3111.countUni (Audit.A3111.pickN N S) else 0 := by
    intro S
    rw [pickN_dropN_eq]
    have h := dropN_det_sq (Audit.A3111.pickN N S) (simpleN_pickN hN S) i
    split_ifs with hg
    · exact h.1 hg
    · exact h.2 hg
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  rfl

end Sub.S6510
