module

public import Mathlib.Data.Sym.Card
public import Review.SymmCountEncodingProof.Recover

@[expose] public section

/-! # Counting the encodings of a pivot with a given label -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {K : Type} [Field K] {s d : ℕ}

/-- The symmetric block on `G`, one bit for each unordered pair. -/
def block (U : Fin s → Fin s → Bool) (G : Finset (Fin s)) : Sym2 ↥G → Bool :=
  fun z => decide (∃ i j : ↥G, z = s(i, j) ∧ U i j = true)

theorem block_apply {U : Fin s → Fin s → Bool} (hU : ∀ i j, U i j = U j i) (G : Finset (Fin s))
    (i j : ↥G) : block U G s(i, j) = U i j := by
  have : (∃ i' j' : ↥G, s(i, j) = s(i', j') ∧ U i' j' = true) ↔ U i j = true := by
    constructor
    · rintro ⟨i', j', h, hU'⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hU'
      · rw [hU]; exact hU'
    · exact fun h => ⟨i, j, rfl, h⟩
  unfold block
  simp only [this, Bool.decide_eq_true]

theorem block_eq {U V : Fin s → Fin s → Bool} (hU : ∀ i j, U i j = U j i)
    (hV : ∀ i j, V i j = V j i) (G : Finset (Fin s)) (h : block U G = block V G) :
    ∀ i ∈ G, ∀ j ∈ G, U i j = V i j := fun i hi j hj => by
  rw [← block_apply hU G ⟨i, hi⟩ ⟨j, hj⟩, h, block_apply hV]

theorem block_card (G : Finset (Fin s)) :
    Fintype.card (Sym2 ↥G → Bool) = 2 ^ (G.card * (G.card+1) / 2) := by
  rw [Fintype.card_fun, Fintype.card_bool, Sym2.card, Fintype.card_coe, Nat.choose_two_right,
    Nat.add_sub_cancel, Nat.mul_comm]

/-- The words of one omitted row, when the block on `G` is known. -/
theorem word_bound (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (X G : Finset (Fin s)) (hX : X ⊆ G)
    (S : Finset (Fin s → Fin s → Bool)) (c : Fin s) (f : ℕ)
    (hf : X.card + rowsRank Λ₁ G ≤ f + rowsRank Λ₂ X)
    (hS : ∀ U ∈ S, ∀ V ∈ S, ∀ i ∈ G, ∀ j ∈ G, U i j = V i j)
    (h : ∀ U ∈ S, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ X, α i = 0) ∧
      (entries K U).row c = Matrix.vecMul α (entries K U) + Λ₁.mulVec β ∧
      Λ₂.row c = Matrix.vecMul α Λ₂) :
    (S.image fun U => word U G c).card ≤ 2 ^ f := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨U₀, h₀⟩
  · simp
  let W := rowDifferences (entries K U₀) Λ₁ Λ₂ X G
  have hW : Module.finrank K W ≤ f := by
    have h' : Module.finrank K W + rowsRank Λ₂ X ≤ X.card + rowsRank Λ₁ G :=
      rowDifferences_finrank (entries K U₀) Λ₁ Λ₂ X G
    omega
  refine le_trans (binary_le W _ (spread K) ?_ ?_ ?_) (Nat.pow_le_pow_right (by norm_num) hW)
  · intro a _ b _ hab
    funext i
    have := congrFun hab i.1
    simp only [spread, i.2, dite_eq_left] at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro a _ i
    unfold spread; split_ifs <;> simp
  · have key : ∀ U ∈ S, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ X, α i = 0) ∧
        spread K (word U G c) = cut K G (Matrix.vecMul α (entries K U₀) + Λ₁.mulVec β) ∧
        Λ₂.row c = Matrix.vecMul α Λ₂ := by
      intro U hU
      obtain ⟨α, β, h0, e1, e2⟩ := h U hU
      refine ⟨α, β, h0, ?_, e2⟩
      funext i
      rw [spread_word]
      change _ = if i ∈ G then _ else _
      split_ifs with hi
      · change (entries K U).row c i = _
        rw [e1, Pi.add_apply, Pi.add_apply]
        congr 1
        change ∑ k, α k * entries K U k i = ∑ k, α k * entries K U₀ k i
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ X
        · rw [show entries K U k i = entries K U₀ k i by
            simp [entries, hS U hU U₀ h₀ k (hX hk) i hi]]
        · rw [h0 k hk, zero_mul, zero_mul]
      · rfl
    intro a ha b hb
    obtain ⟨U, hU, rfl⟩ := mem_image.1 ha
    obtain ⟨V, hV, rfl⟩ := mem_image.1 hb
    obtain ⟨α, β, h0, e1, e2⟩ := key U hU
    obtain ⟨α', β', h0', e1', e2'⟩ := key V hV
    rw [e1, e1']
    exact mem_rowDifferences _ _ _ _ _ _ _ _ _ h0 h0' (e2.symm.trans e2')

/-- The encoding of Theorem 4.2, with an arbitrary bound `M` for the number of
families of words on the indices omitted on both sides. -/
theorem encoding (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (A T Δ₂ Δ₁ : Finset (Fin s))
    (h2 : Δ₂ ⊆ A \ T) (h1 : Δ₁ ⊆ Aᶜ \ T) (δ : ℕ) (c2 : Δ₂.card = δ) (c1 : Δ₁.card = δ)
    (g e M : ℕ) (hg : (kept A T Δ₂ Δ₁).card = g)
    (he : e = rowsRank Λ₁ (A \ (T ∪ Δ₂)) + rowsRank Λ₂ (Aᶜ \ (T ∪ Δ₁)))
    (hM : ∀ U, Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U →
      ∀ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
      core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 → P * core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1 →
      ((univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Bool)).filter fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 →
          Fits (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')).card ≤ M) :
    ((univ : Finset (Fin s → Fin s → Bool)).filter (Labelled Λ₁ Λ₂ A T Δ₂ Δ₁)).card ≤
      2 ^ (g*(g+1)/2 + δ*(g+e) + δ*(δ+1)) * M := by
  set G := kept A T Δ₂ Δ₁ with hG
  set S := (univ : Finset (Fin s → Fin s → Bool)).filter (Labelled Λ₁ Λ₂ A T Δ₂ Δ₁) with hSdef
  have mS : ∀ U ∈ S, Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U := fun U hU => (mem_filter.1 hU).2
  let Code := (_ : Sym2 ↥G → Bool) × ((↥Δ₂ → ↥G → Bool) × (↥Δ₁ → ↥G → Bool) ×
    (Sym2 ↥Δ₂ → Bool) × (Sym2 ↥Δ₁ → Bool))
  let φ : (Fin s → Fin s → Bool) → Code := fun U =>
    ⟨block U G, fun c => word U G c.1, fun c => word U G c.1, block U Δ₂, block U Δ₁⟩
  have base : ∀ U ∈ S, ∀ V ∈ S, φ U = φ V → SameBase A T Δ₂ Δ₁ U V := by
    intro U hU V hV h
    have sU := (mS U hU).1
    have sV := (mS V hV).1
    have a : block U G = block V G := congrArg Sigma.fst h
    have h' := congrArg (fun x : Code => x.2) h
    have b := congrArg Prod.fst h'
    have c := congrArg (fun x => x.2.1) h'
    have e := congrArg (fun x => x.2.2.1) h'
    have f := congrArg (fun x => x.2.2.2) h'
    exact ⟨block_eq sU sV _ a, fun i hi j hj => congrFun (congrFun b ⟨i, hi⟩) ⟨j, hj⟩,
      fun i hi j hj => congrFun (congrFun c ⟨i, hi⟩) ⟨j, hj⟩, block_eq sU sV _ e, block_eq sU sV _ f⟩
  have fiber : ∀ a ∈ S.image φ, (S.filter fun U => φ U = a).card ≤ M := by
    intro a ha
    obtain ⟨U₀, hU₀, rfl⟩ := mem_image.1 ha
    have L₀ := mS U₀ hU₀
    obtain ⟨P, p1, p2, -⟩ := L₀.2.2.2
    refine le_trans (card_le_card_of_injOn (fun U (c : ↥T) => word U G c.1) ?_ ?_) (hM U₀ L₀ P p1 p2)
    · intro U hU
      have hU' := mem_filter.1 hU
      have L := mS U hU'.1
      obtain ⟨r1, r2, r3, -⟩ := recover h1 h2 L L₀ (base U hU'.1 U₀ hU₀ hU'.2)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun c c' _ => ?_⟩)
      have := fits_word h1 h2 L P (by rw [r1]; exact p1) (by rw [r1]; exact p2) c.1 c'.1
      unfold Fits at this ⊢
      rwa [r2, r3] at this
    · intro U hU V hV hw
      have hU' := mem_filter.1 hU
      have hV' := mem_filter.1 hV
      exact (recover h1 h2 (mS U hU'.1) (mS V hV'.1)
        (base U hU'.1 V hV'.1 (hU'.2.trans hV'.2.symm))).2.2.2
        fun c hc => congrFun hw ⟨c, hc⟩
  have u1 := rowsRank_union Λ₁ (A \ (T ∪ Δ₂)) (Aᶜ \ (T ∪ Δ₁))
  have u2 := rowsRank_union Λ₂ (A \ (T ∪ Δ₂)) (Aᶜ \ (T ∪ Δ₁))
  have v1 := rowsRank_le_card Λ₂ (A \ (T ∪ Δ₂))
  have v2 := rowsRank_le_card Λ₁ (Aᶜ \ (T ∪ Δ₁))
  have cG : (A \ (T ∪ Δ₂)).card + (Aᶜ \ (T ∪ Δ₁)).card = g := by
    rw [← hg, hG, kept, card_union_of_disjoint]
    exact disjoint_left.2 fun x hx hx' => mem_compl.1 (mem_sdiff.1 hx').1 (mem_sdiff.1 hx).1
  obtain ⟨f₂, hf₂⟩ : ∃ f₂, f₂ + rowsRank Λ₂ (A \ (T ∪ Δ₂)) =
      (A \ (T ∪ Δ₂)).card + rowsRank Λ₁ G := ⟨_, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f₁, f₁ + rowsRank Λ₁ (Aᶜ \ (T ∪ Δ₁)) =
      (Aᶜ \ (T ∪ Δ₁)).card + rowsRank Λ₂ G := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have hff : f₂ + f₁ ≤ g + e := by
    rw [hG] at hf₂ hf₁; unfold kept at hf₂ hf₁; omega
  let R₂ : (Sym2 ↥G → Bool) → ↥Δ₂ → Finset (↥G → Bool) := fun a c =>
    (S.filter fun U => block U G = a).image fun U => word U G c.1
  let R₁ : (Sym2 ↥G → Bool) → ↥Δ₁ → Finset (↥G → Bool) := fun a c =>
    (S.filter fun U => block U G = a).image fun U => word U G c.1
  have same : ∀ a, ∀ U ∈ S.filter (fun U => block U G = a), ∀ V ∈ S.filter (fun U => block U G = a),
      ∀ i ∈ G, ∀ j ∈ G, U i j = V i j := by
    intro a U hU V hV
    have hU' := mem_filter.1 hU
    have hV' := mem_filter.1 hV
    exact block_eq (mS U hU'.1).1 (mS V hV'.1).1 G (hU'.2.trans hV'.2.symm)
  have cR₂ : ∀ a c, (R₂ a c).card ≤ 2 ^ f₂ := fun a c =>
    word_bound Λ₁ Λ₂ (A \ (T ∪ Δ₂)) G subset_union_left _ c.1 f₂ hf₂.ge (same a)
      fun U hU => (mS U (mem_filter.1 hU).1).2.1 c.1 c.2
  have cR₁ : ∀ a c, (R₁ a c).card ≤ 2 ^ f₁ := fun a c =>
    word_bound Λ₂ Λ₁ (Aᶜ \ (T ∪ Δ₁)) G subset_union_right _ c.1 f₁ hf₁.ge (same a)
      fun U hU => by
        have L := mS U (mem_filter.1 hU).1
        obtain ⟨α, β, h0, e1, e2⟩ := L.2.2.1 c.1 c.2
        have ht : (entries K U).transpose = entries K U := by
          ext i j; exact symm_entries L.1 j i
        refine ⟨α, β, h0, ?_, e2⟩
        calc (entries K U).row c.1 = (entries K U).col c.1 := by
              funext i; exact symm_entries L.1 c.1 i
          _ = _ := by rw [e1, ← Matrix.vecMul_transpose, ht]
  have img : (S.image φ).card ≤ 2 ^ (g*(g+1)/2 + δ*(g+e) + δ*(δ+1)) := by
    calc (S.image φ).card ≤ ((univ : Finset (Sym2 ↥G → Bool)).sigma fun a =>
          Fintype.piFinset (R₂ a) ×ˢ Fintype.piFinset (R₁ a) ×ˢ
            (univ : Finset (Sym2 ↥Δ₂ → Bool)) ×ˢ (univ : Finset (Sym2 ↥Δ₁ → Bool))).card := by
          refine card_le_card fun x hx => ?_
          obtain ⟨U, hU, rfl⟩ := mem_image.1 hx
          have hU' : U ∈ S.filter fun V => block V G = block U G := mem_filter.2 ⟨hU, rfl⟩
          exact mem_sigma.2 ⟨mem_univ _, mem_product.2
            ⟨Fintype.mem_piFinset.2 fun c => mem_image_of_mem (fun U => word U G c.1) hU',
              mem_product.2
              ⟨Fintype.mem_piFinset.2 fun c => mem_image_of_mem (fun U => word U G c.1) hU',
                mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩⟩⟩
      _ ≤ ∑ _a : Sym2 ↥G → Bool, (2^f₂)^δ * ((2^f₁)^δ * (2^(δ*(δ+1)/2) * 2^(δ*(δ+1)/2))) := by
          rw [card_sigma]
          refine sum_le_sum fun a _ => ?_
          rw [card_product, card_product, card_product, card_univ, card_univ, block_card, block_card,
            c2, c1, Fintype.card_piFinset, Fintype.card_piFinset]
          gcongr
          · refine (prod_le_prod' fun c _ => cR₂ a c).trans ?_
            simp [c2]
          · refine (prod_le_prod' fun c _ => cR₁ a c).trans ?_
            simp [c1]
      _ = 2 ^ (g*(g+1)/2 + δ*(f₂+f₁) + δ*(δ+1)) := by
          rw [sum_const, card_univ, block_card, hg, smul_eq_mul]
          have : δ*(δ+1) = δ*(δ+1)/2 + δ*(δ+1)/2 := by
            have := Nat.div_mul_cancel (Nat.even_mul_succ_self δ).two_dvd; omega
          conv_rhs => rw [this]
          rw [← pow_mul, ← pow_mul]
          simp only [← pow_add]
          congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by gcongr)
  calc S.card ≤ M * (S.image φ).card := card_le_mul_card_image S M fiber
    _ ≤ M * _ := Nat.mul_le_mul_left _ img
    _ = _ := Nat.mul_comm _ _

end FiniteMath.SymmCount
