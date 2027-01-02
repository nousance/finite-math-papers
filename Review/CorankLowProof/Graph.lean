module

public import Review.CorankLowProof.Cover
public import Review.ProductSplit.Solution
public import Review.BinaryProducts.Solution

@[expose] public section

/-! # Tables of split graphs -/

noncomputable section
namespace CorankLow

open Finset Matrix
open FiniteMath.Verification.ProductSplit (Stable Clique board Embeds Split Band)
open scoped Classical

variable {m n a b h r k : ℕ} {V : Type}

/-- The table of a graph. -/
def bd (g : V → V → Prop) : Stable g → Clique g → Bool := fun R D => !(decide (Disjoint R.1 D.1))

theorem bd_apply (g : V → V → Prop) (R : Stable g) (D : Clique g) [Decidable (Disjoint R.1 D.1)] :
    bd g R D = !(decide (Disjoint R.1 D.1)) := by
  unfold bd
  congr!

theorem mat_bd (g : V → V → Prop) : mat (bd g) = board g := by
  ext R D
  change sg (!(decide (Disjoint R.1 D.1))) = if Disjoint R.1 D.1 then (1:ℝ) else -1
  by_cases h : Disjoint R.1 D.1 <;> simp [h]

/-- The split graph on `h` vertices whose clique part is the first `k` of them. -/
def std (k : ℕ) (E : Fin k → Fin h → Bool) : Fin h → Fin h → Prop := fun i j =>
  i ≠ j ∧ ((i.val < k ∧ j.val < k) ∨ (k ≤ j.val ∧ ∃ hi : i.val < k, E ⟨i, hi⟩ j = true) ∨
    (k ≤ i.val ∧ ∃ hj : j.val < k, E ⟨j, hj⟩ i = true))

theorem std_split (k : ℕ) (E : Fin k → Fin h → Bool) :
    Split (std k E) (univ.filter fun i => i.val < k) := by
  refine ⟨fun i j ⟨ne, c⟩ => ⟨ne.symm, ?_⟩, fun i c => c.1 rfl, fun i hi j hj ne => ⟨ne, Or.inl
    ⟨(mem_filter.1 hi).2, (mem_filter.1 hj).2⟩⟩, fun i hi j hj ⟨ne, c⟩ => ?_⟩
  · rcases c with c | c | c
    · exact Or.inl c.symm
    · exact Or.inr (Or.inr c)
    · exact Or.inr (Or.inl c)
  · simp only [mem_filter, mem_univ, true_and] at hi hj
    rcases c with c | ⟨-, c, -⟩ | ⟨-, c, -⟩
    · exact hi c.1
    · exact hi c
    · exact hj c

/-- Every split graph has this form. -/
theorem to_std [Fintype V] {g : V → V → Prop} {C : Finset V} (hV : Fintype.card V = h)
    (hg : Split g C) (hC : #C = k) :
    ∃ (E : Fin k → Fin h → Bool) (e : V ≃ Fin h), ∀ v w, g v w ↔ std k E (e v) (e w) := by
  let e0 : V ≃ Fin h := Fintype.equivFinOfCardEq hV
  have hk : k ≤ h := by rw [← hC, ← hV]; exact card_le_univ C
  have c1 : Fintype.card {i // i ∈ C.map e0.toEmbedding} = Fintype.card {i : Fin h // i.val < k} := by
    rw [Fintype.card_coe, card_map, hC, Fintype.card_subtype]
    symm
    have : (univ.filter fun i : Fin h => i.val < k) = univ.image (Fin.castLE hk) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
    rw [this, card_image_of_injective _ (Fin.castLE_injective hk)]
    simp
  let e1 := Fintype.equivOfCardEq c1
  let e : V ≃ Fin h := e0.trans e1.extendSubtype
  have he (v : V) : (e v).val < k ↔ v ∈ C := by
    constructor
    · intro hv
      by_contra no
      refine Equiv.extendSubtype_not_mem e1 (e0 v) ?_ hv
      simpa using no
    · intro hv
      exact Equiv.extendSubtype_mem e1 (e0 v) (by simpa using hv)
  refine ⟨fun i j => decide (g (e.symm (Fin.castLE hk i)) (e.symm j)), e, fun v w => ?_⟩
  have ev {v : V} (hv : (e v).val < k) (w : V) :
      decide (g (e.symm (Fin.castLE hk ⟨e v, hv⟩)) (e.symm (e w))) = decide (g v w) := by
    have : Fin.castLE hk ⟨e v, hv⟩ = e v := rfl
    rw [this, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  constructor
  · intro a
    have ne : v ≠ w := fun x => hg.2.1 v (x ▸ a)
    refine ⟨fun x => ne (e.injective x), ?_⟩
    by_cases hv : v ∈ C
    · by_cases hw : w ∈ C
      · exact Or.inl ⟨(he v).2 hv, (he w).2 hw⟩
      · refine Or.inr (Or.inl ⟨not_lt.1 fun x => hw ((he w).1 x), (he v).2 hv, ?_⟩)
        exact (ev _ w).trans (decide_eq_true a)
    · by_cases hw : w ∈ C
      · refine Or.inr (Or.inr ⟨not_lt.1 fun x => hv ((he v).1 x), (he w).2 hw, ?_⟩)
        exact (ev _ v).trans (decide_eq_true (hg.1 _ _ a))
      · exact absurd a (hg.2.2.2 v hv w hw)
  · rintro ⟨ne, c | ⟨-, hv, c⟩ | ⟨-, hw, c⟩⟩
    · exact hg.2.2.1 v ((he v).1 c.1) w ((he w).1 c.2) fun x => ne (congrArg e x)
    · exact of_decide_eq_true ((ev hv w).symm.trans c)
    · exact hg.1 _ _ (of_decide_eq_true ((ev hw v).symm.trans c))

/-- A table embedded in that of a split graph embeds in one of the standard tables. -/
theorem embeds_std [Fintype V] {g : V → V → Prop} {C : Finset V} (hV : Fintype.card V = h)
    (hg : Split g C) (hC : #C = k) {T : Fin a → Fin b → Bool} (em : Embeds (mat T) g) :
    ∃ E : Fin k → Fin h → Bool, Built T (bd (std k E)) ∧ a ≤ Fintype.card (Stable (std k E)) ∧
      b ≤ Fintype.card (Clique (std k E)) := by
  obtain ⟨E, e, he⟩ := to_std hV hg hC
  obtain ⟨u, v, s, t, hs, ht, eq⟩ := em
  let u' : Fin a → Stable (std k E) := fun i => ⟨(u i).1.map e.toEmbedding, fun x hx y hy a => by
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    exact (u i).2 x' hx' y' hy' ((he _ _).2 a)⟩
  let v' : Fin b → Clique (std k E) := fun j => ⟨(v j).1.map e.toEmbedding, fun x hx y hy ne => by
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    exact (he _ _).1 ((v j).2 x' hx' y' hy' fun q => ne (by rw [q]))⟩
  have ui : Function.Injective u' := fun i j h => u.injective (Subtype.ext
    (map_injective _ (congrArg Subtype.val h)))
  have vi : Function.Injective v' := fun i j h => v.injective (Subtype.ext
    (map_injective _ (congrArg Subtype.val h)))
  refine ⟨E, ⟨u', v', fun i => bitOf (s i), fun j => bitOf (t j), fun i j => sg_inj ?_⟩,
    by simpa using Fintype.card_le_of_injective u' ui, by simpa using Fintype.card_le_of_injective v' vi⟩
  rw [sg_xor, sg_xor, sg_bitOf (hs i), sg_bitOf (ht j)]
  have h1 : sg (bd (std k E) (u' i) (v' j)) = board g (u i) (v j) := by
    rw [← mat_bd]
    change sg (bd (std k E) (u' i) (v' j)) = sg (bd g (u i) (v j))
    rw [bd_apply, bd_apply]
    have q : Disjoint (u' i).1 (v' j).1 ↔ Disjoint (u i).1 (v j).1 := disjoint_map _
    simp only [q]
  rw [h1, ← eq]
  change sg (T i j) = _ * (_ * (_ * (_ * sg (T i j))))
  have a : s i * s i = 1 := by rcases hs i with h | h <;> rw [h] <;> norm_num
  have b : t j * t j = 1 := by rcases ht j with h | h <;> rw [h] <;> norm_num
  linear_combination (-(t j * t j) * sg (T i j)) * a - sg (T i j) * b

theorem board_rank (k : ℕ) (E : Fin k → Fin h → Bool) : (board (std k E)).rank = h + 1 := by
  have := (FiniteMath.Verification.ProductSplit.maximal _ _ (std_split k E)).1
  rwa [Fintype.card_fin] at this

/-- The product bound for the whole table of a graph. -/
theorem board_product (k : ℕ) (E : Fin k → Fin h → Bool) {l : ℕ} (hl : l < h + 1)
    (ha : (h+1-l+1)*2^l < 2 * Fintype.card (Stable (std k E)))
    (hb : (h+1-l+1)*2^l < 2 * Fintype.card (Clique (std k E))) :
    Fintype.card (Stable (std k E)) * Fintype.card (Clique (std k E)) ≤
      (h+1-l)*(2^(h+1-l-1)+l)*2^l := by
  obtain ⟨rk, d1, d2, -⟩ := FiniteMath.Verification.ProductSplit.maximal _ _ (std_split k E)
  rw [Fintype.card_fin] at rk
  refine FiniteMath.Verification.BinaryProducts.signs (board (std k E)) (fun R D => ?_) d1 d2
    (h+1) l hl rk.le ha hb
  rw [← mat_bd]; exact mat_signs _ _ _

/-- With one vertex in the clique part the numbers of stable sets and cliques are explicit. -/
theorem one_sizes (hh : 1 ≤ h) (E : Fin 1 → Fin h → Bool) :
    ∃ t, Fintype.card (Stable (std 1 E)) ≤ 2^(h-1) + 2^t ∧
      Fintype.card (Clique (std 1 E)) + t ≤ 2*h ∧
      (t = 0 → ∀ j : Fin h, 1 ≤ j.val → E 0 j = true) := by
  let z : Fin h := ⟨0, hh⟩
  let X : Finset (Fin h) := univ.erase z
  let N := X.filter fun j => E 0 j = true
  let M := X.filter fun j => ¬ E 0 j = true
  have cX : #X = h - 1 := by simp [X, card_erase_of_mem]
  have cNM : #N + #M = h - 1 := by rw [← cX]; exact card_filter_add_card_filter_not _
  have pos {j : Fin h} (hj : j ≠ z) : 1 ≤ j.val := by
    by_contra no
    exact hj (Fin.ext (by change j.val = 0; omega))
  refine ⟨#M, ?_, ?_, ?_⟩
  · have : (univ : Finset (Stable (std 1 E))).image Subtype.val ⊆
        X.powerset ∪ M.powerset.image (insert z) := by
      intro R hR
      obtain ⟨⟨R, st⟩, -, rfl⟩ := mem_image.1 hR
      by_cases hz : z ∈ R
      · refine mem_union_right _ (mem_image.2 ⟨R.erase z, mem_powerset.2 fun j hj => ?_,
          insert_erase hz⟩)
        obtain ⟨ne, hj⟩ := mem_erase.1 hj
        refine mem_filter.2 ⟨mem_erase.2 ⟨ne, mem_univ _⟩, fun e => st z hz j hj ?_⟩
        exact ⟨ne.symm, Or.inr (Or.inl ⟨pos ne, Nat.one_pos, e⟩)⟩
      · exact mem_union_left _ (mem_powerset.2 fun j hj => mem_erase.2
          ⟨fun e => hz (e ▸ hj), mem_univ _⟩)
    have := (card_le_card this).trans (card_union_le _ _)
    rw [card_image_of_injective _ Subtype.val_injective, card_univ, card_powerset, cX] at this
    exact this.trans (Nat.add_le_add_left (card_image_le.trans (card_powerset _).le) _)
  · have : (univ : Finset (Clique (std 1 E))).image Subtype.val ⊆
        ({∅, {z}} : Finset (Finset (Fin h))) ∪ (X.image singleton ∪ N.image fun j => {z, j}) := by
      intro D hD
      obtain ⟨⟨D, cl⟩, -, rfl⟩ := mem_image.1 hD
      dsimp only
      have one {i j : Fin h} (hi : i ∈ D) (hj : j ∈ D) (iz : i ≠ z) (jz : j ≠ z) : i = j := by
        by_contra ne
        obtain ⟨-, c | ⟨-, c, -⟩ | ⟨-, c, -⟩⟩ := cl i hi j hj ne
        · have := pos iz; omega
        · have := pos iz; omega
        · have := pos jz; omega
      by_cases e : ∃ i ∈ D, i ≠ z
      · obtain ⟨i, hi, iz⟩ := e
        by_cases hz : z ∈ D
        · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨i, mem_filter.2
            ⟨mem_erase.2 ⟨iz, mem_univ _⟩, ?_⟩, ?_⟩))
          · obtain ⟨-, c | ⟨-, c, e⟩ | ⟨c, -⟩⟩ := cl z hz i hi iz.symm
            · have := pos iz; omega
            · exact e
            · exact absurd c (by change ¬ 1 ≤ 0; omega)
          · ext j
            rw [mem_insert, mem_singleton]
            constructor
            · rintro (rfl | rfl) <;> assumption
            · intro hj
              by_cases jz : j = z
              · exact Or.inl jz
              · exact Or.inr (one hj hi jz iz)
        · refine mem_union_right _ (mem_union_left _ (mem_image.2 ⟨i, mem_erase.2
            ⟨iz, mem_univ _⟩, ?_⟩))
          ext j
          rw [mem_singleton]
          constructor
          · rintro rfl; assumption
          · intro hj
            exact one hj hi (fun q => hz (q ▸ hj)) iz
      · push Not at e
        refine mem_union_left _ ?_
        rw [mem_insert, mem_singleton]
        exact subset_singleton_iff.1 fun j hj => mem_singleton.2 (e j hj)
    have := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add card_le_two
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))))
    rw [card_image_of_injective _ Subtype.val_injective, card_univ, cX] at this
    have this : Fintype.card (Clique (std 1 E)) ≤ _ := this
    omega
  · intro h0 j hj
    have := card_eq_zero.1 h0
    by_contra no
    have m : j ∈ M := mem_filter.2 ⟨mem_erase.2 ⟨fun e => by
      rw [e] at hj; exact absurd hj (by change ¬ 1 ≤ 0; omega), mem_univ _⟩, no⟩
    rw [this] at m
    exact notMem_empty _ m

end CorankLow
