module

public import Review.SymmBlockRankProof.Frame

@[expose] public section

/-! # The self product of one frame, with the saving from the signed part -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount
open scoped Classical

variable {s : ℕ}

theorem half_card (Z : Finset (Fin s × Fin s)) (hZ : ∀ p ∈ Z, p.swap ∈ Z) :
    2 * (univ.filter fun p : Fin s × Fin s => p ∉ Z ∧ p.1 ≤ p.2).card + Z.card ≤ s^2 + s := by
  set T : Finset (Fin s × Fin s) := univ.filter fun p => p ∉ Z ∧ p.1 ≤ p.2 with hT
  let T' : Finset (Fin s × Fin s) := T.map (Equiv.prodComm _ _).toEmbedding
  have mT' : ∀ p, p ∈ T' ↔ p ∉ Z ∧ p.2 ≤ p.1 := by
    intro p
    simp only [T', T, mem_map_equiv, mem_filter, mem_univ, true_and]
    refine and_congr ⟨fun h hp => h (hZ _ hp), fun h hp => h ?_⟩ Iff.rfl
    have := hZ _ hp; simpa using this
  have c1 : T'.card = T.card := card_map _
  have c2 : (T ∪ T').card + (T ∩ T').card = T.card + T'.card := card_union_add_card_inter _ _
  have c3 : (T ∪ T').card + Z.card ≤ s^2 := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun p hp hz => by
      rcases mem_union.1 hp with h | h
      · exact (mem_filter.1 h).2.1 hz
      · exact ((mT' p).1 h).1 hz)]
    refine (card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  have c4 : (T ∩ T').card ≤ s := by
    refine (card_le_card_of_injOn (t := (univ : Finset (Fin s))) Prod.fst (fun _ _ => mem_univ _) ?_).trans
      (by simp)
    intro p hp q hq h
    have eqd : ∀ p ∈ (T ∩ T' : Finset _), p.1 = p.2 := fun p hp =>
      le_antisymm (mem_filter.1 (mem_inter.1 hp).1).2.2 ((mT' p).1 (mem_inter.1 hp).2).2
    exact Prod.ext h ((eqd p hp).symm.trans (h.trans (eqd q hq)))
  omega

/-- Each index `i` excludes one value of its own pair of bits. -/
theorem pair_saving {κ ι : Type} [Fintype κ] [Fintype ι] (q : ι × Bool → κ) (hq : Function.Injective q)
    (S : Finset (κ → Bool)) (hb : ∀ x₀ ∈ S, ∀ i, ∃ β : Bool × Bool, ∀ x ∈ S,
      (∀ k, k ∉ Set.range q → x k = x₀ k) → (x (q (i, false)), x (q (i, true))) ≠ β) :
    S.card ≤ 2^(Fintype.card κ - 2*Fintype.card ι) * 3^Fintype.card ι := by
  have cR : (univ.image q).card = 2 * Fintype.card ι := by
    rw [card_image_of_injective _ hq, card_univ, Fintype.card_prod, Fintype.card_bool]; ring
  have := SymmBlock.freeze (univ.image q) S (3^Fintype.card ι) (by
    intro a
    rcases (S.filter fun x => (fun i : {i // i ∉ univ.image q} => x i) = a).eq_empty_or_nonempty with h | ⟨x₀, h₀⟩
    · rw [h, card_empty]; positivity
    obtain ⟨hx, hxa⟩ := mem_filter.1 h₀
    choose β hβ using hb x₀ hx
    have c : (Fintype.piFinset fun i => (univ : Finset (Bool × Bool)).erase (β i)).card = 3^Fintype.card ι := by
      rw [Fintype.card_piFinset, prod_congr rfl fun i _ => card_erase_of_mem (mem_univ _), prod_const]
      simp
    rw [← c]
    have agree : ∀ x ∈ S.filter fun x => (fun i : {i // i ∉ univ.image q} => x i) = a,
        ∀ k, k ∉ Set.range q → x k = x₀ k := by
      intro x hx k hk
      have h1 := (mem_filter.1 hx).2.trans hxa.symm
      exact congrFun h1 ⟨k, by simpa using hk⟩
    refine card_le_card_of_injOn (fun x i => (x (q (i, false)), x (q (i, true)))) ?_ ?_
    · intro x hx
      refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_erase.2 ⟨?_, mem_univ _⟩)
      exact hβ i x (mem_filter.1 hx).1 (agree x hx)
    · intro x hx y hy hxy
      funext k
      by_cases hk : k ∈ Set.range q
      · obtain ⟨⟨i, b⟩, rfl⟩ := hk
        have := congrFun hxy i
        simp only [Prod.mk.injEq] at this
        cases b
        · exact this.1
        · exact this.2
      · exact (agree x hx k hk).trans (agree y hy k hk).symm)
  rwa [cR] at this

/-- The four terms of a product entry. -/
theorem product_entry (f : Frame s) (U : Board s) {i j : Fin s} (hi : f.1 i = true) (hj : f.1 j = true) :
    ((mat f)ᵀ * rational U * mat f) i j = rational U i j + off f (f.2.1 j) j * rational U i (f.2.1 j) +
      off f (f.2.1 i) i * rational U (f.2.1 i) j +
      off f (f.2.1 i) i * off f (f.2.1 j) j * rational U (f.2.1 i) (f.2.1 j) := by
  have col : ∀ (c : Fin s) (v : Fin s → ℚ), f.1 c = true →
      ∑ r, mat f r c * v r = v c + off f (f.2.1 c) c * v (f.2.1 c) := by
    intro c v hc
    have : ∀ r, mat f r c * v r = (if r = c then v c else 0) +
        if r = f.2.1 c then off f (f.2.1 c) c * v (f.2.1 c) else 0 := by
      intro r
      simp only [mat, add_apply, pr, off, of_apply, diagonal_apply, hc, true_and]
      by_cases a : r = c <;> by_cases b : r = f.2.1 c <;> simp_all
    rw [sum_congr rfl fun r _ => this r, sum_add_distrib]; simp
  rw [Matrix.mul_apply, sum_congr rfl fun k _ => mul_comm _ _, col j _ hj]
  have e : ∀ k, ((mat f)ᵀ * rational U) i k = rational U i k + off f (f.2.1 i) i * rational U (f.2.1 i) k := by
    intro k; rw [Matrix.mul_apply]; exact col i (fun r => rational U r k) hi
  rw [e, e]; ring

theorem off_ne {f : Frame s} {r c : Fin s} (h : off f r c ≠ 0) : f.1 c = true ∧ f.1 r = false ∧ r = f.2.1 c ∧
    (off f r c = 1 ∨ off f r c = -1) := by
  simp only [off, of_apply] at h ⊢
  by_cases h1 : f.1 c = true ∧ f.1 r = false ∧ r = f.2.1 c
  · rw [if_pos h1] at h ⊢
    exact ⟨h1.1, h1.2.1, h1.2.2, (sg_cases _).resolve_left h⟩
  · exact absurd (if_neg h1) h

theorem extreme {α β p q K : ℚ} (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1) (hp : p = 0 ∨ p = 1)
    (hq : q = 0 ∨ q = 1)
    (h : p + β * (if (!decide (β = 1)) = true then 1 else 0) + α * (if (!decide (α = 1)) = true then 1 else 0) + K =
      q + β * (if decide (β = 1) = true then 1 else 0) + α * (if decide (α = 1) = true then 1 else 0) + K) : False := by
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> rcases hp with rfl | rfl <;>
    rcases hq with rfl | rfl <;> norm_num at h <;> linarith

theorem count_hubs (f : Frame s) (M : Matrix (Fin s) (Fin s) ℚ) (𝒰 : Finset (Board s))
    (hs : ∀ U ∈ 𝒰, ∀ i j, U i j = U j i) (h : ∀ U ∈ 𝒰, (mat f)ᵀ * rational U * mat f = M) (v : ℕ)
    (hv : 2*v ≤ (hubs f).card) :
    ∃ m, 2*v^2 ≤ m ∧ 𝒰.card ≤ 2^(m - 2*v^2) * 3^(v^2) ∧ 2*m + (inside f).card^2 ≤ s^2 + s := by
  -- distinct hubs with their columns
  obtain ⟨e⟩ : Nonempty (Fin v ⊕ Fin v ↪ hubs f) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]; omega
  have hcol : ∀ k, ∃ c, off f (e k).1 c ≠ 0 := fun k => (mem_filter.1 (e k).2).2
  choose c hc using hcol
  have hc1 : ∀ k, f.1 (c k) = true := fun k => (off_ne (hc k)).1
  have hc2 : ∀ k, f.1 (e k).1 = false := fun k => (off_ne (hc k)).2.1
  have hc3 : ∀ k, (e k).1 = f.2.1 (c k) := fun k => (off_ne (hc k)).2.2.1
  have hc4 : ∀ k, off f (f.2.1 (c k)) (c k) = 1 ∨ off f (f.2.1 (c k)) (c k) = -1 := fun k => by
    have := (off_ne (hc k)).2.2.2; rwa [hc3 k] at this
  have cinj : Function.Injective c := by
    intro k l hkl
    refine e.injective (Subtype.ext ?_)
    rw [hc3, hc3, hkl]
  have einj : ∀ {k l}, (e k).1 = (e l).1 → k = l := fun h => e.injective (Subtype.ext h)
  let Z : Finset (Fin s × Fin s) := inside f ×ˢ inside f
  have mZ : ∀ p : Fin s × Fin s, p ∈ Z ↔ f.1 p.1 = true ∧ f.1 p.2 = true := by
    intro p; simp [Z, inside, mem_product]
  let T : Finset (Fin s × Fin s) := univ.filter fun p => p ∉ Z ∧ p.1 ≤ p.2
  have cT := half_card Z (fun p hp => (mZ _).2 ((mZ p).1 hp).symm)
  -- the position of an unordered pair
  have hpos : ∀ i j, ¬(f.1 i = true ∧ f.1 j = true) → (if i ≤ j then (i, j) else (j, i)) ∈ T := by
    intro i j hij
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [mZ]; split_ifs
      · exact hij
      · exact fun h => hij h.symm
    · split_ifs with h
      · exact h
      · exact (not_le.1 h).le
  let pos : ∀ i j, ¬(f.1 i = true ∧ f.1 j = true) → T := fun i j hij => ⟨_, hpos i j hij⟩
  let ρ : Board s → T → Bool := fun U t => U t.1.1 t.1.2
  have ρpos : ∀ U ∈ 𝒰, ∀ i j (hij : ¬(f.1 i = true ∧ f.1 j = true)), ρ U (pos i j hij) = U i j := by
    intro U hU i j hij
    change U (if i ≤ j then (i, j) else (j, i)).1 (if i ≤ j then (i, j) else (j, i)).2 = U i j
    split_ifs
    · rfl
    · exact hs U hU j i
  have posinj : ∀ {i j i' j'} (h1 : ¬(f.1 i = true ∧ f.1 j = true)) (h2 : ¬(f.1 i' = true ∧ f.1 j' = true)),
      pos i j h1 = pos i' j' h2 → (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
    intro i j i' j' h1 h2 h
    have := congrArg Subtype.val h
    simp only [pos] at this
    split_ifs at this <;> simp only [Prod.mk.injEq] at this <;> tauto
  have rinj : ∀ U ∈ 𝒰, ∀ U' ∈ 𝒰, ρ U = ρ U' → U = U' := by
    intro U hU U' hU' hh
    have out : ∀ i j, ¬(f.1 i = true ∧ f.1 j = true) → rational U i j = rational U' i j := by
      intro i j hij
      have := (ρpos U hU i j hij).symm.trans ((congrFun hh (pos i j hij)).trans (ρpos U' hU' i j hij))
      simp only [rational, of_apply, this]
    refine rational_inj (Matrix.ext fun i j => ?_)
    by_cases hij : f.1 i = true ∧ f.1 j = true
    · have e1 := product_entry f U hij.1 hij.2
      have e2 := product_entry f U' hij.1 hij.2
      rw [h U hU] at e1
      rw [h U' hU', e1] at e2
      have o : ∀ {c}, off f (f.2.1 c) c ≠ 0 → f.1 (f.2.1 c) = false := fun h => (off_ne h).2.1
      have t1 : off f (f.2.1 j) j * rational U i (f.2.1 j) = off f (f.2.1 j) j * rational U' i (f.2.1 j) := by
        by_cases h0 : off f (f.2.1 j) j = 0
        · rw [h0, zero_mul, zero_mul]
        · rw [out _ _ (by rw [o h0]; simp)]
      have t2 : off f (f.2.1 i) i * rational U (f.2.1 i) j = off f (f.2.1 i) i * rational U' (f.2.1 i) j := by
        by_cases h0 : off f (f.2.1 i) i = 0
        · rw [h0, zero_mul, zero_mul]
        · rw [out _ _ (by rw [o h0]; simp)]
      have t3 : off f (f.2.1 i) i * off f (f.2.1 j) j * rational U (f.2.1 i) (f.2.1 j) =
          off f (f.2.1 i) i * off f (f.2.1 j) j * rational U' (f.2.1 i) (f.2.1 j) := by
        by_cases h0 : off f (f.2.1 i) i = 0
        · rw [h0, zero_mul, zero_mul, zero_mul]
        · rw [out _ _ (by rw [o h0]; simp)]
      rw [t1, t2, t3] at e2
      linarith
    · exact out i j hij
  let q : (Fin v × Fin v) × Bool → T := fun k => if k.2 = false then
      pos (c (Sum.inl k.1.1)) (e (Sum.inr k.1.2)).1 (by rw [hc2]; simp)
    else pos (e (Sum.inl k.1.1)).1 (c (Sum.inr k.1.2)) (by rw [hc2]; simp)
  have ce : ∀ k l, c k ≠ (e l).1 := fun k l h => by
    have h1 := hc1 k; rw [h, hc2] at h1; exact absurd h1 (by simp)
  have pe : ∀ k l, ¬(f.1 (e k).1 = true ∧ f.1 (c l) = true) := fun k l => by rw [hc2]; simp
  have pc : ∀ k l, ¬(f.1 (c k) = true ∧ f.1 (e l).1 = true) := fun k l => by rw [hc2]; simp
  have qinj : Function.Injective q := by
    rintro ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩ hh
    cases d <;> cases d' <;> simp only [q, if_true, Bool.true_eq_false, if_false] at hh
    · rcases posinj (pc _ _) (pc _ _) hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := cinj h1; have := einj h2; simp_all
      · exact absurd h1 (ce _ _)
    · rcases posinj (pc _ _) (pe _ _) hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 (ce _ _)
      · have := einj h2; simp at this
    · rcases posinj (pe _ _) (pc _ _) hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1.symm (ce _ _)
      · have := einj h1; simp at this
    · rcases posinj (pe _ _) (pe _ _) hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := cinj h2; have := einj h1; simp_all
      · exact absurd h1.symm (ce _ _)
  refine ⟨T.card, ?_, ?_, by
    have : Z.card = (inside f).card^2 := by rw [card_product, sq]
    rw [← this]; exact cT⟩
  · have := Fintype.card_le_of_injective _ qinj
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] at this
    rw [sq]; omega
  have main := pair_saving q qinj (𝒰.image ρ) (by
    intro x₀ hx₀ i
    let a := c (Sum.inl i.1)
    let b := c (Sum.inr i.2)
    let hi : Bool × Bool := (decide (off f (f.2.1 b) b = 1), decide (off f (f.2.1 a) a = 1))
    by_cases hatt : ∃ x ∈ 𝒰.image ρ, (∀ k, k ∉ Set.range q → x k = x₀ k) ∧
        (x (q (i, false)), x (q (i, true))) = hi
    · refine ⟨(!hi.1, !hi.2), fun x hx hag heq => ?_⟩
      obtain ⟨y, hy, yag, yeq⟩ := hatt
      obtain ⟨U, hU, rfl⟩ := mem_image.1 hx
      obtain ⟨U', hU', rfl⟩ := mem_image.1 hy
      have q0 : ∀ U ∈ 𝒰, ρ U (q (i, false)) = U a (f.2.1 b) := by
        intro U hU
        exact (ρpos U hU _ _ (by rw [hc2]; simp)).trans (by rw [hc3])
      have q1 : ∀ U ∈ 𝒰, ρ U (q (i, true)) = U (f.2.1 a) b := by
        intro U hU
        exact (ρpos U hU _ _ (by rw [hc2]; simp)).trans (by rw [hc3])
      have na : f.1 (f.2.1 a) = false := by rw [← hc3]; exact hc2 _
      have nb : f.1 (f.2.1 b) = false := by rw [← hc3]; exact hc2 _
      have nn : ¬(f.1 (f.2.1 a) = true ∧ f.1 (f.2.1 b) = true) := by rw [na]; simp
      have hh : U (f.2.1 a) (f.2.1 b) = U' (f.2.1 a) (f.2.1 b) := by
        have nr : pos (f.2.1 a) (f.2.1 b) nn ∉ Set.range q := by
          rintro ⟨⟨⟨a', b'⟩, d⟩, h⟩
          cases d <;> simp only [q, if_true, Bool.true_eq_false, if_false] at h <;>
            rcases posinj (by rw [hc2]; simp) nn h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := hc1 (Sum.inl a'); rw [h1, na] at this; simp at this
          · have := hc1 (Sum.inl a'); rw [h1, nb] at this; simp at this
          · have := hc1 (Sum.inr b'); rw [h2, nb] at this; simp at this
          · have := hc1 (Sum.inr b'); rw [h2, na] at this; simp at this
        exact (ρpos U hU _ _ nn).symm.trans (((hag _ nr).trans (yag _ nr).symm).trans (ρpos U' hU' _ _ nn))
      have e1 := product_entry f U (hc1 (Sum.inl i.1)) (hc1 (Sum.inr i.2))
      have e2 := product_entry f U' (hc1 (Sum.inl i.1)) (hc1 (Sum.inr i.2))
      rw [h U hU] at e1
      rw [h U' hU', e1] at e2
      rw [q0 U hU, q1 U hU] at heq
      rw [q0 U' hU', q1 U' hU'] at yeq
      obtain ⟨x1, x2⟩ : U a (f.2.1 b) = !hi.1 ∧ U (f.2.1 a) b = !hi.2 := Prod.ext_iff.1 heq
      obtain ⟨y1, y2⟩ : U' a (f.2.1 b) = hi.1 ∧ U' (f.2.1 a) b = hi.2 := Prod.ext_iff.1 yeq
      have r : ∀ (V : Board s) x y, rational V x y = if V x y then 1 else 0 := fun _ _ _ => rfl
      change rational U a b + off f (f.2.1 b) b * rational U a (f.2.1 b) + off f (f.2.1 a) a * rational U (f.2.1 a) b + _ * rational U (f.2.1 a) (f.2.1 b) =
        rational U' a b + off f (f.2.1 b) b * rational U' a (f.2.1 b) + off f (f.2.1 a) a * rational U' (f.2.1 a) b + _ * rational U' (f.2.1 a) (f.2.1 b) at e2
      rw [r U a (f.2.1 b), r U (f.2.1 a) b, r U' a (f.2.1 b), r U' (f.2.1 a) b, r U (f.2.1 a) (f.2.1 b), r U' (f.2.1 a) (f.2.1 b), hh,
        x1, x2, y1, y2, r U a b, r U' a b] at e2
      have oa : off f (f.2.1 a) a = 1 ∨ off f (f.2.1 a) a = -1 := hc4 (Sum.inl i.1)
      have ob : off f (f.2.1 b) b = 1 ∨ off f (f.2.1 b) b = -1 := hc4 (Sum.inr i.2)
      exact extreme oa ob (by split_ifs <;> simp) (by split_ifs <;> simp) e2
    · refine ⟨hi, fun x hx hag heq => hatt ⟨x, hx, hag, heq⟩⟩)
  rw [card_image_of_injOn (fun U hU U' hU' => rinj U hU U' hU')] at main
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, ← sq] at main
  exact main

end FiniteMath.SymmBlockRank
