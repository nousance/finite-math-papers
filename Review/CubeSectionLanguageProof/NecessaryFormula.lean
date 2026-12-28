module

public import Review.CubeSectionLanguageProof.NecessaryChoice
public import Review.CubeSectionLanguageProof.LangCounts

@[expose] public section

/-! # Theorem 11.5, Step 3: the formula and its count

The variables are `z` for the coordinates in `B`, then `w_1, …, w_h`, a block for each pair `(l, q)` with
`q < m_l`, which has one variable for each coordinate outside `B ∪ {j}`, and `e₀` further ones. For each pair
`(l, q)` the formula has the constraint with `z` at `B`, `w_l` at `j` and the block at the other coordinates. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset
open scoped Classical

/-- The count for blocks: the blocks of `l` are independent of each other, given `γ` and `w_l`. -/
theorem count_blocks {Γ F U : Type} [Fintype Γ] [Fintype F] [Fintype U] {h : ℕ} (m : Fin h → ℕ)
    (S : Γ → ZMod 2 → Finset F) :
    #{z : Γ × (Fin h → ZMod 2) × ((Σ l, Fin (m l)) → F) × U | ∀ t, z.2.2.1 t ∈ S z.1 (z.2.1 t.1)} =
      ∑ γ, Fintype.card U * ∏ l, (#(S γ 0)^(m l) + #(S γ 1)^(m l)) := by
  have hy : ∀ (γ : Γ) (w : Fin h → ZMod 2),
      ∑ y : (Σ l, Fin (m l)) → F, (if ∀ t, y t ∈ S γ (w t.1) then 1 else 0) = ∏ l, #(S γ (w l))^(m l) := by
    intro γ w
    rw [← card_filter]
    have : ({y | ∀ t, y t ∈ S γ (w t.1)} : Finset ((Σ l, Fin (m l)) → F)) =
        Fintype.piFinset fun t => S γ (w t.1) := by
      ext y; simp [Fintype.mem_piFinset]
    rw [this, Fintype.card_piFinset, Fintype.prod_sigma]
    exact prod_congr rfl fun l _ => by simp
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun γ _ => ?_
  rw [Fintype.sum_prod_type]
  have h2 : ∀ w : Fin h → ZMod 2,
      ∑ yu : ((Σ l, Fin (m l)) → F) × U, (if ∀ t, yu.1 t ∈ S γ (w t.1) then 1 else 0) =
        Fintype.card U * ∏ l, #(S γ (w l))^(m l) := by
    intro w
    rw [Fintype.sum_prod_type, ← hy γ w, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases H : ∀ t, y t ∈ S γ (w t.1)
    · simp [H]
    · simp [H]
  rw [sum_congr rfl fun w _ => h2 w, ← mul_sum]
  congr 1
  have := Finset.prod_univ_sum (fun _ : Fin h => (univ : Finset (ZMod 2)))
    (fun l v => #(S γ v)^(m l))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact prod_congr rfl fun l _ => Fin.sum_univ_two (fun v : Fin 2 => #(S γ v)^(m l))

variable {s h : ℕ}

/-- The assignments of the coordinates outside `B ∪ {j}` that give an element of `Q`. -/
def block (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (j : Fin s) (γ : B → ZMod 2) (v : ZMod 2) :
    Finset ({i // i ∉ insert j B} → ZMod 2) :=
  {y | glue (insert j B) (fun i => Function.update (ext B γ) j v i.1) y ∈ Q}

theorem card_block (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (j : Fin s) (γ : B → ZMod 2)
    (v : ZMod 2) : #(block Q B j γ v) = parts Q B j (ext B γ) v := by
  unfold parts
  rw [← cyl_ext, ← ncard_glue, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [block]

/-- The variables of the formula. -/
abbrev Vars (B : Finset (Fin s)) (j : Fin s) (m : Fin h → ℕ) (e₀ : ℕ) : Type :=
  B ⊕ (Fin h ⊕ (((Σ l, Fin (m l)) × {i // i ∉ insert j B}) ⊕ Fin e₀))

/-- The variable at the coordinate `i` in the constraint of `t = (l, q)`. -/
def place (B : Finset (Fin s)) (j : Fin s) (m : Fin h → ℕ) (e₀ : ℕ) (t : Σ l, Fin (m l)) (i : Fin s) :
    Vars B j m e₀ :=
  if hi : i ∈ insert j B then
    if hb : i ∈ B then Sum.inl ⟨i, hb⟩ else Sum.inr (Sum.inl t.1)
  else Sum.inr (Sum.inr (Sum.inl (t, ⟨i, hi⟩)))

/-- An assignment as its four parts. -/
def split4 (B : Finset (Fin s)) (j : Fin s) (m : Fin h → ℕ) (e₀ : ℕ) :
    (Vars B j m e₀ → ZMod 2) ≃ (B → ZMod 2) × (Fin h → ZMod 2) ×
      ((Σ l, Fin (m l)) → {i // i ∉ insert j B} → ZMod 2) × (Fin e₀ → ZMod 2) where
  toFun x := (fun b => x (Sum.inl b), fun l => x (Sum.inr (Sum.inl l)),
    fun t y => x (Sum.inr (Sum.inr (Sum.inl (t, y)))), fun u => x (Sum.inr (Sum.inr (Sum.inr u))))
  invFun z := Sum.elim z.1 (Sum.elim z.2.1 (Sum.elim (fun ty => z.2.2.1 ty.1 ty.2) z.2.2.2))
  left_inv x := by funext a; rcases a with a | a | a | a <;> rfl
  right_inv z := rfl

theorem place_glue {B : Finset (Fin s)} {j : Fin s} (hj : j ∉ B) (m : Fin h → ℕ) (e₀ : ℕ)
    (x : Vars B j m e₀ → ZMod 2) (t : Σ l, Fin (m l)) :
    (fun i => x (place B j m e₀ t i)) =
      glue (insert j B) (fun i => Function.update (ext B (split4 B j m e₀ x).1) j
        ((split4 B j m e₀ x).2.1 t.1) i.1) ((split4 B j m e₀ x).2.2.1 t) := by
  funext i
  by_cases hi : i ∈ insert j B
  · by_cases hb : i ∈ B
    · have hij : i ≠ j := fun h => hj (h ▸ hb)
      simp only [place, glue, dite_eq_left hi, dite_eq_left hb, Function.update_of_ne hij, ext]
      rfl
    · have hij : i = j := (mem_insert.1 hi).resolve_right hb
      subst hij
      simp only [place, glue, dite_eq_left hi, dite_eq_right hb, Function.update_self]
      rfl
  · simp only [place, glue, dite_eq_right hi]
    rfl

theorem card_vars_formula {B : Finset (Fin s)} {j : Fin s} (hj : j ∉ B) (m : Fin h → ℕ) (e₀ : ℕ) :
    Fintype.card (Vars B j m e₀) = #B + (h + ((∑ l, m l) * (s - #B - 1) + e₀)) := by
  simp only [Vars, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_sigma, card_free, card_insert_of_notMem hj, Nat.sub_add_eq]

/-- Step 3 of the proof of Theorem 11.5. -/
theorem formula_count {L : Set Relation} {R : Relation} (hR : R ∈ L) (p : Fin R.arity → Fin s)
    {B : Finset (Fin s)} {j : Fin s} (hj : j ∉ B) (m : Fin h → ℕ) (e₀ : ℕ) :
    ∑ γ : B → ZMod 2, 2^e₀ * ∏ l, (parts (minor R p) B j (ext B γ) 0^(m l) +
      parts (minor R p) B j (ext B γ) 1^(m l)) ∈
      counts L (#B + (h + ((∑ l, m l) * (s - #B - 1) + e₀))) := by
  have key := counts_of_type (L := L) (card_vars_formula hj m e₀) (fun _ : Σ l, Fin (m l) => R)
    (fun _ => hR) (fun t i => place B j m e₀ t (p i))
  convert key using 1
  have h1 := count_blocks (U := Fin e₀ → ZMod 2) m (block (minor R p) B j)
  simp only [card_block, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
  rw [← h1]
  symm
  refine card_equiv (split4 B j m e₀) fun x => ?_
  simp only [mem_filter, mem_univ, true_and]
  refine forall_congr' fun t => ?_
  simp only [block, mem_filter, mem_univ, true_and]
  rw [← place_glue hj m e₀ x t]
  rfl

end FiniteMath.Verification.CubeSectionLanguages.Lang
