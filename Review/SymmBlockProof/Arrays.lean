module

public import Review.SymmBlockProof.Signed

@[expose] public section

/-! # Lemma A.1, two arrays of bits -/

noncomputable section
namespace FiniteMath.SymmBlock
open Finset Module Matrix
open scoped Classical

variable {v h : ℕ}

/-- The rational matrix of an array of bits. -/
def arr {a b : ℕ} (X : Fin a → Fin b → Bool) : Matrix (Fin a) (Fin b) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Binary {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℚ) : Prop := ∀ i j, F i j = 0 ∨ F i j = 1

theorem arr_mul {a b c : ℕ} (X : Fin a → Fin b → Bool) (D : Matrix (Fin b) (Fin c) ℚ) (i : Fin a) :
    (arr X * D) i = val (X i) ᵥ* D := rfl

/-- Row tests: some row succeeds on many inputs. -/
theorem one_row (hv : 1 ≤ v) {z : ℝ} (D : Matrix (Fin h) (Fin v) ℚ) (A : Matrix (Fin v) (Fin v) ℚ)
    (hz : (2:ℝ)^((v*h:ℝ)-z) ≤
      ((univ : Finset (Fin v → Fin h → Bool)).filter fun X => Binary (arr X * D + A)).card) :
    ∃ i, (2:ℝ)^((h:ℝ)-z/v) ≤ (good D (A i)).card := by
  have e : ((univ : Finset (Fin v → Fin h → Bool)).filter fun X => Binary (arr X * D + A)) =
      Fintype.piFinset fun i => good D (A i) := by
    ext X
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, good]; rfl
  rw [e, Fintype.card_piFinset] at hz
  by_contra hcon
  push Not at hcon
  have v0 : (0:ℝ) < v := by exact_mod_cast hv
  have : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  have h1 : ((∏ i : Fin v, (good D (A i)).card : ℕ):ℝ) < ∏ _i : Fin v, (2:ℝ)^((h:ℝ)-z/v) := by
    push_cast
    by_cases h0 : ∃ i, (good D (A i)).card = 0
    · obtain ⟨i, hi⟩ := h0
      rw [prod_eq_zero (mem_univ i) (by exact_mod_cast hi)]
      exact Finset.prod_pos fun _ _ => by positivity
    · push Not at h0
      refine Finset.prod_lt_prod_of_nonempty₀ (fun i _ => ?_) (fun i _ => hcon i) univ_nonempty
      exact_mod_cast Nat.pos_of_ne_zero (h0 i)
  rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
  have : ((h:ℝ)-z/v)*v = (v*h:ℝ)-z := by field_simp
  rw [this] at h1
  linarith

theorem cover {α : Type} [Nonempty α] (J : Finset α) {r : ℕ} (h : J.card ≤ r) :
    ∃ f : Fin r → α, ∀ j ∈ J, ∃ i, f i = j := by
  refine ⟨fun i => if hi : (i:ℕ) < J.card then (J.equivFin.symm ⟨i, hi⟩).1 else Classical.arbitrary α, ?_⟩
  intro j hj
  have hl := (J.equivFin ⟨j, hj⟩).2
  refine ⟨⟨(J.equivFin ⟨j, hj⟩).1, hl.trans_le h⟩, ?_⟩
  simp only [dif_pos hl]
  simp

/-- Few columns span. -/
theorem span_cols (G : Matrix (Fin v) (Fin v) ℚ) : ∃ J : Finset (Fin v), J.card ≤ G.rank ∧
    ∀ k, G.col k ∈ Submodule.span ℚ (G.col '' J) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent'.{0} ℚ G.col
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  refine ⟨univ.image a, ?_, fun k => ?_⟩
  · rw [card_image_of_injective _ ha, card_univ, ← finrank_span_range_col, ← hsp]
    exact (linearIndependent_iff_card_eq_finrank_span.1 hli).le
  · have : G.col '' (univ.image a : Finset (Fin v)) = Set.range (G.col ∘ a) := by
      ext x; simp
    rw [this, hsp]; exact Submodule.subset_span ⟨k, rfl⟩

theorem determined {G G' : Matrix (Fin v) (Fin v) ℚ} {I J : Set (Fin v)}
    (hI : ∀ x ∈ Submodule.span ℚ (Set.range G.col), (∀ i ∈ I, x i = 0) → x = 0)
    (hJ : ∀ k, G.col k ∈ Submodule.span ℚ (G.col '' J))
    (hJ' : ∀ k, G'.col k ∈ Submodule.span ℚ (G'.col '' J))
    (rows : ∀ i ∈ I, ∀ k, G i k = G' i k) (cols : ∀ i, ∀ k ∈ J, G i k = G' i k) : G = G' := by
  have e : G.col '' J = G'.col '' J := Set.image_congr fun k hk => funext fun i => cols i k hk
  ext i k
  have := hI (G.col k - G'.col k) (Submodule.sub_mem _
    (Submodule.span_mono (Set.image_subset_range _ _) (hJ k))
    (Submodule.span_mono (Set.image_subset_range _ _) (e ▸ hJ' k)))
    fun i hi => sub_eq_zero.2 (rows i hi k)
  exact sub_eq_zero.1 (congrFun this i)

/-- Arrays of rank at most `r` with prescribed values at each position. -/
theorem few_arrays (hv : 1 ≤ v) (A : Matrix (Fin v) (Fin v) ℚ) (V : Finset ℚ) (r : ℕ)
    (𝒢 : Finset (Matrix (Fin v) (Fin v) ℚ)) (hG : ∀ G ∈ 𝒢, G.rank ≤ r ∧ ∀ i j, G i j + A i j ∈ V) :
    𝒢.card ≤ (v^r * (V.card^v)^r)^2 := by
  have : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  have key : ∀ G : Matrix (Fin v) (Fin v) ℚ, ∃ p : (Fin r → Fin v) × (Fin r → Fin v), G.rank ≤ r →
      (∀ x ∈ Submodule.span ℚ (Set.range G.col), (∀ i ∈ Set.range p.1, x i = 0) → x = 0) ∧
      ∀ k, G.col k ∈ Submodule.span ℚ (G.col '' Set.range p.2) := by
    intro G
    by_cases h : G.rank ≤ r
    · obtain ⟨I, hI, h1⟩ := SymmBias.coord_select (Submodule.span ℚ (Set.range G.col))
      rw [finrank_span_range_col] at hI
      obtain ⟨J, hJ, h2⟩ := span_cols G
      obtain ⟨f, hf⟩ := cover I (hI.trans h)
      obtain ⟨g, hg⟩ := cover J (hJ.trans h)
      refine ⟨(f, g), fun _ => ⟨fun x hx h0 => h1 x hx fun i hi => ?_, fun k => ?_⟩⟩
      · obtain ⟨a, rfl⟩ := hf i hi; exact h0 _ ⟨a, rfl⟩
      · exact Submodule.span_mono (Set.image_mono fun j hj => hg j hj) (h2 k)
    · exact ⟨(Classical.arbitrary _, Classical.arbitrary _), fun h' => absurd h' h⟩
  choose p hp using key
  let W : Finset (Fin r → Fin v → ℚ) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => V
  have cW : W.card = (V.card^v)^r := by
    simp only [W, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have cT : (((univ : Finset (Fin r → Fin v)) ×ˢ W) ×ˢ ((univ : Finset (Fin r → Fin v)) ×ˢ W)).card =
      (v^r * (V.card^v)^r)^2 := by
    rw [card_product, card_product, cW, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, sq]
  rw [← cT]
  refine card_le_card_of_injOn (fun G => (((p G).1, fun a k => G ((p G).1 a) k + A ((p G).1 a) k),
    ((p G).2, fun a i => G i ((p G).2 a) + A i ((p G).2 a)))) ?_ ?_
  · intro G hg
    have := (hG G hg).2
    refine mem_coe.2 (mem_product.2 ⟨mem_product.2 ⟨mem_univ _, ?_⟩, mem_product.2 ⟨mem_univ _, ?_⟩⟩) <;>
      exact Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun k => this _ _
  · intro G hg G' hg' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have a := hp G (hG G hg).1
    have a' := hp G' (hG G' hg').1
    rw [← h3] at a'
    refine determined a.1 a.2 a'.2 ?_ ?_
    · rintro _ ⟨i, rfl⟩ k
      have := congrFun (congrFun h2 i) k
      simp only [← h1] at this
      exact add_right_cancel this
    · rintro i _ ⟨k, rfl⟩
      have := congrFun (congrFun h4 k) i
      simp only [← h3] at this
      exact add_right_cancel this

/-- Freezing coordinates. -/
theorem freeze {ι : Type} [Fintype ι] [DecidableEq ι] (R : Finset ι) (S : Finset (ι → Bool)) (N : ℕ)
    (fib : ∀ a : {i // i ∉ R} → Bool, (S.filter fun x => (fun i : {i // i ∉ R} => x i) = a).card ≤ N) :
    S.card ≤ 2^(Fintype.card ι - R.card) * N := by
  rw [card_eq_sum_card_fiberwise (f := fun x (i : {i // i ∉ R}) => x i) (t := univ)
    (fun _ _ => mem_univ _)]
  refine (sum_le_card_nsmul _ _ N fun a _ => fib a).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul, Fintype.card_subtype_compl,
    Fintype.card_coe]

/-- Rows of a signed matrix, each with a column of its own. -/
theorem signed_select {a b : ℕ} {P : Matrix (Fin a) (Fin b) ℚ} (hP : IsSigned P) {w : ℕ}
    (hw : w ≤ P.rank) : ∃ (p : Fin w → Fin a) (j : Fin w → Fin b), Function.Injective p ∧
      Function.Injective j ∧ (∀ k, P (p k) (j k) = 1 ∨ P (p k) (j k) = -1) ∧
      ∀ k i, i ≠ p k → P i (j k) = 0 := by
  let R : Finset (Fin a) := univ.filter fun i => P.row i ≠ 0
  have hR : w ≤ R.card := hw.trans (rank_le_card_of_support_subset P R fun i hi =>
    mem_coe.2 (mem_filter.2 ⟨mem_univ _, hi⟩))
  have hr : ∀ i ∈ R, ∃ j, P i j ≠ 0 := by
    intro i hi
    by_contra hcon
    push Not at hcon
    exact (mem_filter.1 hi).2 (funext hcon)
  let p : Fin w → Fin a := fun k => (R.equivFin.symm (Fin.castLE hR k)).1
  have pinj : Function.Injective p := fun x y h =>
    Fin.castLE_injective hR (R.equivFin.symm.injective (Subtype.ext h))
  have pm : ∀ k, p k ∈ R := fun k => (R.equivFin.symm (Fin.castLE hR k)).2
  choose j hj using fun k => hr (p k) (pm k)
  refine ⟨p, j, pinj, fun x y h => pinj (hP.2 _ _ (j x) (hj x) (h ▸ hj y)), fun k => ?_, fun k i hi => ?_⟩
  · rcases hP.1 (p k) (j k) with h | h
    · exact absurd h (hj k)
    · exact h
  · by_contra h
    exact hi (hP.2 _ _ _ h (hj k))

end FiniteMath.SymmBlock
