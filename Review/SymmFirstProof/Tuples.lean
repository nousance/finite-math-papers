module

public import Review.SymmFirstProof.Labelled
public import Review.SymmCountControlProof.Lists

@[expose] public section

/-! # Lemmas C.4 and C.5 -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmFirst
open FiniteMath.SymmCount Finset Matrix
open scoped Classical

variable {q : ℕ} [Fact q.Prime]

section
variable {Lab G : Type} [Fintype Lab] [Fintype G] {p₀ : ℕ}

/-- The test of Appendix C.2 for two labelled words. -/
def Fitting (Pi : Matrix (Fin p₀) (Fin p₀) (ZMod q)) (A : Lab → Matrix (G ⊕ Unit) (Fin p₀) (ZMod q))
    (A' : Lab → Matrix (Fin p₀) (G ⊕ Unit) (ZMod q)) (ξ ζ : Lab × (G → Bool)) : Prop :=
  withOne q ξ.2 ⬝ᵥ (A ξ.1 * Pi⁻¹ * A' ζ.1) *ᵥ withOne q ζ.2 = 0 ∨
    withOne q ξ.2 ⬝ᵥ (A ξ.1 * Pi⁻¹ * A' ζ.1) *ᵥ withOne q ζ.2 = 1

theorem labelled_two_sets {η γ C₀ : ℝ} (h2 : TwoSets q (η/2) γ C₀) (γ0 : 0 ≤ γ) (η0 : 0 < η)
    (Pi : Matrix (Fin p₀) (Fin p₀) (ZMod q)) (hPi : IsUnit Pi.det)
    (A : Lab → Matrix (G ⊕ Unit) (Fin p₀) (ZMod q))
    (A' : Lab → Matrix (Fin p₀) (G ⊕ Unit) (ZMod q))
    (hA : ∀ c, Fintype.card G ≤ (A c).rank) (hA' : ∀ c, Fintype.card G ≤ (A' c).rank)
    (X Y : Finset (Lab × (G → Bool)))
    (hd : η * (X.card * Y.card) < (((X ×ˢ Y).filter fun t => Fitting Pi A A' t.1 t.2).card : ℝ)) :
    (X.card : ℝ) * Y.card ≤
      2/η * (Fintype.card Lab : ℝ)^2 * (C₀ * (2:ℝ)^((1+γ)*(p₀+2))) := by
  have C0 := h2.1
  refine labelled_general (Fitting Pi A A') η _ η0 (by positivity) ?_ X Y hd
  intro c c' S T hS hT h
  refine fibre h2 γ0 (A c * Pi⁻¹ * A' c') p₀ ?_ S T hS hT (lt_of_lt_of_le h
    (Nat.cast_le.2 (card_le_card fun t ht => mem_filter.2 (mem_filter.1 ht))))
  have h1 := sylvester (A c * Pi⁻¹) (A' c')
  rw [Fintype.card_fin] at h1
  have h3 : (A c * Pi⁻¹).rank = (A c).rank := rank_mul_eq_left_of_isUnit_det _ _ (by
    rw [isUnit_nonsing_inv_det_iff]; exact hPi)
  have := hA c; have := hA' c'
  omega

/-- The bound `K` of Lemma C.4. -/
def pairBound (η γ C₀ : ℝ) (R p₀ : ℕ) : ℝ := 2/η * (R:ℝ)^2 * (C₀ * (2:ℝ)^((1+γ)*(p₀+2)))

theorem tuples {η γ C₀ : ℝ} (h2 : TwoSets q (η/2) γ C₀) (γ0 : 0 ≤ γ) (η0 : 0 < η) (η1 : η ≤ 1/2)
    {R : ℕ} (hR : 1 ≤ R) (Pi : Matrix (Fin p₀) (Fin p₀) (ZMod q)) (hPi : IsUnit Pi.det)
    (A : Fin R → Matrix (G ⊕ Unit) (Fin p₀) (ZMod q))
    (A' : Fin R → Matrix (Fin p₀) (G ⊕ Unit) (ZMod q))
    (hA : ∀ c, Fintype.card G ≤ (A c).rank) (hA' : ∀ c, Fintype.card G ≤ (A' c).rank) :
    (((univ : Finset (Fin R → G → Bool)).filter fun x =>
      ∀ j i, j < i → Fitting Pi A A' (j, x j) (i, x i)).card : ℝ) ≤
      (2:ℝ)^((R:ℝ) * ((1+γ)*(p₀+2)/2 + 1/2 * Real.logb 2 (2*(R:ℝ)^2*C₀/η) + 1) +
        Fintype.card G * ((Fintype.card G + Real.logb 2 R)/Real.logb 2 (1/η) + 1)) := by
  set g := Fintype.card G with hg
  have C0 := h2.1
  have R1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  set Z := pairBound η γ C₀ R p₀ with hZ
  have q1 : (1:ℝ) ≤ 2*(R:ℝ)^2*C₀/η := by
    rw [le_div_iff₀ η0]; nlinarith
  have Z1 : 1 ≤ Z := by
    have h3 : (1:ℝ) ≤ (2:ℝ)^((1+γ)*(p₀+2)) := Real.one_le_rpow one_le_two (by positivity)
    have : Z = 2*(R:ℝ)^2*C₀/η * (2:ℝ)^((1+γ)*(p₀+2)) := by rw [hZ, pairBound]; ring
    rw [this]; nlinarith
  set h : ℕ := ⌊Real.sqrt Z⌋₊ with hh
  have h1 : 1 ≤ h := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_sqrt.2 Z1)
  have cW : Fintype.card (G → Bool) = 2^g := by simp [hg]
  let P : Fin R → Finset (Fin R × (G → Bool)) := fun i => univ.filter fun a => a.1 = i
  have cP : ∀ i, (P i).card ≤ 2^g := by
    intro i
    rw [← cW, ← card_univ]
    refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro a ha b hb hab
    exact Prod.ext ((mem_filter.1 (mem_coe.1 ha)).2.trans (mem_filter.1 (mem_coe.1 hb)).2.symm) hab
  set ell := Real.logb 2 (1/η) with hell
  have ell0 : 0 < ell := Real.logb_pos one_lt_two (by rw [lt_div_iff₀ η0]; linarith)
  have lR : 0 ≤ Real.logb 2 R := Real.logb_nonneg one_lt_two R1
  set l : ℕ := ⌊(g + Real.logb 2 R)/ell⌋₊ + 1 with hl
  have l1 : (l:ℝ) ≤ (g + Real.logb 2 R)/ell + 1 := by
    rw [hl]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ (g + Real.logb 2 R)/ell)]
  have l2 : (g:ℝ) + Real.logb 2 R < ell * l := by
    have := Nat.lt_floor_add_one ((g + Real.logb 2 R)/ell)
    rw [div_lt_iff₀ ell0] at this
    rw [hl]; push_cast; linarith
  have etaell : η = (2:ℝ)^(-ell) := by
    rw [hell, one_div, Real.logb_inv, neg_neg, Real.rpow_logb two_pos (by norm_num) η0]
  have H := chains_card_le (Fitting Pi A A') η η0 (2^g) h Nat.one_le_two_pow h1 R P cP (fun i X => by
      set Y := (X ∩ P i).filter fun a => η * X.card < ((X.filter (Fitting Pi A A' a)).card : ℝ) with hY
      suffices hcard : Y.card ≤ h by convert hcard
      rcases Y.eq_empty_or_nonempty with h0 | hne
      · rw [h0]; simp
      have YX : Y ⊆ X := (filter_subset _ _).trans inter_subset_left
      refine Nat.le_floor (Real.le_sqrt_of_sq_le ?_)
      have key := labelled_two_sets h2 γ0 η0 Pi hPi A A' hA hA' Y X (by
        have e : ((Y ×ˢ X).filter fun t => Fitting Pi A A' t.1 t.2).card =
            ∑ a ∈ Y, (X.filter (Fitting Pi A A' a)).card := by
          rw [← card_sigma]
          refine card_bij (fun t _ => ⟨t.1, t.2⟩) ?_ ?_ ?_
          · intro t ht
            obtain ⟨ht, h⟩ := mem_filter.1 ht
            exact mem_sigma.2 ⟨(mem_product.1 ht).1, mem_filter.2 ⟨(mem_product.1 ht).2, h⟩⟩
          · intro t _ t' _ h
            simp only [Sigma.mk.injEq, heq_eq_eq] at h
            exact Prod.ext h.1 h.2
          · rintro ⟨a, b⟩ ht
            obtain ⟨h1, h2⟩ := mem_sigma.1 ht
            exact ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨h1, (mem_filter.1 h2).1⟩, (mem_filter.1 h2).2⟩, rfl⟩
        rw [e]; push_cast
        calc η * (Y.card * X.card) = ∑ _a ∈ Y, η * (X.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
          _ < _ := sum_lt_sum_of_nonempty hne fun a ha => (mem_filter.1 ha).2)
      rw [Fintype.card_fin] at key
      refine le_trans ?_ key
      have : (Y.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card YX
      rw [sq]; exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)) univ l (by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, cW, etaell, ← Real.rpow_natCast ((2:ℝ)^(-ell)),
      ← Real.rpow_mul two_pos.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have e1 : (R:ℝ) = (2:ℝ)^(Real.logb 2 (R:ℝ)) := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
    have e2 : (R:ℝ) * 2^g * (2:ℝ)^(-ell * l) = (2:ℝ)^(Real.logb 2 (R:ℝ) + g + -ell*l) := by
      rw [Real.rpow_add two_pos, Real.rpow_add two_pos, ← e1, Real.rpow_natCast]
    rw [e2]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have inj : ((univ : Finset (Fin R → G → Bool)).filter fun x =>
      ∀ j i, j < i → Fitting Pi A A' (j, x j) (i, x i)).card ≤
      (chains (Fitting Pi A A') R P univ).card := by
    refine card_le_card_of_injOn (fun x i => (i, x i)) ?_ ?_
    · intro x hx
      have hx := (mem_filter.1 (mem_coe.1 hx)).2
      exact mem_coe.2 ((mem_chains _ _ _ _ _).2 ⟨fun i => ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, rfl⟩⟩,
        fun i j hij => hx _ _ hij⟩)
    · intro x _ y _ hxy
      funext c
      exact congrArg Prod.snd (congrFun hxy c)
  calc _ ≤ ((2 ^ R * h ^ R * (2^g) ^ l : ℕ) : ℝ) := by exact_mod_cast inj.trans H
    _ ≤ 2^R * (Real.sqrt Z)^R * (2^g)^l := by
      push_cast
      have : (h:ℝ) ≤ Real.sqrt Z := Nat.floor_le (Real.sqrt_nonneg _)
      gcongr
    _ = (2:ℝ)^((R:ℝ) + 1/2*R*(Real.logb 2 (2*(R:ℝ)^2*C₀/η) + (1+γ)*(p₀+2)) + g*l) := by
      have e1 : Z = (2:ℝ)^(Real.logb 2 (2*(R:ℝ)^2*C₀/η) + (1+γ)*(p₀+2)) := by
        rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by linarith), hZ, pairBound]; ring
      have e2 : ((2:ℝ)^g)^l = (2:ℝ)^((g:ℝ)*l) := by
        rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
      rw [e1, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le, e2, ← Real.rpow_natCast ((2:ℝ)^_) R,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast 2 R, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      congr 1; ring
    _ ≤ _ := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : (g:ℝ)*l ≤ g*((g + Real.logb 2 R)/ell + 1) := by gcongr
      linarith

end

end FiniteMath.SymmFirst
