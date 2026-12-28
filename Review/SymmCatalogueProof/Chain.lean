module

public import Review.SymmCountLevelsProof.Level

@[expose] public section

/-! # Names and their dimension reductions (Paper 11, end of the proof of Theorem 10.1) -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix Module
open scoped Classical

variable {s : ℕ}

theorem mem_nameSpace {m : ℕ} (H : Matrix (Fin m) (Fin s) ℤ) (v : Fin s → ℚ) :
    v ∈ nameSpace H ↔ ∀ i, (fun j => (H i j : ℚ)) ⬝ᵥ v = 0 := by
  unfold nameSpace
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  rfl

/-- A name: the kernel of an integer matrix with entries of magnitude at most `s`. -/
def IsName (S : Submodule ℚ (Fin s → ℚ)) : Prop :=
  ∃ (m : ℕ) (H : Matrix (Fin m) (Fin s) ℤ), (∀ i j, |H i j| ≤ s) ∧ S = nameSpace H

/-- At most `s` rows are needed. -/
theorem IsName.few_rows {S : Submodule ℚ (Fin s → ℚ)} (h : IsName S) :
    ∃ m ≤ s, ∃ H : Matrix (Fin m) (Fin s) ℤ, (∀ i j, |H i j| ≤ s) ∧ S = nameSpace H := by
  obtain ⟨m, H, hH, rfl⟩ := h
  let v : Fin m → Fin s → ℚ := fun i j => (H i j : ℚ)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ v
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  rw [Module.finrank_fin_fun] at hc
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, hc, Matrix.of fun i j => H (a (e.symm i)) j, fun i j => hH _ j, ?_⟩
  ext x
  rw [mem_nameSpace, mem_nameSpace]
  constructor
  · intro h i; exact h (a (e.symm i))
  · intro h
    have h1 : ∀ u ∈ Submodule.span ℚ (Set.range (v ∘ a)), u ⬝ᵥ x = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨k, rfl⟩ := hu
        have := h (e k)
        simp only [Matrix.of_apply, Equiv.symm_apply_apply] at this
        exact this
      | zero => exact zero_dotProduct _
      | add b c _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
      | smul t b _ h1 => rw [smul_dotProduct, h1, smul_zero]
    intro i
    exact h1 (v i) (by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩)

/-- A chain of names, one in every dimension, below a given name. -/
theorem IsName.chain (hs : 1 ≤ s) (n : ℕ) (S : Submodule ℚ (Fin s → ℚ)) (h : IsName S)
    (hn : finrank ℚ S = n) : ∃ ch : ℕ → Submodule ℚ (Fin s → ℚ), ch n = S ∧
      ∀ d ≤ n, IsName (ch d) ∧ finrank ℚ (ch d) = d ∧ ∀ d' ≤ d, ch d' ≤ ch d := by
  induction n generalizing S with
  | zero => exact ⟨fun _ => S, rfl, fun d hd => ⟨h, by obtain rfl := Nat.le_zero.1 hd; exact hn, fun _ _ => le_rfl⟩⟩
  | succ n ih =>
    obtain ⟨m, H, hH, rfl⟩ := h
    obtain ⟨m', H', a1, a2, a3⟩ := trim_name hs H hH hn (Nat.le_succ n)
    obtain ⟨ch, b1, b2⟩ := ih (nameSpace H') ⟨m', H', a1, rfl⟩ a3
    refine ⟨Function.update ch (n+1) (nameSpace H), Function.update_self _ _ _, fun d hd => ?_⟩
    have old : ∀ d' ≤ n, Function.update ch (n+1) (nameSpace H) d' = ch d' := fun d' hd' =>
      Function.update_of_ne (by omega) _ _
    rcases Nat.lt_or_ge n d with hlt | hge
    · obtain rfl : d = n+1 := by omega
      rw [Function.update_self]
      refine ⟨⟨m, H, hH, rfl⟩, hn, fun d' hd' => ?_⟩
      rcases Nat.lt_or_ge n d' with h1 | h1
      · obtain rfl : d' = n+1 := by omega
        rw [Function.update_self]
      · rw [old d' h1]
        exact ((b2 n le_rfl).2.2 d' h1).trans (b1.le.trans a2)
    · rw [old d hge]
      refine ⟨(b2 d hge).1, (b2 d hge).2.1, fun d' hd' => ?_⟩
      rw [old d' (hd'.trans hge)]
      exact (b2 d hge).2.2 d' hd'

/-- The excess over any subspace does not grow under a reduction. -/
theorem excess_reduce {S S' : Submodule ℚ (Fin s → ℚ)} (h : S' ≤ S) (D : Submodule ℚ (Fin s → ℚ)) :
    finrank ℚ S' - finrank ℚ (S' ⊓ D : Submodule ℚ (Fin s → ℚ)) ≤
      finrank ℚ S - finrank ℚ (S ⊓ D : Submodule ℚ (Fin s → ℚ)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S' (S ⊓ D)
  have h2 : S' ⊓ (S ⊓ D) = S' ⊓ D := by rw [← inf_assoc, inf_eq_left.2 h]
  have h3 : finrank ℚ (S' ⊔ (S ⊓ D) : Submodule ℚ (Fin s → ℚ)) ≤ finrank ℚ S :=
    Submodule.finrank_mono (sup_le h inf_le_left)
  rw [h2] at h1
  omega

/-- The bounds of Theorem 10.1 for one catalogue: size `2^N`, dimension loss `a`, excess `e`. -/
def NamesAll (𝒞 : Finset (Submodule ℚ (Fin s → ℚ))) (N a e : ℝ) : Prop :=
  Real.logb 2 𝒞.card ≤ N ∧
    (∀ S ∈ 𝒞, ∃ m ≤ s, ∃ H : Matrix (Fin m) (Fin s) ℤ, (∀ i j, |H i j| ≤ s) ∧ S = nameSpace H) ∧
    (∀ S ∈ 𝒞, ∀ d ≤ finrank ℚ S, ∃ S' ∈ 𝒞, S' ≤ S ∧ finrank ℚ S' = d ∧
      ∀ D : Submodule ℚ (Fin s → ℚ), finrank ℚ S' - finrank ℚ (S' ⊓ D : Submodule ℚ (Fin s → ℚ)) ≤
        finrank ℚ S - finrank ℚ (S ⊓ D : Submodule ℚ (Fin s → ℚ))) ∧
    ∀ P : Finset (Cube s), P.Nonempty → ∃ S ∈ 𝒞,
      Real.logb 2 P.card - a ≤ finrank ℚ S ∧
      (finrank ℚ S : ℝ) - finrank ℚ (S ⊓ diffs P : Submodule ℚ (Fin s → ℚ)) ≤ e ∧
      ∃ Y ⊆ P, Y.Nonempty ∧ Real.logb 2 ((P.card : ℝ) / Y.card) ≤ a ∧ diffs Y ≤ S ∧
        (finrank ℚ S : ℝ) - finrank ℚ (diffs Y) ≤ e

/-- The bounds hold for some catalogue. -/
def NamingAt (s : ℕ) (N a e : ℝ) : Prop :=
  ∃ 𝒞 : Finset (Submodule ℚ (Fin s → ℚ)), NamesAll 𝒞 N a e

theorem NamesAll.mono {𝒞 : Finset (Submodule ℚ (Fin s → ℚ))} {N N' a a' e e' : ℝ}
    (h : NamesAll 𝒞 N a e) (h1 : N ≤ N') (h2 : a ≤ a') (h3 : e ≤ e') : NamesAll 𝒞 N' a' e' := by
  obtain ⟨b1, b2, b3, b4⟩ := h
  refine ⟨b1.trans h1, b2, b3, fun P hP => ?_⟩
  obtain ⟨S, hS, c1, c2, Y, d1, d2, d3, d4, d5⟩ := b4 P hP
  exact ⟨S, hS, by linarith, c2.trans h3, Y, d1, d2, d3.trans h2, d4, d5.trans h3⟩

theorem NamingAt.mono {N N' a a' e e' : ℝ} (h : NamingAt s N a e) (h1 : N ≤ N') (h2 : a ≤ a')
    (h3 : e ≤ e') : NamingAt s N' a' e' := h.imp fun _ h => h.mono h1 h2 h3

theorem diffs_mono {Y P : Finset (Cube s)} (h : Y ⊆ P) : diffs Y ≤ diffs P :=
  Submodule.span_mono fun _ ⟨y, hy, y', hy', e⟩ => ⟨y, h hy, y', h hy', e⟩

/-- A family of names which serves every set of points gives the catalogue. -/
theorem naming_of_family (hs : 1 ≤ s) {I : Type} [Fintype I] [Nonempty I]
    (out : I → Submodule ℚ (Fin s → ℚ)) (hout : ∀ i, IsName (out i)) (N a e : ℝ)
    (hN : Real.logb 2 (Fintype.card I) + Real.logb 2 (s+1) ≤ N)
    (h : ∀ P : Finset (Cube s), P.Nonempty → ∃ i, ∃ Y ⊆ P, Y.Nonempty ∧
      Real.logb 2 ((P.card : ℝ) / Y.card) ≤ a ∧ diffs Y ≤ out i ∧
      (finrank ℚ (out i) : ℝ) - finrank ℚ (diffs Y) ≤ e) : NamingAt s N a e := by
  choose ch h1 h2 using fun i => (hout i).chain hs _ _ rfl
  have dl : ∀ i, finrank ℚ (out i) ≤ s := fun i => by
    have := Submodule.finrank_le (out i); rwa [Module.finrank_fin_fun] at this
  let 𝒞 : Finset (Submodule ℚ (Fin s → ℚ)) := (univ : Finset (I × Fin (s+1))).image fun q =>
    ch q.1 (min q.2.1 (finrank ℚ (out q.1)))
  have mem : ∀ i, ∀ d ≤ finrank ℚ (out i), ch i d ∈ 𝒞 := fun i d hd =>
    mem_image.2 ⟨(i, ⟨d, by have := dl i; omega⟩), mem_univ _, by
      change ch i (min d _) = _
      rw [min_eq_left hd]⟩
  have get : ∀ S ∈ 𝒞, ∃ i, ∃ d ≤ finrank ℚ (out i), S = ch i d := by
    intro S hS
    obtain ⟨⟨i, d⟩, -, rfl⟩ := mem_image.1 hS
    exact ⟨i, _, min_le_right _ _, rfl⟩
  refine ⟨𝒞, ?_, ?_, ?_, ?_⟩
  · have c0 : 0 < 𝒞.card := card_pos.2 ⟨_, mem (Classical.arbitrary I) 0 (Nat.zero_le _)⟩
    have c1 : 𝒞.card ≤ Fintype.card I * (s+1) := by
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    have cI : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    refine le_trans ?_ hN
    rw [← Real.logb_mul cI.ne' (by positivity)]
    exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast c0) (by exact_mod_cast c1)
  · intro S hS
    obtain ⟨i, d, hd, rfl⟩ := get S hS
    exact (h2 i d hd).1.few_rows
  · intro S hS d' hd'
    obtain ⟨i, d, hd, rfl⟩ := get S hS
    rw [(h2 i d hd).2.1] at hd'
    have sub := (h2 i d hd).2.2 d' hd'
    exact ⟨ch i d', mem i d' (hd'.trans hd), sub, (h2 i d' (hd'.trans hd)).2.1, excess_reduce sub⟩
  · intro P hP
    obtain ⟨i, Y, hYP, hY, a1, a2, a3⟩ := h P hP
    refine ⟨out i, by have := mem i _ le_rfl; rwa [h1 i] at this, ?_, ?_, Y, hYP, hY, a1, a2, a3⟩
    · have y0 : (0:ℝ) < Y.card := by exact_mod_cast hY.card_pos
      have p0 : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
      rw [Real.logb_div p0.ne' y0.ne'] at a1
      have b1 : Real.logb 2 Y.card ≤ finrank ℚ (diffs Y) := by
        rw [Real.logb_le_iff_le_rpow one_lt_two y0, Real.rpow_natCast]
        exact_mod_cast card_le_diffs Y
      have b2 : (finrank ℚ (diffs Y) : ℝ) ≤ finrank ℚ (out i) := by
        exact_mod_cast Submodule.finrank_mono a2
      linarith
    · have b2 : (finrank ℚ (diffs Y) : ℝ) ≤ finrank ℚ (out i ⊓ diffs P : Submodule ℚ (Fin s → ℚ)) := by
        exact_mod_cast Submodule.finrank_mono (le_inf a2 (diffs_mono hYP))
      linarith

/-- The catalogue as the pivot count needs it. -/
theorem NamingAt.catalogueAt {N a e : ℝ} {E : ℕ} (h : NamingAt s N a e) (hE : e < E + 1) :
    ∃ M : ℕ, CatalogueAt s M E a ∧ (M:ℝ) ≤ (2:ℝ)^N := by
  obtain ⟨𝒞, h1, h2, -, h4⟩ := h
  choose m hm H a1 a2 using h2
  have c0 : (0:ℝ) < 𝒞.card := by
    obtain ⟨S, hS, -⟩ := h4 {fun _ => true} (singleton_nonempty _)
    exact_mod_cast card_pos.2 ⟨S, hS⟩
  let e₁ := 𝒞.equivFin
  refine ⟨𝒞.card, ⟨fun k => m _ (e₁.symm k).2, fun k => H _ (e₁.symm k).2, fun k => a1 _ _,
    fun P hP => ?_⟩, ?_⟩
  · obtain ⟨S, hS, -, -, Y, hYP, hY, b1, b2, b3⟩ := h4 P hP
    have y0 : (0:ℝ) < Y.card := by exact_mod_cast hY.card_pos
    have p0 : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
    have e2 : nameSpace (H _ (e₁.symm (e₁ ⟨S, hS⟩)).2) = S := by
      rw [← a2]; exact congrArg Subtype.val (e₁.symm_apply_apply ⟨S, hS⟩)
    refine ⟨e₁ ⟨S, hS⟩, Y, hYP, hY, ?_, ?_, ?_⟩
    · rwa [Real.logb_le_iff_le_rpow one_lt_two (by positivity), div_le_iff₀ y0] at b1
    · rw [e2]; exact b2
    · rw [e2]
      have : (finrank ℚ S : ℝ) < finrank ℚ (diffs Y) + E + 1 := by linarith
      have : finrank ℚ S < finrank ℚ (diffs Y) + E + 1 := by exact_mod_cast this
      omega
  · rwa [← Real.logb_le_iff_le_rpow one_lt_two c0]

end FiniteMath.SymmCount
