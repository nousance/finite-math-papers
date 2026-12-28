module

public import Review.SymmTextPivotProof.Weight

@[expose] public section

/-! # The typical number of completions of a pivot -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmBlockRank
open scoped Classical

/-- The completions, in the class of rank exactly `t`, of the block of `X` at `T`. -/
def completions {n : ℕ} (t : ℕ) (hollow : Bool) (X : Board n) (T : Finset (Fin n)) : Finset (Board n) :=
  (family n t hollow true).filter fun Y => ∀ i ∈ T, ∀ j ∈ T, Y i j = X i j

/-- `T` is a principal pivot of `X`. -/
def IsPivot {n : ℕ} (t : ℕ) (X : Board n) (T : Finset (Fin n)) : Prop :=
  T.card = t ∧ IsUnit ((rational X).submatrix (fun i : T => i.1) (fun i : T => i.1))

/-- Members of the class with a pivot at `T` whose number of completions fails a test. -/
def failing {n : ℕ} (t : ℕ) (hollow : Bool) (bad : ℕ → Prop) (T : Finset (Fin n)) : Finset (Board n) :=
  (family n t hollow true).filter fun X => IsPivot t X T ∧ bad (completions t hollow X T).card

theorem unit_reindex {n t : ℕ} {X : Board n} {T : Finset (Fin n)} (cT : T.card = t)
    (h : IsUnit ((rational X).submatrix (fun i : T => i.1) (fun i : T => i.1))) :
    IsUnit ((rational X).submatrix (T.orderEmbOfFin cT) (T.orderEmbOfFin cT)) := by
  have e : (rational X).submatrix (T.orderEmbOfFin cT) (T.orderEmbOfFin cT) =
      ((rational X).submatrix (fun i : T => i.1) (fun i : T => i.1)).submatrix (T.orderIsoOfFin cT).toEquiv
        (T.orderIsoOfFin cT).toEquiv := by ext i j; rfl
  rw [e, isUnit_iff_isUnit_det, det_submatrix_equiv_self]
  exact (isUnit_iff_isUnit_det _).1 h

/-- The completions of one pivot are at most the lists, and the failing members are grouped by
their pivots. -/
theorem group {n t : ℕ} (hollow : Bool) (bad : ℕ → Prop) (T : Finset (Fin n)) (cT : T.card = t) :
    ∃ (P : Finset (Board t)) (G : Board t → ℕ), P ⊆ pivots t ∧ (∀ U ∈ P, G U ≤ lists U (n-t) ∧ bad (G U) ∧ 0 < G U) ∧
      (failing t hollow bad T).card ≤ ∑ U ∈ P, G U := by
  set f := T.orderEmbOfFin cT with hf
  have cc : Tᶜ.card = n - t := by rw [card_compl, cT, Fintype.card_fin]
  set c := Tᶜ.orderEmbOfFin cc with hc
  have cover : ∀ j, (∃ a, f a = j) ∨ ∃ b, c b = j := by
    intro j
    by_cases hj : j ∈ T
    · left
      have : j ∈ Set.range f := by rw [hf, range_orderEmbOfFin]; exact hj
      exact this
    · right
      have : j ∈ Set.range c := by rw [hc, range_orderEmbOfFin]; exact mem_coe.2 (mem_compl.2 hj)
      exact this
  let F := failing t hollow bad T
  let G : Board t → ℕ := fun U => ((family n t hollow true).filter fun Y => blockAt f Y = U).card
  have at' : ∀ Y ∈ family n t hollow true, blockAt f Y ∈ pivots t → At f Y := by
    intro Y hY h
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hY
    exact at_of_unit h1.1 (by simpa using h2) f (mem_filter.1 h).2.2
  have piv : ∀ X ∈ F, blockAt f X ∈ pivots t := by
    intro X hX
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨mem_univ _, ⟨fun i j => (mem_filter.1 h1).2.1.1 _ _, by simp⟩, unit_reindex cT h2.2⟩
  have same : ∀ X : Board n, (completions t hollow X T).card = G (blockAt f X) := by
    intro X
    refine congrArg card (filter_congr fun Y _ => ?_)
    constructor
    · intro h; funext a b
      exact h _ (orderEmbOfFin_mem T cT a) _ (orderEmbOfFin_mem T cT b)
    · intro h i hi j hj
      obtain ⟨a, rfl⟩ : i ∈ Set.range f := by rw [hf, range_orderEmbOfFin]; exact hi
      obtain ⟨b, rfl⟩ : j ∈ Set.range f := by rw [hf, range_orderEmbOfFin]; exact hj
      exact congrFun (congrFun h a) b
  refine ⟨F.image (blockAt f), G, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hU
    exact piv X hX
  · intro U hU
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hU
    obtain ⟨h1, -, h3⟩ := mem_filter.1 hX
    refine ⟨?_, by rw [← same]; exact h3, card_pos.2 ⟨X, mem_filter.2 ⟨h1, rfl⟩⟩⟩
    have := fibre_lists f c cover ((family n t hollow true).filter fun Y => blockAt f Y = blockAt f X)
      (fun Y hY => at' Y (mem_filter.1 hY).1 (by rw [(mem_filter.1 hY).2]; exact piv X hX)) (blockAt f X)
    rwa [filter_filter, filter_congr (q := fun Y => blockAt f Y = blockAt f X) (fun Y _ => by simp)] at this
  · calc F.card = ∑ U ∈ F.image (blockAt f), (F.filter fun X => blockAt f X = U).card :=
          card_eq_sum_card_image _ _
      _ ≤ _ := sum_le_sum fun U _ => card_le_card fun X hX => by
          obtain ⟨h1, h2⟩ := mem_filter.1 hX
          exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩

/-- Over all positions. -/
theorem all_positions {n t : ℕ} (hollow : Bool) (bad : ℕ → Prop) {y : ℝ}
    (h : ∀ T : Finset (Fin n), T.card = t → ((failing t hollow bad T).card : ℝ) ≤ (2:ℝ)^y) :
    (((family n t hollow true).filter fun X => ∃ T, IsPivot t X T ∧ bad (completions t hollow X T).card).card : ℝ) ≤
      (2:ℝ)^(n + y) := by
  have cov : ((family n t hollow true).filter fun X => ∃ T, IsPivot t X T ∧ bad (completions t hollow X T).card) ⊆
      (univ : Finset (Finset (Fin n))).biUnion fun T => failing t hollow bad T := by
    intro X hX
    obtain ⟨h1, T, h2⟩ := mem_filter.1 hX
    exact mem_biUnion.2 ⟨T, mem_univ _, mem_filter.2 ⟨h1, h2⟩⟩
  have each : ∀ T : Finset (Fin n), ((failing t hollow bad T).card : ℝ) ≤ (2:ℝ)^y := by
    intro T
    by_cases cT : T.card = t
    · exact h T cT
    · have : failing t hollow bad T = ∅ := filter_eq_empty_iff.2 fun X _ hX => cT hX.1.1
      rw [this, card_empty, Nat.cast_zero]; positivity
  calc _ ≤ ((∑ T : Finset (Fin n), (failing t hollow bad T).card : ℕ) : ℝ) :=
        Nat.cast_le.2 ((card_le_card cov).trans card_biUnion_le)
    _ ≤ ∑ _T : Finset (Fin n), (2:ℝ)^y := by push_cast; exact sum_le_sum fun T _ => each T
    _ = (2:ℝ)^(n:ℝ) * (2:ℝ)^y := by
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Real.rpow_natCast]; push_cast; ring
    _ = _ := by rw [Real.rpow_add two_pos]

theorem split_power {G N : ℝ} {l q : ℝ} (G0 : 0 < G) (l0 : 0 ≤ l) (hN : G ≤ N)
    (h : (l ≤ 1 ∧ G ≤ (2:ℝ)^q) ∨ (1 ≤ l ∧ (2:ℝ)^q ≤ G)) : G ≤ N^l * (2:ℝ)^((1-l)*q) := by
  have e : G = G^l * G^(1-l) := by rw [← Real.rpow_add G0]; norm_num
  have p : (2:ℝ)^((1-l)*q) = ((2:ℝ)^q)^(1-l) := by rw [mul_comm, Real.rpow_mul two_pos.le]
  rw [p]
  calc G = G^l * G^(1-l) := e
    _ ≤ _ := by
      refine mul_le_mul (Real.rpow_le_rpow G0.le hN l0) ?_ (by positivity) (Real.rpow_nonneg (G0.le.trans hN) _)
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Real.rpow_le_rpow G0.le h2 (by linarith)
      · exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)

/-- The loss is below any multiple of `n²` for `t` large. -/
theorem small_loss {K : ℝ} (K0 : 0 ≤ K) {η : ℝ} (η0 : 0 < η) : ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
    ∀ n : ℕ, s ≤ n → K*(s*omega s) ≤ η*n := by
  obtain ⟨s₀, h1, h⟩ := omega_small (η/(K+1)) (by positivity)
  refine ⟨s₀, h1, fun s hs n hn => ?_⟩
  have sn : (s:ℝ) ≤ n := by exact_mod_cast hn
  have ω0 : 0 ≤ omega s := Real.sqrt_nonneg _
  calc K*(s*omega s) ≤ (K+1)*(n*(η/(K+1))) := by gcongr; linarith; exact h s hs
    _ = _ := by field_simp

/-- Above the crossing: few completions. -/
theorem high (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) {κ : ℝ} (hκ : 4/5 < κ) (ζ : ℝ) (ζ0 : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow : Bool), n₀ ≤ n → κ*n ≤ t → t ≤ n →
      (((family n t hollow true).filter fun X => ∃ T, IsPivot t X T ∧
        ¬ |Real.logb 2 (completions t hollow X T).card| ≤ ζ*(n:ℝ)^2).card : ℝ) ≤
        (2:ℝ)^(-(c*(n:ℝ)^2)) * (family n t hollow true).card := by
  obtain ⟨b, hc⟩ := character_bias_sample p Cf hFR
  have hN := catalogues_of_naming (naming_of_inputs hc
    (FiniteMath.SymmNaming.peeling_input p (Fact.out : p.Prime).two_le) (FiniteMath.SymmNaming.short_input Cf hFR))
  obtain ⟨β, B, K, hB, K0, hpar⟩ := params hc hN
  obtain ⟨s₁, hs₁⟩ := hpar 1
  by_cases hκ1 : κ < 1
  swap
  · -- only `t = n` is possible
    refine ⟨1, one_pos, 1, fun n t hollow hn h1 h2 => ?_⟩
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have tn : t = n := by
      refine le_antisymm h2 ?_
      have : (n:ℝ) ≤ t := by nlinarith
      exact_mod_cast this
    subst tn
    rw [filter_false_of_mem, card_empty, Nat.cast_zero]
    · positivity
    · rintro X hX ⟨T, hT, h⟩
      apply h
      have : completions t hollow X T = {X} := by
        have hT' : T = univ := (card_eq_iff_eq_univ T).1 (by rw [hT.1, Fintype.card_fin])
        subst hT'
        ext Y
        simp only [completions, mem_filter, mem_singleton, mem_univ, true_implies]
        exact ⟨fun h => funext fun i => funext fun j => h.2 i j, fun h => by rw [h]; exact ⟨hX, fun _ _ => rfl⟩⟩
      rw [this]; simp; positivity
  set l := κ/(4*(1-κ)) with hl
  have k0 : 0 < 4*(1-κ) := by linarith
  have l1 : 1 < l := by rw [hl, lt_div_iff₀ k0]; linarith
  set c := (l-1)*ζ/2 with hc'
  have c0 : 0 < c := by have : 0 < l-1 := by linarith
                        positivity
  obtain ⟨s₂, s21, hs₂⟩ := small_loss K0 (η := c/(12+2*l)) (by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max (2*(s₁:ℝ)) (2*(s₂:ℝ)))
  refine ⟨c, c0, max n₁ 4, fun n t hollow hn h1 h2 => ?_⟩
  have nn : (n₁:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have t2 : (n:ℝ)/2 ≤ t := by nlinarith
  have ts1 : s₁ ≤ t := by
    have := (le_max_left _ _).trans (hn₁.trans nn)
    exact_mod_cast (by linarith : (s₁:ℝ) ≤ t)
  have ts2 : s₂ ≤ t := by
    have := (le_max_right _ _).trans (hn₁.trans nn)
    exact_mod_cast (by linarith : (s₂:ℝ) ≤ t)
  have t2' : 2 ≤ t := by exact_mod_cast (by linarith : (2:ℝ) ≤ t)
  obtain ⟨L, -, hp⟩ := hs₁ t ts1
  have hu := hs₂ t ts2 n h2
  have hu1 := hp.unit
  set u := K*(t*omega t) with hudef
  have tn : (t:ℝ) ≤ n := by exact_mod_cast h2
  have lR : l*((n-t : ℕ):ℝ) ≤ t/4 := by
    rw [Nat.cast_sub h2, hl, div_mul_eq_mul_div, div_le_iff₀ k0]
    nlinarith
  have key := all_positions (n := n) (t := t) hollow (fun N => ¬ |Real.logb 2 N| ≤ ζ*(n:ℝ)^2)
    (y := (t:ℝ)^2/2 + (1-l)*(ζ*(n:ℝ)^2) + (8+2*l)*(u*t)) (by
      intro T cT
      obtain ⟨P, G, h3, h4, h5⟩ := group hollow (fun N => ¬ |Real.logb 2 N| ≤ ζ*(n:ℝ)^2) T cT
      refine le_trans (Nat.cast_le.2 h5) ?_
      push_cast
      refine weight_sum hp hB (by linarith) le_rfl lR P h3 (fun U => (G U : ℝ)) fun U hU => ?_
      obtain ⟨g1, g2, g3⟩ := h4 U hU
      have g0 : (0:ℝ) < G U := by exact_mod_cast g3
      refine split_power g0 (by linarith) (by exact_mod_cast g1) (.inr ⟨l1.le, ?_⟩)
      have lg : 0 ≤ Real.logb 2 (G U) := Real.logb_nonneg one_lt_two (by exact_mod_cast g3)
      rw [abs_of_nonneg lg, not_le] at g2
      exact ((Real.lt_logb_iff_rpow_lt one_lt_two g0).1 g2).le)
  refine le_trans (le_of_eq (by congr!)) (key.trans ?_)
  have lo := lower_count n t hollow true t2' h2
  calc _ ≤ (2:ℝ)^(-(c*(n:ℝ)^2)) * (2:ℝ)^(lead n t - 2*n) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h6 : (t:ℝ)^2/2 ≤ lead n t := le_max_left _ _
        have h7 : u*n ≤ c/(12+2*l)*n*n := by gcongr
        have h8 : (12+2*l)*(c/(12+2*l)*n*n) = c*(n:ℝ)^2 := by field_simp
        have h9 : (12+2*l)*(u*n) ≤ c*(n:ℝ)^2 := by rw [← h8]; gcongr
        have h10 : (n:ℝ) ≤ u*n := by nlinarith
        have h11 : (8+2*l)*(u*t) ≤ (8+2*l)*(u*n) := by gcongr
        have h12 : (1-l)*(ζ*(n:ℝ)^2) = -(2*(c*(n:ℝ)^2)) := by rw [hc']; ring
        rw [h12]
        nlinarith
    _ ≤ _ := by gcongr

/-- Below the crossing: about `2^(t(n-t)/2)` completions. -/
theorem low (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) {κ₀ κ₁ : ℝ} (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5)
    (ζ : ℝ) (ζ0 : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow : Bool), n₀ ≤ n → κ₀*n ≤ t → (t:ℝ) ≤ κ₁*n →
      (((family n t hollow true).filter fun X => ∃ T, IsPivot t X T ∧
        ¬ |Real.logb 2 (completions t hollow X T).card - (t:ℝ)*(n-t)/2| ≤ ζ*(n:ℝ)^2).card : ℝ) ≤
        (2:ℝ)^(-(c*(n:ℝ)^2)) * (family n t hollow true).card := by
  obtain ⟨b, hc⟩ := character_bias_sample p Cf hFR
  have hN := catalogues_of_naming (naming_of_inputs hc
    (FiniteMath.SymmNaming.peeling_input p (Fact.out : p.Prime).two_le) (FiniteMath.SymmNaming.short_input Cf hFR))
  obtain ⟨β, B, K, hB, K0, hpar⟩ := params hc hN
  obtain ⟨s₁, hs₁⟩ := hpar 1
  set θ := 1 - 5*κ₁/4 with hθ
  have θ0 : 0 < θ := by rw [hθ]; linarith
  set c := θ*ζ/2 with hc'
  have c0 : 0 < c := by positivity
  obtain ⟨s₂, s21, hs₂⟩ := small_loss K0 (η := min (c/14) (ζ/6)) (by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max ((s₁:ℝ)/κ₀) (max ((s₂:ℝ)/κ₀) (2/κ₀)))
  refine ⟨c, c0, max n₁ 1, fun n t hollow hn h1 h2 => ?_⟩
  have nn : (n₁:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have lift : ∀ m : ℝ, m/κ₀ ≤ n → m ≤ t := fun m h => by
    rw [div_le_iff₀' h₀] at h; exact h.trans h1
  have ts1 : s₁ ≤ t := by exact_mod_cast lift _ ((le_max_left _ _).trans (hn₁.trans nn))
  have ts2 : s₂ ≤ t := by
    exact_mod_cast lift _ ((le_max_left _ _).trans ((le_max_right _ _).trans (hn₁.trans nn)))
  have t2' : 2 ≤ t := by
    exact_mod_cast lift _ ((le_max_right _ _).trans ((le_max_right _ _).trans (hn₁.trans nn)))
  have tn : (t:ℝ) ≤ n := by nlinarith
  have htn : t ≤ n := by exact_mod_cast tn
  have t0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  obtain ⟨L, -, hp⟩ := hs₁ t ts1
  have hu := hs₂ t ts2 n htn
  have hu1 := hp.unit
  set u := K*(t*omega t) with hudef
  have hu2 : u ≤ c/14*n := hu.trans (by gcongr; exact min_le_left _ _)
  have hu3 : u ≤ ζ/6*n := hu.trans (by gcongr; exact min_le_right _ _)
  have eR : ((n-t : ℕ):ℝ) = n - t := Nat.cast_sub htn
  have R0 : (n:ℝ)/5 < n - t := by nlinarith
  have R0' : (0:ℝ) < n - t := by linarith
  set l := (t:ℝ)/(4*(n-t)) with hl
  have l0 : 0 ≤ l := by positivity
  have lR' : l*(n-t) = t/4 := by rw [hl]; field_simp
  have l1 : l ≤ 1 - θ := by
    rw [hl, div_le_iff₀ (by positivity), hθ]
    have : 0 ≤ κ₁ := by
      by_contra h; push Not at h
      have : κ₁*n < 0 := mul_neg_of_neg_of_pos h (by linarith)
      linarith
    nlinarith [mul_nonneg this (by linarith : (0:ℝ) ≤ n)]
  have key := all_positions (n := n) (t := t) hollow (fun N => ¬ |Real.logb 2 N - (t:ℝ)*(n-t)/2| ≤ ζ*(n:ℝ)^2)
    (y := (t:ℝ)^2/2 + (1-l)*((t:ℝ)*(n-t)/2 - ζ*(n:ℝ)^2) + (8+2*1)*(u*t)) (by
      intro T cT
      obtain ⟨P, G, h3, h4, h5⟩ := group hollow (fun N => ¬ |Real.logb 2 N - (t:ℝ)*(n-t)/2| ≤ ζ*(n:ℝ)^2) T cT
      refine le_trans (Nat.cast_le.2 h5) ?_
      push_cast
      refine weight_sum hp hB l0 (by linarith) (by rw [eR]; exact lR'.le) P h3 (fun U => (G U : ℝ)) fun U hU => ?_
      obtain ⟨g1, g2, g3⟩ := h4 U hU
      have g0 : (0:ℝ) < G U := by exact_mod_cast g3
      refine split_power g0 l0 (by exact_mod_cast g1) (.inl ⟨by linarith, ?_⟩)
      have up : Real.logb 2 (G U) ≤ (t:ℝ)*(n-t)/2 + ζ*(n:ℝ)^2 := by
        rw [Real.logb_le_iff_le_rpow one_lt_two g0]
        refine ((Nat.cast_le.2 g1).trans (lists_max hp hB U (h3 hU))).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        rw [eR]
        change _ + 3*(u*(t+(n-t))) ≤ _
        have : u*n ≤ ζ/6*n*n := by gcongr
        nlinarith
      rw [abs_le, not_and_or, not_le, not_le] at g2
      rcases g2 with g2 | g2
      · rw [← Real.logb_le_iff_le_rpow one_lt_two g0]; linarith
      · exact absurd up (by linarith))
  refine le_trans (le_of_eq (by congr!)) (key.trans ?_)
  have lo := lower_count n t hollow true t2' htn
  calc _ ≤ (2:ℝ)^(-(c*(n:ℝ)^2)) * (2:ℝ)^(lead n t - 2*n) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h6 : (n:ℝ)*t/2 - (t:ℝ)^2/8 ≤ lead n t := le_max_right _ _
        have h7 : u*n ≤ c/14*n*n := by gcongr
        have h10 : (n:ℝ) ≤ u*n := by nlinarith
        have h11 : u*t ≤ u*n := by gcongr
        have h13 : 0 ≤ ζ*(n:ℝ)^2 := by positivity
        have h12 : θ*(ζ*(n:ℝ)^2) ≤ (1-l)*(ζ*(n:ℝ)^2) := by gcongr; linarith
        have h14 : θ*(ζ*(n:ℝ)^2) = 2*(c*(n:ℝ)^2) := by rw [hc']; ring
        have h15 : (1-l)*((t:ℝ)*(n-t)/2 - ζ*(n:ℝ)^2) = t*(n-t)/2 - (l*(n-t))*t/2 - (1-l)*(ζ*(n:ℝ)^2) := by ring
        rw [h15, lR']
        have h16 : c/14*n*n = c*(n:ℝ)^2/14 := by ring
        rw [h16] at h7
        nlinarith
    _ ≤ _ := by gcongr

end FiniteMath.SymmText
