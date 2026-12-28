module

public import FiniteMath.ExactWalk.Optimal
public import Review.WalkNextProof.Labels
public import Review.WalkNextProof.Odds

@[expose] public section

/-!
# A correlated pair for different step probabilities

The omitted labels pay for new pairs in a cheap partition. This bounds the odds on all
small sets of retained labels, and with them the atoms of the visible signs. The count of
masks and the balancing of two bases then give a pair, as for equal probabilities.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset
open scoped Classical
open LazyWalk LazyWalk.Exact

variable {I N : Type} [Fintype I] {u : I → ℝ}

theorem log_cost {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/30) :
    0 ≤ Real.log (1 + 2*x) ∧ Real.log (1 + 2*x) ≤ 1/15 ∧
      Real.log (1 + x/15) ≤ Real.log (1 + 2*x) / 2 := by
  have hp : 0 < 1 + 2*x := by linarith
  refine ⟨Real.log_nonneg (by linarith), ?_, ?_⟩
  · linarith [Real.log_le_sub_one_of_pos hp]
  · have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + x/15 by linarith)
    have h3 := Real.one_sub_inv_le_log_of_pos hp
    have h4 : (1 + 2*x)⁻¹ ≤ 1 - x := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith
    linarith

theorem half_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]

omit [Fintype I] in
/-- A set covered by t small sets and e further labels. -/
theorem cover_sum {S : Finset I} {g : I → ℝ} {δ : ℝ} {m : ℕ} (h1 : ∀ i, g i ≤ 1/15)
    (hJ : ∀ J ⊆ S, J.card ≤ m → ∑ i ∈ J, g i ≤ δ) (e : ℕ) :
    ∀ (t : ℕ) (X : Finset I), X ⊆ S → X.card ≤ m*t + e →
      ∑ i ∈ X, g i ≤ t * δ + e / 15 := by
  intro t
  induction t with
  | zero =>
    intro X _ hc
    have h2 := sum_le_card_nsmul X g (1/15) fun i _ => h1 i
    have h3 : (X.card : ℝ) ≤ e := by exact_mod_cast (by simpa using hc)
    rw [nsmul_eq_mul] at h2
    push_cast
    linarith
  | succ t ih =>
    intro X hX hc
    obtain ⟨J, hJX, hcard⟩ := exists_subset_card_eq (min_le_right m X.card)
    have h2 := ih (X \ J) (sdiff_subset.trans hX) (by
      rw [card_sdiff_of_subset hJX, hcard]
      rw [Nat.mul_succ] at hc
      omega)
    have h3 := hJ J (hJX.trans hX) (hcard.trans_le (min_le_left _ _))
    rw [← sum_sdiff hJX]
    push_cast
    linarith

omit [Fintype I] in
theorem log_prod_cost (h0 : ∀ i, 0 ≤ u i) (S : Finset I) :
    Real.log (∏ i ∈ S, (1 + 2 * u i)) = ∑ i ∈ S, Real.log (1 + 2 * u i) :=
  Real.log_prod fun i _ => by have := h0 i; positivity

/-- The two consequences of the cheap partitions, for t new pairs. -/
theorem pay_log (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) {S J : Finset I} (hJ : J ⊆ S) {t : ℕ}
    (hc : S.card + 2*t + J.card ≤ Fintype.card I) (ha : 0 < S.card + t) :
    Real.log (low u (S.card + t)) ≤ ∑ i ∈ S, Real.log (1 + 2 * u i) -
      (∑ i ∈ J, Real.log (1 + 2 * u i)) / 2 + t / 450 := by
  have hl := low_pay h0 h1 hJ hc ha
  have hpos : ∀ i ∈ S, (0:ℝ) < if i ∈ J then 1 + u i / 15 else 1 + 2 * u i := fun i _ => by
    have := h0 i; split <;> positivity
  have hP : (0:ℝ) < ∏ i ∈ S, if i ∈ J then 1 + u i / 15 else 1 + 2 * u i := prod_pos hpos
  have hlow := low_pos h0 (a := S.card + t) (by omega)
  refine (Real.log_le_log hlow hl).trans ?_
  rw [Real.log_mul hP.ne' (by positivity), Real.log_pow, Real.log_prod fun i hi => (hpos i hi).ne']
  have h2 : (t:ℝ) * Real.log (451/450) ≤ t / 450 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 451/450 by norm_num)
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) t)
    linarith
  have h3 : ∑ i ∈ S, Real.log (if i ∈ J then 1 + u i / 15 else 1 + 2 * u i) ≤
      ∑ i ∈ S, (Real.log (1 + 2 * u i) - if i ∈ J then Real.log (1 + 2 * u i) / 2 else 0) := by
    refine sum_le_sum fun i _ => ?_
    split
    · linarith [(log_cost (h0 i) (h1 i)).2.2]
    · linarith
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hJ, ← sum_div] at h3
  linarith

/-- The law of the visible signs has atoms bounded by the loss of the least cost over the
cost of the retained residual labels. -/
theorem visible_atom [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ) {k r n : ℕ} (e : Split I k r n)
    (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) (hm : 0 < signMass A b) {L : ℝ}
    (hrev : oddsW u A.col ≤ 2^k * signMass A b * L) :
    ∃ T : Finset (Fin n), n ≤ T.card + 2 * (residual A e).rank ∧ ∀ w,
      law A b e w ≤ (L / ∏ j ∈ T, (1 + 2 * u (rest e j))) / 2^(r + (residual A e).rank) := by
  obtain ⟨T, hT, hb⟩ := fair_residual (residual A e)
  rw [Fintype.card_fin] at hT
  refine ⟨T, hT, fun w => ?_⟩
  have hinj : Function.Injective (rest e) :=
    e.injective.comp (Sum.inr_injective.comp Sum.inr_injective)
  have hc := (hb (remainingTarget A b e w) (u ∘ rest e) (fun j => h0 _) fun j => h1 _).trans
    ((oddsW_inj h0 A.col hinj).trans hrev)
  have hP : 0 < ∏ j ∈ T, (1 + 2 * u (rest e j)) :=
    prod_pos fun j _ => by have := h0 (rest e j); positivity
  rw [law_eq_residual, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [Function.comp_apply] at hc
  calc
    _ = (2:ℝ)^r * (2^(residual A e).rank * signMass (residual A e) (remainingTarget A b e w) *
        ∏ j ∈ T, (1 + 2 * u (rest e j))) := by rw [pow_add]; ring
    _ ≤ 2^r * (2^k * signMass A b * L) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- The count of masks against two balanced bases, with a bound on the atoms. -/
theorem weak_pairs_false [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ) {r n : ℕ}
    (a : I → Fin A.rank → ℤ) (e : Split I A.rank r n)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a)))
    (hm : 0 < signMass A b) {K : ℝ} (hK : 0 < K)
    (hatom : ∀ w, law A b e w ≤ K / 2^(r + (residual A e).rank))
    (hl : parityRank a e < r)
    (hlog : Real.log K ≤ ((r:ℝ) - parityRank a e) * (7/450) +
      2 * ((residual A e).rank - parityRank a e) / 15)
    (hsmall : ∀ i j, i ≠ j → |condPair A b i j| ≤ 14/100) : False := by
  obtain ⟨t, C, x, y, _, hcard, hC, hx, hy, hxy, haff⟩ := law_quotient A b e a rfl hrel hE hF
  have hcount := counting_bound C (law A b e) K hK hcard hC (law_nonneg A b e)
    (law_sum_classical A b e hm) hatom haff (card_masks_le hrel hE (law_supported A b e))
  have henergy := pair_energy C x y (law A b e) hx hy (law_nonneg A b e)
    (law_sum_classical A b e hm) fun i j hij => by
      rw [law_corr]; exact hsmall _ _ ((index_inj e).ne hij)
  have hd := parityRank_le_residual_rank hrel e
  obtain ⟨κ, henergy, hcount⟩ : ∃ κ : ℝ, ((exposed x y).card : ℝ) / 16 ≤ κ ∧
      Real.log 2 * κ + ((r + (residual A e).rank : ℕ) : ℝ) * Real.log 2 ≤
        2 * Real.log K + ((r + parityRank a e : ℕ) : ℝ) * Real.log 2 := ⟨_, henergy, hcount⟩
  generalize parityRank a e = l at *
  generalize (residual A e).rank = d at *
  have hxy : 2 * (r : ℝ) ≤ (exposed x y).card + 2 * (d : ℝ) := by exact_mod_cast hxy
  have hd : (l:ℝ) ≤ d := by exact_mod_cast hd
  have hl : (l:ℝ) < r := by exact_mod_cast hl
  push_cast at hcount
  have hpos : 0 ≤ κ + d - l := by linarith
  have h2 := mul_le_mul_of_nonneg_left half_log_two hpos
  linarith

/-- A reverse comparison with the least cost forces a correlated pair. At equality all
odds have to be positive. -/
theorem forced [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ)
    (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) (hk : 0 < A.rank)
    (ha : A.rank < Fintype.card I) (hm : 0 < signMass A b)
    (hrev : oddsW u A.col ≤ 2^A.rank * signMass A b * low u (Fintype.card I - A.rank))
    (hs : oddsW u A.col < 2^A.rank * signMass A b * low u (Fintype.card I - A.rank) ∨
      ∀ i, 0 < u i) :
    ∃ i j, i ≠ j ∧ 14/100 < |condPair A b i j| := by
  obtain ⟨a, r, n, e, D, hrel, hr, hE, hF, hD, _⟩ := relative_blocks A
  have hl := exchange_rank_le a e hF D hD
  have hd := parityRank_le_residual_rank hrel e
  obtain ⟨S, hS, hrest, hvis⟩ := fair_visible A a e hrel hE hF D hD
  have hcard : Fintype.card I = A.rank + r + n := by
    rw [← Fintype.card_congr e]; simp [add_assoc]
  have hB : 0 < 2^A.rank * signMass A b := by positivity
  have hvis := hvis b u h0 h1
  have hSL : ∏ i ∈ S, (1 + 2 * u i) ≤ low u (Fintype.card I - A.rank) :=
    le_of_mul_le_mul_left (hvis.trans hrev) hB
  have hlt : parityRank a e < r := by
    by_contra! hge
    have hSc : S.card = Fintype.card I - A.rank := by omega
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra! hall
      have := card_eq_of_equiv_fin (s := S) (n := S.card) (S.equivFin)
      have := card_univ (α := I)
      rw [← eq_univ_of_forall hall] at this
      omega
    obtain ⟨hatt, hstrict⟩ := low_attach h0 h1 hne hj
    rw [hSc] at hatt hstrict
    rcases hs with hs | hs
    · exact (hvis.trans_lt hs).not_ge (mul_le_mul_of_nonneg_left hatt hB.le)
    · exact (hstrict hs).not_ge hSL
  by_contra! hsmall
  obtain ⟨T, hT, hatom⟩ := visible_atom A b e h0 h1 hm hrev
  have hinj : Function.Injective (rest e) :=
    e.injective.comp (Sum.inr_injective.comp Sum.inr_injective)
  let σ : I → ℝ := fun i => Real.log (1 + 2 * u i)
  let X := S \ T.image (rest e)
  have hTS : T.image (rest e) ⊆ S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact hrest j
  have hX : X.card ≤ (A.rank - (r - parityRank a e)) * 3 +
      2 * ((residual A e).rank - parityRank a e) := by
    have : X.card = S.card - T.card := by
      rw [card_sdiff_of_subset hTS, card_image_of_injective _ hinj]
    omega
  have hSa : S.card + (r - parityRank a e) = Fintype.card I - A.rank := by omega
  have hlow := low_pos h0 (a := Fintype.card I - A.rank) (Nat.sub_le _ _)
  have hSlog : ∑ i ∈ S, σ i ≤ Real.log (low u (Fintype.card I - A.rank)) := by
    rw [← log_prod_cost h0]
    exact Real.log_le_log (prod_pos fun i _ => by have := h0 i; positivity) hSL
  have pay (J : Finset I) (hJ : J ⊆ S) (hc : J.card ≤ A.rank - (r - parityRank a e)) :
      Real.log (low u (Fintype.card I - A.rank)) ≤ ∑ i ∈ S, σ i - (∑ i ∈ J, σ i) / 2 +
        ((r - parityRank a e : ℕ) : ℝ) / 450 := by
    rw [← hSa]
    exact pay_log h0 h1 hJ (by omega) (by omega)
  have hcover := cover_sum (S := S) (g := σ) (m := A.rank - (r - parityRank a e))
    (δ := ((r - parityRank a e : ℕ) : ℝ) / 225)
    (fun i => (log_cost (h0 i) (h1 i)).2.1)
    (fun J hJ hc => by have := pay J hJ hc; linarith)
    (2 * ((residual A e).rank - parityRank a e)) 3 X sdiff_subset hX
  have hzero := pay ∅ (empty_subset _) (Nat.zero_le _)
  have hP : 0 < ∏ j ∈ T, (1 + 2 * u (rest e j)) :=
    prod_pos fun j _ => by have := h0 (rest e j); positivity
  refine weak_pairs_false A b a e hrel hE hF hm (div_pos hlow hP) hatom hlt ?_ hsmall
  rw [Real.log_div hlow.ne' hP.ne', Real.log_prod fun j _ => by
    have := h0 (rest e j); positivity]
  have hsum : ∑ i ∈ X, σ i + ∑ j ∈ T, σ (rest e j) = ∑ i ∈ S, σ i := by
    rw [← sum_image hinj.injOn]
    exact sum_sdiff hTS
  rw [sum_empty] at hzero
  push_cast [Nat.cast_sub hl, Nat.cast_sub hd] at hcover hzero
  have hsum' : ∑ j ∈ T, Real.log (1 + 2 * u (rest e j)) = ∑ i ∈ S, σ i - ∑ i ∈ X, σ i := by
    rw [← hsum]; simp only [σ]; ring
  rw [hsum']
  linarith

end FiniteMath.WalkNext
