module

public import Review.ExpansionExplicitProof.Localize
public import Review.ExpansionProof.Finite

@[expose] public section

/-! # The finite expansion at an explicit remainder base

The missed event is restricted to spaces of codimension at least k. This lets
the endpoint use its sharper support bound. -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Filter Finset Module Expansion Expansion.Strips
open scoped Classical
open FiniteMath.Review.ExpansionIndex

variable {m l t a b s S k k' h : ℕ} {D : Bool} {B r p q C g T : ℝ}

/-- An occurring space of bounded support and codimension at least k below the cutoff. -/
def missedAt (D : Bool) (B : ℝ) (k s : ℕ) (x : Sample m l) : Prop :=
  ∃ U : Supported D m s, (finrank ℝ U.val + k ≤ m ∧ fair U.val < B) ∧ occurs U.val x

/-- Below the cutoff the fair masses at codimension at least k are at most g. -/
def FairGap (B g : ℝ) (k : ℕ) : Prop :=
  ∀ (m : ℕ) (V : Core.Space m), finrank ℝ V + k ≤ m → fair V < B → fair V ≤ g

private theorem rowLocal_cases (hl : 0 < l) {x : Sample m l} (hg : ∀ j, grid D (x j))
    (hs : k'*s ≤ S) (hk : k ≤ k') (h : rowLocal k' s x) :
    witnessed D B k' x ∨ missedAt D B k S x := by
  obtain ⟨U, ho, hdim⟩ := supported_of_rowLocal hl hg hs h
  rcases lt_or_ge (fair U.val) B with hf | hf
  · exact Or.inr ⟨U, ⟨(Nat.add_le_add_left hk _).trans hdim, hf⟩, ho⟩
  · exact Or.inl ⟨OrderDual.toDual ⟨U.val, U.property.1, hdim, hf⟩, ho⟩

private theorem missed_of_bad (hl : 0 < l) {x : Sample m l} (hg : ∀ j, grid D (x j))
    (hk : k ≤ k')
    (hs : ∀ n (V : Core.Space n), B ≤ fair V → (active V).card ≤ S)
    (hbad : Incidence.bad (fun y : Sample m l => fun i : Witness D B m k' =>
      occurs (space i) y) x) : missedAt D B k (S+S) x := by
  obtain ⟨i, j, hi, hj, hn⟩ := hbad
  let W := space i ⊓ space j
  let V := gridSpan D W
  have hW : occurs W x := fun d => ⟨hi d, hj d⟩
  have hV : occurs V x := occurs_gridSpan hg hW
  have hVi : V ≤ space i := (gridSpan_le D W).trans inf_le_left
  have hVj : V ≤ space j := (gridSpan_le D W).trans inf_le_right
  have hdim : finrank ℝ V + k' ≤ m :=
    (Nat.add_le_add_right (Submodule.finrank_mono hVi) k').trans (space_listed i).2.1
  have hcard : (active V).card ≤ S+S := by
    unfold V
    rw [active_gridSpan (hg ⟨0, hl⟩) (hW _)]
    refine (card_le_card (active_inf _ _)).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add (hs _ _ (space_listed i).2.2) (hs _ _ (space_listed j).2.2)
  refine ⟨⟨V, closed_gridSpan D W, hcard⟩, ⟨(Nat.add_le_add_left hk _).trans hdim, ?_⟩, hV⟩
  change fair V < B
  by_contra! hf
  exact hn ⟨OrderDual.toDual ⟨V, closed_gridSpan D W, hdim, hf⟩, hV, hVi, hVj⟩

theorem missed_rate (hg : FairGap B g k) (hg₀ : 0 ≤ g) (hgC : g < C) (hC : C ≤ 1)
    (S a b : ℕ) (T : ℝ) (D : Bool) :
    StrictRate D C T (fun t ρ δ => prob ρ (pos ρ δ) (neg ρ δ)
      (missedAt D B k S (m := t+a) (l := t+b))) := by
  obtain ⟨u, hu, hu'⟩ := exists_between hgC
  obtain ⟨c, ε, hc, hcB, hε, hgap⟩ := actual_gap u (hg₀.trans_lt hu) S
  have hc₁ : c ≤ 1 := (hcB.trans (hu'.trans_le hC)).le
  refine StrictRate.of_poly (polynomial_supported D S a) hc (hcB.trans hu') hε ?_
  refine Eventually.of_forall fun t ρ δ hρ hρε hδ hp hn _ _ => ?_
  let P := fun (U : Supported D (t+a) S) (x : Sample (t+a) (t+b)) =>
    (finrank ℝ U.val + k ≤ t+a ∧ fair U.val < B) ∧ occurs U.val x
  refine prob_exists_le_card hρ hp hn P ?_
  intro U
  by_cases hf : finrank ℝ U.val + k ≤ t+a ∧ fair U.val < B
  · have hU := hgap U.val U.property.2 ((hg _ _ hf.1 hf.2).trans_lt hu) ρ δ hρ hρε hδ
    refine (prob_mono hρ hp hn (F := occurs U.val) (fun _ hx => hx.2)).trans ?_
    rw [prob_occurs]
    exact (pow_le_pow_left₀ (Strips.mass_nonneg hρ hp hn U.val) hU _).trans
      (pow_le_pow_of_le_one hc.le hc₁ (Nat.le_add_right _ _))
  · simp only [P, hf, false_and, prob_false]
    exact pow_nonneg hc.le _

private theorem incidence_one_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ q)
    (hD : D = true ∨ r = 0) (hl : 0 < l) (hk : k ≤ k')
    (hs : ∀ n (V : Core.Space n), B ≤ fair V → (active V).card ≤ S) :
    |prob r p q (witnessed D B k' (m := m) (l := l)) - Z D B m k' l r p q| ≤
      discrepancy D B m k' * prob r p q (missedAt D B k (S+S) (m := m) (l := l)) := by
  let E := fun (y : Sample m l) (i : Witness D B m k') => occurs (space i) y
  have hdown : ∀ y i j, i ≤ j → E y j → E y i :=
    fun _ _ _ hij hj d => witness_le_iff.mp hij (hj d)
  have h := Incidence.incidence_bound (weight r p q) E w (weight_nonneg hr hp hb) hdown w_spec
  change |prob r p q (witnessed D B k' (m := m) (l := l)) -
      ∑ i : Witness D B m k', w i * prob r p q (occurs (space i) (l := l))| ≤
        discrepancy D B m k' * prob r p q (Incidence.bad E) at h
  simp_rw [prob_occurs] at h
  refine h.trans (mul_le_mul_of_nonneg_left (prob_mono_ne hr hp hb ?_) ?_)
  · exact fun _ hw => missed_of_bad hl (grid_of_weight_ne hD hw) hk hs
  · exact add_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)

theorem incidence_one_rate (hg : FairGap ((1/2)^h) g k) (hg₀ : 0 ≤ g) (hgC : g < C)
    (hC : C ≤ 1) (hk : k ≤ k') (a b : ℕ) (T : ℝ) (D : Bool) :
    StrictRate D C T (fun t ρ δ =>
      |prob ρ (pos ρ δ) (neg ρ δ) (witnessed D ((1/2)^h) k' (m := t+a) (l := t+b)) -
        Z D ((1/2)^h) (t+a) k' (t+b) ρ (pos ρ δ) (neg ρ δ)|) := by
  obtain ⟨S, hS⟩ := exists_active_bound h
  refine ((missed_rate hg hg₀ hgC hC (S+S) a b T D).mul_poly
    (polynomial_discrepancy D h a k')).mono ?_
  intro t ht ρ δ hρ hp hn hD
  exact incidence_one_le hρ hp hn hD (by omega) hk hS

/-! ### Simultaneous occurrences on opposite sides -/

private def cap (a : ℕ) : ℝ := 4 / 3 * (1 / 2) ^ a

private theorem cap_pos (a : ℕ) : 0 < cap a := by unfold cap; positivity

private theorem cap_le_one (ha : 0 < a) : cap a ≤ 1 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (show 1 ≤ a from ha)
  unfold cap
  rw [pow_one] at h
  linarith only [h]

private theorem fair_lt_cap (V : Core.Space (t+a)) (hV : finrank ℝ V ≤ t) :
    fair V < cap a := by
  have hcount : ((Core.accepted V).card : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast (Core.card_le V).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hV)
  calc
    _ ≤ (2 : ℝ) ^ t / 2 ^ (t+a) := div_le_div_of_nonneg_right hcount (by positivity)
    _ = (1 / 2 : ℝ) ^ a := by
      rw [pow_add, ← div_div, div_self (by positivity), one_div_pow]
    _ < _ := lt_mul_of_one_lt_left (by positivity) (by norm_num : (1 : ℝ) < 4 / 3)

private theorem caps_eq (ha : 0 < a) : cap a * cap b = 8/9 * (1 / 2 : ℝ) ^ (a+b-1) := by
  have he : (1 / 2 : ℝ) ^ (a+b) = (1 / 2 : ℝ) ^ (a+b-1) * (1 / 2) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  unfold cap
  rw [show 4 / 3 * (1 / 2 : ℝ) ^ a * (4 / 3 * (1 / 2) ^ b) = 16/9 * (1/2)^(a+b) by
    rw [pow_add]; ring, he]
  ring

private theorem opposite_rate (ha : 0 < a) (hb : 0 < b) (hh : h ≤ a+b-1)
    (hC : 8/9 * (1/2:ℝ)^h < C) (T : ℝ) (D : Bool) :
    StrictRate D C T (fun t ρ δ => prob ρ (pos ρ δ) (neg ρ δ)
      (fun x : Sample (t+a) (t+b) =>
        witnessed D ((1/2)^h) a x ∧ witnessed D ((1/2)^h) b (transpose x))) := by
  obtain ⟨S, hS⟩ := exists_active_bound h
  obtain ⟨_, η₁, _, hc₁, hη₁, hgap₁⟩ := actual_gap (cap a) (cap_pos a) S
  obtain ⟨_, η₂, _, hc₂, hη₂, hgap₂⟩ := actual_gap (cap b) (cap_pos b) S
  have hcaps : cap a * cap b < C := by
    rw [caps_eq ha]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh)
      (by norm_num)).trans_lt hC
  obtain ⟨c, hc, hcC⟩ := exists_between hcaps
  have hu := mul_pos (cap_pos a) (cap_pos b)
  refine StrictRate.of_poly ((polynomial_witness D h a a).mul (polynomial_witness D h b b))
    (hu.trans hc) hcC (show 0 < min (1/2) (min η₁ η₂) by positivity) ?_
  filter_upwards [pow_sub_eventually hu hc S] with t ht ρ δ hρ hρη hδ hp hn _ _
  rw [le_min_iff, le_min_iff] at hρη hδ
  let B := (1/2:ℝ)^h
  let P := fun (i : Witness D B (t+a) a × Witness D B (t+b) b)
      (x : Sample (t+a) (t+b)) => occurs (space i.1) x ∧ occurs (space i.2) (transpose x)
  rw [← Nat.cast_mul, ← Fintype.card_prod]
  refine le_trans ?_ (prob_exists_le_card hρ hp hn P ?_)
  · apply prob_mono hρ hp hn
    rintro x ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨(i, j), hi, hj⟩
  · rintro ⟨i, j⟩
    have h₁ : actual ρ (pos ρ δ) (neg ρ δ) (space i) ≤ cap a :=
      (hgap₁ _ (hS _ _ (space_listed i).2.2) (fair_lt_cap _
        (Nat.le_of_add_le_add_right (space_listed i).2.1)) ρ δ hρ hρη.2.1 hδ.2.1).trans hc₁.le
    have h₂ : actual ρ (pos ρ δ) (neg ρ δ) (space j) ≤ cap b :=
      (hgap₂ _ (hS _ _ (space_listed j).2.2) (fair_lt_cap _
        (Nat.le_of_add_le_add_right (space_listed j).2.1)) ρ δ hρ hρη.2.2 hδ.2.2).trans hc₂.le
    have hUS : (active (space (i, j).2)).card ≤ S := hS _ _ (space_listed j).2.2
    refine (opposite_le hρ hp hn (pos_neg_sum ρ δ) _ _).trans (le_trans ?_ ht)
    rw [mul_pow]
    refine mul_le_mul ?_ ?_ (pow_nonneg (mass_nonneg hρ hp hn _) _) (pow_nonneg (cap_pos a).le _)
    · exact (pow_le_pow_left₀ (mass_nonneg hρ hp hn _) h₁ _).trans
        (pow_le_pow_of_le_one (cap_pos a).le (cap_le_one ha) (by omega))
    · exact (pow_le_pow_left₀ (mass_nonneg hρ hp hn _) h₂ _).trans
        (pow_le_pow_of_le_one (cap_pos b).le (cap_le_one hb) (by omega))

private theorem union_error {u l r d x y : ℝ} (hd : 0 ≤ d) (he : u+d = l+r) :
    |u - (x+y)| ≤ |l-x| + |r-y| + d := by
  rw [show u - (x+y) = (l-x + (r-y)) - d by linarith]
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
  exact (abs_of_nonneg hd).le

private theorem incidence_rate (hg : FairGap ((1/2)^h) g k) (hg₀ : 0 ≤ g) (hgC : g < C)
    (hC₁ : C ≤ 1) (hC : 8/9 * (1/2:ℝ)^h < C) (ha : 0 < a) (hb : 0 < b)
    (hka : k ≤ a) (hkb : k ≤ b) (hh : h ≤ a+b-1) (T : ℝ) (D : Bool) :
    StrictRate D C T (fun t ρ δ =>
      |prob ρ (pos ρ δ) (neg ρ δ) (eitherSide D ((1/2)^h) a b (m := t+a) (l := t+b)) -
        sides D ((1/2)^h) (t+a) (t+b) a b ρ δ|) := by
  have hl := incidence_one_rate hg hg₀ hgC hC₁ hka a b T D
  have hr := incidence_one_rate hg hg₀ hgC hC₁ hkb b a T D
  refine ((hl.add hr).add (opposite_rate ha hb hh hC T D)).mono ?_
  intro t _ ρ δ hρ hp hn _
  let L := witnessed D ((1/2)^h) a (m := t+a) (l := t+b)
  let R := witnessed D ((1/2)^h) b (m := t+b) (l := t+a)
  have he := prob_union_inter ρ (pos ρ δ) (neg ρ δ) L (fun x => R (transpose x))
  rw [prob_transpose R] at he
  exact union_error (prob_nonneg hρ hp hn _) he

/-! ### The rank event -/

private theorem rank_cover (ht : 0 < t) (hD : D = true ∨ r = 0) (hka : k ≤ a) (hkb : k ≤ b)
    {x : Sample (t+a) (t+b)} (hx : weight r p q x ≠ 0) (hr : (realMat x).rank ≤ t) :
    eitherSide D B a b x ∨ unlocalized t a b s x ∨
      missedAt D B k (a*s) x ∨ missedAt D B k (b*s) (transpose x) := by
  by_cases hl : rowLocal a s x
  · rcases rowLocal_cases (B := B) (by omega) (grid_of_weight_ne hD hx) le_rfl hka hl with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  by_cases hc : rowLocal b s (transpose x)
  · have ht' : weight r p q (transpose x) ≠ 0 := by rwa [weight_transpose]
    rcases rowLocal_cases (B := B) (by omega) (grid_of_weight_ne hD ht') le_rfl hkb hc with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (Or.inr h))
  exact Or.inr (Or.inl ⟨hr, hl, hc⟩)

private theorem unlisted_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 < t) (hD : D = true ∨ r = 0) (hka : k ≤ a) (hkb : k ≤ b) :
    |prob r p q (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t) -
        prob r p q (eitherSide D B a b (m := t+a) (l := t+b))| ≤
      prob r p q (unlocalized t a b s (m := t+a) (l := t+b)) +
        (prob r p q (missedAt D B k (a*s) (m := t+a) (l := t+b)) +
          prob r p q (missedAt D B k (b*s) (m := t+b) (l := t+a))) := by
  let E := eitherSide D B a b (m := t+a) (l := t+b)
  let U := unlocalized t a b s (m := t+a) (l := t+b)
  let L := missedAt D B k (a*s) (m := t+a) (l := t+b)
  let R := missedAt D B k (b*s) (m := t+b) (l := t+a)
  have hsub : prob r p q E ≤ prob r p q
      (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t) :=
    prob_mono hr hp hq fun _ => rank_le_of_eitherSide
  rw [abs_of_nonneg (sub_nonneg.mpr hsub), sub_le_iff_le_add', ← prob_transpose R]
  refine (prob_mono_ne hr hp hq
    (fun _ hx => rank_cover (s := s) (B := B) ht hD hka hkb hx)).trans ?_
  refine (prob_or_le hr hp hq E _).trans (add_le_add le_rfl ?_)
  refine (prob_or_le hr hp hq U _).trans (add_le_add le_rfl ?_)
  exact prob_or_le hr hp hq L (fun x => R (transpose x))

/-- One rank tail at the dyadic cutoff 2^(-h), with every base C above the fair gap and
above the relative saving exp(-2z). -/
theorem tail_rate (hg : FairGap ((1/2)^h) g k) (hg₀ : 0 ≤ g) (hgC : g < C) (hC₁ : C ≤ 1)
    (hC : (1/2:ℝ)^h * Real.exp (-(2*z)) < C) (ha : 0 < a) (hb : 0 < b)
    (hka : k ≤ a) (hkb : k ≤ b) (hh : h ≤ a+b-1) (T : ℝ) (D : Bool) :
    StrictRate D C T (tailError D ((1/2)^h) a b) := by
  have hC' : 8/9 * (1/2:ℝ)^h < C := by
    refine lt_of_le_of_lt ?_ hC
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := Real.add_one_le_exp (-(2*z))
    unfold z at *
    linarith only [h]
  have hloc : localBase a b < C := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh) (Real.exp_pos _).le) hC
  obtain ⟨s, c, ε, _, hc₀, hc', hε, hᵤ⟩ := unlocalized_tail a b ha hb T C hloc
  have hu : StrictRate D C T (fun t ρ δ =>
      prob ρ (pos ρ δ) (neg ρ δ) (unlocalized t a b s (m := t+a) (l := t+b))) := by
    refine ⟨c, ε, hc₀, hc', hε, ?_⟩
    filter_upwards [hᵤ] with t ht ρ δ hρ hρε hδ _
    exact ht ρ δ hρ hρε hδ
  have hl := missed_rate hg hg₀ hgC hC₁ (a*s) a b T D
  have hr := missed_rate hg hg₀ hgC hC₁ (b*s) b a T D
  have hun : StrictRate D C T (fun t ρ δ =>
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t) -
        prob ρ (pos ρ δ) (neg ρ δ) (eitherSide D ((1/2)^h) a b (m := t+a) (l := t+b))|) := by
    refine (hu.add (hl.add hr)).mono ?_
    intro t ht ρ δ hρ hp hn hD
    exact unlisted_le hρ hp hn ht hD hka hkb
  refine (hun.add (incidence_rate hg hg₀ hgC hC₁ hC' ha hb hka hkb hh T D)).mono ?_
  intro t _ ρ δ _ _ _ _
  exact abs_sub_le _ _ _

private theorem merge_shifted {c d C : ℝ} (hc : 0 < c) (hd : 0 < d) (hcC : c < C)
    (hdC : d < C) (b : ℕ) : ∀ᶠ t : ℕ in atTop, c^(t+1) + d^t ≤ C^(t+1+b) := by
  obtain ⟨θ, hθ, hθC, h⟩ := Expansion.merge_shifted hc hd hcC hdC b
  exact h.mono fun t ht => ht.trans (pow_le_pow_left₀ hθ.le hθC.le _)

/-- Both formulas of Theorem 2 with an explicit remainder base. -/
theorem expansion_at (hg : FairGap ((1/2)^h) g k) (hg₀ : 0 ≤ g) (hgC : g < C) (hC₁ : C ≤ 1)
    (hC : (1/2:ℝ)^h * Real.exp (-(2*z)) < C) (ha : 0 < a) (hb : 0 < b)
    (hka : k ≤ a) (hkb : k ≤ b) (hh : h ≤ a+b-1) (T : ℝ) (D : Bool) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t:ℝ)*δ^2 ≤ T →
        (D = true ∨ ρ = 0) → formulasAt D ((1/2:ℝ)^h) a b t ρ δ C := by
  obtain ⟨c, ε, hc, hcB, hε, h₀⟩ := tail_rate hg hg₀ hgC hC₁ hC ha hb hka hkb hh T D
  obtain ⟨d, η, hd, hdB, hη, h₁⟩ := tail_rate (a := a+1) (b := b+1) hg hg₀ hgC hC₁ hC
    (by omega) (by omega) (by omega) (by omega) (by omega) T D
  refine ⟨min ε η, lt_min hε hη, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h₀.and h₁).and (merge_shifted hc hd hcB hdB b))
  filter_upwards [eventually_gt_atTop N] with t ht ρ δ hρ hρ' hδ hD
  obtain _ | t := t
  · omega
  obtain ⟨hρε, hρη⟩ := le_min_iff.mp hρ'
  have hδ' : (t:ℝ)*δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ t)) (sq_nonneg δ)).trans hδ
  have hx := (hN (t+1) ht.le).1.1 ρ δ hρ hρε hδ hD
  have hy := (hN t (by omega)).1.2 ρ δ hρ hρη hδ' hD
  exact formulasAt_of_tail_errors ((add_le_add hx hy).trans (hN t (by omega)).2)

end FiniteMath.Boundary.Explicit
end
