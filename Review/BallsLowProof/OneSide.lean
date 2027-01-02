module

public import Review.BallsLowProof.Mass
public import Review.BallsLowProof.Absence

@[expose] public section

/-! # The one-sided upper bound in one environment (Section 8.2) -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsLow
open Finset Filter Topology
open BallsNormal (Nonaffine res)
open BallsGumbel (rho Q)
open BallsGroup (Table Grouped W M Frequent places width log_top)
open BallsRows (tables env given Only Admissible level rate given_mono given_nonneg)
open scoped Classical

/-- The selected indices: those with a shift above -1. -/
def Pick {α : Type} (P : Finset α) (z : α → ℝ) : Type := {a : α // a ∈ P ∧ -1 < z a}
instance {α : Type} [Fintype α] (P : Finset α) (z : α → ℝ) : Fintype (Pick P z) := by unfold Pick; exact Fintype.ofFinite _

/-- Sums over the selected indices. -/
lemma sub_sum {α : Type} [Fintype α] (P : Finset α) (z : α → ℝ) (R : α → Prop) {_ : DecidablePred R} {dd : DecidablePred fun i : Pick P z => R i.1} (g : α → ℝ) (g0 : ∀ a, 0 ≤ g a) :
    ∑ i : Pick P z with R i.1, g i.1 ≤ ∑ a ∈ P with R a, g a := by
  have e : ∑ i : Pick P z with R i.1, g i.1 = ∑ a ∈ (univ.filter fun i : Pick P z => R i.1).map ⟨fun i => i.1, Subtype.val_injective⟩, g a := by
    rw [sum_map]; rfl
  rw [e]
  refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => g0 _
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
  exact mem_filter.2 ⟨i.2.1, (mem_filter.1 hi).2⟩

lemma sub_sum' {α : Type} [Fintype α] (P : Finset α) (z : α → ℝ) (R : α → Prop) (g : α → ℝ) (g0 : ∀ a, 0 ≤ g a) :
    ∑ i : Pick P z with R i.1, g i.1 ≤ ∑ a ∈ P with R a, g a := sub_sum P z R g g0

lemma pick_card {α : Type} [Fintype α] (P : Finset α) (z : α → ℝ) : Fintype.card (Pick P z) ≤ #P := by
  have := sub_sum' P z (fun _ => True) (fun _ => 1) fun _ => zero_le_one
  simpa using this

lemma pick_sum {α : Type} [Fintype α] (P : Finset α) (z g : α → ℝ) : ∑ a ∈ P with -1 < z a, g a = ∑ i : Pick P z, g i.1 := by
  have e : ∑ i : Pick P z, g i.1 = ∑ a ∈ (univ : Finset (Pick P z)).map ⟨fun i => i.1, Subtype.val_injective⟩, g a := by
    rw [sum_map]; rfl
  rw [e]; refine sum_congr ?_ fun _ _ => rfl
  ext a; simp only [mem_filter, Finset.mem_map, mem_univ, true_and]
  exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩

lemma Q_mono {u v : ℝ} (h : u ≤ v) : Q v ≤ Q u := MeasureTheory.measureReal_mono (Set.Ioi_subset_Ioi h)

lemma admissible_mono {n d : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {X₀ : Table n} {Wt : Table n → ℝ} {l : ℕ} {α α' β : ℝ} (h : Admissible ρ d X₀ Wt l α β) (a : α ≤ α') :
    Admissible ρ d X₀ Wt l α' β :=
  ⟨h.full, h.one, fun F hF X₁ h₁ E hE => (h.close F hF X₁ h₁ E hE).trans (by gcongr)⟩

/-- If one table of the environment satisfies the tests, then so do the means. -/
lemma M_top {n d h : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {X₀ X : Table n} {p : ℝ} {f : ℕ → ℝ} {T : ℝ} (hX : X ∈ env ρ d X₀)
    (top : ∀ I ∈ places ρ h, W h p f X I ≤ T) {I : Finset (Fin n)} (hI : I ∈ places ρ h) : M h p f ρ X₀ I ≤ T := by
  rw [BallsGroup.M_env (mem_filter.1 hX).2]
  unfold M
  rw [div_le_iff₀ (BallsGroup.alike_pos ρ I)]
  calc _ ≤ ∑ J with BallsGroup.Alike ρ I J, T := sum_le_sum fun J hJ => top J ?_
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have a := (mem_filter.1 hJ).2
  refine mem_filter.2 ⟨mem_univ _, (BallsGroup.alike_card a).trans (mem_filter.1 hI).2.1, fun j hj e => ?_⟩
  have := a none
  have z : #{i ∈ I | ρ i = none} = 0 := by rw [card_eq_zero, filter_eq_empty_iff]; exact fun i hi => (mem_filter.1 hI).2.2 i hi
  rw [z] at this
  exact absurd this (card_pos.2 ⟨j, mem_filter.2 ⟨hj, e⟩⟩).ne

set_option maxHeartbeats 2000000 in
/-- The one-sided bound in one environment under any admissible law. -/
theorem one_bound {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ D n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G),
      Grouped (width n) ρ → (#{i | ρ i = none} : ℝ) ≤ δ * √(n / Real.log n) → ∀ X₀ ∈ tables n d, Frequent h (d / n) ρ X₀ →
        ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ x₁ → ∀ Wt : Table n → ℝ, Admissible ρ d X₀ Wt (2 * h) δ (1 / (n : ℝ) ^ D) →
          ∑ X ∈ env ρ d X₀ with (∀ I ∈ places ρ h, W h (d / n) f X I ≤ √n * level h n x), Wt X ≤ Real.exp (-((1 - ε) * rate h n x)) := by
  have h2 := BallsNormal.nonaffine_two hf
  have hr : (2 : ℝ) ≤ h := by exact_mod_cast h2
  obtain ⟨e, e0, e1, e2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 10 ∧ 6 * e ≤ ε := ⟨min (1 / 10) (ε / 6), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 10 : ℝ) (ε / 6)]⟩
  set s : ℝ := 1 / (16 * h) with hs
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 / 32 := by rw [hs]; gcongr; linarith
  obtain ⟨δ₁, δ₁0, D, n₁, abs⟩ := BallsRows.absence_env h (8 * h ^ 2 + 2) e0
  obtain ⟨δ₂, δ₂0, ms⟩ := mass hη hf e0
  obtain ⟨n₂, sgl⟩ := single_tail (V := 4 * h) hη hf (v := 1 / 4) (by norm_num) e0 (by linarith)
  obtain ⟨n₃, pr⟩ := pair_tail hη hf (4 * h) s0
  obtain ⟨U, U1, sh⟩ := shifted e0 (by linarith)
  have ev : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G),
      Grouped (width n) ρ → (#{i | ρ i = none} : ℝ) ≤ min δ₁ δ₂ * √(n / Real.log n) → ∀ X₀ ∈ tables n d, Frequent h (d / n) ρ X₀ →
        ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ x₁ → ∀ Wt : Table n → ℝ, Admissible ρ d X₀ Wt (2 * h) (min δ₁ δ₂) (1 / (n : ℝ) ^ D) →
          ∑ X ∈ env ρ d X₀ with (∀ I ∈ places ρ h, W h (d / n) f X I ≤ √n * level h n x), Wt X ≤ Real.exp (-((1 - ε) * rate h n x)) := by
    filter_upwards [ms, eventually_ge_atTop n₁, eventually_ge_atTop n₂, eventually_ge_atTop n₃, eventually_ge_atTop 2, numbers (h := h) (by omega) x₁ s0 (max U 1),
      level_range (h := h) (by omega) x₁ one_pos, pairs h2 e0, Q_power (4 * h), BallsGroup.width_facts, BallsTilt.ev_log (6 * h / δ₁) 1 (s := 1 / 4) (by norm_num),
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - s by linarith)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n hms hn1 hn2 hn3 n2 hnum hlv hpr hQ hw hL hbig d d1 d2 G _ ρ hρ hJ X₀ h₀ hfr x x1 x2 Wt hWt
    have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have n1r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have n2r : (2 : ℝ) ≤ n := by exact_mod_cast n2
    obtain ⟨p0, p1⟩ := dens hη n0 d1 d2
    have p0' : 0 < (d / n : ℝ) := by linarith
    have p1' : (d / n : ℝ) < 1 := by linarith
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hnum x x1 x2
    obtain ⟨b1, b2, -, -⟩ := hlv x x1 x2
    obtain ⟨u, hu⟩ : ∃ u, u = level h n x := ⟨_, rfl⟩
    rw [← hu] at a1 a2 a3 a4 a5 b1 b2 ⊢
    have uU : U ≤ u := (le_max_left _ _).trans a1
    have u1 : 1 ≤ u := (le_max_right _ _).trans a1
    have u0 : 0 < u := by linarith
    have sn : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
    set Λ := rate h n x with hΛ
    have Λ1 : 1 ≤ Λ := le_trans (by simpa using hbig) a6
    by_cases ne : ∃ X ∈ env ρ d X₀, ∀ I ∈ places ρ h, W h (d / n) f X I ≤ √n * u
    swap
    · rw [filter_eq_empty_iff.2 fun X hX hh => ne ⟨X, hX, hh⟩, sum_empty]; exact (Real.exp_pos _).le
    obtain ⟨X', hX', hX''⟩ := ne
    set z : Finset (Fin n) → ℝ := fun I => u * M h (d / n) f ρ X₀ I / √n with hz
    have zle : ∀ I ∈ places ρ h, z I ≤ u ^ 2 := by
      intro I hI
      have := M_top hX' hX'' hI
      rw [hz]; simp only
      rw [div_le_iff₀ sn]; nlinarith
    set t : Finset (Fin n) → ℝ := fun I => u - cap u (z I) / u with ht
    let ι : Type := Pick (places ρ h) z
    let A : ι → Table n → Prop := fun i X => √n * t i.1 < W h (d / n) f X i.1 - M h (d / n) f ρ X₀ i.1
    let S : ι → Finset G := fun i => meets ρ i.1
    have tf : ∀ i : ι, u / 2 ≤ t i.1 ∧ t i.1 ≤ 2 * u ∧ u ^ 2 - 2 * cap u (z i.1) ≤ t i.1 ^ 2 ∧ (1 - e) * (Q u * Real.exp (cap u (z i.1))) ≤ Q (t i.1) :=
      fun i => sh u (z i.1) uU i.2.2
    have tl : ∀ i : ι, low u ≤ t i.1 := fun i => low_le u0 _
    have tr : ∀ i : ι, t i.1 ≤ 4 * h * √(Real.log n) := fun i => by linarith [(tf i).2.1]
    have sg : ∀ i : ι, (1 - e) * Q (t i.1) ≤ given ρ d X₀ (A i) ∧ given ρ d X₀ (A i) ≤ (1 + e) * Q (t i.1) := fun i =>
      sgl n d hn2 d1 d2 G ρ hρ X₀ h₀ hfr i.1 i.2.1 (t i.1) (by linarith [(tf i).1]) (tr i)
    have q0 : ∀ i : ι, 0 ≤ Q (t i.1) := fun i => (Q_pos (by linarith [tl i])).le
    -- each event is not too rare
    have low1 : ∀ i : ι, 1 / (n : ℝ) ^ (8 * h ^ 2 + 2) ≤ given ρ d X₀ (A i) := by
      intro i
      refine le_trans ?_ (sg i).1
      have := hQ (t i.1) (by linarith [tl i]) (tr i)
      have e3 : (n : ℝ) ^ (-((4 * h : ℝ) ^ 2 / 2 + 1)) = n / (n : ℝ) ^ (8 * h ^ 2 + 2) := by
        rw [eq_div_iff (by positivity), ← Real.rpow_natCast (n : ℝ) (8 * h ^ 2 + 2), ← Real.rpow_add n0]
        push_cast
        rw [show -((4 * (h : ℝ)) ^ 2 / 2 + 1) + (8 * h ^ 2 + 2) = 1 by ring, Real.rpow_one]
      rw [e3] at this
      calc _ ≤ (1 - e) * (n / (n : ℝ) ^ (8 * h ^ 2 + 2)) := by
            rw [← mul_div_assoc]; gcongr; nlinarith
        _ ≤ _ := by gcongr; linarith
    -- each event is rare
    have high : ∀ i : ι, given ρ d X₀ (A i) ≤ 2 * (n : ℝ) ^ (-(h - 1 / 2) + s : ℝ) := by
      intro i
      refine (sg i).2.trans ?_
      have := (Q_mono (tl i)).trans a4
      calc _ ≤ 2 * Q (t i.1) := by have := q0 i; gcongr; linarith
        _ ≤ _ := by gcongr
    have nb : ∀ i : ι, ∑ j with j = i ∨ ¬ Disjoint (S i) (S j), given ρ d X₀ (A j) ≤ δ₁ := by
      intro i
      have c := sub_sum' (places ρ h) z (fun J => J = i.1 ∨ ¬ Disjoint (meets ρ i.1) (meets ρ J)) (fun _ => 1) fun _ => zero_le_one
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at c
      have c' := nb_card hρ i.2.1 (by omega)
      have c'' : (#{j : ι | j = i ∨ ¬ Disjoint (S i) (S j)} : ℝ) ≤ h * (width n + 1) * (n : ℝ) ^ (h - 1) := by
        refine le_trans (le_of_eq ?_) (c.trans ?_)
        · congr 2; ext j; simp only [mem_filter, mem_univ, true_and]
          exact or_congr_left Subtype.ext_iff
        · refine le_trans (le_of_eq ?_) (((Nat.cast_le (α := ℝ)).2 c').trans (le_of_eq (by push_cast; ring)))
          congr!
      calc _ ≤ ∑ j : ι with j = i ∨ ¬ Disjoint (S i) (S j), 2 * (n : ℝ) ^ (-(h - 1 / 2) + s : ℝ) := sum_le_sum fun j _ => high j
        _ ≤ h * (width n + 1) * (n : ℝ) ^ (h - 1) * (2 * (n : ℝ) ^ (-(h - 1 / 2) + s : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]; gcongr
        _ = 2 * h * (width n + 1) * (n : ℝ) ^ (-(1 / 2) + s : ℝ) := by
          have : (n : ℝ) ^ (-(1 / 2) + s : ℝ) = (n : ℝ) ^ (h - 1) * (n : ℝ) ^ (-(h - 1 / 2) + s : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add n0, Nat.cast_sub (by omega)]; congr 1; push_cast; ring
          rw [this]; ring
        _ ≤ 2 * h * (3 * Real.log n) * (n : ℝ) ^ (-(1 / 4) : ℝ) := by
          have q1 : (n : ℝ) ^ (-(1 / 2) + s : ℝ) ≤ (n : ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_exponent_le n1r (by linarith)
          have q2 : (width n : ℝ) + 1 ≤ 3 * Real.log n := by linarith [hw.1, hw.2.2]
          have := hw.1
          gcongr
        _ ≤ δ₁ := by
          rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ δ₁0] at hL
          rw [Real.rpow_neg n0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          linarith
    have card : Fintype.card ι ≤ n ^ h := by
      exact (pick_card _ _).trans places_card
    have main := (abs n hn1 d G ι ρ X₀ Wt S A h₀ (admissible_mono hWt (min_le_left _ _)) (fun i => (meets_card _).trans (mem_filter.1 i.2.1).2.1.le)
      (fun i => meets_only i.2.1 _) card low1 nb).2
    -- the total
    have total : (1 - e) ^ 3 * Λ ≤ ∑ i, given ρ d X₀ (A i) := by
      have m := hms d d1 d2 G ρ (hJ.trans (by gcongr; exact min_le_right _ _)) X₀ h₀ u u0.le b2
      have m' := pick_sum (places ρ h) z fun I => 1 + z I
      simp only [hz] at m'
      rw [m'] at m
      have qu := (Q_pos u0).le
      have e3 : 0 ≤ 1 - e := by linarith
      calc (1 - e) ^ 3 * Λ = (1 - e) ^ 2 * Q u * ((1 - e) * n.choose h) := by rw [hΛ]; unfold rate; rw [← hu]; ring
        _ ≤ (1 - e) ^ 2 * Q u * ∑ i : ι, (1 + z i.1) := by gcongr
        _ = ∑ i : ι, (1 - e) * ((1 - e) * (Q u * (1 + z i.1))) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ ≤ _ := sum_le_sum fun i _ => by
          refine le_trans ?_ (sg i).1
          gcongr
          refine le_trans ?_ (tf i).2.2.2
          gcongr
          exact cap_exp (zle _ i.2.1)
    -- the pairs
    have two : ∑ i, ∑ j with (j = i ∨ ¬ Disjoint (S i) (S j)) ∧ j ≠ i, given ρ d X₀ (fun X => A i X ∧ A j X) ≤ e * Λ := by
      let g : Finset (Fin n) → Finset (Fin n) → ℝ := fun I J => (n : ℝ) ^ (2 * s - (2 * h - 1) / (1 + rho h (d / n) f #(I ∩ J)) : ℝ)
      have g0 : ∀ I J, 0 ≤ g I J := fun I J => by positivity
      have one : ∀ i j : ι, given ρ d X₀ (fun X => A i X ∧ A j X) ≤ g i.1 j.1 := by
        intro i j
        have r0 := BallsGumbel.rho_nonneg (h := h) (p := d / n) (f := f) #(i.1 ∩ j.1)
        refine (given_mono fun X hX => ?_).trans ((pr n d hn3 d1 d2 G ρ hρ X₀ h₀ hfr i.1 i.2.1 j.1 j.2.1 (low u) (by linarith) a3).trans ?_)
        · exact ⟨lt_of_le_of_lt (by gcongr; exact tl i) hX.1, lt_of_le_of_lt (by gcongr; exact tl j) hX.2⟩
        · calc _ ≤ (n : ℝ) ^ s * (n : ℝ) ^ (-((2 * h - 1) / (1 + rho h (d / n) f #(i.1 ∩ j.1))) + s : ℝ) := by gcongr; exact a5 _ (by linarith)
            _ = _ := by rw [← Real.rpow_add n0]; congr 1; ring
      have row : ∀ i : ι, ∑ j with (j = i ∨ ¬ Disjoint (S i) (S j)) ∧ j ≠ i, given ρ d X₀ (fun X => A i X ∧ A j X) ≤
          ∑ J ∈ places ρ h with (J = i.1 ∨ ¬ Disjoint (meets ρ i.1) (meets ρ J)) ∧ J ≠ i.1, g i.1 J := by
        intro i
        refine (sum_le_sum fun j _ => one i j).trans ?_
        refine le_trans (le_of_eq ?_) (sub_sum (places ρ h) z
          (fun J => (J = i.1 ∨ ¬ Disjoint (meets ρ i.1) (meets ρ J)) ∧ J ≠ i.1) (dd := Classical.decPred _) (g i.1) (g0 _))
        refine sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
        simp only [mem_filter, mem_univ, true_and]
        exact and_congr (or_congr_left Subtype.ext_iff) (not_congr Subtype.ext_iff)
      refine (sum_le_sum fun i _ => row i).trans ?_
      have q := sub_sum' (places ρ h) z (fun _ => True)
        (fun I => ∑ J ∈ places ρ h with (J = I ∨ ¬ Disjoint (meets ρ I) (meets ρ J)) ∧ J ≠ I, g I J) fun I => sum_nonneg fun J _ => g0 I J
      simp only [filter_true] at q
      refine q.trans ((hpr G ρ hρ (d / n) f p0' p1' hf).trans ?_)
      gcongr
    refine le_trans ?_ (main.trans (Real.exp_le_exp.2 ?_))
    · refine sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X hX _ => (hWt.full X (mem_filter.1 hX).1).le
      obtain ⟨h1, h3⟩ := mem_filter.1 hX
      refine mem_filter.2 ⟨h1, fun i hi => ?_⟩
      have w := h3 i.1 i.2.1
      have c : √n * (cap u (z i.1) / u) ≤ M h (d / n) f ρ X₀ i.1 := by
        have : cap u (z i.1) / u ≤ z i.1 / u := by gcongr; exact min_le_left _ _
        calc _ ≤ √n * (z i.1 / u) := by gcongr
          _ = _ := by simp only [hz]; field_simp
      have hi : √n * (u - cap u (z i.1) / u) < W h (d / n) f X i.1 - M h (d / n) f ρ X₀ i.1 := hi
      rw [mul_sub] at hi
      linarith
    · have e3 : 1 - 3 * e ≤ (1 - e) ^ 3 := by nlinarith [sq_nonneg e, mul_nonneg e0.le (sq_nonneg e)]
      have t1 : (1 - 3 * e) * Λ ≤ ∑ i, given ρ d X₀ (A i) := le_trans (by gcongr) total
      have t2 : (1 - e) * ((1 - 3 * e) * Λ) ≤ (1 - e) * ∑ i, given ρ d X₀ (A i) := mul_le_mul_of_nonneg_left t1 (by linarith)
      have t3 : 0 ≤ e * e * Λ := by positivity
      have t4 : e ≤ e * Λ := le_mul_of_one_le_right e0.le Λ1
      have t5 : 6 * e * Λ ≤ ε * Λ := by gcongr
      nlinarith
  obtain ⟨n₀, H⟩ := eventually_atTop.1 ev
  exact ⟨min δ₁ δ₂, by positivity, D, n₀, fun n d hn => H n hn d⟩

end BallsLow
