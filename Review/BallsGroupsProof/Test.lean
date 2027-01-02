module

public import Review.BallsGroupsProof.Frequency

@[expose] public section

/-! # The frequency test fails rarely -/

noncomputable section
namespace BallsGroup
open Finset Filter Topology
open BallsStrip (tables)
open scoped Classical

variable {n d h : ℕ} {G : Type} [Fintype G]

lemma prob_nonneg (E : Table n → Prop) : 0 ≤ BallsNormal.prob n d E := by unfold BallsNormal.prob; positivity

lemma prob_union {ι : Type} (S : Finset ι) (E : ι → Table n → Prop) {u : ℝ} (hu : ∀ a ∈ S, BallsNormal.prob n d (E a) ≤ u) {F : Table n → Prop}
    (hF : ∀ X, F X → ∃ a ∈ S, E a X) : BallsNormal.prob n d F ≤ #S * u := by
  have s : BallsNormal.prob n d F ≤ ∑ a ∈ S, BallsNormal.prob n d (E a) := by
    unfold BallsNormal.prob
    rw [← sum_div]
    gcongr
    have : {X ∈ tables n d | F X} ⊆ S.biUnion fun a => {X ∈ tables n d | E a X} := by
      intro X hX
      obtain ⟨h1, h2⟩ := mem_filter.1 hX
      obtain ⟨a, ha, he⟩ := hF X h2
      exact mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨h1, he⟩⟩
    exact_mod_cast (card_le_card this).trans card_biUnion_le
  refine s.trans ((sum_le_sum hu).trans (by rw [sum_const, nsmul_eq_mul]))

lemma few_sets (a : ℕ) {N : ℕ} (hN : Fintype.card G ≤ N) : #{F : Finset G | #F ≤ a} ≤ (a + 1) * (N + 1) ^ a := by
  have : ({F : Finset G | #F ≤ a} : Finset _) ⊆ (range (a + 1)).biUnion fun i => powersetCard i univ := by
    intro F hF
    exact mem_biUnion.2 ⟨#F, mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hF).2), mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ i ∈ range (a + 1), (N + 1) ^ a := by
        refine sum_le_sum fun i hi => ?_
        rw [card_powersetCard, card_univ]
        exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (hN.trans (Nat.le_succ _)) i).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.lt_succ_iff.1 (mem_range.1 hi))))
    _ = _ := by simp

lemma groups_le {K : ℕ} (hK : 0 < K) {ρ : Fin n → Option G} (hρ : Grouped K ρ) : Fintype.card G ≤ n := by
  have : ∀ g, ∃ i, ρ i = some g := by
    intro g
    have : 0 < size ρ g := by rcases hρ g with h | h <;> omega
    obtain ⟨i, hi⟩ := card_pos.1 this
    exact ⟨i, (mem_filter.1 hi).2⟩
  choose r hr using this
  have inj : Function.Injective r := fun a b hab => by
    have := hr a; rw [hab, hr b] at this; exact (Option.some.inj this).symm
  simpa using Fintype.card_le_of_injective r inj

def rowsOf (ρ : Fin n → Option G) (F : Finset G) : Finset (Fin n) := {i | ∃ g ∈ F, ρ i = some g}

lemma rowsOf_card {K : ℕ} {ρ : Fin n → Option G} (hρ : Grouped K ρ) (F : Finset G) : #(rowsOf ρ F) ≤ #F * (K + 1) := by
  have : rowsOf ρ F ⊆ F.biUnion fun g => {i | ρ i = some g} := by
    intro i hi
    obtain ⟨g, hg, h⟩ := (mem_filter.1 hi).2
    exact mem_biUnion.2 ⟨g, hg, by simp [h]⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun g _ => ?_
  have := hρ g; unfold size at this; omega

/-- The deviation of one frequency. -/
def Bad (p : ℝ) (ρ : Fin n → Option G) (F : Finset G) (t : G → ℕ) (X : Table n) : Prop :=
  (n : ℝ) ^ (-(1 / 8) : ℝ) < |(#{j | ∀ g ∈ F, total ρ X g j = t g} : ℝ) / n -
      ∏ g ∈ F, ((size ρ g).choose (t g) : ℝ) * p ^ t g * (1 - p) ^ (size ρ g - t g)|

theorem one_tail {η : ℝ} (hη : 0 < η) : ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∃ n₀ : ℕ, ∀ n d m : ℕ, n₀ ≤ n → 0 < n →
    η * n ≤ d → d ≤ (1 - η) * n → m ≤ κ * n → m ≤ d → (tables n d).Nonempty → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G)
      (F : Finset G) (t : G → ℕ), #(rowsOf ρ F) ≤ m →
        BallsNormal.prob n d (Bad (d / n) ρ F t) ≤ Real.exp (C * m ^ 2) * (((n : ℝ) + 1) ^ m * (2 * Real.exp (-((n : ℝ) ^ (3 / 4 : ℝ) / 4)))) := by
  obtain ⟨C, κ, C0, k0, n₀, H⟩ := rows_tail hη
  refine ⟨C, κ, C0, k0, n₀, fun n d m hn n0 h1 h2 hm hd ne G _ ρ F t hF => ?_⟩
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  set I := rowsOf ρ F with hI
  have mem : ∀ i : I, ∃ g : F, ρ i = some g.1 := fun i => by
    obtain ⟨g, hg, h⟩ := (mem_filter.1 i.2).2; exact ⟨⟨g, hg⟩, h⟩
  choose r hr using mem
  have rr : ∀ (i : I) (g : F), r i = g ↔ ρ i = some g.1 := fun i g => by
    rw [hr i]; exact ⟨fun h => by rw [h], fun h => Subtype.ext (Option.some.inj h)⟩
  let φ : (I → Bool) → ℝ := fun x => if ∀ g : F, #{i | r i = g ∧ x i = true} = t g then 1 else 0
  have := H n d m hn n0 h1 h2 hm hd ne I hF φ (fun x => by simp only [φ]; split_ifs <;> norm_num) (fun x => by simp only [φ]; split_ifs <;> norm_num)
    ((n : ℝ) ^ (7 / 8 : ℝ)) (by positivity) (by
      calc (n : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
        _ ≤ 2 * n := by rw [Real.rpow_one]; linarith)
  have e1 : ((n : ℝ) ^ (7 / 8 : ℝ)) ^ 2 / (4 * n) = (n : ℝ) ^ (3 / 4 : ℝ) / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul nr.le]
    have : (n : ℝ) ^ (7 / 8 * ((2 : ℕ) : ℝ) : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * n := by
      nth_rewrite 3 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add nr]; norm_num
    rw [this]; field_simp
  rw [e1] at this
  refine le_trans (le_of_eq ?_) this
  have q : ∑ x, word (d / n) x * φ x = ∏ g ∈ F, ((size ρ g).choose (t g) : ℝ) * (d / n : ℝ) ^ t g * (1 - d / n : ℝ) ^ (size ρ g - t g) := by
    have s : ∀ g : F, Fintype.card {i // r i = g} = size ρ g := fun g => by
      unfold size
      rw [Fintype.card_subtype]
      rw [← card_map (Function.Embedding.subtype _)]
      congr 1; ext i
      simp only [rr, Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem_filter.2 ⟨mem_univ _, g, g.2, h⟩, h⟩⟩
    have := pattern_prob r (fun g : F => t g) (d / n : ℝ) (fun g => size ρ g) (fun g => by rw [← s g]; congr!)
    have pt : ∀ x, word (d / n) x * φ x = if (∀ g : F, #{i | r i = g ∧ x i = true} = t g) then word (d / n) x else 0 := by
      intro x; simp only [φ]; split_ifs <;> simp
    rw [← prod_coe_sort F, ← this, sum_congr rfl fun x _ => pt x, sum_filter]
    congr!
  rw [q]
  have c : ∀ X : Table n, ∑ j, φ (fun i => X i j) = #{j | ∀ g ∈ F, total ρ X g j = t g} := by
    intro X
    simp only [φ]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext j; simp only [mem_filter, mem_univ, true_and, Subtype.forall]
    refine forall_congr' fun g => forall_congr' fun hg => ?_
    have : #{i : I | r i = ⟨g, hg⟩ ∧ X i j = true} = total ρ X g j := by
      unfold total
      rw [← card_map (Function.Embedding.subtype _)]
      congr 1; ext i
      simp only [rr, Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨⟨_, h⟩, h'⟩ => ⟨h, h'⟩, fun h => ⟨⟨mem_filter.2 ⟨mem_univ _, g, hg, h.1⟩, h.1⟩, h.2⟩⟩
    rw [this]
  unfold BallsNormal.prob Bad
  congr 3; ext X
  rw [mem_filter, mem_filter]
  refine and_congr_right fun _ => ?_
  beta_reduce
  rw [c X]
  set a : ℝ := ((#{j | ∀ g ∈ F, total ρ X g j = t g} : ℕ) : ℝ)
  set b : ℝ := ∏ g ∈ F, ((size ρ g).choose (t g) : ℝ) * (d / n : ℝ) ^ t g * (1 - d / n : ℝ) ^ (size ρ g - t g)
  have : a - n * b = n * (a / n - b) := by field_simp
  rw [this, abs_mul, abs_of_pos nr]
  have : (n : ℝ) ^ (7 / 8 : ℝ) = n * (n : ℝ) ^ (-(1 / 8) : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add nr]; norm_num
  rw [this, mul_lt_mul_iff_right₀ nr]

/-- All tests together. -/
theorem all_tail {η : ℝ} (hη : 0 < η) (h : ℕ) : ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∃ n₀ : ℕ, ∀ n d K : ℕ, n₀ ≤ n → 0 < n →
    η * n ≤ d → d ≤ (1 - η) * n → 0 < K → ((2 * h * (K + 1) : ℕ) : ℝ) ≤ κ * n → 2 * h * (K + 1) ≤ d → (tables n d).Nonempty →
      ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), Grouped K ρ →
        BallsNormal.prob n d (fun X => ¬ Frequent h (d / n) ρ X) ≤ (((2 * h + 1) * (n + 1) ^ (2 * h) * (K + 2) ^ (2 * h) : ℕ) : ℝ) *
          (Real.exp (C * ((2 * h * (K + 1) : ℕ) : ℝ) ^ 2) * (((n : ℝ) + 1) ^ (2 * h * (K + 1)) * (2 * Real.exp (-((n : ℝ) ^ (3 / 4 : ℝ) / 4))))) := by
  obtain ⟨C, κ, C0, k0, n₀, H⟩ := one_tail hη
  refine ⟨C, κ, C0, k0, n₀, fun n d K hn n0 h1 h2 K0 hm hd ne G _ ρ hρ => ?_⟩
  let S : Finset (Σ F : Finset G, F → Fin (K + 2)) := ({F : Finset G | #F ≤ 2 * h} : Finset _).sigma fun F => univ
  let ext : (Σ F : Finset G, F → Fin (K + 2)) → G → ℕ := fun a g => if hg : g ∈ a.1 then (a.2 ⟨g, hg⟩ : ℕ) else 0
  have cS : #S ≤ (2 * h + 1) * (n + 1) ^ (2 * h) * (K + 2) ^ (2 * h) := by
    simp only [S]
    rw [card_sigma]
    calc _ ≤ ∑ F : Finset G with #F ≤ 2 * h, (K + 2) ^ (2 * h) := by
          refine sum_le_sum fun F hF => ?_
          rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          exact Nat.pow_le_pow_right (by omega) (mem_filter.1 hF).2
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (few_sets _ (groups_le K0 hρ))
  refine (prob_union S (fun a => Bad (d / n) ρ a.1 (ext a)) (fun a ha => H n d (2 * h * (K + 1)) hn n0 h1 h2 hm hd ne G ρ a.1 (ext a) ?_) fun X hX => ?_).trans ?_
  · have := (mem_filter.1 (mem_sigma.1 ha).1).2
    exact (rowsOf_card hρ _).trans (Nat.mul_le_mul_right _ this)
  · unfold Frequent at hX
    push Not at hX
    obtain ⟨F, hF, t, ht⟩ := hX
    have small : ∀ g ∈ F, t g < K + 2 := by
      intro g hg
      by_contra hh
      have s1 : size ρ g < t g := by rcases hρ g with q | q <;> omega
      have z1 : #{j | ∀ g ∈ F, total ρ X g j = t g} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j _ hj
        have a1 := hj g hg
        have : total ρ X g j ≤ size ρ g := card_le_card fun i hi => by
          simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1
        omega
      rw [z1, prod_eq_zero hg (by rw [Nat.choose_eq_zero_of_lt s1]; simp)] at ht
      simp only [Nat.cast_zero, zero_div, sub_zero, abs_zero] at ht
      exact absurd ht (not_lt.2 (by positivity))
    refine ⟨⟨F, fun g => ⟨t g, small g g.2⟩⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hF⟩, mem_univ _⟩, ?_⟩
    have e : ∀ g ∈ F, ext ⟨F, fun g => ⟨t g, small g g.2⟩⟩ g = t g := fun g hg => by simp [ext, hg]
    unfold Bad
    have e1 : ∀ j, (∀ g ∈ F, total ρ X g j = ext ⟨F, fun g => ⟨t g, small g g.2⟩⟩ g) ↔ ∀ g ∈ F, total ρ X g j = t g := fun j =>
      forall_congr' fun g => forall_congr' fun hg => by rw [e g hg]
    simp only [e1]
    rw [prod_congr rfl fun g hg => by rw [e g hg]]
    exact ht
  · gcongr

end BallsGroup
