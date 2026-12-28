module

public import Review.CubeSectionStrictProof.Fibre
public import Review.CubeSectionStrictProof.Carry

@[expose] public section
/-! # The subsystem with the same comparison, and the case of equality -/

noncomputable section
namespace CubeStrict
open Finset
open scoped Classical

variable {ι J : Type*} [Fintype ι] {a : J → ι → ℝ} {b : J → ℝ}

/-- The feasible settings. -/
def feas (a : J → ι → ℝ) (b : J → ℝ) (H : Finset ι) (T : Finset J) : Finset (Finset ι) :=
  H.powerset.filter fun x => (fib a b H T x).Nonempty

lemma density_eq {H : Finset ι} (h1 : ∀ j, #(supp a j \ H) ≤ 1) (T : Finset J) :
    (#(sols a b T) : ℝ) = (∑ x ∈ feas a b H T, (1/2:ℝ)^(#H + #(forced a b H T x))) * 2^Fintype.card ι := by
  rw [card_sols (H := H), feas, sum_filter, sum_mul, Nat.cast_sum]
  refine sum_congr rfl fun x hx => ?_
  split_ifs with h
  · have := fib_card h1 (mem_powerset.mp hx) h
    have h2 : (#(fib a b H T x) : ℝ) * 2^(#H + #(forced a b H T x)) = 2^Fintype.card ι := by exact_mod_cast this
    rw [← h2, mul_comm, mul_assoc, ← mul_pow]; norm_num
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

lemma cmp_iff {α p : ℝ} {k : ℕ} : (p * 2^k < α * 2^k ↔ p < α) ∧ (p * 2^k = α * 2^k ↔ p = α) := by
  have hp : (0:ℝ) < 2^k := by positivity
  exact ⟨mul_lt_mul_iff_left₀ hp, mul_left_inj' hp.ne'⟩

lemma card_feas (H : Finset ι) (T : Finset J) {H₀ : ℕ} (hH : #H ≤ H₀) : #(feas a b H T) ≤ 2^H₀ :=
  (card_le_card (filter_subset _ _)).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hH)

lemma stage_lt {H : Finset ι} {S : Finset J} (h : Stage a b H S) {α : ℝ} (h₀ : 0 < α) {H₀ : ℕ}
    (hα : 4 < α^2 * (4 + (H₀+1))) (hH : H₀ < #H) : (#(sols a b S) : ℝ) < α * 2^Fintype.card ι := by
  have h1 : (#(sols a b S) : ℝ)^2 * (4 + #H) ≤ 4 * (2^Fintype.card ι)^2 := by exact_mod_cast h.dens
  have h2 : (H₀:ℝ) + 1 ≤ #H := by exact_mod_cast hH
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have hK : (0:ℝ) < (2^Fintype.card ι)^2 := by positivity
  have h3 : 4 < α^2 * (4 + #H) := by nlinarith [sq_nonneg α]
  rw [mul_pow]
  by_contra hcon
  push Not at hcon
  have h4 : (0:ℝ) < 4 + #H := by positivity
  nlinarith

/-- The first assertion of the theorem, for any place `E` as in `Cut`. -/
theorem subsystem [Fintype J] {α : ℝ} (h₀ : 0 < α) {H₀ E : ℕ} (hα : 4 < α^2 * (4 + (H₀+1)))
    (hE : Cut α E (2^H₀)) : ∃ S : Finset J, #S ≤ 2^H₀ * (E + 2^H₀ + 1) ∧
      ((#(sols a b S) : ℝ) < α * 2^Fintype.card ι ↔ (#(sols a b univ) : ℝ) < α * 2^Fintype.card ι) ∧
      ((#(sols a b S) : ℝ) = α * 2^Fintype.card ι ↔ (#(sols a b univ) : ℝ) = α * 2^Fintype.card ι) := by
  rcases greedy a b H₀ with ⟨H, S, hS, hH, hc⟩ | ⟨H, S', hS, hH, h1⟩
  · have h2 := stage_lt hS h₀ hα hH
    have h3 : (#(sols a b univ) : ℝ) ≤ #(sols a b S) := by
      exact_mod_cast card_le_card (sols_anti a b (subset_univ S))
    refine ⟨S, ?_, ⟨fun _ => by linarith, fun _ => h2⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    have h4 := Nat.lt_two_pow_self (n := H₀)
    calc #S ≤ 2^H₀ * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨S, -, hSc, hp⟩ := subsystem_fibres (b := b) h1 univ (M := E + 2^H₀ + 1)
      (by have := Nat.one_le_two_pow (n := H₀); omega)
    refine ⟨S, hSc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hH)), ?_⟩
    have hf : feas a b H S = feas a b H univ :=
      filter_congr fun x hx => (hp x (mem_powerset.mp hx)).1
    rw [density_eq h1, density_eq h1, cmp_iff.1, cmp_iff.2, cmp_iff.1, cmp_iff.2, hf]
    refine compare_congr hE _ _ _ (card_feas H univ hH) fun x hx => ?_
    obtain ⟨hx, hne⟩ := mem_filter.mp hx
    have := (hp x (mem_powerset.mp hx)).2 hne
    omega

/-- At density exactly `α` few inputs determine the solutions. -/
theorem determined {α : ℝ} (h₀ : 0 < α) {H₀ E : ℕ} (hα : 4 < α^2 * (4 + (H₀+1)))
    (hE : Cut α E (2^H₀)) (T : Finset J) (h : (#(sols a b T) : ℝ) = α * 2^Fintype.card ι) :
    ∃ W : Finset ι, #W ≤ H₀ + 2^H₀ * (E + 2^H₀) ∧
      ∀ x y : Finset ι, x ∩ W = y ∩ W → (x ∈ sols a b T ↔ y ∈ sols a b T) := by
  -- the tests in `T` only
  let a' : T → ι → ℝ := fun j => a j
  let b' : T → ℝ := fun j => b j
  have hs : sols a' b' univ = sols a b T := by
    ext x; simp only [mem_sols, mem_univ, true_implies]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩
  rw [← hs] at h ⊢
  rcases greedy a' b' H₀ with ⟨H, S, hS, hH, hc⟩ | ⟨H, S', hS, hH, h1⟩
  · have h2 := stage_lt hS h₀ hα hH
    have h3 : (#(sols a' b' univ) : ℝ) ≤ #(sols a' b' S) := by
      exact_mod_cast card_le_card (sols_anti a' b' (subset_univ S))
    linarith
  · have h2 := h
    rw [density_eq h1, cmp_iff.2] at h2
    have h3 := equal_small hE _ _ (card_feas H univ hH) h2
    refine ⟨H ∪ (feas a' b' H univ).biUnion (forced a' b' H univ), ?_, ?_⟩
    · refine (card_union_le _ _).trans (Nat.add_le_add hH ?_)
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (E + 2^H₀) fun x hx => ?_).trans ?_)
      · have := h3 x hx; omega
      · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_feas H univ hH)
    · set W := H ∪ (feas a' b' H univ).biUnion (forced a' b' H univ)
      have key : ∀ x y : Finset ι, x ∩ W = y ∩ W → x ∈ sols a' b' univ → y ∈ sols a' b' univ := by
        intro x y hxy hx
        have hsp : ∀ z : Finset ι, z ∈ sols a' b' univ ↔ z ∩ Hᶜ ∈ fib a' b' H univ (z ∩ H) := by
          intro z
          rw [mem_fib, mem_sols, ← inter_union_distrib_left, union_compl, inter_univ]
          exact ⟨fun h => ⟨inter_subset_right, h⟩, fun h => h.2⟩
        have hW : ∀ {i}, i ∈ W → (i ∈ x ↔ i ∈ y) := fun {i} hi => by
          have := congrArg (i ∈ ·) hxy; simpa [hi] using this
        have hH' : x ∩ H = y ∩ H := by
          ext i; simp only [mem_inter]
          exact and_congr_left fun hi => hW (mem_union_left _ hi)
        rw [hsp] at hx ⊢
        rw [← hH']
        refine (fib_eq h1 inter_subset_right hx _).mpr ⟨inter_subset_right, ?_⟩
        ext i
        simp only [mem_inter]
        refine and_congr_left fun hi => and_congr_left fun _ => (hW (mem_union_right _ ?_)).symm
        exact mem_biUnion.mpr ⟨x ∩ H, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, _, hx⟩, hi⟩
      exact fun x y hxy => ⟨key x y hxy, key y x hxy.symm⟩

end CubeStrict
