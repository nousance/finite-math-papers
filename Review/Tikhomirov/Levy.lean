module

public import Review.Tikhomirov.Prob

@[expose] public section

/-!
# The Lévy concentration function of a finitely supported variable

Basic properties of `levy μ X t = sup_λ P{|X - λ| ≤ t}` (TeX 322-323) in the
finite model of `Defs.lean`:

* `prob_le_levy`, `levy_le`: the defining properties of the supremum (it is
  bounded for every real weight, so no hypothesis is needed for the first);
* `levy_nonneg`, `IsLaw.levy_le_one`, `levy_mono` (in `t`), `levy_of_neg`;
* `exists_levy_eq`: the supremum is attained;
* `prob_eq_le_levy`, `weight_le_levy`: `L(X, t)` is at least every atom of `X`;
* `levy_add_const`, `levy_const_mul`: translation and scaling;
* `levy_add_indep`, `levy_piW_add_coord`: adding an independent variable does
  not increase the concentration function, `L(X + Y, t) ≤ L(X, t)`;
* `levy_bern_sum_mono`, `bernLevy_le_levy_sum_subset`: for Bernoulli sums,
  `L(∑_{i ∈ S'} b_i x_i, t) ≤ L(∑_{i ∈ S} b_i x_i, t)` when `S ⊆ S'` (the first
  inequality in the proof of Lemma 5.1, TeX 1551-1552);
* `one_sub_pow_le_bernLevy`: `L(∑ b_i x_i, t) ≥ (1 - p)^n`.
-/

namespace Tikhomirov

open Finset

noncomputable section

section Levy

variable {Ω : Type*} [Fintype Ω]

theorem bddAbove_range_prob (μ : Ω → ℝ) {κ : Sort*} (E : κ → Ω → Prop) :
    BddAbove (Set.range fun i => prob μ (E i)) :=
  ⟨∑ ω, |μ ω|, by rintro _ ⟨i, rfl⟩; exact prob_le_sum_abs μ _⟩

theorem prob_le_levy (μ : Ω → ℝ) (X : Ω → ℝ) (t lam : ℝ) :
    prob μ (fun ω => |X ω - lam| ≤ t) ≤ levy μ X t :=
  le_ciSup (bddAbove_range_prob μ fun (lam : ℝ) ω => |X ω - lam| ≤ t) lam

theorem levy_le {μ : Ω → ℝ} {X : Ω → ℝ} {t c : ℝ}
    (h : ∀ lam, prob μ (fun ω => |X ω - lam| ≤ t) ≤ c) : levy μ X t ≤ c :=
  ciSup_le h

theorem levy_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → ℝ) (t : ℝ) : 0 ≤ levy μ X t :=
  (prob_nonneg hμ _).trans (prob_le_levy μ X t 0)

theorem levy_le_sum {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → ℝ) (t : ℝ) :
    levy μ X t ≤ ∑ ω, μ ω :=
  levy_le fun _ => prob_le_sum hμ _

/-- `L(X, t) ≤ 1`. -/
theorem IsLaw.levy_le_one {μ : Ω → ℝ} (h : IsLaw μ) (X : Ω → ℝ) (t : ℝ) : levy μ X t ≤ 1 :=
  levy_le fun _ => h.prob_le_one _

/-- `L(X, ·)` is non-decreasing. -/
theorem levy_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → ℝ) {s t : ℝ} (h : s ≤ t) :
    levy μ X s ≤ levy μ X t :=
  levy_le fun lam =>
    (prob_mono hμ fun _ h' => le_trans h' h).trans (prob_le_levy μ X t lam)

/-- For `t < 0` the definition gives `0` (the paper only uses `t ≥ 0`). -/
theorem levy_of_neg (μ : Ω → ℝ) (X : Ω → ℝ) {t : ℝ} (ht : t < 0) : levy μ X t = 0 := by
  have h0 : ∀ lam : ℝ, prob μ (fun ω => |X ω - lam| ≤ t) = 0 := fun lam =>
    sum_eq_zero fun ω _ => by
      rw [ind_of_not (by have := abs_nonneg (X ω - lam); linarith), mul_zero]
  unfold levy
  simp_rw [h0]
  exact ciSup_const

open Classical in
theorem prob_eq_sum_filter (μ : Ω → ℝ) (E : Ω → Prop) :
    prob μ E = ∑ ω ∈ univ.filter E, μ ω := by
  rw [sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : E ω
  · simp [ind, h]
  · simp [ind, h]

/-- The supremum defining the concentration function is attained. -/
theorem exists_levy_eq (μ : Ω → ℝ) (X : Ω → ℝ) (t : ℝ) :
    ∃ lam : ℝ, levy μ X t = prob μ (fun ω => |X ω - lam| ≤ t) := by
  classical
  have hfin : (Set.range fun lam : ℝ => prob μ (fun ω => |X ω - lam| ≤ t)).Finite := by
    refine (Set.finite_range fun S : Finset Ω => ∑ ω ∈ S, μ ω).subset ?_
    rintro _ ⟨lam, rfl⟩
    exact ⟨univ.filter fun ω => |X ω - lam| ≤ t, (prob_eq_sum_filter μ _).symm⟩
  obtain ⟨lam, h⟩ := (Set.range_nonempty _).csSup_mem hfin
  exact ⟨lam, h.symm⟩

/-- `L(X, t)` is at least every atom of `X`, for `t ≥ 0`. -/
theorem prob_eq_le_levy {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (a : ℝ) : prob μ (fun ω => X ω = a) ≤ levy μ X t :=
  (prob_mono hμ fun ω h => by rw [h, sub_self, abs_zero]; exact ht).trans
    (prob_le_levy μ X t a)

/-- `L(X, t)` is at least the weight of every single outcome, for `t ≥ 0`. -/
theorem weight_le_levy {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω₀ : Ω) : μ ω₀ ≤ levy μ X t :=
  calc μ ω₀ = μ ω₀ * ind (X ω₀ = X ω₀) := by rw [ind_of rfl, mul_one]
    _ ≤ prob μ (fun ω => X ω = X ω₀) :=
      single_le_sum (f := fun ω => μ ω * ind (X ω = X ω₀))
        (fun ω _ => mul_nonneg (hμ ω) (ind_nonneg _)) (mem_univ ω₀)
    _ ≤ levy μ X t := prob_eq_le_levy hμ X ht _

/-- Translation invariance: `L(X + a, t) = L(X, t)`. -/
theorem levy_add_const (μ : Ω → ℝ) (X : Ω → ℝ) (a t : ℝ) :
    levy μ (fun ω => X ω + a) t = levy μ X t := by
  refine le_antisymm (levy_le fun lam => ?_) (levy_le fun lam => ?_)
  · have h : prob μ (fun ω => |X ω + a - lam| ≤ t) = prob μ (fun ω => |X ω - (lam - a)| ≤ t) :=
      prob_congr μ fun ω => by rw [show X ω + a - lam = X ω - (lam - a) by ring]
    rw [h]
    exact prob_le_levy μ X t _
  · have h : prob μ (fun ω => |X ω - lam| ≤ t) = prob μ (fun ω => |X ω + a - (lam + a)| ≤ t) :=
      prob_congr μ fun ω => by rw [show X ω + a - (lam + a) = X ω - lam by ring]
    rw [h]
    exact prob_le_levy μ (fun ω => X ω + a) t _

theorem abs_mul_le_abs_mul_iff {c : ℝ} (hc : c ≠ 0) (y t : ℝ) : |c * y| ≤ |c| * t ↔ |y| ≤ t := by
  rw [abs_mul]
  exact ⟨fun h => le_of_mul_le_mul_left h (abs_pos.mpr hc),
    fun h => mul_le_mul_of_nonneg_left h (abs_nonneg c)⟩

/-- Scaling: `L(c X, |c| t) = L(X, t)` for `c ≠ 0`. -/
theorem levy_const_mul (μ : Ω → ℝ) (X : Ω → ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    levy μ (fun ω => c * X ω) (|c| * t) = levy μ X t := by
  refine le_antisymm (levy_le fun lam => ?_) (levy_le fun lam => ?_)
  · have h : prob μ (fun ω => |c * X ω - lam| ≤ |c| * t) =
        prob μ (fun ω => |X ω - lam / c| ≤ t) :=
      prob_congr μ fun ω => by
        rw [show c * X ω - lam = c * (X ω - lam / c) by field_simp]
        exact abs_mul_le_abs_mul_iff hc _ _
    rw [h]
    exact prob_le_levy μ X t _
  · have h : prob μ (fun ω => |X ω - lam| ≤ t) =
        prob μ (fun ω => |c * X ω - c * lam| ≤ |c| * t) :=
      prob_congr μ fun ω => by
        rw [← mul_sub]
        exact (abs_mul_le_abs_mul_iff hc _ _).symm
    rw [h]
    exact prob_le_levy μ (fun ω => c * X ω) (|c| * t) _

/-- Adding an independent variable does not increase the concentration
function: on a product space with product weight, `L(X + Y, t) ≤ L(X, t)` when
`X` depends on the first factor and `Y` on the second, and the second weight
is a law. -/
theorem levy_add_indep {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (μ₁ : Ω₁ → ℝ) {μ₂ : Ω₂ → ℝ}
    (h₂ : IsLaw μ₂) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ) (t : ℝ) :
    levy (fun ω : Ω₁ × Ω₂ => μ₁ ω.1 * μ₂ ω.2) (fun ω => X ω.1 + Y ω.2) t ≤ levy μ₁ X t := by
  refine levy_le fun lam => ?_
  calc prob (fun ω : Ω₁ × Ω₂ => μ₁ ω.1 * μ₂ ω.2) (fun ω => |X ω.1 + Y ω.2 - lam| ≤ t)
      = ∑ ω₂, μ₂ ω₂ * prob μ₁ (fun ω₁ => |X ω₁ - (lam - Y ω₂)| ≤ t) := by
        unfold prob
        rw [Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun ω₂ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun ω₁ _ => ?_
        dsimp only
        rw [show X ω₁ + Y ω₂ - lam = X ω₁ - (lam - Y ω₂) by ring]
        ring
    _ ≤ ∑ ω₂, μ₂ ω₂ * levy μ₁ X t :=
        sum_le_sum fun ω₂ _ =>
          mul_le_mul_of_nonneg_left (prob_le_levy μ₁ X t _) (h₂.nonneg ω₂)
    _ = levy μ₁ X t := by rw [← sum_mul, h₂.sum_one, one_mul]

end Levy

section Coord

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- The same for one coordinate of a product law: if `X` does not depend on
coordinate `k` and `μ k` is a law then `L(X + g(ω_k), t) ≤ L(X, t)`. -/
theorem levy_piW_add_coord {μ : ∀ i, α i → ℝ} (k : ι) (hk : IsLaw (μ k))
    (X : (∀ i, α i) → ℝ) (hX : ∀ ω a, X (Function.update ω k a) = X ω) (g : α k → ℝ)
    (t : ℝ) :
    levy (piW μ) (fun ω => X ω + g (ω k)) t ≤ levy (piW μ) X t := by
  refine levy_le fun lam => ?_
  calc prob (piW μ) (fun ω => |X ω + g (ω k) - lam| ≤ t)
      = ∑ ω, piW μ ω * ∑ a, μ k a * ind (|X ω - (lam - g a)| ≤ t) := by
        unfold prob
        rw [sum_piW_update k hk.sum_one]
        refine sum_congr rfl fun ω _ => ?_
        congr 1
        refine sum_congr rfl fun a _ => ?_
        dsimp only
        rw [hX, Function.update_self,
          show X ω + g a - lam = X ω - (lam - g a) by ring]
    _ = ∑ a, μ k a * prob (piW μ) (fun ω => |X ω - (lam - g a)| ≤ t) := by
        unfold prob
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ ∑ a, μ k a * levy (piW μ) X t :=
        sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (prob_le_levy (piW μ) X t _) (hk.nonneg a)
    _ = levy (piW μ) X t := by rw [← sum_mul, hk.sum_one, one_mul]

end Coord

section Bernoulli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For Bernoulli sums the concentration function decreases when terms are
added: `L(∑_{i ∈ S ∪ T} b_i x_i, t) ≤ L(∑_{i ∈ S} b_i x_i, t)` for disjoint `S`, `T`. -/
theorem levy_bern_sum_union {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ι → ℝ) (t : ℝ)
    (T : Finset ι) : ∀ S : Finset ι, Disjoint S T →
      levy (bernVec p ι) (fun v => ∑ i ∈ S ∪ T, bit (v i) * x i) t ≤
        levy (bernVec p ι) (fun v => ∑ i ∈ S, bit (v i) * x i) t := by
  induction T using Finset.induction_on with
  | empty => intro S _; rw [union_empty]
  | insert k T hk ih =>
    intro S hS
    rw [disjoint_insert_right] at hS
    have hkST : k ∉ S ∪ T := by
      rw [mem_union]; exact fun h => h.elim hS.1 hk
    have hfun : (fun v : ι → Bool => ∑ i ∈ S ∪ insert k T, bit (v i) * x i) =
        fun v => (∑ i ∈ S ∪ T, bit (v i) * x i) + bit (v k) * x k := by
      funext v
      rw [union_insert, sum_insert hkST, add_comm]
    rw [hfun]
    refine le_trans ?_ (ih S hS.2)
    refine levy_piW_add_coord (μ := fun _ : ι => bern p) k (isLaw_bern h0 h1)
      (fun v => ∑ i ∈ S ∪ T, bit (v i) * x i) ?_ (fun b => bit b * x k) t
    intro v a
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := fun h => hkST (by rw [← h]; exact hi)
    rw [Function.update_of_ne hik]

theorem levy_bern_sum_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ι → ℝ) (t : ℝ)
    {S S' : Finset ι} (h : S ⊆ S') :
    levy (bernVec p ι) (fun v => ∑ i ∈ S', bit (v i) * x i) t ≤
      levy (bernVec p ι) (fun v => ∑ i ∈ S, bit (v i) * x i) t := by
  have h' := levy_bern_sum_union h0 h1 x t (S' \ S) S disjoint_sdiff
  rwa [union_sdiff_of_subset h] at h'

/-- `L(∑_i b_i x_i, t) ≤ L(∑_{i ∈ S} b_i x_i, t)` for every set `S` of indices
(TeX 1551-1552). -/
theorem bernLevy_le_levy_sum_subset {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ι → ℝ) (t : ℝ)
    (S : Finset ι) :
    bernLevy p x t ≤ levy (bernVec p ι) (fun v => ∑ i ∈ S, bit (v i) * x i) t :=
  levy_bern_sum_mono h0 h1 x t (subset_univ S)

/-- `L(∑ b_i x_i, t) ≥ (1 - p)^n` for `t ≥ 0`: the all-zero outcome is an atom. -/
theorem one_sub_pow_le_bernLevy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) : (1 - p) ^ Fintype.card ι ≤ bernLevy p x t := by
  rw [← bernVec_false p ι]
  exact weight_le_levy (isLaw_bernVec h0 h1 ι).nonneg (bsum x) ht _

theorem bernLevy_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ι → ℝ) (t : ℝ) :
    bernLevy p x t ≤ 1 :=
  (isLaw_bernVec h0 h1 ι).levy_le_one _ _

theorem bernLevy_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ι → ℝ) (t : ℝ) :
    0 ≤ bernLevy p x t :=
  levy_nonneg (isLaw_bernVec h0 h1 ι).nonneg _ _

theorem bernLevy_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ι → ℝ) {s t : ℝ} (h : s ≤ t) :
    bernLevy p x s ≤ bernLevy p x t :=
  levy_mono (isLaw_bernVec h0 h1 ι).nonneg _ h

end Bernoulli

end

end Tikhomirov
