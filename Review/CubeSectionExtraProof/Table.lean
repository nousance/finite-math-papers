module

public import Review.CubeSectionExtraProof.Families

@[expose] public section
/-!
# The rows of the table with real leading coefficients
-/
noncomputable section
namespace CubeSections.Compare
open Finset Filter
open scoped Classical

def BigO (e : ℕ) (f : ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ᶠ k in atTop, f k ≤ C * k^e

def Leading (c : ℝ) (e : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, |(f k : ℝ) - c * (k:ℝ)^(e+1)| ≤ C * (k:ℝ)^e

variable {α : ℝ} {f : ℕ → ℕ}

lemma square_le {k : ℕ} (hk : 1 ≤ k) : (k+1)^2 ≤ 4*k^2 := by nlinarith

lemma bounded {C k₀ : ℕ} (h : ∀ k ≥ k₀, f k ≤ C) : BigO 0 f :=
  ⟨C,(eventually_ge_atTop k₀).mono fun k hk => by simpa using h k hk⟩

lemma quadratic {C k₀ : ℕ} (h : ∀ k ≥ k₀, f k ≤ C*(k+1)^2) : BigO 2 f := by
  refine ⟨C*4,?_⟩
  filter_upwards [eventually_ge_atTop k₀,eventually_ge_atTop 1] with k hk h1
  rw [mul_assoc]
  exact (h k hk).trans (Nat.mul_le_mul_left _ (square_le h1))

lemma line {a C k₀ : ℕ} (h : ∀ k ≥ k₀, f k ≤ a*k+C) (h' : ∀ k ≥ k₀, a*k ≤ f k+C) :
    Leading a 0 f := by
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop k₀] with k hk
  have x : (f k : ℝ) ≤ a*k+C := by exact_mod_cast h k hk
  have y : (a:ℝ)*k ≤ f k+C := by exact_mod_cast h' k hk
  rw [zero_add,pow_one,pow_zero,mul_one,abs_le]
  constructor <;> linarith

lemma cube {a C k₀ : ℕ} (h : ∀ k ≥ k₀, 12*f k ≤ a*k^3+C*(k+1)^2)
    (h' : ∀ k ≥ k₀, a*k^3 ≤ 12*f k+C*(k+1)^2) : Leading (a/12) 2 f := by
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop k₀,eventually_ge_atTop 1] with k hk h1
  have x : (12:ℝ)*f k ≤ a*k^3+C*(k+1)^2 := by exact_mod_cast h k hk
  have y : (a:ℝ)*k^3 ≤ 12*f k+C*(k+1)^2 := by exact_mod_cast h' k hk
  have z : (C:ℝ)*(k+1)^2 ≤ C*(4*k^2) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast square_le h1) (Nat.cast_nonneg C)
  have w : (0:ℝ) ≤ C*k^2 := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma leading_congr {c c' : ℝ} {e : ℕ} (h : Leading c e f) (hc : c = c') : Leading c' e f := hc ▸ h

private lemma growth_zero (h : 1/2 < α) : ∃ C, ∀ k, (upperTail k α).ncard ≤ C := by
  obtain ⟨C,hC⟩ := fixed_upper (d := 0) (α := α) (by norm_num; linarith)
  exact ⟨C,fun k => by simpa using hC k⟩

theorem row_half (h : 1/2 < α) : BigO 0 (fun k => (linearTail k α).ncard) ∧
    BigO 0 (fun k => (graphTail k α).ncard) := by
  obtain ⟨C,hC⟩ := growth_zero h
  have a (k : ℕ) := (linear_le k α).trans (hC k)
  exact ⟨bounded (k₀ := 0) fun k _ => a k,bounded (k₀ := 0) fun k _ =>
    (Set.ncard_le_ncard (graph_subset k α) (linear_finite k α)).trans (a k)⟩

private lemma graph_le (k : ℕ) (α : ℝ) : (graphTail k α).ncard ≤ (linearTail k α).ncard :=
  Set.ncard_le_ncard (graph_subset k α) (linear_finite k α)

theorem row_one (lo : 3/8 < α) (hi : α ≤ 1/2) :
    Leading 1 0 (fun k => (linearTail k α).ncard) ∧ Leading 1 0 (fun k => (graphTail k α).ncard) ∧
    BigO 0 (fun k => (missing k α).ncard) := by
  obtain ⟨C,hC⟩ := linear_upper (by linarith : 5/16 < α)
  obtain ⟨D,hD⟩ := linear_missing (by linarith : 5/16 < α)
  rw [ite_eq_right (by linarith)] at hC
  have g (k : ℕ) (hk : k ≥ 3) := CliqueCounts.Triples.graph_linear (k := k) (by omega) hi
  refine ⟨leading_congr (line (a := 1) (C := C) (k₀ := 3) ?_ ?_) Nat.cast_one,
    leading_congr (line (a := 1) (C := C) (k₀ := 3) ?_ ?_) Nat.cast_one,bounded hD⟩ <;>
    intro k hk <;> have a := hC k hk <;> have b := g k hk <;> have c := graph_le k α <;>
    have d := linear_le k α <;> omega

theorem row_three (lo : 5/16 < α) (hi : α ≤ 3/8) :
    Leading 3 0 (fun k => (linearTail k α).ncard) ∧ Leading 3 0 (fun k => (graphTail k α).ncard) ∧
    BigO 0 (fun k => (missing k α).ncard) := by
  obtain ⟨C,hC⟩ := linear_upper lo
  obtain ⟨D,hD⟩ := linear_missing lo
  rw [ite_eq_left hi] at hC
  have g (k : ℕ) (hk : k ≥ 5) := CliqueCounts.Triples.graph_triple (k := k) hk hi
  refine ⟨leading_congr (line (a := 3) (C := C+8) (k₀ := 5) ?_ ?_) (by norm_num),
    leading_congr (line (a := 3) (C := C+8) (k₀ := 5) ?_ ?_) (by norm_num),bounded hD⟩ <;>
    intro k hk <;> have a := hC k (by omega) <;> have b := g k hk <;> have c := graph_le k α <;>
    have d := linear_le k α <;> omega

theorem row_free (lo : 3/16 < α) (hi : α ≤ 1/4) :
    Leading (1/12) 2 (fun k => (linearTail k α).ncard) ∧
    Leading (1/12) 2 (fun k => (graphTail k α).ncard) ∧
    BigO 2 (fun k => (missing k α).ncard) := by
  obtain ⟨C,hC⟩ := cubic_free_row lo hi
  refine ⟨leading_congr (cube (a := 1) (C := C) (k₀ := 4) ?_ ?_) (by norm_num),
    leading_congr (cube (a := 1) (C := C) (k₀ := 4) ?_ ?_) (by norm_num),
    quadratic (C := C) (k₀ := 4) ?_⟩ <;>
    intro k hk <;> obtain ⟨a,b,c⟩ := hC k hk <;> have d := graph_le k α <;>
    have e := linear_le k α <;> omega

theorem row_cubic (lo : 5/32 < α) (hi : α ≤ 3/16) :
    Leading (3/4) 2 (fun k => (linearTail k α).ncard) ∧
    Leading (5/12) 2 (fun k => (graphTail k α).ncard) ∧
    Leading (1/3) 2 (fun k => (missing k α).ncard) := by
  obtain ⟨C,hC⟩ := cubic_row lo hi
  refine ⟨leading_congr (cube (a := 9) (C := 2*C) (k₀ := 4) ?_ ?_) (by norm_num),
    leading_congr (cube (a := 5) (C := 2*C) (k₀ := 4) ?_ ?_) (by norm_num),
    leading_congr (cube (a := 4) (C := 2*C) (k₀ := 4) ?_ ?_) (by norm_num)⟩ <;>
    intro k hk <;> obtain ⟨a,b,c⟩ := hC k hk <;> have d := missing_add k α <;>
    have e := linear_le k α <;> rw [mul_assoc 2 C] <;> omega

end CubeSections.Compare
