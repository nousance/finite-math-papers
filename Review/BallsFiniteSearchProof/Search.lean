module

public import Review.BallsFiniteSearchProof.Split
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Prod.Lex
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! # A search whose size depends only on the degree -/

noncomputable section
namespace BallsFin
open Finset BallsMove
open BallsStab (Full)
open scoped Classical

variable {d : ℕ}

/-- The largest number of nonzero moves. -/
def top (n d : ℕ) : ℕ := (univ.filter fun X : Board (Fin n) => Regular X d).sup fun X => #(changes X d)

lemma top_ge {n : ℕ} {X : Board (Fin n)} (hX : Regular X d) : #(changes X d) ≤ top n d :=
  le_sup (f := fun X : Board (Fin n) => #(changes X d)) (mem_filter.mpr ⟨mem_univ _, hX⟩)

lemma top_mem {n : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    ∃ X : Board (Fin n), Regular X d ∧ #(changes X d) = top n d := by
  obtain ⟨X₀, h₀⟩ := cyclic n hd hn
  obtain ⟨X, hX, h⟩ := exists_mem_eq_sup (univ.filter fun X : Board (Fin n) => Regular X d)
    ⟨X₀, mem_filter.mpr ⟨mem_univ _, h₀⟩⟩ (fun X => #(changes X d))
  exact ⟨X, (mem_filter.mp hX).2, h.symm⟩

lemma Hn_cast (d : ℕ) : (Hn d : ℝ) = BallsStab.H d := by
  unfold Hn BallsStab.H
  rw [Nat.cast_sub (Nat.choose_pos (by omega))]; simp

/-- A maximizer has fewer than 100 d rows outside full blocks. -/
lemma few_rows (hd : 0 < d) {h r : ℕ} (hr : r < d) (hh : 1 ≤ h) {X : Board (Fin (h * d + r))}
    (hX : Regular X d) (hm : #(changes X d) = top (h * d + r) d) :
    #{i | ¬ Full X d i} < 100 * d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hr' : (r : ℝ) + 1 ≤ d := by exact_mod_cast hr
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hH := BallsStab.H_pos hd
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · -- d divides the order
    obtain ⟨W, w1, -, w3⟩ := build 0 (fun i _ => i.elim0) ⟨fun i => i.elim0, fun i => i.elim0⟩ (d := d) h
    have ge := top_ge w1
    rw [w3, ← hm] at ge
    have ge' : h.choose 2 * Hn d ^ 2 ≤ #(changes X d) := le_trans (by unfold val; omega) ge
    have g := (Nat.cast_le (α := ℝ)).mpr ge'
    push_cast at g
    rw [Nat.cast_choose_two, Hn_cast] at g
    have key := BallsStab.stable X d hd hX 0 le_rfl (by
      refine le_trans (le_of_eq ?_) g
      rw [Fintype.card_fin]; push_cast; field_simp; ring)
    simp only [mul_zero, zero_mul] at key
    have : #{i | ¬ Full X d i} = 0 := by exact_mod_cast le_antisymm key (Nat.cast_nonneg _)
    omega
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  obtain ⟨Y, hY⟩ := cyclic (d + r) hd (by omega)
  obtain ⟨W, w1, -, w3⟩ := build (d + r) Y hY (h - 1)
  have hn : (h - 1) * d + (d + r) = h * d + r := by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have ge := top_ge w1
  rw [w3, hn, ← hm] at ge
  have ge' : (h - 1).choose 2 * Hn d ^ 2 ≤ #(changes X d) := le_trans (by unfold val; omega) ge
  have g := (Nat.cast_le (α := ℝ)).mpr ge'
  push_cast at g
  rw [Nat.cast_choose_two, Hn_cast, Nat.cast_sub hh, Nat.cast_one] at g
  set x : ℝ := (h : ℝ) - 1 with hx
  have x0 : 0 ≤ x := by linarith
  have en : ((h * d + r : ℕ) : ℝ) = x * d + d + r := by push_cast; rw [hx]; ring
  have xd : 0 ≤ x * d := by positivity
  have hq : 0 < (x * d + d + r) * (x * d + r) := by positivity
  have hle : x * (x - 1) * d ^ 2 ≤ (x * d + d + r) * (x * d + r) := by nlinarith
  have key := BallsStab.stable X d hd hX
    (1 - x * (x - 1) * d ^ 2 / ((x * d + d + r) * (x * d + r)))
    (by rw [sub_nonneg, div_le_one hq]; exact hle) (by
      refine le_trans (le_of_eq ?_) g
      rw [Fintype.card_fin, en]
      have : (x * d + d + r - d : ℝ) = x * d + r := by ring
      rw [this]
      have e1 : (x * d + d + r : ℝ) ≠ 0 := by positivity
      have e2 : (x * d + r : ℝ) ≠ 0 := by positivity
      field_simp
      ring)
  rw [Fintype.card_fin, en] at key
  have e : 25 * (1 - x * (x - 1) * d ^ 2 / ((x * d + d + r) * (x * d + r))) * (x * d + d + r) =
      25 * ((x * d + d + r) * (x * d + r) - x * (x - 1) * d ^ 2) / (x * d + r) := by
    have e1 : (x * d + d + r : ℝ) ≠ 0 := by positivity
    have e2 : (x * d + r : ℝ) ≠ 0 := by positivity
    field_simp
  rw [e] at key
  have : 25 * ((x * d + d + r) * (x * d + r) - x * (x - 1) * d ^ 2) / (x * d + r) < 100 * d := by
    rw [div_lt_iff₀ (by positivity)]
    have t1 : 0 ≤ x * d * (d - r) := mul_nonneg xd (by linarith)
    have t2 : 0 < (r : ℝ) * (3 * d - r) := mul_pos (by linarith) (by linarith)
    nlinarith
  exact_mod_cast key.trans_lt this

/-- The candidates: a remainder square without a full block and t full blocks. -/
def Cand (d n c : ℕ) : Prop := ∃ (t m : ℕ) (Y : Board (Fin m)), n = t * d + m ∧ m < 100 * d ∧
  Regular Y d ∧ (∀ i, ¬ Full Y d i) ∧ c = val d t Y

theorem search (hd : 0 < d) {h r : ℕ} (hr : r < d) (hh : 1 ≤ h) :
    IsGreatest {c | Cand d (h * d + r) c} (top (h * d + r) d) := by
  constructor
  · obtain ⟨X, hX, hm⟩ := top_mem (n := h * d + r) hd (by nlinarith)
    obtain ⟨t, m, Y, h1, h2, h3, h4, -, h6⟩ := decompose hd _ _ (Fintype.card_fin _) X hX
    refine ⟨t, m, Y, h3, ?_, h1, h2, hm ▸ h6⟩
    rw [h4]; exact few_rows hd hr hh hX hm
  · rintro c ⟨t, m, Y, h1, -, h3, -, rfl⟩
    obtain ⟨W, w1, -, w3⟩ := build m Y h3 t
    rw [h1, ← w3]
    exact top_ge w1

/-- Among finitely many lines one is highest from some point on. -/
lemma highest (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) :
    ∃ p ∈ S, ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ q ∈ S, q.1 * h + q.2 ≤ p.1 * h + p.2 := by
  obtain ⟨p, hp, hmax⟩ := exists_max_image S (fun q => toLex q) hS
  have : ∀ q, ∃ N : ℕ, q ∈ S → ∀ h : ℕ, N ≤ h → q.1 * (h : ℝ) + q.2 ≤ p.1 * h + p.2 := by
    intro q
    by_cases hq : q ∈ S
    · have hle := hmax q hq
      rw [Prod.Lex.toLex_le_toLex] at hle
      rcases hle with hlt | ⟨he, hle⟩
      · obtain ⟨N, hN⟩ := exists_nat_ge ((q.2 - p.2) / (p.1 - q.1))
        refine ⟨N, fun _ h hh => ?_⟩
        have h1 : (q.2 - p.2) / (p.1 - q.1) ≤ h := hN.trans (by exact_mod_cast hh)
        rw [div_le_iff₀ (by linarith)] at h1
        linarith
      · exact ⟨0, fun _ h _ => by rw [he]; linarith⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose N hN using this
  exact ⟨p, hp, S.sup N, fun h hh q hq => hN q hq h ((le_sup hq).trans hh)⟩

/-- The coefficients of a candidate with remainder order s d + r. -/
def coef (d r : ℕ) (x : (s : Fin 100) × Board (Fin (s * d + r))) : ℝ × ℝ :=
  ((F x.2 d : ℝ) - (2 * (x.1 : ℕ) + 1) / 2 * (Hn d : ℝ) ^ 2,
    (x.1 : ℕ) * ((x.1 : ℕ) + 1) / 2 * (Hn d : ℝ) ^ 2 - (x.1 : ℕ) * F x.2 d + #(changes x.2 d))

lemma coef_val {r h : ℕ} (x : (s : Fin 100) × Board (Fin (s * d + r))) (hs : (x.1 : ℕ) ≤ h) :
    (val d (h - x.1) x.2 : ℝ) =
      (Hn d : ℝ) ^ 2 / 2 * h ^ 2 + ((coef d r x).1 * h + (coef d r x).2) := by
  unfold val coef
  push_cast
  rw [Nat.cast_choose_two, Nat.cast_sub hs]
  ring

theorem polynomial (hd : 0 < d) {r : ℕ} (hr : r < d) : ∃ (b c : ℝ) (h₀ : ℕ), ∀ h : ℕ, h₀ ≤ h →
    (top (h * d + r) d : ℝ) = (Hn d : ℝ) ^ 2 / 2 * h ^ 2 + b * h + c := by
  set S := (univ.filter fun x : (s : Fin 100) × Board (Fin (s * d + r)) =>
    Regular x.2 d ∧ ∀ i, ¬ Full x.2 d i) with hS
  have mem {h : ℕ} (hh : 100 ≤ h) (x) (hx : x ∈ S) : val d (h - x.1) x.2 ≤ top (h * d + r) d := by
    have hx' := (mem_filter.mp hx).2
    refine (search hd hr (by omega)).2 ⟨h - x.1, _, x.2, ?_, ?_, hx'.1, hx'.2, rfl⟩
    · have := x.1.2
      rw [Nat.sub_mul, ← add_assoc, Nat.sub_add_cancel (Nat.mul_le_mul_right d (by omega))]
    · have : (x.1 : ℕ) * d ≤ 99 * d := Nat.mul_le_mul_right d (by have := x.1.2; omega)
      omega
  have att {h : ℕ} (hh : 100 ≤ h) : ∃ x ∈ S, top (h * d + r) d = val d (h - x.1) x.2 := by
    obtain ⟨t, m, Y, h1, h2, h3, h4, h5⟩ := (search hd hr (show 1 ≤ h by omega)).1
    have ht : t ≤ h := by
      by_contra hc
      have : (h + 1) * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
      rw [add_mul, one_mul] at this; omega
    have hm : m = (h - t) * d + r := by
      rw [Nat.sub_mul]; have := Nat.mul_le_mul_right d ht; omega
    have hs : h - t < 100 := by
      by_contra hc
      have : 100 * d ≤ (h - t) * d := Nat.mul_le_mul_right d (by omega)
      omega
    subst hm
    exact ⟨⟨⟨h - t, hs⟩, Y⟩, mem_filter.mpr ⟨mem_univ _, h3, h4⟩, by
      rw [h5]; congr 1; simp only; omega⟩
  obtain ⟨x₀, hx₀, -⟩ := att le_rfl
  obtain ⟨p, hp, h₀, hbest⟩ := highest (S.image (coef d r)) ⟨_, mem_image_of_mem _ hx₀⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
  refine ⟨(coef d r y).1, (coef d r y).2, max h₀ 100, fun h hh => ?_⟩
  have h1 : h₀ ≤ h := (le_max_left _ _).trans hh
  have h2 : 100 ≤ h := (le_max_right _ _).trans hh
  obtain ⟨x, hx, e⟩ := att h2
  have lo := (Nat.cast_le (α := ℝ)).mpr (mem h2 y hy)
  have up := hbest h h1 _ (mem_image_of_mem _ hx)
  have e' := congrArg (Nat.cast (R := ℝ)) e
  rw [coef_val x (by have := x.1.2; omega)] at e'
  rw [coef_val y (by have := y.1.2; omega)] at lo
  linarith

end BallsFin
