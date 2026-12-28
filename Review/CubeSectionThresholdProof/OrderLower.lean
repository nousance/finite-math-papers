module

public import Review.CubeSectionThresholdProof.OrderBound
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The order type of the graph densities is at least `ω^D` for every `D`

A star has the density `1/2 + 2^(-A)`, and a disjoint union of graphs has the product of their densities.
An ordinal below `ω^D` gives `D` coefficients, and these give a disjoint union of `D` stars. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionOrderType.Rank

open Finset Ordinal
open scoped Classical

/-! ## Graphs -/

/-- The number of independent sets of a graph on any finite type. -/
def independent {V : Type*} (G : SimpleGraph V) : Set (Finset V) :=
  {S | G.IsIndepSet (S : Set V)}

lemma mem_independent {V : Type*} {G : SimpleGraph V} {S : Finset V} :
    S ∈ independent G ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
  rw [independent, Set.mem_ofPred_eq, SimpleGraph.isIndepSet_iff]
  constructor
  · intro h x hx y hy hxy
    exact h hx hy hxy.ne hxy
  · exact fun h x hx y hy _ => h x hx y hy

/-- The density of a graph on any finite type is in `𝒢`. -/
lemma density_graph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ((independent G).ncard : ℝ) / 2^Fintype.card V ∈ graphDensities := by
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, _, ⟨G.comap e.symm, rfl⟩, ?_⟩
  congr 2
  rw [← Set.ncard_image_of_injective _ e.finsetCongr.injective]
  congr 1
  ext S
  change _ ↔ S ∈ independent (G.comap e.symm)
  rw [mem_independent]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rw [mem_independent] at hT
    intro x hx y hy h
    simp only [Equiv.finsetCongr_apply, mem_map_equiv] at hx hy
    exact hT _ hx _ hy h
  · intro h
    refine ⟨e.finsetCongr.symm S, mem_independent.mpr fun x hx y hy hxy => ?_,
      e.finsetCongr.apply_symm_apply S⟩
    simp only [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, mem_map_equiv, Equiv.symm_symm] at hx hy
    exact h _ hx _ hy (by simpa using hxy)

lemma one_mem : (1:ℝ) ∈ graphDensities := by
  have h : independent (⊥ : SimpleGraph Empty) = Set.univ := by
    ext S; simp [mem_independent, Finset.eq_empty_of_isEmpty S]
  have := density_graph (⊥ : SimpleGraph Empty)
  rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_finset] at this
  simpa using this

/-- The density of a disjoint union is the product of the densities. -/
lemma mul_mem {x y : ℝ} (hx : x ∈ graphDensities) (hy : y ∈ graphDensities) :
    x * y ∈ graphDensities := by
  obtain ⟨k, _, ⟨G, rfl⟩, rfl⟩ := hx
  obtain ⟨l, _, ⟨H, rfl⟩, rfl⟩ := hy
  have h : independent (G ⊕g H) =
      Finset.sumEquiv.symm '' (independent G ×ˢ independent H) := by
    ext S
    constructor
    · intro hS
      rw [mem_independent] at hS
      refine ⟨Finset.sumEquiv S, ⟨mem_independent.mpr fun x hx y hy h => ?_,
        mem_independent.mpr fun x hx y hy h => ?_⟩, Finset.sumEquiv.symm_apply_apply S⟩
      · exact hS _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy) (by simpa using h)
      · exact hS _ (mem_toRight.mp hx) _ (mem_toRight.mp hy) (by simpa using h)
    · rintro ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩
      replace hA := mem_independent.mp hA
      replace hB := mem_independent.mp hB
      refine mem_independent.mpr ?_
      rintro (x|x) hx (y|y) hy h
      · exact hA x (by simpa using hx) y (by simpa using hy) (by simpa using h)
      · simp at h
      · simp at h
      · exact hB x (by simpa using hx) y (by simpa using hy) (by simpa using h)
  have := density_graph (G ⊕g H)
  rw [h, Set.ncard_image_of_injective _ Finset.sumEquiv.symm.injective, Set.ncard_prod,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, pow_add, ← div_mul_div_comm] at this
  exact this

/-- A star with `n` edges has `2^n + 1` independent sets. -/
lemma star_mem (n : ℕ) : 1/2 + (1/2 : ℝ)^(n+1) ∈ graphDensities := by
  have h : independent (SimpleGraph.starGraph (none : Option (Fin n))) =
      insert {none} (Set.range (Finset.map Function.Embedding.some)) := by
    ext S
    rw [mem_independent, Set.mem_insert_iff]
    constructor
    · intro hS
      by_cases h0 : none ∈ S
      · left
        refine eq_singleton_iff_unique_mem.mpr ⟨h0, fun x hx => ?_⟩
        by_contra hne
        exact hS _ hx _ h0 (by simpa using hne)
      · right
        refine ⟨Finset.eraseNone S, ?_⟩
        rw [Finset.map_some_eraseNone, erase_eq_of_notMem h0]
    · rintro (rfl | ⟨T, rfl⟩) x hx y hy h
      · rw [mem_singleton] at hx hy
        exact h.ne (hx.trans hy.symm)
      · obtain ⟨x, -, rfl⟩ := mem_map.mp hx
        obtain ⟨y, -, rfl⟩ := mem_map.mp hy
        simp at h
  have := density_graph (SimpleGraph.starGraph (none : Option (Fin n)))
  rw [h, Set.ncard_insert_of_notMem, Set.ncard_range_of_injective (Finset.map_injective _),
    Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_option, Fintype.card_fin] at this
  · convert this using 1
    push_cast
    rw [pow_succ, pow_succ, div_pow, one_pow]
    field_simp
  · rintro ⟨T, hT⟩
    have := mem_singleton_self (none : Option (Fin n))
    rw [← hT] at this
    simp at this

/-! ## The map from the ordinals below `ω^D` -/

/-- Strictly antitone maps from `ω^D` into `𝒢`, after multiplication by `2^D`. The number `s` bounds
the exponents from below, and so the distance of the values from one. -/
theorem tuples (D : ℕ) : ∃ g : ℕ → Ordinal.{0} → ℝ, ∀ s,
    (∀ u < ω ^ (D : Ordinal.{0}), 1 ≤ g s u ∧ g s u ≤ 1 + (1/2)^s ∧ g s u / 2^D ∈ graphDensities) ∧
    StrictAntiOn (g s) (Set.Iio (ω ^ (D : Ordinal.{0}))) := by
  induction D with
  | zero =>
    refine ⟨fun _ _ => 1, fun s => ⟨fun u _ => ⟨le_rfl, ?_, ?_⟩, fun u hu v hv huv => ?_⟩⟩
    · have : (0:ℝ) < (1/2)^s := by positivity
      linarith
    · simpa using one_mem
    · rw [Nat.cast_zero, opow_zero] at hv
      exact absurd (huv.trans_le (Order.lt_one_iff.mp hv).le) not_lt_zero
  | succ D ih =>
    obtain ⟨g, hg⟩ := ih
    have h0 : ω ^ (D : Ordinal.{0}) ≠ 0 := opow_ne_zero _ omega0_ne_zero
    have hq : ∀ u : Ordinal.{0}, ∃ n : ℕ, u < ω ^ ((D+1 : ℕ) : Ordinal.{0}) →
        u / ω ^ (D : Ordinal.{0}) = n := by
      intro u
      by_cases hu : u < ω ^ ((D+1 : ℕ) : Ordinal.{0})
      · rw [Nat.cast_add, Nat.cast_one, opow_add_one, lt_mul_iff_div_lt h0] at hu
        obtain ⟨n, hn⟩ := lt_omega0.mp hu
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h => absurd h hu⟩
    choose q hq using hq
    have hr : ∀ u, u % ω ^ (D : Ordinal.{0}) < ω ^ (D : Ordinal.{0}) := fun u => mod_lt u h0
    refine ⟨fun s u => (1 + 2*(1/2)^(s+3+q u)) * g (s+3+q u) (u % ω ^ (D : Ordinal.{0})), fun s => ?_⟩
    have small : ∀ n, (1/2 : ℝ)^(s+3+n) ≤ (1/2)^s / 8 := by
      intro n
      have : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hs : (0:ℝ) < (1/2)^s := by positivity
      rw [pow_add, pow_add]
      nlinarith
    have hs1 : (1/2 : ℝ)^s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpos : ∀ n : ℕ, (0:ℝ) < (1/2)^n := fun n => by positivity
    refine ⟨fun u hu => ?_, fun u hu v hv huv => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := (hg (s+3+q u)).1 _ (hr u)
      have hp := hpos (s+3+q u)
      have hl := small (q u)
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      convert mul_mem (star_mem (s+2+q u)) h3 using 1
      rw [show s+2+q u+1 = s+3+q u by omega, pow_succ (2:ℝ) D]
      field_simp
    · have hle : (q u : Ordinal.{0}) ≤ q v := by
        rw [← hq u hu, ← hq v hv]
        exact div_le_left huv.le _
      replace hle : q u ≤ q v := by exact_mod_cast hle
      change (1 + 2*(1/2)^(s+3+q v)) * g (s+3+q v) (v % ω ^ (D : Ordinal.{0})) <
        (1 + 2*(1/2)^(s+3+q u)) * g (s+3+q u) (u % ω ^ (D : Ordinal.{0}))
      rcases hle.eq_or_lt with he | hlt
      · rw [← he]
        have hlt : u % ω ^ (D : Ordinal.{0}) < v % ω ^ (D : Ordinal.{0}) := by
          rw [← div_add_mod u (ω ^ (D : Ordinal.{0})), ← div_add_mod v (ω ^ (D : Ordinal.{0})),
            hq u hu, hq v hv, he] at huv
          exact (add_lt_add_iff_left _).mp huv
        exact mul_lt_mul_of_pos_left ((hg _).2 (hr u) (hr v) hlt) (by positivity)
      · obtain ⟨h1, -, -⟩ := (hg (s+3+q u)).1 _ (hr u)
        obtain ⟨h1', h2, -⟩ := (hg (s+3+q v)).1 _ (hr v)
        have hp := hpos (s+3+q u)
        have hp' := hpos (s+3+q v)
        have hl := small (q u)
        have hh : (1/2 : ℝ)^(s+3+q v) ≤ (1/2)^(s+3+q u) / 2 := by
          calc (1/2 : ℝ)^(s+3+q v) ≤ (1/2)^(s+3+q u+1) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = _ := by rw [pow_succ]; ring
        calc (1 + 2*(1/2)^(s+3+q v)) * g (s+3+q v) (v % ω ^ (D : Ordinal.{0}))
            ≤ (1 + (1/2)^(s+3+q u)) * (1 + (1/2)^(s+3+q u) / 2) := by
              apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
          _ < 1 + 2*(1/2)^(s+3+q u) := by nlinarith
          _ ≤ _ := by nlinarith

/-- The graph densities are positive. -/
lemma graph_pos {x : ℝ} (h : x ∈ graphDensities) : 0 < x := by
  obtain ⟨k, a, ⟨G, rfl⟩, rfl⟩ := h
  have : 0 < {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨∅, by simp⟩
  positivity

/-- The order type of `𝒢` is at least `ω^D` for every `D`. -/
theorem graph_lower (D : ℕ) : ∃ g : Ordinal.{0} → ℝ,
    StrictAntiOn g (Set.Iio (ω ^ (D : Ordinal.{0}))) ∧
      ∀ u < ω ^ (D : Ordinal.{0}), g u ∈ graphDensities := by
  obtain ⟨g, hg⟩ := tuples D
  refine ⟨fun u => g 0 u / 2^D, fun u hu v hv huv => ?_, fun u hu => ((hg 0).1 u hu).2.2⟩
  exact div_lt_div_of_pos_right ((hg 0).2 hu hv huv) (by positivity)

end FiniteMath.Verification.CubeSectionOrderType.Rank
