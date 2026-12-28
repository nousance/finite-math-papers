module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Proposition 11.9: systems of linear equations modulo three with values in `{0,1}`

A solvable system of linear equations over the field with three elements has the same solutions as `c`
of its equations with independent left sides. Some `c` columns of these are independent, so the other
`k - c` coordinates determine a solution, and there are at most `2^(k-c)` solutions in `{0,1}^k`. Their
number depends only on the right sides and on the number of times that each nonzero vector occurs as a
column. So `c` independent equations give at most `3^c (k+1)^(3^c-1)` numbers. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionExamples.Modular

open Finset
open scoped Classical

variable {k c n : ℕ}

/-- The value of a bit modulo three. -/
abbrev up (a : ZMod 2) : ZMod 3 := (a.val : ZMod 3)

theorem up_inj : ∀ a b : ZMod 2, up a = up b → a = b := by decide

/-- The number of solutions `x ∈ {0,1}^k` of the equations `∑ u, M i u * x u = β i` modulo three. -/
def sol (M : Matrix (Fin c) (Fin k) (ZMod 3)) (β : Fin c → ZMod 3) : ℕ :=
  #(univ.filter fun x : Fin k → ZMod 2 => ∀ i, ∑ u, M i u * up (x u) = β i)

/-! ## Independent equations -/

/-- A solvable system has the same solutions as some of its equations with independent left sides. -/
theorem independent_rows (A : Matrix (Fin n) (Fin k) (ZMod 3)) (b : Fin n → ZMod 3)
    (h : 0 < sol A b) : ∃ (c : ℕ) (M : Matrix (Fin c) (Fin k) (ZMod 3)) (β : Fin c → ZMod 3),
      LinearIndependent (ZMod 3) M.row ∧ sol M β = sol A b := by
  obtain ⟨x₀, hx₀⟩ := card_pos.1 h
  have hx₀' := (mem_filter.1 hx₀).2
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 3) A.row
  have : Fintype κ := Fintype.ofInjective a ha
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun i => A (a (e i)), fun i => b (a (e i)), hli.comp e e.injective, ?_⟩
  unfold sol
  congr 1
  refine filter_congr fun x _ => ⟨fun hx j => ?_, fun hx i => hx _⟩
  -- the functional `v ↦ v · (x - x₀)` vanishes on the chosen rows, hence on all rows
  let F : (Fin k → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    { toFun := fun v => ∑ u, v u * (up (x u) - up (x₀ u))
      map_add' := fun v w => by simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum, RingHom.id_apply] }
  have hF : ∀ i, F (A i) = ∑ u, A i u * up (x u) - b i := by
    intro i
    show ∑ u, A i u * (up (x u) - up (x₀ u)) = _
    rw [← hx₀' i, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by ring
  have hker : Submodule.span (ZMod 3) (Set.range (A.row ∘ a)) ≤ LinearMap.ker F := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    show F (A (a t)) = 0
    rw [hF, sub_eq_zero]
    have := hx (e.symm t)
    simpa using this
  rw [hspan] at hker
  have h0 : F (A j) = 0 := hker (Submodule.subset_span ⟨j, rfl⟩)
  rw [hF, sub_eq_zero] at h0
  exact h0

/-- `c` independent equations have at most `2^(k-c)` solutions in `{0,1}^k`, and `c ≤ k`. -/
theorem independent_bound {M : Matrix (Fin c) (Fin k) (ZMod 3)}
    (hM : LinearIndependent (ZMod 3) M.row) (β : Fin c → ZMod 3) : c ≤ k ∧ sol M β ≤ 2^(k-c) := by
  obtain ⟨κ, b, hb, hspan, hli⟩ := exists_linearIndependent' (ZMod 3) M.col
  have : Fintype κ := Fintype.ofInjective b hb
  have hκ : Fintype.card κ = c := by
    rw [← finrank_span_eq_card hli, hspan, Matrix.finrank_span_range_col, hM.rank_matrix,
      Fintype.card_fin]
  have hck : c ≤ k := by
    rw [← hκ]; simpa using Fintype.card_le_of_injective b hb
  refine ⟨hck, ?_⟩
  let T : Finset (Fin k) := (univ.image b)ᶜ
  have hT : #T = k - c := by
    rw [card_compl, card_image_of_injective _ hb, card_univ, hκ, Fintype.card_fin]
  have hcard : #(univ : Finset (T → ZMod 2)) = 2^(k-c) := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe, hT]
  rw [← hcard]
  refine card_le_card_of_injOn (fun x t => x t.1) (fun _ _ => mem_univ _) ?_
  intro x hx y hy hxy
  have hx' := (mem_filter.1 (mem_coe.1 hx)).2
  have hy' := (mem_filter.1 (mem_coe.1 hy)).2
  have hoff : ∀ u, u ∉ Set.range b → x u = y u := by
    intro u hu
    have hu' : u ∈ T := by
      rw [mem_compl, mem_image]
      rintro ⟨t, -, ht⟩
      exact hu ⟨t, ht⟩
    exact congrFun hxy ⟨u, hu'⟩
  have hzero : ∑ t, (up (x (b t)) - up (y (b t))) • (M.col ∘ b) t = 0 := by
    funext i
    rw [Finset.sum_apply, Pi.zero_apply]
    have h1 : ∑ u, M i u * (up (x u) - up (y u)) = 0 := by
      have : ∀ u, M i u * (up (x u) - up (y u)) = M i u * up (x u) - M i u * up (y u) :=
        fun u => by ring
      simp only [this]
      rw [sum_sub_distrib, hx' i, hy' i, sub_self]
    rw [← h1]
    refine Fintype.sum_of_injective b hb _ _ (fun u hu => ?_) fun t => ?_
    · rw [hoff u hu, sub_self, mul_zero]
    · show (up (x (b t)) - up (y (b t))) * M i (b t) = _
      rw [mul_comm]
  have hall := Fintype.linearIndependent_iff.1 hli _ hzero
  funext u
  by_cases hu : u ∈ Set.range b
  · obtain ⟨t, rfl⟩ := hu
    exact up_inj _ _ (sub_eq_zero.1 (hall t))
  · exact hoff u hu

/-! ## Multiplicities of the columns -/

/-- The number of columns of `M` equal to `v`. -/
def mult (M : Matrix (Fin c) (Fin k) (ZMod 3)) (v : Fin c → ZMod 3) : ℕ :=
  #(univ.filter fun u => M.col u = v)

theorem sum_mult (M : Matrix (Fin c) (Fin k) (ZMod 3)) : ∑ v, mult M v = k := by
  unfold mult
  rw [← card_eq_sum_card_fiberwise (f := M.col) (t := univ) fun _ _ => mem_coe.2 (mem_univ _),
    card_univ, Fintype.card_fin]

/-- Matrices with the same multiplicities of the nonzero columns have the same numbers of solutions. -/
theorem sol_eq_of_mult {M M' : Matrix (Fin c) (Fin k) (ZMod 3)}
    (h : ∀ v, v ≠ 0 → mult M v = mult M' v) (β : Fin c → ZMod 3) : sol M β = sol M' β := by
  have h0 : mult M 0 = mult M' 0 := by
    have h1 := sum_mult M
    have h2 := sum_mult M'
    rw [← add_sum_erase _ _ (mem_univ 0)] at h1 h2
    have h3 : ∑ v ∈ univ.erase 0, mult M v = ∑ v ∈ univ.erase 0, mult M' v :=
      sum_congr rfl fun v hv => h v (ne_of_mem_erase hv)
    omega
  have hall : ∀ v, mult M v = mult M' v := fun v => by
    by_cases hv : v = 0
    · rw [hv, h0]
    · exact h v hv
  have hfib : ∀ v, Nonempty ({u // M.col u = v} ≃ {u // M'.col u = v}) := fun v =>
    Fintype.card_eq.1 (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hall v)
  let σ : Fin k ≃ Fin k := Equiv.ofFiberEquiv fun v => (hfib v).some
  have hσ : ∀ u, M'.col (σ u) = M.col u := Equiv.ofFiberEquiv_map _
  have hent : ∀ i u, M' i (σ u) = M i u := fun i u => congrFun (hσ u) i
  unfold sol
  refine card_bij' (fun x _ => x ∘ σ.symm) (fun x _ => x ∘ σ) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    intro i
    rw [← hx i, ← Equiv.sum_comp σ]
    exact sum_congr rfl fun u _ => by
      rw [hent, Function.comp_apply, Equiv.symm_apply_apply]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    intro i
    rw [← hx i, ← Equiv.sum_comp σ fun u => M' i u * up (x u)]
    exact sum_congr rfl fun u _ => by rw [hent, Function.comp_apply]
  · intro x _; funext u; simp
  · intro x _; funext u; simp

/-- The numbers of solutions of `c` equations on `k` variables. -/
def values (c k : ℕ) : Set ℕ :=
  {q | ∃ (M : Matrix (Fin c) (Fin k) (ZMod 3)) (β : Fin c → ZMod 3), q = sol M β}

/-- `c` equations give at most `3^c (k+1)^(3^c-1)` numbers of solutions. -/
theorem values_card (c k : ℕ) :
    (values c k).Finite ∧ (values c k).ncard ≤ 3^c * (k+1)^(3^c - 1) := by
  let D := (Fin c → ZMod 3) × ({v : Fin c → ZMod 3 // v ≠ 0} → Fin (k+1))
  let g : D → ℕ := fun d =>
    if h : ∃ M : Matrix (Fin c) (Fin k) (ZMod 3), ∀ v, mult M v.1 = d.2 v then sol h.choose d.1 else 0
  have hsub : values c k ⊆ (univ.image g : Finset ℕ) := by
    rintro q ⟨M, β, rfl⟩
    have hle : ∀ v, mult M v < k + 1 := fun v => by
      have := card_le_univ (univ.filter fun u => M.col u = v)
      rw [Fintype.card_fin] at this
      exact Nat.lt_succ_of_le this
    let d : D := (β, fun v => ⟨mult M v.1, hle v.1⟩)
    have hd : ∃ M' : Matrix (Fin c) (Fin k) (ZMod 3), ∀ v, mult M' v.1 = d.2 v := ⟨M, fun _ => rfl⟩
    refine mem_coe.2 (mem_image.2 ⟨d, mem_univ _, ?_⟩)
    show (if h : ∃ M' : Matrix (Fin c) (Fin k) (ZMod 3), ∀ v, mult M' v.1 = d.2 v
      then sol h.choose d.1 else 0) = _
    rw [dite_eq_left hd]
    exact sol_eq_of_mult (fun v hv => hd.choose_spec ⟨v, hv⟩) β
  refine ⟨(finite_toSet _).subset hsub, ?_⟩
  have h1 := Set.ncard_le_ncard hsub (finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  refine h1.trans (card_image_le.trans (le_of_eq ?_))
  have hne : Fintype.card {v : Fin c → ZMod 3 // v ≠ 0} = 3^c - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hne, ZMod.card,
    Fintype.card_fin, Fintype.card_fin]

end FiniteMath.Verification.CubeSectionExamples.Modular
