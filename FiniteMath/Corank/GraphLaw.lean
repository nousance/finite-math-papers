module

public import FiniteMath.Corank.Smooth
public import FiniteMath.Corank.Sparse
public import FiniteMath.Corank.Pontryagin

@[expose] public section

/-!
# The probability of annihilating a dyadic graph

A choice of the nonpivot homomorphisms determines the graph. We identify the
uniform row law, including the pivot bits, with the convolution in `Smooth`.
For a fixed graph the rows are independent. Restricting the parameter group
can only increase the probability that a row annihilates the graph.
-/

noncomputable section
namespace GraphLaw
open Finset Matrix
open scoped BigOperators Classical DyadicDual

variable {J n k a m : ℕ}

/-- The pivot, initial, middle and final positions in order. -/
abbrev Order (n k a m : ℕ) := Fin n ≃ Fin k ⊕ Fin a ⊕ Fin m ⊕ Fin m

abbrev Ambient (J k : ℕ) := Fin k → ZMod (2 ^ J)

abbrev Graph (P : AddSubgroup (Ambient J k)) (a m : ℕ) :=
  Smooth.Blocks (DyadicDual.Dual P (2 ^ J)) a m

section Probability

variable {G : Type*} [AddCommGroup G]

def legal (h : Fin n → G) (x : Fin n → Bool) : Prop :=
  ∑ i, (if x i then h i else 0) = 0

def π (h : Fin n → G) : ℝ := Smooth.pr (legal h)

def annihilates (h : Fin n → G) (A : SignRank.Square n) : Prop :=
  ∀ j, legal h (A j)

lemma π_nonneg (h : Fin n → G) : 0 ≤ π h := Smooth.pr_nonneg _

lemma π_le_one (h : Fin n → G) : π h ≤ 1 := Smooth.pr_le_one _

/-- Both probability conventions agree, including on empty index types. -/
lemma pr_eq_proportion {X : Type*} [Fintype X] (p : X → Prop) :
    Smooth.pr p = (SignRank.proportion p : ℝ) := by
  simp only [Smooth.pr, Fintype.expect_eq_sum_div_card, Smooth.flag, sum_boole,
    SignRank.proportion, Rat.cast_div, Rat.cast_natCast, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma prob_eq_pr (p : SignRank.Square n → Prop) : Sparse.prob p = Smooth.pr p :=
  (pr_eq_proportion p).symm

/-- Conditioning on a fixed graph leaves the rows independent. -/
theorem matrix_probability (h : Fin n → G) :
    Sparse.prob (annihilates h) = π h ^ n := by
  rw [prob_eq_pr, π, Smooth.pr, Smooth.pr, expect_pow, Fintype.piFinset_univ]
  apply expect_congr rfl
  intro A _
  by_cases ha : ∀ i, legal h (A i) <;> simp [annihilates, Smooth.flag, prod_boole, ha]

/-- A homomorphism of target groups preserves legal rows. -/
theorem legal_map {H : Type*} [AddCommGroup H] (f : G →+ H) {h : Fin n → G}
    {x : Fin n → Bool} (hx : legal h x) : legal (fun i => f (h i)) x := by
  unfold legal at *
  simpa only [map_sum, apply_ite f, map_zero] using congrArg f hx

end Probability

section Coordinates

variable {N : ℕ} {D : Type*} [AddCommGroup D]

/-- Legality in the dual group means annihilating every parameter. -/
theorem legal_iff (h : Fin n → DyadicDual.Dual D N) (x : Fin n → Bool) :
    legal h x ↔ ∀ z : D, ∑ i, (if x i then h i z else 0) = 0 := by
  constructor
  · intro hx z
    exact legal_map (AddMonoidHom.eval z) hx
  · intro hx
    apply AddMonoidHom.ext
    intro z
    change AddMonoidHom.eval z (∑ i, if x i then h i else 0) = 0
    rw [map_sum]
    simp only [apply_ite (AddMonoidHom.eval z), map_zero]
    exact hx z

/-- Bits in the residue ring, where a field structure is unnecessary. -/
def bitsMod (N : ℕ) (A : SignRank.Square n) : Matrix (Fin n) (Fin n) (ZMod N) :=
  Matrix.of fun i j => if A i j then 1 else 0

theorem annihilates_iff (h : Fin n → DyadicDual.Dual D N) (A : SignRank.Square n) :
    annihilates h A ↔ ∀ z : D, bitsMod N A *ᵥ (fun i => h i z) = 0 := by
  simp only [annihilates, legal_iff, funext_iff, mulVec, dotProduct, bitsMod, of_apply,
    ite_mul, one_mul, zero_mul, Pi.zero_apply]
  exact forall_comm

/-- Restrict an arbitrary parameterization to a subgroup, coordinate by coordinate. -/
def coordinates (V : D →+ (Fin n → ZMod N)) (P : AddSubgroup D) (i : Fin n) :
    DyadicDual.Dual P N :=
  (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod N) i).comp (V.comp P.subtype)

@[simp] lemma coordinates_apply (V : D →+ (Fin n → ZMod N)) (P : AddSubgroup D)
    (i : Fin n) (z : P) : coordinates V P i z = V z.val i := rfl

lemma legal_coordinates (V : D →+ (Fin n → ZMod N)) (P : AddSubgroup D) (x : Fin n → Bool) :
    legal (coordinates V P) x ↔ ∀ z ∈ P, ∑ i, (if x i then V z i else 0) = 0 := by
  rw [legal_iff]
  exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z.val z.property⟩

theorem annihilates_coordinates (V : D →+ (Fin n → ZMod N)) (P : AddSubgroup D)
    (A : SignRank.Square n) :
    annihilates (coordinates V P) A ↔ ∀ z ∈ P, bitsMod N A *ᵥ V z = 0 := by
  rw [annihilates_iff]
  exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z.val z.property⟩

/-- The monotonicity used at the first crossing of the concentration threshold. -/
theorem π_antitone (V : D →+ (Fin n → ZMod N)) :
    Antitone (fun P : AddSubgroup D => π (coordinates V P)) := by
  intro P Q hpq
  apply Smooth.pr_mono
  intro x hx
  rw [legal_coordinates] at hx ⊢
  exact fun z hz => hx z (hpq hz)

theorem π_bot (V : D →+ (Fin n → ZMod N)) :
    π (coordinates V ⊥) = 1 := by
  have h (x : Fin n → Bool) : legal (coordinates V ⊥) x := by
    rw [legal_coordinates]
    simp
  simp only [π, Smooth.pr, Smooth.flag, h, ite_true, Fintype.expect_const]

end Coordinates

section Blocks

variable {G : Type*} [AddCommGroup G]

/-- Place the prescribed pivot homomorphisms and the three random lists in
the positions specified by E. -/
def assemble (E : Order n k a m) (p : Fin k → G) (v : Smooth.Blocks G a m) (i : Fin n) : G :=
  Sum.elim p (Sum.elim v.1 (Sum.elim v.2.1 v.2.2)) (E i)

/-- The nonpivot masks are associated as in `Smooth.fullDensity`; the
last factor is the independent mask for the pivots. -/
abbrev Masks (k a m : ℕ) :=
  ((Smooth.Cube (Fin a) × Smooth.Cube (Fin m)) × Smooth.Cube (Fin m)) × Smooth.Cube (Fin k)

def rowEquiv (E : Order n k a m) : (Fin n → Bool) ≃ Masks k a m :=
  (E.arrowCongr Sparse.bit).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _)))).trans <|
    (Equiv.prodComm _ _).trans <|
      Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _)

lemma bit_smul (b : Bool) (g : G) : (Sparse.bit b).val • g = if b then g else 0 := by
  cases b <;> simp [Sparse.bit, ZMod.val_one]

lemma row_sum (E : Order n k a m) (p : Fin k → G) (v : Smooth.Blocks G a m)
    (x : Fin n → Bool) :
    (∑ i, if x i then assemble E p v i else 0) =
      Smooth.binarySum v.1 (rowEquiv E x).1.1.1 +
      Smooth.binarySum v.2.1 (rowEquiv E x).1.1.2 +
      Smooth.binarySum v.2.2 (rowEquiv E x).1.2 +
      Smooth.binarySum p (rowEquiv E x).2 := by
  rw [← E.symm.sum_comp]
  change _ =
    Smooth.binarySum v.1 (fun i => Sparse.bit (x (E.symm (.inr (.inl i))))) +
    Smooth.binarySum v.2.1 (fun i => Sparse.bit (x (E.symm (.inr (.inr (.inl i)))))) +
    Smooth.binarySum v.2.2 (fun i => Sparse.bit (x (E.symm (.inr (.inr (.inr i)))))) +
    Smooth.binarySum p (fun i => Sparse.bit (x (E.symm (.inl i))))
  simp only [Fintype.sum_sum_type, assemble, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
    Smooth.binarySum, bit_smul]
  rw [add_comm]
  simp only [add_assoc]

/-- The exact relative density of a zero sum, with all pivot bits included. -/
theorem density_identity [Fintype G] (E : Order n k a m) (p : Fin k → G)
    (v : Smooth.Blocks G a m) :
    Fintype.card G * π (assemble E p v) =
      Smooth.smear (Smooth.fullDensity v) (Smooth.binarySum p) 0 := by
  rw [Smooth.fullDensity, Smooth.smear_density, Smooth.density, π]
  apply congrArg ((Fintype.card G : ℝ) * ·)
  apply Fintype.expect_equiv (rowEquiv E)
  intro x
  unfold legal
  rw [row_sum]

end Blocks

section Graphs

variable (E : Order n k a m) (P : AddSubgroup (Ambient J k))

def pivot (i : Fin k) : DyadicDual.Dual P (2 ^ J) :=
  (Pi.evalAddMonoidHom (fun _ : Fin k => ZMod (2 ^ J)) i).comp P.subtype

def output (v : Graph P a m) : Fin n → DyadicDual.Dual P (2 ^ J) :=
  assemble E (pivot P) v

@[simp] lemma output_pivot (v : Graph P a m) (i : Fin k) (z : P) :
    output E P v (E.symm (.inl i)) z = z.val i := by
  rw [output, assemble, Equiv.apply_symm_apply]
  rfl

@[simp] lemma output_initial (v : Graph P a m) (i : Fin a) :
    output E P v (E.symm (.inr (.inl i))) = v.1 i := by
  rw [output, assemble, Equiv.apply_symm_apply]
  rfl

@[simp] lemma output_middle (v : Graph P a m) (i : Fin m) :
    output E P v (E.symm (.inr (.inr (.inl i)))) = v.2.1 i := by
  rw [output, assemble, Equiv.apply_symm_apply]
  rfl

@[simp] lemma output_final (v : Graph P a m) (i : Fin m) :
    output E P v (E.symm (.inr (.inr (.inr i)))) = v.2.2 i := by
  rw [output, assemble, Equiv.apply_symm_apply]
  rfl

end Graphs

section Restriction

variable (E : Order n k a m) (V : Ambient J k →+ (Fin n → ZMod (2 ^ J)))
    (P : AddSubgroup (Ambient J k))

/-- Read off the three lists of homomorphisms on the projected subgroup. -/
def restricted : Graph P a m :=
  (fun i => coordinates V P (E.symm (.inr (.inl i))),
   fun i => coordinates V P (E.symm (.inr (.inr (.inl i)))),
   fun i => coordinates V P (E.symm (.inr (.inr (.inr i)))))

/-- For a graph in pivot form, the three lists determine every coordinate. -/
theorem output_restricted (hI : ∀ z i, V z (E.symm (.inl i)) = z i) :
    output E P (restricted E V P) = coordinates V P := by
  funext i
  obtain ⟨j, rfl⟩ := E.symm.surjective i
  rcases j with j | j | j | j
  · apply AddMonoidHom.ext
    intro z
    rw [output_pivot, coordinates_apply, hI]
  · rw [output_initial]
    rfl
  · rw [output_middle]
    rfl
  · rw [output_final]
    rfl

theorem annihilates_restricted (hI : ∀ z i, V z (E.symm (.inl i)) = z i)
    (A : SignRank.Square n) :
    annihilates (output E P (restricted E V P)) A ↔ ∀ z ∈ P, bitsMod (2 ^ J) A *ᵥ V z = 0 := by
  rw [output_restricted E V P hI, annihilates_coordinates]

theorem restricted_antitone (hI : ∀ z i, V z (E.symm (.inl i)) = z i) :
    Antitone (fun Q => π (output E Q (restricted E V Q))) := by
  simp only [output_restricted E V _ hI]
  exact π_antitone V

end Restriction

section Nested

variable {P Q : AddSubgroup (Ambient J k)}

/-- Restriction of a graph that is already represented by three blocks. -/
def restrict (hpq : P ≤ Q) (v : Graph Q a m) : Graph P a m :=
  (fun i => DyadicDual.restrict hpq (v.1 i),
   fun i => DyadicDual.restrict hpq (v.2.1 i),
   fun i => DyadicDual.restrict hpq (v.2.2 i))

theorem output_restrict (E : Order n k a m) (hpq : P ≤ Q) (v : Graph Q a m) :
    output E P (restrict hpq v) = fun i => DyadicDual.restrict hpq (output E Q v i) := by
  funext i
  obtain ⟨j, rfl⟩ := E.symm.surjective i
  simp only [output, assemble, Equiv.apply_symm_apply]
  rcases j with j | j | j | j <;> rfl

theorem π_restrict (E : Order n k a m) (hpq : P ≤ Q) (v : Graph Q a m) :
    π (output E Q v) ≤ π (output E P (restrict hpq v)) := by
  rw [output_restrict]
  exact Smooth.pr_mono fun _ => legal_map (DyadicDual.restrict hpq)

/-- Every nonzero point of the projected subgroup passes the middle-block test. -/
def quiet (v : Graph P a m) (ρ : ℝ) : Prop :=
  ∀ z : P, z ≠ 0 → ∏ i, ‖(1 + ZMod.stdAddChar (v.2.1 i z)) / 2‖ ≤ ρ

theorem quiet_restrict (hpq : P ≤ Q) {v : Graph Q a m} {ρ : ℝ} (h : quiet v ρ) :
    quiet (restrict hpq v) ρ :=
  fun z hz => h (AddSubgroup.inclusion hpq z) (DyadicDual.inclusion_ne_zero hpq hz)

end Nested

section Tail
variable (E : Order n k a m) (P : AddSubgroup (Ambient J k))

/-- The number of graph parameters equals the cardinality of the dual. -/
lemma dual_card : Fintype.card (DyadicDual.Dual P (2 ^ J)) = Nat.card P :=
  (Nat.card_eq_fintype_card.symm).trans (DyadicDual.card (DyadicDual.subgroup_killed P))

theorem graph_card : Nat.card (Graph P a m) = Nat.card P ^ (a + 2 * m) := by
  unfold Graph Smooth.Blocks
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, DyadicDual.card (DyadicDual.subgroup_killed P),
    two_mul, pow_add, pow_add]

/-- Excess normalized row probability and the spectral test imply the precise
joint event controlled by the three-block estimate. -/
theorem binary_excess {δ ρ : ℝ} {v : Graph P a m}
    (hq : quiet v ρ) (hπ : 1 + δ < Nat.card P * π (output E P v)) :
    Smooth.binaryExcess δ ρ v := by
  refine Smooth.excess_of_extra (Smooth.binarySum (pivot P)) 0 ?_ ?_
  · intro ψ hψ
    obtain ⟨z, hz, he⟩ := DyadicDual.exists_eval (DyadicDual.subgroup_killed P) ψ hψ
    simp only [he]
    exact hq z hz
  · rw [← density_identity E (pivot P), dual_card]
    exact hπ

/-- The fraction of graphs satisfying the spectral test and exceeding
the row threshold. The classification is over the actual projected subgroup. -/
theorem concentration_tail {N s c r d : ℕ} {ε : ℝ}
    (hN : 1 ≤ N) (hg : Nat.card P ≤ 2 ^ N) (hε : 1 / (2 : ℝ) ^ d ≤ ε)
    (hX : 2 ^ (s + 1) * Nat.card P ≤ 2 ^ a)
    (hZ : s + 1 + c + d ≤ m) (hc : 22 * N + s ≤ c * s) (hr : (c + d) * 3 ≤ r * 2) :
    Smooth.pr (fun v : Graph P a m =>
      quiet v (1 / 2 ^ r) ∧ 1 + 2 * ε < Nat.card P * π (output E P v)) ≤
        1 / 2 ^ (20 * N) := by
  refine le_trans ?_ (Smooth.binary_exp_tail (G := DyadicDual.Dual P (2 ^ J))
    (a := a) (m := m) DyadicDual.killed hN (by rw [dual_card]; exact hg) hε
    (by rw [dual_card]; exact hX) hZ hc hr)
  exact Smooth.pr_mono fun _ h => binary_excess E P h.1 h.2

end Tail

/-- The dimensions follow directly from the ordering equivalence. -/
lemma order_size (E : Order n k a m) : n = k + (a + 2 * m) := by
  simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using Fintype.card_congr E

section Counting
variable (E : Order n k a m) (P : AddSubgroup (Ambient J k))

/-- The small-corank cutoff from the binary sum estimate, including the
pivot list and translated from characters to points of P. -/
theorem concentration_small_corank {q d : ℕ} {ε : ℝ}
    (hε : 1 / (2 : ℝ) ^ d ≤ ε) (hk : 1 ≤ k)
    (hq : n ≤ q * m) (hg : 2 ^ (4 * m) * Nat.card P ≤ 2 ^ n)
    (hsmall : (66 * q + 1) * k + d + 1 ≤ m / 2) :
    Smooth.pr (fun v : Graph P a m =>
      quiet v (1 / 2 ^ (2 * (66 * q + 1 + d) * k)) ∧
      1 + 2 * ε < Nat.card P * π (output E P v)) ≤ 1 / 2 ^ (20 * (n * k)) := by
  have ha : n - k - 2 * m = a := by have := order_size E; omega
  have hb := Smooth.binary_small_corank (G := DyadicDual.Dual P (2 ^ J))
    DyadicDual.killed hε hk hq (by rw [dual_card]; exact hg) hsmall
  rw [ha] at hb
  exact (Smooth.pr_mono fun _ h => binary_excess E P h.1 h.2).trans hb

lemma eligible_count (eligible : Graph P a m → Prop) :
    (Fintype.card {v // eligible v} : ℝ) =
      (Nat.card P : ℝ) ^ (a + 2 * m) * Smooth.pr eligible := by
  have hcard : Fintype.card (Graph P a m) = Nat.card P ^ (a + 2 * m) :=
    Nat.card_eq_fintype_card.symm.trans (graph_card P)
  rw [← Nat.cast_pow, ← hcard, Smooth.pr, Fintype.card_mul_expect]
  simp only [Smooth.flag, sum_boole, Fintype.card_subtype]

/-- Fixed projected subgroup. Restrict to any eligible family, insert
the upper row threshold in the matrix event and sum over the family.
The factor g^(n−k) for the number of graphs cancels g^n up to g^(-k). -/
theorem fixed_union (eligible : Graph P a m → Prop) {η B : ℝ}
    (hη : Smooth.pr eligible ≤ η) (hB : 0 ≤ B) :
    Sparse.prob (fun A => ∃ v : Graph P a m,
      eligible v ∧ Nat.card P * π (output E P v) ≤ B ∧ annihilates (output E P v) A) ≤
        η * B ^ n / (Nat.card P : ℝ) ^ k := by
  let g := (Nat.card P : ℝ)
  have hg : 0 < g := Nat.cast_pos.mpr Nat.card_pos
  let event := fun (A : SignRank.Square n) (v : {v // eligible v}) =>
    g * π (output E P v.val) ≤ B ∧ annihilates (output E P v.val) A
  have hprob (v : {v // eligible v}) : Smooth.pr (fun A => event A v) ≤ (B / g) ^ n := by
    by_cases hp : g * π (output E P v.val) ≤ B
    · refine le_trans (Smooth.pr_mono (q := annihilates (output E P v.val)) fun _ h => h.2) ?_
      rw [← prob_eq_pr, matrix_probability]
      exact pow_le_pow_left₀ (π_nonneg _) ((le_div_iff₀' hg).mpr hp) _
    · simp only [Smooth.pr, event, hp, false_and, Smooth.flag, ite_false, expect_const_zero]
      exact pow_nonneg (div_nonneg hB hg.le) _
  rw [prob_eq_pr]
  refine le_trans ?_ ((Smooth.pr_union event hprob).trans ?_)
  · apply Smooth.pr_mono
    rintro A ⟨v, hv, hp, ha⟩
    exact ⟨⟨v, hv⟩, hp, ha⟩
  rw [eligible_count]
  calc
    _ ≤ g ^ (a + 2 * m) * η * (B / g) ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη (pow_nonneg hg.le _))
        (pow_nonneg (div_nonneg hB hg.le) _)
    _ = η * B ^ n / g ^ k := by
      rw [div_pow, show g ^ n = g ^ k * g ^ (a + 2 * m) by rw [order_size E, pow_add]]
      field_simp

end Counting

end GraphLaw
