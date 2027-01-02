module

public import FiniteMath.Corank.GraphLaw
public import FiniteMath.FiniteLaw.JSSMasks
public import FiniteMath.FiniteLaw.JSSResample
public import FiniteMath.FiniteLaw.JSSRows
public import FiniteMath.FiniteLaw.JSSWeighted

@[expose] public section

/-!
# Small coranks: graphs over subgroups

The opening of the section "Small coranks: graphs over subgroups". Letters act on an abelian group by natural
coefficients `c s`. A row is a string of independent letters of law `w`, and a graph assigns a group element to every
column. For one graph the rows of a matrix are independent, so the matrix annihilates the graph with probability
`rowProb ^ m`. Restriction to a smaller parameter group can only increase `rowProb`.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset JSS
open scoped BigOperators Classical DyadicDual

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {c : ι → ℕ}

section Rows

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n m : ℕ}

/-- The sum of the group elements `v i`, each multiplied by the `i`th letter of the string. -/
def wordSum (c : ι → ℕ) (v : Fin n → G) (x : Fin n → ι) : G := ∑ i, c (x i) • v i

/-- The probability that a random row annihilates the graph `v`. The paper writes `ψ(v)`. -/
def rowProb (w : ι → ℝ) (c : ι → ℕ) (v : Fin n → G) : ℝ :=
  hitMass (rowProduct w) fun x : Fin n → ι => wordSum c v x = 0

/-- Every row of the matrix annihilates the graph. -/
def Annihilates (c : ι → ℕ) (v : Fin n → G) (X : Matrix (Fin m) (Fin n) ι) : Prop :=
  ∀ i, wordSum c v (X i) = 0

omit [Fintype ι] in
lemma wordSum_map (f : G →+ H) (v : Fin n → G) (x : Fin n → ι) :
    f (wordSum c v x) = wordSum c (fun i => f (v i)) x := by
  simp only [wordSum, map_sum, map_nsmul]

omit [Fintype ι] in
lemma Annihilates.map {v : Fin n → G} {X : Matrix (Fin m) (Fin n) ι} (h : Annihilates c v X) (f : G →+ H) :
    Annihilates c (fun i => f (v i)) X := fun i => by
  rw [← wordSum_map, h i, map_zero]

lemma rowProb_nonneg (hw : ∀ s, 0 < w s) (v : Fin n → G) : 0 ≤ rowProb w c v :=
  hitMass_nonneg (rowProduct_nonneg hw) _

lemma rowProb_le_one (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (v : Fin n → G) : rowProb w c v ≤ 1 := by
  refine (hitMass_mono (rowProduct_nonneg hw) (p' := fun _ => True) fun _ _ => trivial).trans ?_
  simp [hitMass, flag, rowProduct_sum hs]

/-- A homomorphism of target groups can only make annihilation more likely. -/
lemma rowProb_map (hw : ∀ s, 0 < w s) (f : G →+ H) (v : Fin n → G) :
    rowProb w c v ≤ rowProb w c (fun i => f (v i)) := by
  apply hitMass_mono (rowProduct_nonneg hw)
  intro x hx
  rw [← wordSum_map, hx, map_zero]

lemma mass_eq_hitMass (E : Matrix (Fin m) (Fin n) ι → Prop) :
    JSS.Sparse.mass w E = hitMass (rowProduct (rowProduct w)) E := by
  unfold JSS.Sparse.mass hitMass
  refine sum_congr rfl fun X _ => ?_
  change _ = JSS.Sparse.weight w X * flag (E X)
  by_cases h : E X <;> simp [flag, h]

/-- For a fixed graph the rows are independent. -/
theorem mass_annihilates (v : Fin n → G) :
    JSS.Sparse.mass w (Annihilates (m := m) c v) = rowProb w c v ^ m := by
  rw [mass_eq_hitMass]
  refine (hitMass_rowProduct (rowProduct w) fun (_ : Fin m) x => wordSum c v x = 0).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  rfl

end Rows

section Blocks

variable {G : Type*} [AddCommGroup G] {n k a m : ℕ}

omit [Fintype ι] in
lemma wordSum_blocks (E : GraphLaw.Order n k a m) (p : Fin k → G) (v : Smooth.Blocks G a m)
    (x : Fin n → ι) :
    wordSum c (GraphLaw.assemble E p v) x =
      wordSum c v.1 (fun i => x (E.symm (.inr (.inl i)))) +
      wordSum c v.2.1 (fun i => x (E.symm (.inr (.inr (.inl i))))) +
      wordSum c v.2.2 (fun i => x (E.symm (.inr (.inr (.inr i))))) +
      wordSum c p (fun i => x (E.symm (.inl i))) := by
  unfold wordSum
  rw [← E.symm.sum_comp]
  simp only [Fintype.sum_sum_type, GraphLaw.assemble, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  rw [add_comm]
  simp only [add_assoc]

/-- A string on all positions is four strings, one for each block and one for the pivots. -/
def splitRow (E : GraphLaw.Order n k a m) :
    (Fin n → ι) ≃ (((Fin a → ι) × (Fin m → ι)) × (Fin m → ι)) × (Fin k → ι) where
  toFun x := (((fun i => x (E.symm (.inr (.inl i))), fun i => x (E.symm (.inr (.inr (.inl i))))),
    fun i => x (E.symm (.inr (.inr (.inr i))))), fun i => x (E.symm (.inl i)))
  invFun y i := Sum.elim y.2 (Sum.elim y.1.1.1 (Sum.elim y.1.1.2 y.1.2)) (E i)
  left_inv x := by
    funext i
    obtain ⟨j, rfl⟩ := E.symm.surjective i
    rcases j with j | j | j | j <;> simp
  right_inv y := by simp

omit [Fintype ι] in
lemma weight_blocks (E : GraphLaw.Order n k a m) (x : Fin n → ι) :
    rowProduct w x = rowProduct w (splitRow E x).1.1.1 * rowProduct w (splitRow E x).1.1.2 *
      rowProduct w (splitRow E x).1.2 * rowProduct w (splitRow E x).2 := by
  unfold rowProduct splitRow
  rw [← E.symm.prod_comp]
  simp only [Fintype.prod_sum_type, Equiv.coe_fn_mk]
  ring

variable [Fintype G]

/-- The density of the sum over the three blocks, with the pivots left out. -/
def blockDensity (w : ι → ℝ) (c : ι → ℕ) (v : Smooth.Blocks G a m) : G → ℝ :=
  Weighted.smear (rowProduct w) (wordSum c v.2.2)
    (Weighted.smear (rowProduct w) (wordSum c v.2.1) (Weighted.density (rowProduct w) (wordSum c v.1)))

/-- The pivot part of a random row only shifts the target. -/
theorem rowProb_blocks (E : GraphLaw.Order n k a m) (p : Fin k → G) (v : Smooth.Blocks G a m) :
    Fintype.card G * rowProb w c (GraphLaw.assemble E p v) =
      Weighted.smear (rowProduct w) (wordSum c p) (blockDensity w c v) 0 := by
  rw [blockDensity, Weighted.smear_density, Weighted.smear_density, Weighted.smear_density,
    Weighted.density, rowProb]
  apply congrArg ((Fintype.card G : ℝ) * ·)
  unfold hitMass
  apply Fintype.sum_equiv (splitRow E)
  intro x
  change rowProduct w x * flag (wordSum c (GraphLaw.assemble E p v) x = 0) = _
  rw [weight_blocks E x, wordSum_blocks E p v x]
  rfl

lemma rowProb_blocks_le (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (E : GraphLaw.Order n k a m)
    (p : Fin k → G) (v : Smooth.Blocks G a m) {U : ℝ} (h : ∀ z, blockDensity w c v z ≤ U) :
    Fintype.card G * rowProb w c (GraphLaw.assemble E p v) ≤ U := by
  rw [rowProb_blocks]
  exact Weighted.smear_le (rowProduct_nonneg hw) (rowProduct_sum hs) _ h 0

end Blocks

section Graphs

variable {N n k a m : ℕ} [NeZero N]

/-- The parameter group of all kernel vectors, the paper's `U`. -/
abbrev Host (N k : ℕ) := Fin k → ZMod N

/-- The free coordinates of a graph over `P`, in three blocks. The pivot coordinates are prescribed. -/
abbrev Graph (P : AddSubgroup (Host N k)) (a m : ℕ) := Smooth.Blocks (DyadicDual.Dual P N) a m

variable (E : GraphLaw.Order n k a m) (P : AddSubgroup (Host N k))

/-- The coordinate maps of the parameter group, restricted to `P`. -/
def pivot (i : Fin k) : DyadicDual.Dual P N :=
  (Pi.evalAddMonoidHom (fun _ : Fin k => ZMod N) i).comp P.subtype

/-- All coordinates of a graph. -/
def output (v : Graph P a m) : Fin n → DyadicDual.Dual P N := GraphLaw.assemble E (pivot P) v

/-- The three blocks of the graph of a parameterization `V`. -/
def restricted (V : Host N k →+ (Fin n → ZMod N)) : Graph P a m :=
  (fun i => GraphLaw.coordinates V P (E.symm (.inr (.inl i))),
   fun i => GraphLaw.coordinates V P (E.symm (.inr (.inr (.inl i)))),
   fun i => GraphLaw.coordinates V P (E.symm (.inr (.inr (.inr i)))))

omit [NeZero N] in
theorem output_restricted {V : Host N k →+ (Fin n → ZMod N)} (hV : ∀ z i, V z (E.symm (.inl i)) = z i) :
    output E P (restricted E P V) = GraphLaw.coordinates V P := by
  funext i
  obtain ⟨j, rfl⟩ := E.symm.surjective i
  apply AddMonoidHom.ext
  intro z
  rcases j with j | j | j | j
  · simp [output, GraphLaw.assemble, pivot, hV]
  all_goals simp [output, GraphLaw.assemble, restricted]

omit [NeZero N] [Fintype ι] in
/-- A matrix that kills all vectors `V z` annihilates the graph of `V` over every subgroup. -/
theorem annihilates_restricted {V : Host N k →+ (Fin n → ZMod N)}
    (hV : ∀ z i, V z (E.symm (.inl i)) = z i) {r : ℕ} {X : Matrix (Fin r) (Fin n) ι}
    (h : ∀ z i, ∑ j, (c (X i j) : ZMod N) * V z j = 0) :
    Annihilates c (output E P (restricted E P V)) X := by
  rw [output_restricted E P hV]
  intro i
  apply AddMonoidHom.ext
  intro z
  change AddMonoidHom.eval z (wordSum c (GraphLaw.coordinates V P) (X i)) = 0
  rw [wordSum_map]
  simpa only [wordSum, AddMonoidHom.eval_apply_apply, GraphLaw.coordinates_apply, nsmul_eq_mul]
    using h z.val i

variable {P} {Q : AddSubgroup (Host N k)}

/-- Restriction of a graph to a smaller parameter group. -/
def restrict (h : P ≤ Q) (v : Graph Q a m) : Graph P a m :=
  (fun i => DyadicDual.restrict h (v.1 i), fun i => DyadicDual.restrict h (v.2.1 i),
   fun i => DyadicDual.restrict h (v.2.2 i))

omit [NeZero N] in
theorem output_restrict (h : P ≤ Q) (v : Graph Q a m) :
    output E P (restrict h v) = fun i => DyadicDual.restrict h (output E Q v i) := by
  funext i
  obtain ⟨j, rfl⟩ := E.symm.surjective i
  simp only [output, GraphLaw.assemble, Equiv.apply_symm_apply]
  rcases j with j | j | j | j <;> rfl

omit [NeZero N] in
theorem rowProb_restrict (hw : ∀ s, 0 < w s) (h : P ≤ Q) (v : Graph Q a m) :
    rowProb w c (output E Q v) ≤ rowProb w c (output E P (restrict h v)) := by
  rw [output_restrict]
  exact rowProb_map hw (DyadicDual.restrict h) _

end Graphs

section Quiet

variable {N n k a m : ℕ} [NeZero N]

/-- The modulus of the character sum of one letter at the frequency `z`, the paper's `|φ_J(z)|`. -/
def phase (w : ι → ℝ) (c : ι → ℕ) (z : ZMod N) : ℝ :=
  ‖∑ s, (w s : ℂ) * ZMod.stdAddChar ((c s : ZMod N) * z)‖

lemma phase_nonneg (z : ZMod N) : 0 ≤ phase w c z := norm_nonneg _

lemma phase_le_one (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (z : ZMod N) : phase w c z ≤ 1 := by
  refine (norm_sum_le _ _).trans_eq ?_
  rw [← hs]
  refine sum_congr rfl fun s _ => ?_
  rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw s)]

/-- Every nonzero parameter passes the test on the middle block. -/
def Quiet {P : AddSubgroup (Host N k)} (w : ι → ℝ) (c : ι → ℕ) (ρ : ℝ) (v : Graph P a m) : Prop :=
  ∀ z : P, z ≠ 0 → ∏ i, phase w c (v.2.1 i z) ≤ ρ

theorem Quiet.restrict {P Q : AddSubgroup (Host N k)} (h : P ≤ Q) {v : Graph Q a m} {ρ : ℝ}
    (hq : Quiet w c ρ v) : Quiet w c ρ (restrict h v) :=
  fun z hz => hq (AddSubgroup.inclusion h z) (DyadicDual.inclusion_ne_zero h hz)

/-- Quietness bounds the Fourier coefficients of the middle sum at all characters but the trivial one. -/
theorem Quiet.spectrum {P : AddSubgroup (Host N k)} {v : Graph P a m} {ρ : ℝ} (hq : Quiet w c ρ v)
    (χ : AddChar (DyadicDual.Dual P N) ℂ) (hχ : χ ≠ 0) :
    ‖∑ x : Fin m → ι, (rowProduct w x : ℂ) * χ (wordSum c v.2.1 x)‖ ≤ ρ := by
  obtain ⟨z, hz, he⟩ := DyadicDual.exists_eval (DyadicDual.subgroup_killed P) χ hχ
  refine le_trans (le_of_eq ?_) (hq z hz)
  have h := Fintype.prod_sum (κ := fun _ : Fin m => ι)
    (fun i s => (w s : ℂ) * ZMod.stdAddChar ((c s : ZMod N) * v.2.1 i z))
  have hx (x : Fin m → ι) : (wordSum c v.2.1 x) z = ∑ i, (c (x i) : ZMod N) * v.2.1 i z := by
    change AddMonoidHom.eval z (wordSum c v.2.1 x) = _
    simp only [wordSum, map_sum, map_nsmul, AddMonoidHom.eval_apply_apply, nsmul_eq_mul]
  simp only [phase, ← norm_prod, h, prod_mul_distrib, rowProduct, Complex.ofReal_prod, he, hx,
    Smooth.char_sum]

end Quiet

section Counting

variable {N n k a m : ℕ} [NeZero N] (E : GraphLaw.Order n k a m) (P : AddSubgroup (Host N k))

lemma dual_card : Fintype.card (DyadicDual.Dual P N) = Nat.card P :=
  Nat.card_eq_fintype_card.symm.trans (DyadicDual.card (DyadicDual.subgroup_killed P))

/-- There are `|P|^(n-k)` graphs over `P`. -/
theorem graph_card : Fintype.card (Graph P a m) = Nat.card P ^ (a + 2 * m) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, dual_card,
    Fintype.card_fin, Fintype.card_fin, two_mul, pow_add, pow_add]

/-- The event that the matrix annihilates some graph of a family with small row probabilities. The number
`|P|^(n-k)` of graphs cancels `|P|^n` up to `|P|^k`. -/
theorem family_bound (hw : ∀ s, 0 < w s) (good : Graph P a m → Prop) {η B : ℝ}
    (hη : pr good ≤ η) (hB : 0 ≤ B) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => ∃ v : Graph P a m,
      good v ∧ Nat.card P * rowProb w c (output E P v) ≤ B ∧ Annihilates c (output E P v) X) ≤
        η * B ^ n / (Nat.card P : ℝ) ^ k := by
  have hg : (0 : ℝ) < Nat.card P := Nat.cast_pos.mpr Nat.card_pos
  have hη0 : 0 ≤ η := (Smooth.pr_nonneg _).trans hη
  rw [mass_eq_hitMass]
  refine (hitMass_choice_le (rowProduct_nonneg (rowProduct_pos hw)) good
    (fun v X => Nat.card P * rowProb w c (output E P v) ≤ B ∧ Annihilates c (output E P v) X)
    hη (c := (B / Nat.card P) ^ n) (by positivity) ?_).trans_eq ?_
  · intro v _
    by_cases hp : Nat.card P * rowProb w c (output E P v) ≤ B
    · refine (hitMass_mono (rowProduct_nonneg (rowProduct_pos hw))
        (p' := Annihilates c (output E P v)) fun _ h => h.2).trans ?_
      rw [← mass_eq_hitMass, mass_annihilates]
      exact pow_le_pow_left₀ (rowProb_nonneg hw _) ((le_div_iff₀' hg).mpr hp) _
    · simp only [hitMass, hp, false_and, flag, ite_false, mul_zero, sum_const_zero]
      positivity
  · rw [graph_card, div_pow, Nat.cast_pow]
    conv_lhs => rw [show (Nat.card P : ℝ) ^ n = (Nat.card P : ℝ) ^ k * (Nat.card P : ℝ) ^ (a + 2 * m) by
      rw [← pow_add, ← GraphLaw.order_size E]]
    field_simp

end Counting

end FiniteMath.LawEvery.Small
