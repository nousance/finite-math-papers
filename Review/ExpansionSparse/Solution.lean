module

public import Review.ExpansionCramer.Solution
public import Review.ExpansionDivisors.Solution
public import Review.ExpansionEntropy.Solution
public import Review.ExpansionExposure.Solution
public import Review.ExpansionTriangular.Solution
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FinCases

/-!
# Excluding modular annihilators of bounded support

A nonzero minor of the supporting rows bounds the order of a primitive
annihilator. A fixed number of slots then suffices to list all candidate
residue rows. At a coordinate of order greater than two, at most one of
the three symbols can pass a given column test. With a fixed order cutoff,
counting support sets also allows a fixed positive support fraction and
requires no rank assumption.
-/

@[expose] public section

noncomputable section
namespace FiniteMath.Review.ExpansionIndex.Sparse

open Matrix Finset
open scoped Classical

variable {m l q L : ℕ}

/-- Indices where the integer coefficient has nonzero residue. -/
def residueSupport (q : ℕ) (v : Fin m → ℤ) : Finset (Fin m) :=
  univ.filter fun i => ¬ (q : ℤ) ∣ v i

/-- Restricting a modular linear form to its support preserves its value. -/
theorem support_sum (q : ℕ) (v w : Fin m → ℤ) :
    (∑ i : ↥(residueSupport q v), (v i.val : ZMod q) * (w i.val : ZMod q)) =
      ((∑ i, v i * w i : ℤ) : ZMod q) := by
  rw [Int.cast_sum, Finset.sum_coe_sort (residueSupport q v)
    (fun i => (v i : ZMod q) * (w i : ZMod q))]
  simp only [Int.cast_mul]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  have hd : (q : ℤ) ∣ v i := by simpa [residueSupport] using hi
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd, zero_mul]

/-- Integer primitivity gives a combination of the residues equal to one. -/
theorem primitive_mod (q : ℕ) (v c : Fin m → ℤ)
    (h : (q : ℤ) ∣ (∑ i, v i * c i) - 1) :
    (∑ i, (v i : ZMod q) * (c i : ZMod q)) = 1 := by
  simpa only [Int.cast_sub, Int.cast_one, Int.cast_sum, Int.cast_mul, sub_eq_zero] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h

/-- At modulus greater than two at least one coefficient has order greater
than two. No individual coefficient is required to be a unit. -/
theorem exists_double_ne_zero (hq : 2 < q) (v : Fin m → ℤ)
    (hprim : ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1) :
    ∃ i, (2 : ZMod q) * (v i : ZMod q) ≠ 0 := by
  obtain ⟨c, hc⟩ := hprim
  have h2 : (2 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hq.not_ge (Nat.le_of_dvd (by decide) h)
  by_contra! h
  apply h2
  calc
    (2 : ZMod q) = 2 * ∑ i, (v i : ZMod q) * (c i : ZMod q) := by
      rw [primitive_mod q v c hc, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, h i, zero_mul]

/-- Full rational row rank supplies a nonzero minor on the supporting rows.
Primitivity forces the modulus to divide this same minor. -/
theorem support_minor (A : Matrix (Fin m) (Fin l) ℤ)
    (hrank : Function.Injective fun u : Fin m → ℚ => u ᵥ* A.map (Int.castRingHom ℚ))
    (q : ℕ) (v : Fin m → ℤ)
    (hprim : ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1)
    (hann : ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j) :
    ∃ I : ↥(residueSupport q v) → Fin l,
      let B := A.submatrix (fun i : ↥(residueSupport q v) => i.val) I
      B.det ≠ 0 ∧ (q : ℤ) ∣ B.det := by
  let s := residueSupport q v
  let C := A.submatrix (fun i : ↥s => i.val) id
  have hC : Function.Injective fun u : ↥s → ℚ => u ᵥ* C.map (Int.castRingHom ℚ) := by
    apply Matrix.vecMul_injective_iff.mpr
    exact (Matrix.vecMul_injective_iff.mp hrank).comp (fun i : ↥s => i.val) Subtype.val_injective
  obtain ⟨I, hI⟩ := Triangular.exists_nonzero_minor_of_row_injective C hC
  refine ⟨I, hI, ?_⟩
  let B := A.submatrix (fun i : ↥s => i.val) I
  apply Cramer.modulus_dvd_det_of_primitive q B (fun i => (v i.val : ZMod q))
  · funext j
    change (∑ i : ↥s, (v i.val : ZMod q) * (A i.val (I j) : ZMod q)) = 0
    exact (support_sum q v (fun i => A i (I j))).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hann (I j)))
  · obtain ⟨c, hc⟩ := hprim
    refine ⟨fun i => (c i.val : ZMod q), (support_sum q v c).trans ?_⟩
    simpa only [Int.cast_sub, Int.cast_one, sub_eq_zero] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hc

/-- A support of size at most L forces a modulus of size at most L!. -/
theorem modulus_le_factorial (A : Matrix (Fin m) (Fin l) ℤ) (hA : ∀ i j, |A i j| ≤ 1)
    (hrank : Function.Injective fun u : Fin m → ℚ => u ᵥ* A.map (Int.castRingHom ℚ))
    (q : ℕ) (v : Fin m → ℤ)
    (hprim : ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1)
    (hann : ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j)
    (hs : (residueSupport q v).card ≤ L) :
    q ≤ L.factorial := by
  obtain ⟨I, hn, hd⟩ := support_minor A hrank q v hprim hann
  let B := A.submatrix (fun i : ↥(residueSupport q v) => i.val) I
  have hb : ∀ i j, |B i j| ≤ ((1 : ℕ) : ℤ) := fun i j => by
    simpa [B] using hA i.val (I j)
  have hdet := Divisors.natAbs_det_le_factorial B hb
  rw [one_pow, mul_one, Fintype.card_coe] at hdet
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn))
    (Int.natCast_dvd.mp hd)).trans (hdet.trans (Nat.factorial_le hs))

/-- A modulus minus one, followed by L pairs of positions and residues.
Repeating a position pads a nonempty support of size less than L. -/
abbrev Label (m L : ℕ) :=
  Fin L.factorial × (Fin L → Fin m × Fin L.factorial)

/-- Decode the positive modulus. -/
def labelModulus (t : Label m L) : ℕ := t.1.val + 1

/-- Use one occurrence of each position and put zero elsewhere. Any ties in
the encoding of an actual row have identical coefficient values. -/
def labelRow (t : Label m L) (i : Fin m) : ℤ :=
  if h : ∃ k, (t.2 k).1 = i then (t.2 h.choose).2.val else 0

/-- The total number of labels is a polynomial in m for each fixed L. -/
theorem card_label (m L : ℕ) :
    Fintype.card (Label m L) = L.factorial * (m * L.factorial) ^ L := by
  simp only [Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

/-- Every sparse primitive row of the bounded orders has a label preserving
all coefficients modulo its order. -/
theorem exists_label (hq : 2 < q) (hbound : q ≤ L.factorial) (v : Fin m → ℤ)
    (hprim : ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1)
    (hs : (residueSupport q v).card ≤ L) :
    ∃ t : Label m L, labelModulus t = q ∧ ∀ i, (labelRow t i : ZMod q) = (v i : ZMod q) := by
  let s := residueSupport q v
  obtain ⟨i, hi⟩ := exists_double_ne_zero hq v hprim
  have hi' : i ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hd => hi ?_⟩
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd, mul_zero]
  have hs' : Fintype.card ↥s ≤ Fintype.card (Fin L) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hs
  obtain ⟨g, hg⟩ : ∃ g : Fin L → ↥s, Function.Surjective g :=
    Function.exists_surjective_iff.mpr
      ⟨⟨fun _ => ⟨i, hi'⟩⟩, Function.Embedding.nonempty_of_card_le hs'⟩
  let _ : NeZero q := ⟨by omega⟩
  let a (k : Fin L) : Fin m × Fin L.factorial :=
    ⟨(g k).val, ⟨(v (g k).val : ZMod q).val, lt_of_lt_of_le (ZMod.val_lt _) hbound⟩⟩
  let t : Label m L := ⟨⟨q - 1, by omega⟩, a⟩
  refine ⟨t, ?_, ?_⟩
  · change q - 1 + 1 = q
    omega
  intro j
  unfold labelRow
  split
  · rename_i h
    rw [Int.cast_natCast]
    exact (ZMod.natCast_zmod_val (v (t.2 h.choose).1 : ZMod q)).trans
      (congrArg (fun r => (v r : ZMod q)) h.choose_spec)
  · rename_i h
    have hj : j ∉ s := by
      intro hj
      obtain ⟨k, hk⟩ := hg ⟨j, hj⟩
      exact h ⟨k, congrArg Subtype.val hk⟩
    have hd : (q : ℤ) ∣ v j := by simpa [s, residueSupport] using hj
    rw [Int.cast_zero, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd]

/-- The symbols zero, one and minus one in that order. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

theorem abs_letter_le (a : Fin 3) : |letter a| ≤ 1 := by
  fin_cases a <;> simp [letter]

/-- The three masses may vanish individually. -/
theorem symbol_law {r p b : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hsum : r + p + b = 1) : Exposure.IsLaw ![r, p, b] := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hr, hp, hb]
  · simpa [Fin.sum_univ_succ, add_assoc] using hsum

/-- The product law on a column in the order zero, one, minus one. -/
def columnLaw (m : ℕ) (r p b : ℝ) (y : Fin m → Fin 3) : ℝ :=
  ∏ i, ![r, p, b] (y i)

/-- A normalized symbol law gives a normalized product law. -/
theorem iid_law {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (w : β → ℝ)
    (hw : Exposure.IsLaw w) : Exposure.IsLaw (Exposure.iid w α) := by
  refine ⟨fun y => prod_nonneg fun i _ => hw.1 (y i), ?_⟩
  unfold Exposure.iid
  rw [← Fintype.prod_sum (κ := fun _ : α => β) (fun _ => w)]
  simp [hw.2]

/-- The three possible values at a coefficient of order greater than two are distinct. -/
theorem letter_injective (z : ZMod q) (hz : 2 * z ≠ 0) :
    Function.Injective fun a => z * (letter a : ZMod q) := by
  have hn : z ≠ 0 := by
    intro h
    exact hz (by rw [h, mul_zero])
  have hs : z ≠ -z := by
    intro h
    exact hz (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h)
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [letter, hn, hn.symm, hs, hs.symm] at h ⊢

/-- With all other entries fixed, at most one symbol can pass a prescribed test. -/
theorem symbol_atom (w : Fin 3 → ℝ) {c : ℝ} (hc : 0 ≤ c) (hw : ∀ a, w a ≤ c)
    (z a : ZMod q) (hz : 2 * z ≠ 0) :
    Exposure.mass w (fun j => z * (letter j : ZMod q) + a = 0) ≤ c := by
  by_cases hex : ∃ j, z * (letter j : ZMod q) + a = 0
  · obtain ⟨j, hj⟩ := hex
    have he (i : Fin 3) : z * (letter i : ZMod q) + a = 0 ↔ i = j :=
      ⟨fun hi => letter_injective z hz (add_right_cancel (hi.trans hj.symm)),
        fun h => h.symm ▸ hj⟩
    simpa [Exposure.mass, he] using hw j
  · simp [Exposure.mass, not_exists.mp hex, hc]

/-- A column passes when the integer linear form vanishes modulo q. -/
def columnTest (q : ℕ) (v : Fin m → ℤ) (y : Fin m → Fin 3) : Prop :=
  (q : ℤ) ∣ ∑ i, v i * letter (y i)

/-- A single coefficient surviving doubling suffices for the atom estimate,
by exposing all other coordinates before testing the remaining symbol. -/
theorem column_atom (w : Fin 3 → ℝ) (hw : Exposure.IsLaw w) {c : ℝ} (hc : 0 ≤ c)
    (hw' : ∀ a, w a ≤ c) (q : ℕ) (v : Fin m → ℤ)
    (hv : ∃ i, (2 : ZMod q) * (v i : ZMod q) ≠ 0) :
    Exposure.mass (Exposure.iid w (Fin m)) (columnTest q v) ≤ c := by
  obtain ⟨i, hi⟩ := hv
  let R := {j : Fin m // j ≠ i}
  let e : (Fin m → Fin 3) ≃ (R → Fin 3) × Fin 3 :=
    (Equiv.funSplitAt i (Fin 3)).trans (Equiv.prodComm _ _)
  have hR : Exposure.IsLaw (Exposure.iid w R) := iid_law w hw
  have he : Exposure.IsProduct (Exposure.iid w (Fin m)) e (Exposure.iid w R) w := by
    refine ⟨hR, hw, fun y => ?_⟩
    rw [mul_comm]
    exact Fintype.prod_eq_mul_prod_subtype_ne (fun j => w (y j)) i
  let a (u : R → Fin 3) : ZMod q :=
    ∑ j, (v j.val : ZMod q) * (letter (u j) : ZMod q)
  let test (u : R → Fin 3) (x : Fin 3) :=
    (v i : ZMod q) * (letter x : ZMod q) + a u = 0
  have heq : columnTest q v = Exposure.passes e (fun _ => True) test := by
    funext y
    apply propext
    rw [columnTest, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    simp only [Int.cast_mul, Exposure.passes, true_and]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    rfl
  rw [heq]
  refine (Exposure.split_bound _ _ _ _ _ _ c he
    (fun u _ => symbol_atom w hc hw' (v i : ZMod q) (a u) hi)).trans ?_
  simp [Exposure.mass, hR.2]

/-- For a primitive row of order greater than two the ternary column test costs
at most three fifths whenever each individual symbol does. -/
theorem primitive_column_atom {r p b : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hr' : r ≤ 3 / 5) (hp' : p ≤ 3 / 5) (hb' : b ≤ 3 / 5) (hsum : r + p + b = 1)
    (hq : 2 < q) (v : Fin m → ℤ)
    (hprim : ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1) :
    Exposure.mass (columnLaw m r p b) (columnTest q v) ≤ 3 / 5 := by
  apply column_atom ![r, p, b] (symbol_law hr hp hb hsum) (hr.trans hr') _ q v
    (exists_double_ne_zero hq v hprim)
  intro j
  fin_cases j <;> simp [hr', hp', hb']

/-- The data are sampled by columns. -/
def sampleMatrix (x : Fin l → Fin m → Fin 3) : Matrix (Fin m) (Fin l) ℤ :=
  Matrix.of fun i j => letter (x j i)

/-- A sample with full rational row rank and a primitive annihilator modulo
some q greater than two supported on at most L coordinates. -/
def sparseEvent (L : ℕ) (x : Fin l → Fin m → Fin 3) : Prop :=
  (Function.Injective fun u : Fin m → ℚ => u ᵥ* (sampleMatrix x).map (Int.castRingHom ℚ)) ∧
  ∃ q : ℕ, 2 < q ∧ ∃ v : Fin m → ℤ,
    (∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1) ∧
    (∀ j, (q : ℤ) ∣ ∑ i, v i * sampleMatrix x i j) ∧
    (residueSupport q v).card ≤ L

/-- Retain only labels with a coefficient surviving doubling. -/
def active (t : Label m L) : Prop :=
  ∃ i, (2 : ZMod (labelModulus t)) * (labelRow t i : ZMod (labelModulus t)) ≠ 0

/-- The column test depends only on residues. -/
theorem columnTest_congr (v w : Fin m → ℤ) (h : ∀ i, (v i : ZMod q) = (w i : ZMod q))
    (y : Fin m → Fin 3) : columnTest q v y ↔ columnTest q w y := by
  unfold columnTest
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sum, Int.cast_mul, h]

/-- Every offending sample is covered by a label from one fixed finite set
independent of the sample. -/
theorem sparse_cover (x : Fin l → Fin m → Fin 3) (hx : sparseEvent L x) :
    ∃ t ∈ (univ : Finset (Label m L)).filter active,
      ∀ j, columnTest (labelModulus t) (labelRow t) (x j) := by
  obtain ⟨hrank, q, hq, v, hprim, hann, hs⟩ := hx
  have hbound := modulus_le_factorial (sampleMatrix x) (fun i j => abs_letter_le (x j i))
    hrank q v hprim hann hs
  obtain ⟨t, ht, hv⟩ := exists_label hq hbound v hprim hs
  refine ⟨t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · unfold active
    rw [ht]
    simp only [hv]
    exact exists_double_ne_zero hq v hprim
  · intro j
    rw [ht]
    exact (columnTest_congr _ v hv (x j)).mpr (hann j)

private theorem mass_le_of_imp {α : Type*} [Fintype α] {μ : α → ℝ}
    (hμ : Exposure.IsLaw μ) {E F : α → Prop} (hsub : ∀ x, E x → F x) :
    Exposure.mass μ E ≤ Exposure.mass μ F := by
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : E x
  · simp [hx, hsub x hx]
  · rw [ite_eq_right hx]
    exact ite_nonneg (hμ.1 x) le_rfl

/-- A finite cover by rows with a coefficient surviving doubling. -/
private theorem bound_by_labels {T : Type} [Fintype T] (w : Fin 3 → ℝ) (hw : Exposure.IsLaw w)
    {c : ℝ} (hc : 0 ≤ c) (hw' : ∀ i, w i ≤ c)
    (d : T → ℕ) (v : T → Fin m → ℤ) (E : (Fin l → Fin m → Fin 3) → Prop)
    (hcover : ∀ x, E x → ∃ t : T, (∃ i, (2 : ZMod (d t)) * (v t i : ZMod (d t)) ≠ 0) ∧
      ∀ j, columnTest (d t) (v t) (x j)) :
    Exposure.mass (Exposure.iid (Exposure.iid w (Fin m)) (Fin l)) E ≤
      (Fintype.card T : ℝ) * c ^ l := by
  let trials := (univ : Finset T).filter fun t =>
    ∃ i, (2 : ZMod (d t)) * (v t i : ZMod (d t)) ≠ 0
  let finish (t : T) (x : Fin l → Fin m → Fin 3) :=
    ∀ j, columnTest (d t) (v t) (x j)
  have hμ : Exposure.IsLaw (Exposure.iid w (Fin m)) := iid_law w hw
  have hn : trials.card ≤ Fintype.card T := Finset.card_le_univ _
  have ht : ∀ t ∈ trials, ∃ test : Fin l → (Fin m → Fin 3) → Prop,
      (∀ j, Exposure.mass (Exposure.iid w (Fin m)) (test j) ≤ c) ∧
      ∀ x, finish t x → ∀ j, test j (x j) := by
    intro t h
    refine ⟨fun _ => columnTest (d t) (v t), ?_, fun _ h' => h'⟩
    exact fun _ => column_atom w hw hc hw' _ _ (Finset.mem_filter.mp h).2
  have upper := Exposure.trials_bound _ hμ trials finish _ c hn hc ht
  rw [Fintype.card_fin] at upper
  refine (mass_le_of_imp (iid_law _ hμ) (F := fun x => ∃ t ∈ trials, finish t x) ?_).trans upper
  intro x hx
  obtain ⟨t, ha, ht'⟩ := hcover x hx
  exact ⟨t, mem_filter.mpr ⟨mem_univ t, ha⟩, ht'⟩

/-- The bound for any law on the three symbols with a common atom cap. -/
theorem sparse_bound_of_weights (m l L : ℕ) (w : Fin 3 → ℝ) (hw : Exposure.IsLaw w)
    {c : ℝ} (hc : 0 ≤ c) (hw' : ∀ i, w i ≤ c) :
    Exposure.mass (Exposure.iid (Exposure.iid w (Fin m)) (Fin l)) (sparseEvent L) ≤
      ((L.factorial * (m * L.factorial) ^ L : ℕ) : ℝ) * c ^ l := by
  rw [← card_label]
  apply bound_by_labels w hw hc hw' (labelModulus (m := m) (L := L)) labelRow
  intro x hx
  obtain ⟨t, ha, ht⟩ := sparse_cover x hx
  exact ⟨t, (mem_filter.mp ha).2, ht⟩

/-- The bounded-support exception in the ternary matrix model. -/
theorem sparse_bound (m l L : ℕ) {r p b : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hr' : r ≤ 3 / 5) (hp' : p ≤ 3 / 5) (hb' : b ≤ 3 / 5) (hsum : r + p + b = 1) :
    Exposure.mass (Exposure.iid (columnLaw m r p b) (Fin l)) (sparseEvent L) ≤
      ((L.factorial * (m * L.factorial) ^ L : ℕ) : ℝ) * (3 / 5 : ℝ) ^ l := by
  apply sparse_bound_of_weights m l L ![r, p, b] (symbol_law hr hp hb hsum) (hr.trans hr')
  intro i
  fin_cases i <;> simp [hr', hp', hb']

/-- The same finite inequality with the complete event, weights and all
integer congruences expanded. Its statement uses only Mathlib objects. -/
theorem sparse_bound_explicit (m l L : ℕ) {r p b : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hr' : r ≤ 3 / 5) (hp' : p ≤ 3 / 5) (hb' : b ≤ 3 / 5) (hsum : r + p + b = 1) :
    (∑ x : Fin l → Fin m → Fin 3,
      let A : Matrix (Fin m) (Fin l) ℤ := Matrix.of fun i j => ![(0 : ℤ), 1, -1] (x j i)
      if (Function.Injective fun u : Fin m → ℚ => u ᵥ* A.map (Int.castRingHom ℚ)) ∧
          ∃ q : ℕ, 2 < q ∧ ∃ v : Fin m → ℤ,
            (∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1) ∧
            (∀ j, (q : ℤ) ∣ ∑ i, v i * A i j) ∧
            (Finset.univ.filter fun i => ¬ (q : ℤ) ∣ v i).card ≤ L
      then ∏ j, ∏ i, ![r, p, b] (x j i)
      else 0) ≤
      ((L.factorial * (m * L.factorial) ^ L : ℕ) : ℝ) * (3 / 5 : ℝ) ^ l := by
  refine le_of_eq_of_le ?_ (sparse_bound m l L hr hp hb hr' hp' hb' hsum)
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  congr 1

/-- Outside the exception, every primitive annihilator at every divisor
greater than two has support larger than L. -/
theorem support_gt_of_not_sparse (x : Fin l → Fin m → Fin 3)
    (hrank : Function.Injective fun u : Fin m → ℚ =>
      u ᵥ* (sampleMatrix x).map (Int.castRingHom ℚ)) (hx : ¬ sparseEvent L x) (q : ℕ) :
    ∀ d : ℕ, d ∣ q → 2 < d → ∀ w : Fin m → ℤ,
      (∃ c : Fin m → ℤ, (d : ℤ) ∣ (∑ i, w i * c i) - 1) →
      (∀ j, (d : ℤ) ∣ ∑ i, w i * sampleMatrix x i j) →
      L < (Finset.univ.filter fun i => ¬ (d : ℤ) ∣ w i).card := by
  intro d _ hd w hprim hann
  exact lt_of_not_ge fun hs => hx ⟨hrank, d, hd, w, hprim, hann, hs⟩

/-- The finite estimate in the polynomial form used in the entropy argument. -/
theorem sparse_bound_polynomial (m l L : ℕ) {r p b : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hr' : r ≤ 3 / 5) (hp' : p ≤ 3 / 5) (hb' : b ≤ 3 / 5) (hsum : r + p + b = 1) :
    Exposure.mass (Exposure.iid (columnLaw m r p b) (Fin l)) (sparseEvent L) ≤
      (L.factorial : ℝ) ^ (L + 1) * ((m : ℝ) + 1) ^ L * (3 / 5 : ℝ) ^ l := by
  refine (sparse_bound m l L hr hp hb hr' hp' hb' hsum).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hr.trans hr') _)
  calc
    _ = (L.factorial : ℝ) ^ (L + 1) * (m : ℝ) ^ L := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, mul_pow, pow_succ]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg m) (le_add_of_nonneg_right zero_le_one) _)
      (pow_nonneg (Nat.cast_nonneg _) _)

/-- Uniform exponential decay over all admissible symbol weights and all
column counts at least m, once L is fixed. -/
theorem eventually_sparse_bound (L : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ l : ℕ, m ≤ l → ∀ r p b : ℝ,
      0 ≤ r → 0 ≤ p → 0 ≤ b → r ≤ 3 / 5 → p ≤ 3 / 5 → b ≤ 3 / 5 → r + p + b = 1 →
      Exposure.mass (Exposure.iid (columnLaw m r p b) (Fin l)) (sparseEvent L) ≤
        (1 / 2 : ℝ) * Real.exp (-(1 / 16 : ℝ) * m) := by
  refine (Entropy.eventually_sparse_cost_le ((L.factorial : ℝ) ^ (L + 1)) L).mono ?_
  intro m hm l hml r p b hr hp hb hr' hp' hb' hsum
  exact (sparse_bound_polynomial m l L hr hp hb hr' hp' hb' hsum).trans (hm l hml)

section BoundedOrders

variable {Q : ℕ}

/-- For the small-order range, retain the support as a set of the prescribed
size and label each of its elements independently. -/
abbrev SubsetLabel (m L Q : ℕ) :=
  Fin Q × (Σ s : Fin (L + 1), Σ S : {S : Finset (Fin m) // S.card = s.val}, ↥S.val → Fin Q)

/-- The exact label count pays a binomial coefficient per support size. -/
theorem card_subsetLabel (m L Q : ℕ) :
    Fintype.card (SubsetLabel m L Q) =
      Q * ∑ s ∈ Finset.range (L + 1), m.choose s * Q ^ s := by
  unfold SubsetLabel
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun s => m.choose s * Q ^ s)]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _ : {S : Finset (Fin m) // S.card = s.val}, Q ^ s.val := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, S.property]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
        smul_eq_mul]

/-- Decode the modulus from a set-based label. -/
def subsetModulus (t : SubsetLabel m L Q) : ℕ := t.1.val + 1

/-- Read the residue on the chosen set and extend by zero elsewhere. -/
def subsetRow (t : SubsetLabel m L Q) (i : Fin m) : ℤ :=
  if h : i ∈ t.2.2.1.val then (t.2.2.2 ⟨i, h⟩).val else 0

/-- A bounded order row with at most L nonzero residues has an exact label. -/
theorem exists_subsetLabel (hq : 0 < q) (hbound : q ≤ Q) (v : Fin m → ℤ)
    (hs : (residueSupport q v).card ≤ L) :
    ∃ t : SubsetLabel m L Q, subsetModulus t = q ∧
      ∀ i, (subsetRow t i : ZMod q) = (v i : ZMod q) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let s := residueSupport q v
  let z (i : ↥s) : Fin Q :=
    ⟨(v i.val : ZMod q).val, lt_of_lt_of_le (ZMod.val_lt _) hbound⟩
  let t : SubsetLabel m L Q :=
    ⟨⟨q - 1, by omega⟩, ⟨s.card, Nat.lt_succ_of_le hs⟩, ⟨s, rfl⟩, z⟩
  refine ⟨t, ?_, ?_⟩
  · change q - 1 + 1 = q
    omega
  intro i
  unfold subsetRow
  split
  · rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val (v i : ZMod q)
  · rename_i h
    have hi : i ∉ residueSupport q v := h
    have hd : (q : ℤ) ∣ v i := by simpa [residueSupport] using hi
    rw [Int.cast_zero, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd]

/-- Bounded orders can be handled directly without a rank restriction. -/
def boundedEvent (L Q : ℕ) (x : Fin l → Fin m → Fin 3) : Prop :=
  ∃ q : ℕ, 2 < q ∧ q ≤ Q ∧ ∃ v : Fin m → ℤ,
    (∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1) ∧
    (∀ j, (q : ℤ) ∣ ∑ i, v i * sampleMatrix x i j) ∧
    (residueSupport q v).card ≤ L

/-- The binomial support count is suitable also when L varies with m. -/
theorem bounded_order_bound_of_weights (m l L Q : ℕ) (w : Fin 3 → ℝ) (hw : Exposure.IsLaw w)
    {c : ℝ} (hc : 0 ≤ c) (hw' : ∀ i, w i ≤ c) :
    Exposure.mass (Exposure.iid (Exposure.iid w (Fin m)) (Fin l)) (boundedEvent L Q) ≤
      ((Q * ∑ s ∈ Finset.range (L + 1), m.choose s * Q ^ s : ℕ) : ℝ) * c ^ l := by
  rw [← card_subsetLabel]
  apply bound_by_labels w hw hc hw' (subsetModulus (m := m) (L := L) (Q := Q)) subsetRow
  rintro x ⟨q, hq, hq', v, hprim, hann, hs⟩
  obtain ⟨t, ht, hv⟩ := exists_subsetLabel (by omega) hq' v hs
  refine ⟨t, ?_, ?_⟩
  · rw [ht]
    simp only [hv]
    exact exists_double_ne_zero hq v hprim
  · intro j
    rw [ht]
    exact (columnTest_congr _ v hv (x j)).mpr (hann j)

/-- The concrete bounded-order estimate with no full-rank assumption. -/
theorem bounded_order_bound (m l L Q : ℕ) {r p b : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hr' : r ≤ 3 / 5) (hp' : p ≤ 3 / 5) (hb' : b ≤ 3 / 5) (hsum : r + p + b = 1) :
    Exposure.mass (Exposure.iid (columnLaw m r p b) (Fin l)) (boundedEvent L Q) ≤
      ((Q * ∑ s ∈ Finset.range (L + 1), m.choose s * Q ^ s : ℕ) : ℝ) * (3 / 5 : ℝ) ^ l := by
  apply bounded_order_bound_of_weights m l L Q ![r, p, b] (symbol_law hr hp hb hsum)
    (hr.trans hr')
  intro i
  fin_cases i <;> simp [hr', hp', hb']

/-- Every unbounded-order sparse witness at full rank meets the deterministic order cutoff. -/
theorem sparse_to_bounded (x : Fin l → Fin m → Fin 3) (hx : sparseEvent L x) :
    boundedEvent L L.factorial x := by
  obtain ⟨hrank, q, hq, v, hprim, hann, hs⟩ := hx
  exact ⟨q, hq, modulus_le_factorial (sampleMatrix x) (fun i j => abs_letter_le (x j i))
    hrank q v hprim hann hs, v, hprim, hann, hs⟩

/-- Reweight the binomial sum by 1/4, paying at most (4Q)^L on the
short support range. -/
theorem subset_count_le (m L Q : ℕ) (hL : L ≤ m) (hQ : 0 < Q) :
    ((Q * ∑ s ∈ Finset.range (L + 1), m.choose s * Q ^ s : ℕ) : ℝ) ≤
      (Q : ℝ) * ((4 * (Q : ℝ)) ^ L * (5 / 4 : ℝ) ^ m) := by
  let f (s : ℕ) := (1 / 4 : ℝ) ^ s * 1 ^ (m - s) * (m.choose s : ℝ)
  have hf (s : ℕ) : 0 ≤ f s := by
    unfold f
    positivity
  have hf' : ∑ s ∈ Finset.range (m + 1), f s = (5 / 4 : ℝ) ^ m := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, add_pow]
  have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h4 : (1 : ℝ) ≤ 4 * (Q : ℝ) := by linarith
  rw [Nat.cast_mul, Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ (4 * (Q : ℝ)) ^ L * ∑ s ∈ Finset.range (L + 1), f s := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      rw [Nat.cast_mul, Nat.cast_pow]
      calc
        _ = (4 * (Q : ℝ)) ^ s * f s := by
          have h : (4 * (Q : ℝ)) * (1 / 4) = Q := by ring
          unfold f
          rw [one_pow, mul_one, ← mul_assoc, ← mul_pow, h, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ h4 (Nat.le_of_lt_succ (Finset.mem_range.mp hs))) (hf s)
    _ ≤ _ := by
      rw [← hf']
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hL))
          (fun s _ _ => hf s)) (by positivity)

/-- An entirely geometric estimate in the longer-column regime. -/
theorem bounded_order_geometric (m l L Q : ℕ) (hml : m ≤ l) (hL : L ≤ m) (hQ : 0 < Q)
    {r p b : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hr' : r ≤ 3 / 5) (hp' : p ≤ 3 / 5) (hb' : b ≤ 3 / 5) (hsum : r + p + b = 1) :
    Exposure.mass (Exposure.iid (columnLaw m r p b) (Fin l)) (boundedEvent L Q) ≤
      (Q : ℝ) * ((4 * (Q : ℝ)) ^ L * (3 / 4 : ℝ) ^ m) := by
  refine (bounded_order_bound m l L Q hr hp hb hr' hp' hb' hsum).trans ?_
  have hpow : (3 / 5 : ℝ) ^ l ≤ (3 / 5 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hml
  refine (mul_le_mul (subset_count_le m L Q hL hQ) hpow (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← mul_pow]
  norm_num

/-- An explicit logarithmic cutoff on the support and order gives
exponential decay without using the rank. -/
theorem bounded_order_exp (m l L Q : ℕ) (hml : m ≤ l) (hL : L ≤ m) (hQ : 0 < Q)
    (hcut : Real.log Q + (L : ℝ) * Real.log (4 * (Q : ℝ)) ≤ (m : ℝ) / 8)
    {r p b : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hr' : r ≤ 3 / 5) (hp' : p ≤ 3 / 5) (hb' : b ≤ 3 / 5) (hsum : r + p + b = 1) :
    Exposure.mass (Exposure.iid (columnLaw m r p b) (Fin l)) (boundedEvent L Q) ≤
      Real.exp (-(1 / 8 : ℝ) * m) := by
  refine (bounded_order_geometric m l L Q hml hL hQ hr hp hb hr' hp' hb' hsum).trans ?_
  have hA : (Q : ℝ) * (4 * (Q : ℝ)) ^ L ≤ Real.exp ((m : ℝ) / 8) := by
    have h := Real.exp_le_exp.mpr hcut
    rwa [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by positivity : (0 : ℝ) < Q),
      Real.exp_log (by positivity : (0 : ℝ) < 4 * (Q : ℝ))] at h
  have hB : (3 / 4 : ℝ) ^ m ≤ Real.exp (-(1 / 4 : ℝ) * m) := by
    rw [mul_comm, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (-(1 / 4 : ℝ))]) _
  rw [← mul_assoc]
  refine (mul_le_mul hA hB (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Each fixed order cutoff admits a positive support fraction, uniformly
over the column count and the admissible symbol weights. -/
theorem eventually_bounded_order (Q : ℕ) (hQ : 0 < Q) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ m : ℕ in Filter.atTop,
      ∀ l L : ℕ, m ≤ l → (L : ℝ) ≤ α * m → ∀ r p b : ℝ,
      0 ≤ r → 0 ≤ p → 0 ≤ b → r ≤ 3 / 5 → p ≤ 3 / 5 → b ≤ 3 / 5 → r + p + b = 1 →
      Exposure.mass (Exposure.iid (columnLaw m r p b) (Fin l)) (boundedEvent L Q) ≤
        Real.exp (-(1 / 8 : ℝ) * m) := by
  have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlog : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
  let α := min (1 : ℝ) (1 / (16 * Real.log (4 * (Q : ℝ))))
  refine ⟨α, lt_min zero_lt_one (by positivity), ?_⟩
  have hev : ∀ᶠ m : ℕ in Filter.atTop, 16 * Real.log (Q : ℝ) ≤ m :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Filter.eventually_ge_atTop _)
  refine hev.mono ?_
  intro m hm l L hml hL r p b hr hp hb hr' hp' hb' hsum
  have hnat : L ≤ m := by
    have h : (L : ℝ) ≤ m :=
      hL.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg m)).trans_eq
        (one_mul _))
    exact_mod_cast h
  have hsmall : (L : ℝ) * Real.log (4 * (Q : ℝ)) ≤ m / 16 := by
    have h : (L : ℝ) ≤ (m : ℝ) / (16 * Real.log (4 * (Q : ℝ))) := by
      refine hL.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg m)).trans_eq ?_)
      ring
    linarith only [(le_div_iff₀ (by positivity)).mp h]
  exact bounded_order_exp m l L Q hml hnat hQ (by linarith only [hm, hsmall])
    hr hp hb hr' hp' hb' hsum

end BoundedOrders

#print axioms support_minor
#print axioms modulus_le_factorial
#print axioms column_atom
#print axioms primitive_column_atom
#print axioms sparse_bound_of_weights
#print axioms sparse_bound
#print axioms sparse_bound_explicit
#print axioms support_gt_of_not_sparse
#print axioms sparse_bound_polynomial
#print axioms eventually_sparse_bound
#print axioms bounded_order_bound_of_weights
#print axioms bounded_order_bound
#print axioms sparse_to_bounded
#print axioms bounded_order_geometric
#print axioms bounded_order_exp
#print axioms eventually_bounded_order

end FiniteMath.Review.ExpansionIndex.Sparse
end
