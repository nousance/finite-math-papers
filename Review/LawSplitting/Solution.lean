module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Complex.Basic
public import Review.LawSplitProof.Terms

@[expose] public section

/-! Paper 2, Section 22: two transitions on a rectangle with fewer rows than columns. The proofs are
in the modules of `LawSplitProof`. This file does not import the statement file.

A sequence of tables is indexed by a type `T` with a filter `l`. Sequences indexed by the natural numbers are the
case `l = atTop`. -/

noncomputable section
namespace FiniteMath.Verification.LawSplitting
open Finset Filter Matrix Topology
open scoped Classical

/-- The probability of an event for a matrix of independent letters of law `w`. -/
def prob {ι : Type} [Fintype ι] {m n : ℕ} (w : ι → ℝ) (E : Matrix (Fin m) (Fin n) ι → Prop) : ℝ :=
  ∑ X, if E X then ∏ i, ∏ j, w (X i j) else 0

theorem prob_mass {ι : Type} [Fintype ι] {m n : ℕ} (w : ι → ℝ) (E E' : Matrix (Fin m) (Fin n) ι → Prop)
    (h : ∀ X, E X ↔ E' X) : prob w E = JSS.Sparse.mass w E' := by
  have e : E = E' := funext fun X => propext (h X)
  subst e
  rfl

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The group `G` of the scalars that map the set of letters onto itself. -/
def group (b : ι → F) : Set F := {g | g ≠ 0 ∧ (fun y => g * y) '' Set.range b = Set.range b}

/-- The group is finite, as there are finitely many letters and none is zero. -/
theorem group_finite [Nonempty ι] (b : ι → F) (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) :
    (group b).Finite := JSS.Split.group_finite hb h0

/-! ## Making two weights unequal -/

/-- The limit in Section 22.1, for both probabilities. The letters `b x` are nonzero and distinct, and only the
identity maps the set of letters onto itself. The letter `b x` has probability `1/a + v x`, where `a` is the number
of letters. -/
theorem two_weights [Algebra ℚ F] {T : Type*} (l : Filter T) (b : ι → F) (hb : Function.Injective b)
    (h0 : ∀ x, b x ≠ 0) (ha : 2 ≤ Fintype.card ι) (hG : group b = {1}) (k : ℕ) (hk : 2 ≤ k)
    (m n : T → ℕ) (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s)
    (v : T → ι → ℝ) (hv : ∀ s, ∑ x, v s x = 0) (hw : ∀ s x, 0 ≤ 1/(Fintype.card ι : ℝ) + v s x)
    (t : ℝ) (ht : Tendsto (fun s => n s * Fintype.card ι * ∑ x, v s x^2 - 2/k * Real.log (m s)) l (𝓝 t)) :
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) *
        prob (fun x => 1/(Fintype.card ι : ℝ) + v s x) (fun X : Matrix (Fin (m s)) (Fin (n s)) ι =>
          (X.map b).rank ≤ m s - k) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (k*t) / (2^k * k.factorial) + Real.exp (((k+1).choose 2 : ℝ) * t) / (k+1).factorial)) ∧
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) *
        prob (fun x => 1/(Fintype.card ι : ℝ) + v s x) (fun X : Matrix (Fin (m s)) (Fin (n s)) ι =>
          (X.map b).rank = m s - k) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (k*t) / (2^k * k.factorial) + Real.exp (((k+1).choose 2 : ℝ) * t) / (k+1).factorial)) := by
  have hG' : ∀ g : F, g ≠ 0 → (∀ x, ∃ y, g * b x = b y) → g = 1 := fun g h1 h2 => by
    have : g ∈ group b := (JSS.Split.group_sym hb).mpr ⟨h1,h2⟩
    rw [hG] at this
    exact this
  constructor
  · refine (JSS.Split.bias_limit hb h0 ha hG' hk hm hmn hv hw ht
      (fun s X => (X.map b).rank + k ≤ m s) (Or.inl fun _ _ => Iff.rfl)).congr' ?_
    filter_upwards [hm.eventually_ge_atTop k] with s hs
    rw [prob_mass _ _ _ fun X => (by omega : (X.map b).rank ≤ m s - k ↔ (X.map b).rank + k ≤ m s)]
  · refine (JSS.Split.bias_limit hb h0 ha hG' hk hm hmn hv hw ht
      (fun s X => (X.map b).rank + k = m s) (Or.inr fun _ _ => Iff.rfl)).congr' ?_
    filter_upwards [hm.eventually_ge_atTop k] with s hs
    rw [prob_mass _ _ _ fun X => (by omega : (X.map b).rank = m s - k ↔ (X.map b).rank + k = m s)]

/-- The origin of the two terms. The first is the limit for the expected number of choices of `k` disjoint pairs of
equal rows, the second for the expected number of blocks of `k+1` equal rows. -/
theorem two_weights_terms {T : Type*} (l : Filter T) (ha : 2 ≤ Fintype.card ι) (k : ℕ) (hk : 2 ≤ k)
    (m n : T → ℕ) (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s)
    (v : T → ι → ℝ) (hv : ∀ s, ∑ x, v s x = 0) (hw : ∀ s x, 0 ≤ 1/(Fintype.card ι : ℝ) + v s x)
    (t : ℝ) (ht : Tendsto (fun s => n s * Fintype.card ι * ∑ x, v s x^2 - 2/k * Real.log (m s)) l (𝓝 t)) :
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) * (((m s).descFactorial (2*k) : ℝ) / (2^k * k.factorial) *
        ((∑ x, (1/(Fintype.card ι : ℝ) + v s x)^2)^(n s))^k) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (k*t) / (2^k * k.factorial))) ∧
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) * (((m s).choose (k+1) : ℝ) *
        (∑ x, (1/(Fintype.card ι : ℝ) + v s x)^(k+1))^(n s)) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (((k+1).choose 2 : ℝ) * t) / (k+1).factorial)) := JSS.Split.terms_limit ha hk hm hmn hv hw ht

/-- The rank event remains exponentially rare. -/
theorem two_weights_rare [Algebra ℚ F] {T : Type*} (l : Filter T) (b : ι → F) (hb : Function.Injective b)
    (h0 : ∀ x, b x ≠ 0) (ha : 2 ≤ Fintype.card ι) (hG : group b = {1}) (k : ℕ) (hk : 2 ≤ k)
    (m n : T → ℕ) (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s)
    (v : T → ι → ℝ) (hv : ∀ s, ∑ x, v s x = 0) (hw : ∀ s x, 0 ≤ 1/(Fintype.card ι : ℝ) + v s x)
    (t : ℝ) (ht : Tendsto (fun s => n s * Fintype.card ι * ∑ x, v s x^2 - 2/k * Real.log (m s)) l (𝓝 t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in l, prob (fun x => 1/(Fintype.card ι : ℝ) + v s x)
      (fun X : Matrix (Fin (m s)) (Fin (n s)) ι => (X.map b).rank ≤ m s - k) ≤ Real.exp (-c * n s) := by
  have h := (two_weights l b hb h0 ha hG k hk m n hm hmn v hv hw t ht).1
  refine JSS.Split.rare_decay ha hk hm hmn (fun s => ?_) h
  unfold prob
  refine sum_nonneg fun X _ => ?_
  split
  · exact JSS.Proper.weight_nonneg (hw s) X
  · exact le_rfl

/-- Only the identity maps the set `{1,2}` of complex numbers onto itself. -/
theorem one_two : group (![1, 2] : Fin 2 → ℂ) = {1} := by
  have hb : Function.Injective (![1,2] : Fin 2 → ℂ) := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  ext g
  rw [Set.mem_singleton_iff]
  constructor
  · intro hg
    obtain ⟨h0,h⟩ := (JSS.Split.group_sym hb).mp hg
    obtain ⟨x,hx⟩ := h 0
    obtain ⟨y,hy⟩ := h 1
    fin_cases x
    · simpa using hx
    · exfalso
      have h1 : g = 2 := by simpa using hx
      rw [h1] at hy
      fin_cases y <;> norm_num at hy
  · rintro rfl
    exact (JSS.Split.group_sym hb).mpr ⟨one_ne_zero,fun x => ⟨x,one_mul _⟩⟩

/-- For `k = 2` the two terms agree exactly at `t = log (3/4)`. -/
theorem balance (t : ℝ) : Real.exp ((2:ℕ)*t) / (2^2 * (2:ℕ).factorial) =
    Real.exp (((2+1).choose 2 : ℝ) * t) / (2+1).factorial ↔ t = Real.log (3/4) := by
  have h1 : ((2+1).choose 2 : ℝ) = 3 := by norm_num [Nat.choose]
  have h2 : ((2+1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have h3 : ((2:ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h1,h2,h3]
  have e1 : Real.exp ((2:ℕ)*t) = Real.exp t^2 := by rw [← Real.exp_natCast_mul]
  have e2 : Real.exp (3*t) = Real.exp t^3 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [e1,e2]
  have hp := Real.exp_pos t
  constructor
  · intro h
    have : Real.exp t = 3/4 := by
      have h4 : Real.exp t^2 * (Real.exp t - 3/4) = 0 := by nlinarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact absurd h5 (pow_pos hp 2).ne'
      · linarith
    rw [← this,Real.log_exp]
  · intro h
    rw [h,Real.exp_log (by norm_num)]
    norm_num

/-! ## Adding a rare letter -/

/-- The letters `b x` with one more letter `c`, which has the index `none`. -/
def adjoin (b : ι → F) (c : F) (o : Option ι) : F := o.elim c b

/-- A vector on the letters as a function on the field, zero elsewhere. -/
def extend (b : ι → F) (v : ι → ℝ) (y : F) : ℝ := ∑ x, if b x = y then v x else 0

/-- The number `C_j`. The sum runs over `g` in `G^j`, with `g_0 = 1`. -/
def C (b : ι → F) (v : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ᶠ g : Fin j → group b, Real.exp (Fintype.card ι * ∑ i : Fin (j+1), ∑ i' : Fin (j+1), if i < i' then
    ∑ x, extend b v ((Fin.cons 1 (fun u => (g u : F)) : Fin (j+1) → F) i * b x) *
      extend b v ((Fin.cons 1 (fun u => (g u : F)) : Fin (j+1) → F) i' * b x) else 0)

/-- The coefficient of `z^k` in `exp (∑_{j=1}^k c_j z^j)`, where `exp p` is the formal sum of the `p^i/i!`. -/
def expCoeff (k : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, ((∑ j ∈ Icc 1 k, Polynomial.C (c j) * Polynomial.X^j)^i).coeff k / (i.factorial : ℝ)

/-- Proposition 22.1, for both probabilities. The new letter `c` has mass `w s none`. The masses of the old letters
are `(1-u)(1/a + v_x/√n + r_x)` with `r_x = o(n^{-1/2})`. -/
theorem rare_letter [Algebra ℚ F] {T : Type*} (l : Filter T) (b : ι → F) (hb : Function.Injective b)
    (h0 : ∀ x, b x ≠ 0) (ha : 2 ≤ Fintype.card ι) (c : F) (hc : c ∉ Set.range b) (hc0 : c ≠ 0)
    (k : ℕ) (hk : 2 ≤ k) (m n : T → ℕ) (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s)
    (w : T → Option ι → ℝ) (hw : ∀ s o, 0 ≤ w s o) (hs : ∀ s, ∑ o, w s o = 1)
    (v : ι → ℝ) (hv : ∑ x, v x = 0) (r : T → ι → ℝ)
    (hr : ∀ x, Tendsto (fun s => Real.sqrt (n s) * r s x) l (𝓝 0))
    (hold : ∀ s x, w s (some x) = (1 - w s none) * (1/(Fintype.card ι : ℝ) + v x / Real.sqrt (n s) + r s x))
    (lam : ℝ) (hlam : 0 < lam) (h : Tendsto (fun s => (m s : ℝ) * (1 - w s none)^(n s)) l (𝓝 lam)) :
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) *
        prob (w s) (fun X : Matrix (Fin (m s)) (Fin (n s)) (Option ι) => (X.map (adjoin b c)).rank ≤ m s - k)) l
      (𝓝 (expCoeff k fun j => lam^(j+1) * C b v j / (j+1).factorial)) ∧
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) *
        prob (w s) (fun X : Matrix (Fin (m s)) (Fin (n s)) (Option ι) => (X.map (adjoin b c)).rank = m s - k)) l
      (𝓝 (expCoeff k fun j => lam^(j+1) * C b v j / (j+1).factorial)) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hC (j : ℕ) : (∑ g : Fin j → JSS.Moving.ratios (JSS.Split.adjoin b c),
      if ∀ i, JSS.Split.Sym (JSS.Split.adjoin b c) some (g i : F) then
        Real.exp (JSS.Split.energy b v (fun i => (g i : F))) else 0) = C b v j := by
    rw [JSS.Split.group_finsum hb h0 j (fun g => Real.exp (JSS.Split.energy b v g))]
    unfold C
    refine finsum_congr fun g => ?_
    unfold JSS.Split.energy
    rw [JSS.Split.pairs_sum (fun i x => JSS.Moving.atom b v
      ((Fin.cons 1 (fun u => (g u : F)) : Fin (j+1) → F) i * b x))]
    rfl
  have hE : expCoeff k (fun j => lam^(j+1) * C b v j / (j+1).factorial) =
      JSS.Split.blocks k fun j => lam^(j.val+2) * (∑ g : Fin (j.val+1) →
        JSS.Moving.ratios (JSS.Split.adjoin b c),
        if ∀ i, JSS.Split.Sym (JSS.Split.adjoin b c) some (g i : F) then
          Real.exp (JSS.Split.energy b v (fun i => (g i : F))) else 0) / (j.val+2).factorial := by
    simp_rw [hC]
    exact JSS.Split.coefficient_Icc k _
  rw [hE]
  constructor
  · refine (JSS.Split.rare_limit hb h0 ha hc hc0 (by omega) hm hmn hw hs hr hold hlam h
      (fun s X => (X.map (adjoin b c)).rank + k ≤ m s) (Or.inl fun _ _ => Iff.rfl)).congr' ?_
    filter_upwards [hm.eventually_ge_atTop k] with s hs
    rw [prob_mass _ _ _ fun X =>
      (by omega : (X.map (adjoin b c)).rank ≤ m s - k ↔ (X.map (adjoin b c)).rank + k ≤ m s)]
  · refine (JSS.Split.rare_limit hb h0 ha hc hc0 (by omega) hm hmn hw hs hr hold hlam h
      (fun s X => (X.map (adjoin b c)).rank + k = m s) (Or.inr fun _ _ => Iff.rfl)).congr' ?_
    filter_upwards [hm.eventually_ge_atTop k] with s hs
    rw [prob_mass _ _ _ fun X =>
      (by omega : (X.map (adjoin b c)).rank = m s - k ↔ (X.map (adjoin b c)).rank + k = m s)]

/-- For unbiased old letters `C_j` is the power `|G|^j`. -/
theorem unbiased [Nonempty ι] (b : ι → F) (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) (j : ℕ) :
    C b (fun _ => 0) j = (Set.ncard (group b) : ℝ)^j := by
  have : Finite (group b) := JSS.Split.group_finite hb h0
  have : Fintype (group b) := Fintype.ofFinite _
  unfold C extend
  simp only [ite_self,sum_const_zero,mul_zero,Real.exp_zero]
  rw [finsum_eq_sum_of_fintype,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  push_cast
  rfl

/-- For `k = 2` the limit is `λ⁴ C₁²/8 + λ³ C₂/6`. -/
theorem two_coefficient (lam : ℝ) (D : ℕ → ℝ) :
    expCoeff 2 (fun j => lam^(j+1) * D j / (j+1).factorial) = lam^4 * D 1^2 / 8 + lam^3 * D 2 / 6 := by
  unfold expCoeff
  rw [JSS.Split.coefficient_Icc,JSS.Split.blocks_two le_rfl]
  · simp [Nat.factorial]
    ring
  · intro j h1 h2
    have := j.isLt
    omega

end FiniteMath.Verification.LawSplitting
