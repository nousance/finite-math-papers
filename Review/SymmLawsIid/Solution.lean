module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmLawsIidProof.Rate
public import Review.SymmCatalogueProof.Limits

@[expose] public section

/-! # Independent entries at positive rank fractions

Low rank at fixed edge density and prescribed entry counts, Theorem 4.2 and the limit stated after its
proof. The bounded-torsion Freiman-Ruzsa theorem at one prime is a hypothesis. Bukh's theorem is not:
the necessity of the primitive relation is proved here. -/

noncomputable section
namespace FiniteMath.Verification.SymmLawsIid
open Matrix Finset
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def omega (s : ℝ) : ℝ := Real.sqrt (Real.logb 2 (2 * bigT s) / bigT s)

/-- The three models of Section 4: symmetric with free diagonal, symmetric with zero diagonal, and
alternating. -/
inductive Model | free | hollow | alternating

/-- The matrix with entry `l (ω (i,j))` at each position `i < j`, reflected with the transpose sign of
the model. The diagonal entry is `l (ω (i,i))` in the free model and zero in the other two. Letters
at the remaining positions are not read. -/
def matrixOf {k : ℕ} (l : Fin k → ℂ) (T : Model) {n : ℕ} (ω : Fin n × Fin n → Fin k) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i < j then l (ω (i, j))
    else if j < i then (match T with | .alternating => -l (ω (j, i)) | _ => l (ω (j, i)))
    else match T with | .free => l (ω (i, i)) | _ => 0

/-- The probability that the matrix has rank `t` (`exactRank = true`) or rank at most `t`, when the
letters at all positions are independent and the `i`-th letter has probability `p i`. -/
def prob {k : ℕ} (l : Fin k → ℂ) (p : Fin k → ℝ) (T : Model) (n t : ℕ) (exactRank : Bool) : ℝ :=
  ∑ ω : Fin n × Fin n → Fin k,
    if (if exactRank then (matrixOf l T ω).rank = t else (matrixOf l T ω).rank ≤ t) then ∏ e, p (ω e) else 0

/-- `I = -log₂ P(rk A ⋄ t)`. -/
def cost {k : ℕ} (l : Fin k → ℂ) (p : Fin k → ℝ) (T : Model) (n t : ℕ) (exactRank : Bool) : ℝ :=
  -Real.logb 2 (prob l p T n t exactRank)

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

/-- `q = max_i p_i`. -/
def top {k : ℕ} (p : Fin k → ℝ) : ℝ := ⨆ i, p i

/-- `I₀ = (M - F(n,t)) log₂ (1/q)` with `M = n(n-1)/2`. -/
def ideal {k : ℕ} (p : Fin k → ℝ) (n t : ℕ) : ℝ := ((n:ℝ)*(n-1)/2 - lead n t) * Real.logb 2 (1/top p)

/-- A primitive linear relation on the alphabet: integers of sum one with `∑ z_i l_i = 0`. -/
def Primitive {k : ℕ} (l : Fin k → ℂ) : Prop :=
  ∃ z : Fin k → ℤ, ∑ i, z i = 1 ∧ ∑ i, (z i : ℂ) * l i = 0

/-- The hypotheses of the three models: none for the free diagonal, a primitive relation for the zero
diagonal, a zero letter for alternating matrices. -/
def Eligible {k : ℕ} (l : Fin k → ℂ) : Model → Prop
  | .free => True
  | .hollow => Primitive l
  | .alternating => ∃ i, l i = 0

/-- The estimate (mass) for one rank relation at rank fractions at least `η`: with constants that depend on
`l`, `p`, `η` only, for `n ≥ n₀` and `ηn ≤ t ≤ n` the probability is positive and
`|-log₂ P(rk A ⋄ t) - (M - F(n,t)) log₂ (1/q)| ≤ K n² ω_t`. Exact odd alternating rank is excluded. -/
def Rate {k : ℕ} (l : Fin k → ℂ) (p : Fin k → ℝ) (T : Model) (exactRank : Bool) (η : ℝ) : Prop :=
  ∃ (n₀ : ℕ) (K : ℝ), ∀ n t : ℕ, n₀ ≤ n → η * n ≤ t → t ≤ n →
    (T = .alternating → exactRank = true → Even t) →
    0 < prob l p T n t exactRank ∧ |cost l p T n t exactRank - ideal p n t| ≤ K*((n:ℝ)^2*omega t)

def kind : Model → SymmLaws.Kind
  | .free => .free
  | .hollow => .hollow
  | .alternating => .alternating

theorem matrix_eq {k : ℕ} (l : Fin k → ℂ) (T : Model) {n : ℕ} (ω : Fin n × Fin n → Fin k) :
    matrixOf l T ω = SymmLaws.matrixOf l (kind T) ω := by cases T <;> rfl

theorem prob_eq {k : ℕ} (l : Fin k → ℂ) (p : Fin k → ℝ) (T : Model) (n t : ℕ) (x : Bool) :
    prob l p T n t x = SymmLaws.rankPr p l (kind T) n t x := by
  unfold prob SymmLaws.rankPr SymmLaws.pr
  exact sum_congr rfl fun ω _ => by simp only [matrix_eq]; congr

theorem le_top {k : ℕ} (p : Fin k → ℝ) (i : Fin k) : p i ≤ top p := le_ciSup (Set.finite_range p).bddAbove i

theorem exists_top {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ) : ∃ c, p c = top p := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact exists_eq_ciSup_of_finite

/-- Theorem 4.2, the estimate, in the three models and for both rank relations. -/
theorem independent (r : ℕ) [Fact r.Prime] (Cf : ℕ) (hFR : FreimanRuzsa r Cf) {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ)
    (hl : Function.Injective l) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (T : Model)
    (hT : Eligible l T) (exactRank : Bool) (η : ℝ) (η0 : 0 < η) : Rate l p T exactRank η:= by
  obtain ⟨c, hc⟩ := exists_top hk p
  have hc' : ∀ a, p a ≤ p c := fun a => by rw [hc]; exact le_top p a
  obtain ⟨n₀, K, K0, h⟩ := SymmLaws.independent_lower l hl hk hp h1 c hc' (kind T) (by
    cases T with
    | free => exact Or.inl rfl
    | hollow => exact Or.inr (Or.inr ⟨rfl, hT⟩)
    | alternating => exact Or.inr (Or.inl hT)) η0
  obtain ⟨K', K0', h'⟩ := SymmLaws.independent_upper hFR l hl hk hp h1 c hc'
  refine ⟨n₀, K + K', fun n t hn ht htn hx => ?_⟩
  obtain ⟨t2, g1, g2⟩ := h n t exactRank hn ht htn (fun h => hx (by cases T <;> simp_all [kind]))
  have g3 := h' n t (kind T) exactRank t2 htn g1
  unfold cost ideal
  rw [prob_eq, ← hc]
  refine ⟨g1, ?_⟩
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  have X0 : 0 ≤ (n:ℝ)^2*omega t := by positivity
  have X1 : (n:ℝ)*t*omega t ≤ (n:ℝ)^2*omega t := by
    have : (t:ℝ) ≤ n := by exact_mod_cast htn
    rw [pow_two]; gcongr
  have a1 : K'*((n:ℝ)*t*omega t) ≤ K'*((n:ℝ)^2*omega t) := by gcongr
  have a2 : 0 ≤ K*((n:ℝ)^2*omega t) := by positivity
  have a3 : 0 ≤ K'*((n:ℝ)^2*omega t) := by positivity
  change _ ≤ ((n:ℝ)*(n-1)/2 - lead n t) * Real.logb 2 (1/p c) + K*((n:ℝ)^2*omega t) at g2
  change ((n:ℝ)*(n-1)/2 - lead n t) * Real.logb 2 (1/p c) - K'*((n:ℝ)*t*omega t) ≤ _ at g3
  unfold SymmLaws.lg at g2 g3
  rw [abs_le]
  constructor <;> linarith

/-- Theorem 4.2, the criterion: for the hollow symmetric model and any law with support `l`, the estimate
holds at every fixed positive rank fraction if and only if the alphabet has a primitive relation. This
is true for each of the two rank relations. -/
theorem criterion (r : ℕ) [Fact r.Prime] (Cf : ℕ) (hFR : FreimanRuzsa r Cf) {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ)
    (hl : Function.Injective l) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (exactRank : Bool) :
    (∀ η : ℝ, 0 < η → Rate l p .hollow exactRank η) ↔ Primitive l:= by
  refine ⟨fun h => ?_, fun h η η0 => independent r Cf hFR hk l hl p hp h1 .hollow h exactRank η η0⟩
  by_contra hz
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨n₀, K, hK⟩ := h (1/(4*k)) (by positivity)
  have e : n₀ + 1 ≤ 4*k*(n₀+1) := Nat.le_mul_of_pos_left _ (by omega)
  have := (hK (4*k*(n₀+1)) (n₀+1) (by omega) (by push_cast; field_simp; exact le_rfl) e (fun h => by cases h)).1
  rw [prob_eq] at this
  refine this.ne' (SymmLaws.nothing l hz p ?_ exactRank)
  have : 1 ≤ k*(n₀+1) := Nat.mul_pos (by omega) (by omega)
  have e2 : 4*k*(n₀+1) = 4*(k*(n₀+1)) := by ring
  omega

/-- The obstruction behind the necessity, attributed to Bukh in the text: a square matrix of order `n`
with zero diagonal, off-diagonal entries in an alphabet of `k` letters without a primitive relation, and
rank at most `t` has `n ≤ k(t+1)`. No symmetry is assumed. -/
theorem obstruction {k : ℕ} (hk : 1 ≤ k) (l : Fin k → ℂ) (hl : ¬ Primitive l) (n t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (h0 : ∀ i, A i i = 0) (hA : ∀ i j, i ≠ j → A i j ∈ Set.range l) (hr : A.rank ≤ t) : n ≤ k*(t+1):= by
  by_contra h
  refine hl (SymmLaws.obstruct l A h0 (fun i j hij => ?_) hr ?_)
  · obtain ⟨s, hs⟩ := hA i j hij; exact ⟨s, hs.symm⟩
  · rw [Nat.mul_add] at h; omega

/-- The limiting cost per `n²` when `t/n → ρ > 0`. -/
theorem limiting_cost (r : ℕ) [Fact r.Prime] (Cf : ℕ) (hFR : FreimanRuzsa r Cf) {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ)
    (hl : Function.Injective l) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (T : Model)
    (hT : Eligible l T) (exactRank : Bool) (ρ : ℝ) (ρ0 : 0 < ρ) (t : ℕ → ℕ) (htn : ∀ n, t n ≤ n)
    (ht : Filter.Tendsto (fun n => (t n : ℝ)/n) Filter.atTop (nhds ρ))
    (he : T = .alternating → exactRank = true → ∀ n, Even (t n)) :
    Filter.Tendsto (fun n => cost l p T n (t n) exactRank / (n:ℝ)^2) Filter.atTop
      (nhds (Real.logb 2 (1/top p) * min ((1-ρ^2)/2) ((1-ρ/2)^2/2))):= by
  obtain ⟨n₀, K, hK⟩ := independent r Cf hFR hk l hl p hp h1 T hT exactRank (ρ/2) (by positivity)
  have tt : Filter.Tendsto t Filter.atTop Filter.atTop := by
    have h2 : Filter.Tendsto (fun n : ℕ => (t n : ℝ)/n * n) Filter.atTop Filter.atTop :=
      ht.pos_mul_atTop ρ0 tendsto_natCast_atTop_atTop
    refine tendsto_natCast_atTop_iff.1 (Filter.Tendsto.congr' ?_ h2)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have w : Filter.Tendsto (fun n => K * omega (t n)) Filter.atTop (nhds 0) := by
    have := (SymmCount.omega_tendsto.comp tt).const_mul K
    rw [mul_zero] at this; exact this
  have main : Filter.Tendsto (fun n : ℕ => ((1 - 1/(n:ℝ))/2 - max (((t n:ℝ)/n)^2/2) ((t n:ℝ)/n/2 - ((t n:ℝ)/n)^2/8)) * Real.logb 2 (1/top p))
      Filter.atTop (nhds (((1-0)/2 - max (ρ^2/2) (ρ/2 - ρ^2/8)) * Real.logb 2 (1/top p))) := by
    refine Filter.Tendsto.mul_const _ (Filter.Tendsto.sub ?_ (Filter.Tendsto.max ((ht.pow 2).div_const 2) ((ht.div_const 2).sub ((ht.pow 2).div_const 8))))
    exact (tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).div_const 2
  have lim : ((1-0)/2 - max (ρ^2/2) (ρ/2 - ρ^2/8)) * Real.logb 2 (1/top p) = Real.logb 2 (1/top p) * min ((1-ρ^2)/2) ((1-ρ/2)^2/2) := by
    rw [mul_comm]; congr 1
    rw [show (1-ρ^2)/2 = (1-0)/2 - ρ^2/2 by ring, show (1-ρ/2)^2/2 = (1-0)/2 - (ρ/2 - ρ^2/8) by ring, min_sub_sub_left]
  rw [lim] at main
  refine (tendsto_of_tendsto_of_dist main (squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ w))
  filter_upwards [Filter.eventually_ge_atTop (max n₀ 1), ht.eventually (lt_mem_nhds (show ρ/2 < ρ by linarith))] with n hn hr
  have n1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  have h2 := (hK n (t n) ((le_max_left _ _).trans hn) (by rw [lt_div_iff₀ n0] at hr; exact hr.le) (htn n) (fun a b => he a b n)).2
  have e1 : ((1 - 1/(n:ℝ))/2 - max (((t n:ℝ)/n)^2/2) ((t n:ℝ)/n/2 - ((t n:ℝ)/n)^2/8)) * Real.logb 2 (1/top p) = ideal p n (t n) / (n:ℝ)^2 := by
    have : max (((t n:ℝ)/n)^2/2) ((t n:ℝ)/n/2 - ((t n:ℝ)/n)^2/8) = lead n (t n) / (n:ℝ)^2 := by
      unfold lead
      rw [← max_div_div_right (by positivity)]
      congr 1 <;> field_simp
    rw [this]; unfold ideal; field_simp
  rw [e1, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < (n:ℝ)^2 by positivity), div_le_iff₀ (by positivity), abs_sub_comm]
  linarith

/-- The other direction in Section 7: `I ≥ I₀ - O(n t ω_t)` for all `2 ≤ t ≤ n`, every model and both rank
relations, whenever the probability is positive (otherwise `I` is infinite). -/
theorem cost_lower (r : ℕ) [Fact r.Prime] (Cf : ℕ) (hFR : FreimanRuzsa r Cf) {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ)
    (hl : Function.Injective l) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) :
    ∃ K : ℝ, ∀ (n t : ℕ) (T : Model) (exactRank : Bool), 2 ≤ t → t ≤ n → 0 < prob l p T n t exactRank →
      ideal p n t - K*((n:ℝ)*t*omega t) ≤ cost l p T n t exactRank:= by
  obtain ⟨c, hc⟩ := exists_top hk p
  obtain ⟨K, -, h⟩ := SymmLaws.independent_upper hFR l hl hk hp h1 c (fun a => by rw [hc]; exact le_top p a)
  refine ⟨K, fun n t T x h2 htn hP => ?_⟩
  rw [prob_eq] at hP
  have := h n t (kind T) x h2 htn hP
  unfold cost ideal
  rw [prob_eq, ← hc]
  exact this

end FiniteMath.Verification.SymmLawsIid
