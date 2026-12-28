module

public import Review.LostTypicalProof.Nearby
public import Review.LostTypicalProof.Generic
public import Review.LostTypicalProof.Laws
public import Review.LostTypesProof.Sizes

@[expose] public section

/-!
# Polynomials of bounded weight in e₂, ..., e_b, and what they decide
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

variable {r : ℕ}

/-- The values e₂(p), ..., e_b(p) for b = r+1 slots. -/
def place (p : Fin (r+1) → ℝ) (i : Fin r) : ℝ :=
  MvPolynomial.eval p (MvPolynomial.esymm (Fin (r+1)) ℝ (i+2))

/-- The weight of a monomial in e₂, ..., e_b. -/
def mass (m : Fin r →₀ ℕ) : ℕ := ∑ i, m i * ((i:ℕ)+2)

/-- The functions given by polynomials of weight at most n. -/
def low (r n : ℕ) : Submodule ℝ ((Fin r → ℝ) → ℝ) where
  carrier := {f | ∃ Q : MvPolynomial (Fin r) ℝ, (∀ m ∈ Q.support, mass m ≤ n) ∧
    ∀ e, f e = MvPolynomial.eval e Q}
  add_mem' := by
    rintro f g ⟨P, dP, eP⟩ ⟨Q, dQ, eQ⟩
    refine ⟨P + Q, fun m hm => ?_, fun e => by simp [eP, eQ]⟩
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact dP m h
    · exact dQ m h
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c f ⟨P, dP, eP⟩
    exact ⟨c • P, fun m hm => dP m (MvPolynomial.support_smul hm), fun e => by simp [eP]⟩

theorem low_mono {m n : ℕ} (h : m ≤ n) : low r m ≤ low r n := by
  rintro f ⟨Q, dQ, eQ⟩
  exact ⟨Q, fun k hk => (dQ k hk).trans h, eQ⟩

theorem low_const (n : ℕ) (c : ℝ) : (fun _ => c) ∈ low r n := by
  refine ⟨MvPolynomial.C c, fun m hm => ?_, by simp⟩
  have := MvPolynomial.support_monomial_subset (s := (0 : Fin r →₀ ℕ)) (a := c) hm
  rw [Finset.mem_singleton.mp this]
  simp [mass]

theorem low_coord (i : Fin r) : (fun e => e i) ∈ low r (i+2) := by
  refine ⟨MvPolynomial.X i, fun m hm => ?_, by simp⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [mass, Finsupp.single_apply]

theorem low_mul {m n : ℕ} {f g : (Fin r → ℝ) → ℝ} (hf : f ∈ low r m) (hg : g ∈ low r n) :
    (fun e => f e * g e) ∈ low r (m+n) := by
  obtain ⟨P, dP, eP⟩ := hf
  obtain ⟨Q, dQ, eQ⟩ := hg
  refine ⟨P * Q, fun k hk => ?_, fun e => by simp [eP, eQ]⟩
  obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hk)
  have : mass (a + c) = mass a + mass c := by
    simp [mass, add_mul, Finset.sum_add_distrib]
  rw [this]
  exact add_le_add (dP a ha) (dQ c hc)

theorem low_pow {n : ℕ} {f : (Fin r → ℝ) → ℝ} (hf : f ∈ low r n) (k : ℕ) :
    (fun e => f e ^ k) ∈ low r (k*n) := by
  induction k with
  | zero => simpa using low_const (r := r) 0 1
  | succ k ih =>
    have := low_mul ih hf
    simpa [pow_succ, Nat.succ_mul] using this

theorem low_prod {ι : Type*} (s : Finset ι) {n : ι → ℕ} {f : ι → (Fin r → ℝ) → ℝ}
    (hf : ∀ i ∈ s, f i ∈ low r (n i)) : (fun e => ∏ i ∈ s, f i e) ∈ low r (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simpa using low_const (r := r) 0 1
  | insert a s ha ih =>
    have := low_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.prod_insert ha, Finset.sum_insert ha] using this

theorem low_sum {ι : Type*} (s : Finset ι) {n : ℕ} {f : ι → (Fin r → ℝ) → ℝ}
    (hf : ∀ i ∈ s, f i ∈ low r n) : (fun e => ∑ i ∈ s, f i e) ∈ low r n := by
  have := (low r n).sum_mem hf
  convert this using 1
  funext e
  simp

/-- A polynomial in one coordinate. -/
theorem low_poly (i : Fin r) (q : Polynomial ℝ) :
    (fun e => q.eval (e i)) ∈ low r (q.natDegree * (i+2)) := by
  simp only [Polynomial.eval_eq_sum_range]
  refine low_sum _ fun k hk => ?_
  have h1 := low_mono (Nat.mul_le_mul_right (i.1+2) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    (low_pow (low_coord i) k)
  exact (low r _).smul_mem (q.coeff k) h1

theorem coords_succ (p : Fin (r+1) → ℝ) (i : Fin r) : coords p i.succ = place p i := by
  simp only [coords, place, Fin.val_succ]

theorem coords_eq (p : Simplex (Fin (r+1))) : coords p.1 = Fin.cons 1 (place p.1) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [coords_zero p 0 rfl, Fin.cons_zero]
  · rw [coords_succ, Fin.cons_succ]

theorem place_inj {p q : Simplex (Fin (r+1))} (h : place p.1 = place q.1) :
    typeOf ⊤ p = typeOf ⊤ q :=
  coords_inj (by rw [coords_eq, coords_eq, h])

theorem place_type {p q : Simplex (Fin (r+1))} (h : typeOf ⊤ p = typeOf ⊤ q) :
    place p.1 = place q.1 := by
  obtain ⟨σ, _, hσ⟩ := Quotient.exact h
  have e : q.1 = p.1 ∘ σ := funext fun i => (hσ i).symm
  funext i
  rw [place, place, e, ← MvPolynomial.eval_rename, MvPolynomial.esymm_isSymmetric (Fin (r+1)) ℝ _ σ]

abbrev One (r : ℕ) := Types (⊤ : Subgroup (Equiv.Perm (Fin (r+1))))

theorem shown_low {n : ℕ} {f : C(One r, ℝ)} (hf : f ∈ shown ⊤ n) :
    ∃ g ∈ low r n, ∀ p, f (typeOf ⊤ p) = g (place p.1) := by
  obtain ⟨Q, hQ, e⟩ := shown_coords hf
  refine ⟨fun y => MvPolynomial.eval (Fin.cons 1 y) Q, ?_, fun p => by rw [e, coords_eq]⟩
  simp only [MvPolynomial.eval_eq']
  refine low_sum _ fun m hm => (low r n).smul_mem (Q.coeff m) ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, one_pow, one_mul, Fin.cons_succ]
  refine low_mono ?_ (low_prod univ fun i _ => low_pow (low_coord i) (m i.succ))
  refine le_trans ?_ (hQ m hm)
  rw [weight, Fin.sum_univ_succ]
  refine le_trans (le_of_eq ?_) (Nat.le_add_left _ _)
  simp

theorem low_shown {n : ℕ} {g : (Fin r → ℝ) → ℝ} (hg : g ∈ low r n) :
    ∃ f ∈ shown (⊤ : Subgroup (Equiv.Perm (Fin (r+1)))) n, ∀ p, f (typeOf ⊤ p) = g (place p.1) := by
  obtain ⟨Q, hQ, e⟩ := hg
  obtain ⟨f, hf, ef⟩ := coords_shown (b := r+1) (n := n) (MvPolynomial.rename Fin.succ Q) (by
    intro m hm
    rw [MvPolynomial.support_rename_of_injective (Fin.succ_injective r)] at hm
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
    refine le_trans (le_of_eq ?_) (hQ m' hm')
    rw [weight, Fin.sum_univ_succ, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    simp only [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective r), mass, Fin.val_succ, zero_mul,
      zero_add])
  refine ⟨f, hf, fun p => ?_⟩
  rw [ef, e, MvPolynomial.eval_rename]
  rfl

/-- Near the coordinates of a vector with different positive entries all values occur. -/
theorem place_nearby (p : Simplex (Fin (r+1))) (inj : Function.Injective p.1)
    (pos : ∀ i, 0 < p.1 i) : ∀ᶠ e in 𝓝 (place p.1), ∃ q : Simplex (Fin (r+1)), place q.1 = e := by
  have c : Continuous fun e : Fin r → ℝ => (Fin.cons 1 e : Fin (r+1) → ℝ) :=
    continuous_pi fun i => Fin.cases (by simpa using continuous_const)
      (fun i => by simpa using continuous_apply i) i
  have := (c.tendsto (place p.1)).eventually (by rw [← coords_eq]; exact nearby p inj pos)
  filter_upwards [this] with e he
  obtain ⟨q, hq⟩ := he fun i hi => by
    have : i = 0 := Fin.ext hi
    rw [this, Fin.cons_zero]
  refine ⟨q, funext fun i => ?_⟩
  rw [← coords_succ, hq, Fin.cons_succ]

/-- Groups of size n tell the mixture from every other law. -/
def identifies {ι : Type*} [Fintype ι] (G : Subgroup (Equiv.Perm ι)) (n : ℕ)
    (μ : Measure (Types G)) : Prop :=
  ∀ ν : Measure (Types G), IsProbabilityMeasure ν →
    (∀ x : Fin n → ι, ∫ t, chance G x t ∂ν = ∫ t, chance G x t ∂μ) → ν = μ

end FiniteMath.LostTypical
