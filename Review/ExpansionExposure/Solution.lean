module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Auxiliary witnesses and exposure of a fixed set of columns

For every eligible sample there is one witness selected before the auxiliary
draw. Conversely, after fixing the auxiliary draw, each candidate exposes
its own prescribed coordinates. The exposed values determine the possible
tests on the remaining coordinates. A covering event may select a successful
candidate using the entire sample. The upper bound pays for all candidates.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionIndex.Exposure

open Finset
open scoped Classical

variable {Ω W Z : Type*}

/-- A probability law on a finite type. -/
def IsLaw [Fintype Ω] (μ : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Mass of an event under finite real weights. -/
def mass [Fintype Ω] (μ : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x, if E x then μ x else 0

/-- A sample is eligible if it admits a witness in the specified class. -/
def eligible (witness : Ω → W → Prop) (x : Ω) : Prop :=
  ∃ w, witness x w

/-- At least one witness for the sample is represented by the auxiliary draw. -/
def represented (witness : Ω → W → Prop) (hit : W → Z → Prop) (x : Ω) (z : Z) : Prop :=
  ∃ w, witness x w ∧ hit w z

/-- A different product decomposition can be used for each candidate. -/
def IsProduct {U V : Type*} [Fintype U] [Fintype V] (μ : Ω → ℝ)
    (e : Ω ≃ U × V) (p : U → ℝ) (q : V → ℝ) : Prop :=
  IsLaw p ∧ IsLaw q ∧ ∀ x, μ x = p (e x).1 * q (e x).2

/-- The first predicate sees only the exposed part. The exposed value
determines the second predicate on the fresh part. -/
def passes {U V : Type*} (e : Ω ≃ U × V) (early : U → Prop)
    (late : U → V → Prop) (x : Ω) : Prop :=
  early (e x).1 ∧ late (e x).1 (e x).2

variable [Fintype Ω]

private theorem mass_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (E : Ω → Prop) :
    0 ≤ mass μ E := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact hμ.1 x
  · exact le_rfl

private theorem mass_mono {μ : Ω → ℝ} (hμ : IsLaw μ) {E F : Ω → Prop}
    (h : ∀ x, E x → F x) : mass μ E ≤ mass μ F := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : E x
  · simp [hx, h x hx]
  · rw [ite_eq_right hx]
    split
    · exact hμ.1 x
    · exact le_rfl

private theorem mass_cover {T : Type*} {μ : Ω → ℝ} (hμ : IsLaw μ)
    (s : Finset T) (F : T → Ω → Prop) :
    mass μ (fun x => ∃ t ∈ s, F t x) ≤ ∑ t ∈ s, mass μ (F t) := by
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hn (t : T) (_ : t ∈ s) : 0 ≤ if F t x then μ x else 0 := by
    split
    · exact hμ.1 x
    · exact le_rfl
  by_cases he : ∃ t ∈ s, F t x
  · rw [ite_eq_left he]
    obtain ⟨t, ht, hx⟩ := he
    simpa only [ite_eq_left hx] using single_le_sum hn ht
  · rw [ite_eq_right he]
    exact sum_nonneg hn

private theorem mass_exists {T : Type*} [Fintype T] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (F : T → Ω → Prop) :
    mass μ (fun x => ∃ t, F t x) ≤ ∑ t, mass μ (F t) := by
  simpa only [mem_univ, true_and] using mass_cover hμ univ F

/-- A fixed witness can depend on the sample but must give a lower bound
over the whole independent auxiliary law. No factor for counting witnesses
appears on the lower side. -/
theorem auxiliary_lower [Fintype Z] (μ : Ω → ℝ) (ν : Z → ℝ)
    (witness : Ω → W → Prop) (hit : W → Z → Prop) (L : ℝ)
    (hμ : IsLaw μ) (hν : IsLaw ν)
    (hchoose : ∀ x, eligible witness x → ∃ w, witness x w ∧ L ≤ mass ν (hit w)) :
    mass μ (eligible witness) * L ≤
      ∑ z, ν z * mass μ (fun x => represented witness hit x z) := by
  have hswap : (∑ z, ν z * mass μ (fun x => represented witness hit x z)) =
      ∑ x, μ x * mass ν (represented witness hit x) := by
    simp only [mass, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
    by_cases h : represented witness hit x z <;> simp [h, mul_comm]
  rw [hswap, mass, sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : eligible witness x
  · rw [ite_eq_left hx]
    obtain ⟨w, hw, hL⟩ := hchoose x hx
    refine mul_le_mul_of_nonneg_left (hL.trans ?_) (hμ.1 x)
    exact mass_mono hν fun z hz => ⟨w, hw, hz⟩
  · rw [ite_eq_right hx, zero_mul]
    exact mul_nonneg (hμ.1 x) (mass_nonneg hν _)

/-- For a fixed split, only exposed values passing the early test need
a bound on the fresh test. This includes exposed values of mass zero. -/
theorem split_bound {U V : Type*} [Fintype U] [Fintype V]
    (μ : Ω → ℝ) (e : Ω ≃ U × V) (p : U → ℝ) (q : V → ℝ)
    (early : U → Prop) (late : U → V → Prop) (b : ℝ)
    (hprod : IsProduct μ e p q)
    (hlate : ∀ u, early u → mass q (late u) ≤ b) :
    mass μ (passes e early late) ≤ mass p early * b := by
  let f (y : U × V) : ℝ := if early y.1 ∧ late y.1 y.2 then p y.1 * q y.2 else 0
  calc
    mass μ (passes e early late) = ∑ y, f y := by
      unfold mass
      refine Fintype.sum_equiv e _ f fun x => ?_
      simp only [passes, f, hprod.2.2 x]
    _ ≤ mass p early * b := by
      rw [Fintype.sum_prod_type, mass, sum_mul]
      refine sum_le_sum fun u _ => ?_
      by_cases hu : early u
      · simpa [f, hu, mass, mul_sum] using
          mul_le_mul_of_nonneg_left (hlate u hu) (hprod.1.1 u)
      · simp [f, hu]

variable {I : Type*} [Fintype I]

/-- Charge represented samples in both directions. For every fixed auxiliary
draw and split, the sum of the masses of the early tests counts all passing
labels with multiplicity. Each passing label may choose its late test from
the exposed values alone. The covering implication may use the entire sample
to identify a successful split and label. -/
theorem exposure_bound [Fintype Z] {U V G : I → Type*}
    [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (G i)]
    (μ : Ω → ℝ) (ν : Z → ℝ) (witness : Ω → W → Prop) (hit : W → Z → Prop)
    (e : ∀ i, Ω ≃ U i × V i) (p : ∀ i, U i → ℝ) (q : ∀ i, V i → ℝ)
    (early : Z → ∀ i, G i → U i → Prop) (late : Z → ∀ i, G i → U i → V i → Prop)
    (L : ℝ) (a b : I → ℝ)
    (hμ : IsLaw μ) (hν : IsLaw ν) (hprod : ∀ i, IsProduct μ (e i) (p i) (q i))
    (hchoose : ∀ x, eligible witness x → ∃ w, witness x w ∧ L ≤ mass ν (hit w))
    (hcover : ∀ x z, represented witness hit x z →
      ∃ i g, passes (e i) (early z i g) (late z i g) x)
    (hearly : ∀ z i, (∑ g, mass (p i) (early z i g)) ≤ a i)
    (hb : ∀ i, 0 ≤ b i)
    (hlate : ∀ z i g u, early z i g u → mass (q i) (late z i g u) ≤ b i) :
    mass μ (eligible witness) * L ≤ ∑ i, a i * b i := by
  have hpoint (z : Z) :
      mass μ (fun x => represented witness hit x z) ≤ ∑ i, a i * b i := by
    let test (i : I) (g : G i) := passes (e i) (early z i g) (late z i g)
    have hm : mass μ (fun x => represented witness hit x z) ≤
        mass μ (fun x => ∃ i g, test i g x) :=
      mass_mono hμ fun x hx => hcover x z hx
    refine hm.trans ((mass_exists hμ (fun i x => ∃ g, test i g x)).trans ?_)
    refine sum_le_sum fun i _ => (mass_exists hμ (test i)).trans ?_
    calc
      (∑ g, mass μ (test i g)) ≤ ∑ g, mass (p i) (early z i g) * b i :=
        sum_le_sum fun g _ => split_bound μ (e i) (p i) (q i) (early z i g)
          (late z i g) (b i) (hprod i) (hlate z i g)
      _ ≤ a i * b i := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hearly z i) (hb i)
  refine (auxiliary_lower μ ν witness hit L hμ hν hchoose).trans ?_
  calc
    _ ≤ ∑ z, ν z * (∑ i, a i * b i) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint z) (hν.1 z)
    _ = _ := by rw [← sum_mul, hν.2, one_mul]

variable {Y : Type*}

/-- Independent copies of the one-column law on a finite coordinate set. -/
def iid (p : Y → ℝ) (J : Type*) [Fintype J] (x : J → Y) : ℝ :=
  ∏ j, p (x j)

/-- The two injections of the sum into the original coordinate type
specify the exposed positions and their complement before seeing the sample. -/
def splitCoords (Y : Type*) {J H R : Type*} (e : H ⊕ R ≃ J) :
    (J → Y) ≃ (H → Y) × (R → Y) :=
  (e.symm.arrowCongr (Equiv.refl Y)).trans (Equiv.sumArrowEquivProdArrow H R Y)

variable [Fintype Y]

private theorem iid_law (p : Y → ℝ) (hp : IsLaw p) (J : Type*) [Fintype J] [DecidableEq J] :
    IsLaw (iid p J) := by
  refine ⟨fun x => prod_nonneg fun j _ => hp.1 (x j), ?_⟩
  unfold iid
  rw [← Fintype.prod_sum (κ := fun _ : J => Y) (fun _ => p)]
  simp [hp.2]

/-- Under any fixed relabeling of the iid coordinates, the exposed and
remaining coordinates have their respective product laws independently. -/
theorem iid_split {J H R : Type*} [Fintype J] [Fintype H] [Fintype R]
    [DecidableEq H] [DecidableEq R]
    (p : Y → ℝ) (hp : IsLaw p) (e : H ⊕ R ≃ J) :
    IsProduct (iid p J) (splitCoords Y e) (iid p H) (iid p R) := by
  refine ⟨iid_law p hp H, iid_law p hp R, fun x => ?_⟩
  change (∏ j, p (x j)) =
    (∏ h, p (x (e (.inl h)))) * ∏ r, p (x (e (.inr r)))
  rw [← e.prod_comp (fun j => p (x j))]
  exact Fintype.prod_sum_type (fun k => p (x (e k)))

/-- A fixed test at each coordinate costs the product of the individual masses. -/
theorem iid_all (p : Y → ℝ) (J : Type*) [Fintype J] [DecidableEq J] (test : J → Y → Prop) :
    mass (iid p J) (fun x => ∀ j, test j (x j)) = ∏ j, mass p (test j) := by
  unfold mass iid
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ j, test j (x j)
  · rw [ite_eq_left h]
    exact prod_congr rfl fun j _ => (ite_eq_left (h j)).symm
  · obtain ⟨j, hj⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm

private theorem iid_all_le {J : Type*} [Fintype J] [DecidableEq J] {p : Y → ℝ} (hp : IsLaw p)
    (test : J → Y → Prop) {a : ℝ} (htest : ∀ j, mass p (test j) ≤ a) :
    mass (iid p J) (fun x => ∀ j, test j (x j)) ≤ a ^ Fintype.card J := by
  rw [iid_all]
  calc
    _ ≤ ∏ _ : J, a := prod_le_prod₀ (fun _ _ => mass_nonneg hp _) (fun j _ => htest j)
    _ = _ := by simp

/-- For each trial we may choose one family of necessary tests. That choice
is outside the universal quantifier over the fresh sample. -/
theorem trials_bound {T J : Type*} [Fintype J] [DecidableEq J] (p : Y → ℝ) (hp : IsLaw p)
    (trials : Finset T) (finish : T → (J → Y) → Prop) (d : ℕ) (b : ℝ)
    (hd : trials.card ≤ d) (hb : 0 ≤ b)
    (htest : ∀ t ∈ trials, ∃ test : J → Y → Prop,
      (∀ j, mass p (test j) ≤ b) ∧ ∀ v, finish t v → ∀ j, test j (v j)) :
    mass (iid p J) (fun v => ∃ t ∈ trials, finish t v) ≤ (d : ℝ) * b ^ Fintype.card J := by
  have hq := iid_law p hp J
  calc
    _ ≤ ∑ t ∈ trials, mass (iid p J) (finish t) := mass_cover hq trials finish
    _ ≤ ∑ _t ∈ trials, b ^ Fintype.card J := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨test, hsmall, hneed⟩ := htest t ht
      exact (mass_mono hq hneed).trans (iid_all_le hp test hsmall)
    _ = (trials.card : ℝ) * b ^ Fintype.card J := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (pow_nonneg hb _)

/-- Each split fixes a set of columns to expose. Each label supplies one
test per exposed column. Only after those values are known may one enumerate
the late trials and choose one necessary test per fresh column and trial.
The final cost counts all splits, all labels and the number of trials,
but no further factor for the number of ways to choose a necessary test. -/
theorem iid_exposure_bound {J T : Type*} [Fintype J] [DecidableEq J] [Fintype Z]
    {H R G : I → Type*} [∀ i, Fintype (H i)] [∀ i, Fintype (R i)] [∀ i, Fintype (G i)]
    (p : Y → ℝ) (ν : Z → ℝ) (witness : (J → Y) → W → Prop) (hit : W → Z → Prop)
    (e : ∀ i, H i ⊕ R i ≃ J)
    (early : Z → ∀ i, G i → H i → Y → Prop)
    (trials : Z → ∀ i, G i → (H i → Y) → Finset T)
    (finish : Z → ∀ i, G i → (H i → Y) → T → (R i → Y) → Prop)
    (L : ℝ) (a b : I → ℝ) (d : I → ℕ)
    (hp : IsLaw p) (hν : IsLaw ν)
    (hchoose : ∀ x, eligible witness x → ∃ w, witness x w ∧ L ≤ mass ν (hit w))
    (hcover : ∀ x z, represented witness hit x z →
      ∃ i g, passes (splitCoords Y (e i)) (fun u => ∀ j, early z i g j (u j))
        (fun u v => ∃ t ∈ trials z i g u, finish z i g u t v) x)
    (hearly : ∀ z i g j, mass p (early z i g j) ≤ a i)
    (hd : ∀ z i g (u : H i → Y), (∀ j, early z i g j (u j)) → (trials z i g u).card ≤ d i)
    (hb : ∀ i, 0 ≤ b i)
    (htest : ∀ z i g (u : H i → Y), (∀ j, early z i g j (u j)) →
      ∀ t ∈ trials z i g u, ∃ test : R i → Y → Prop,
        (∀ j, mass p (test j) ≤ b i) ∧ ∀ v, finish z i g u t v → ∀ j, test j (v j)) :
    mass (iid p J) (eligible witness) * L ≤
      ∑ i, ((Fintype.card (G i) : ℝ) * a i ^ Fintype.card (H i)) *
        ((d i : ℝ) * b i ^ Fintype.card (R i)) := by
  refine exposure_bound (iid p J) ν witness hit (fun i => splitCoords Y (e i))
    (fun i => iid p (H i)) (fun i => iid p (R i))
    (fun z i (g : G i) u => ∀ j, early z i g j (u j))
    (fun z i g u v => ∃ t ∈ trials z i g u, finish z i g u t v)
    L (fun i => (Fintype.card (G i) : ℝ) * a i ^ Fintype.card (H i))
    (fun i => (d i : ℝ) * b i ^ Fintype.card (R i))
    (iid_law p hp J) hν (fun i => iid_split p hp (e i)) hchoose hcover ?_ ?_ ?_
  · intro z i
    calc
      _ ≤ ∑ _g : G i, a i ^ Fintype.card (H i) :=
        sum_le_sum fun g _ => iid_all_le hp (early z i g) (hearly z i g)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  · exact fun i => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hb i) _)
  · intro z i g u hu
    exact trials_bound p hp (trials z i g u) (finish z i g u) (d i) (b i)
      (hd z i g u hu) (hb i) (htest z i g u hu)

#print axioms auxiliary_lower
#print axioms split_bound
#print axioms exposure_bound
#print axioms iid_split
#print axioms iid_all
#print axioms trials_bound
#print axioms iid_exposure_bound

end FiniteMath.Review.ExpansionIndex.Exposure
end
