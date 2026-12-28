module

public import Review.SymmNamingProof.WeakBox
public import Review.SymmCountCollisionProof.Collision
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Integer growth (display `qr-growth` of Paper 11, in the form used by Theorem 10.1)

Sums of `M (1 + p + ⋯ + p^(J-1))` members of `Z ⊆ ℤ^d` number at least
`(2^((1-θ) d log₂ p - 8 M))^J`, by base-`p` digits. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset Module FiniteMath.SymmCount
open scoped Classical Pointwise

variable {s d : ℕ}

theorem sums_add {V : Type} [AddCommMonoid V] {m n : ℕ} {Z : Finset V} {a b : V}
    (ha : a ∈ sums m Z) (hb : b ∈ sums n Z) : a + b ∈ sums (m+n) Z := by
  obtain ⟨f, hf, rfl⟩ := mem_sums.mp ha
  obtain ⟨g, hg, rfl⟩ := mem_sums.mp hb
  refine mem_sums.mpr ⟨Fin.append f g, fun j => ?_, by rw [Fin.sum_univ_add]; simp⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left]; exact hf j
  · rw [Fin.append_right]; exact hg j

theorem sums_zero {V : Type} [AddCommMonoid V] {Z : Finset V} : (0:V) ∈ sums 0 Z :=
  mem_sums.mpr ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩

theorem sums_nsmul {V : Type} [AddCommMonoid V] {m : ℕ} {Z : Finset V} {a : V}
    (ha : a ∈ sums m Z) (k : ℕ) : k • a ∈ sums (k*m) Z := by
  induction k with
  | zero => rw [zero_smul, zero_mul]; exact sums_zero
  | succ k ih => rw [succ_nsmul, Nat.succ_mul]; exact sums_add ih ha

/-- Reduction modulo `p`. -/
def red (p d : ℕ) : (Fin d → ℤ) →+ (Fin d → ZMod p) where
  toFun v i := (v i : ZMod p)
  map_zero' := by funext i; simp
  map_add' v w := by funext i; simp

theorem red_nsmul (p : ℕ) (v : Fin d → ℤ) : red p d (p • v) = 0 := by
  funext i; simp [red]

theorem red_surjective (p d : ℕ) : Function.Surjective (red p d) := by
  intro w
  choose v hv using fun i => ZMod.intCast_surjective (w i)
  exact ⟨v, funext hv⟩

variable {p : ℕ} [Fact p.Prime]

/-- Number of summands for `J` digits. -/
def geo (p M : ℕ) : ℕ → ℕ
  | 0 => 0
  | J+1 => M + p * geo p M J

theorem geo_le (M J : ℕ) : geo p M J + M ≤ M * p ^ J := by
  have hp := (Fact.out : p.Prime).two_le
  induction J with
  | zero => simp [geo]
  | succ J ih =>
    calc geo p M (J+1) + M ≤ p * (geo p M J + M) := by
          change M + p * geo p M J + M ≤ _
          rw [mul_add]; nlinarith
      _ ≤ p * (M * p^J) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem digits (Z : Finset (Fin d → ℤ)) (M J : ℕ) :
    ((sums M Z).image (red p d)).card ^ J ≤ (sums (geo p M J) Z).card := by
  have hp := (Fact.out : p.Prime).pos
  induction J with
  | zero =>
    rw [pow_zero]
    exact Finset.card_pos.mpr ⟨0, sums_zero⟩
  | succ J ih =>
    set R := (sums M Z).image (red p d)
    have h0 : ∀ x : R, ∃ r ∈ sums M Z, red p d r = x.1 := fun x => Finset.mem_image.mp x.2
    choose r hr hr' using h0
    let F : R × (Fin d → ℤ) → (Fin d → ℤ) := fun q => r q.1 + p • q.2
    have hinj : Function.Injective F := by
      rintro ⟨x, t⟩ ⟨x', t'⟩ h
      have h1 := congrArg (red p d) h
      simp only [F, map_add, red_nsmul, add_zero, hr'] at h1
      have h2 : x = x' := Subtype.ext h1
      subst h2
      have h3 : p • t = p • t' := add_left_cancel h
      have h4 : t = t' := by
        funext i
        have := congrFun h3 i
        simp only [Pi.smul_apply, nsmul_eq_mul] at this
        exact mul_left_cancel₀ (by exact_mod_cast hp.ne') this
      rw [h4]
    calc R.card ^ (J+1) = R.card * R.card^J := by ring
      _ ≤ R.card * (sums (geo p M J) Z).card := Nat.mul_le_mul_left _ ih
      _ = ((univ : Finset R) ×ˢ sums (geo p M J) Z).card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_coe]
      _ ≤ _ := by
          refine Finset.card_le_card_of_injOn F ?_ hinj.injOn
          rintro ⟨x, t⟩ hq
          exact sums_add (hr x) (sums_nsmul (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2 p)

theorem sumLaw_support (Z : Finset (Fin d → ℤ)) (μ : (Fin d → ZMod p) → ℝ)
    (hZ : ∀ x, μ x ≠ 0 → x ∈ Z.image (red p d)) (m : ℕ) :
    ∀ x, sumLaw μ m x ≠ 0 → x ∈ (sums m Z).image (red p d) := by
  induction m with
  | zero =>
    intro x hx
    have : x = 0 := by by_contra h; exact hx (by simp [sumLaw, h])
    rw [this]
    exact Finset.mem_image.mpr ⟨0, sums_zero, map_zero _⟩
  | succ m ih =>
    intro z hz
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ x, μ x * sumLaw μ m (z - x) ≠ 0 from hz)
    obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp (hZ x (left_ne_zero_of_mul hx))
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp (ih _ (right_ne_zero_of_mul hx))
    have ha1 : a ∈ sums 1 Z := mem_sums.mpr ⟨fun _ => a, fun _ => ha, by simp⟩
    refine Finset.mem_image.mpr ⟨b + a, sums_add hb ha1, ?_⟩
    rw [map_add, ha', hb']; abel

theorem support_ge {G : Type} [AddCommGroup G] [Fintype G] {f : G → ℝ} (hf : IsLaw f)
    (S : Finset G) (hS : ∀ x, f x ≠ 0 → x ∈ S) : 1 ≤ S.card * collide f := by
  have h1 : ∑ x ∈ S, f x = 1 := by
    rw [← hf.total]
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
      by_contra h; exact hx (hS x h)
  have h2 := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
  rw [h1, one_pow] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- Integer growth. -/
theorem growth (C : ℕ) (hFR : FreimanRuzsa p C) :
    ∃ c : ℕ, ∀ K θ : ℝ, 1 ≤ K → 0 < θ → θ < 1 → ∃ M : ℕ, 1 ≤ M ∧ (M:ℝ) ≤ (2*K/θ)^c ∧
      ∀ (d : ℕ) (Z : Finset (Fin d → ℤ)) (μ : (Fin d → ZMod p) → ℝ), IsLaw μ → Spread p K μ →
        (∀ x, μ x ≠ 0 → x ∈ Z.image (red p d)) → ∀ J : ℕ,
        (2:ℝ) ^ (J * ((1-θ) * (d * Real.logb 2 p) - 8*M)) ≤ (sums (geo p M J) Z).card := by
  obtain ⟨c, hc⟩ := collision_growth p C hFR
  refine ⟨c, fun K θ hK h0 h1 => ?_⟩
  obtain ⟨j, hj, hs⟩ := hc K θ hK h0 h1
  refine ⟨2^j, Nat.one_le_two_pow, by exact_mod_cast hj, fun d Z μ hμ hsp hZ J => ?_⟩
  have h2 := hs (Fin d → ZMod p) μ hμ hsp
  rw [Module.finrank_fin_fun] at h2
  set R := (sums (2^j) Z).image (red p d)
  have h3 := support_ge (hμ.sumLaw (2^j)) R (sumLaw_support Z μ hZ (2^j))
  have h4 : (2:ℝ) ^ ((1-θ) * (d * Real.logb 2 p) - 8*((2^j : ℕ) : ℝ)) ≤ R.card := by
    have h5 : (1:ℝ) ≤ R.card * (2:ℝ)^(8*(2:ℝ)^j - (1-θ) * (d * Real.logb 2 p)) :=
      h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have e : (1-θ) * (d * Real.logb 2 p) - 8*((2^j : ℕ) : ℝ) =
        -(8*(2:ℝ)^j - (1-θ) * (d * Real.logb 2 p)) := by push_cast; ring
    rw [e, Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    exact h5
  calc _ = ((2:ℝ) ^ ((1-θ) * (d * Real.logb 2 p) - 8*((2^j : ℕ) : ℝ))) ^ J := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    _ ≤ (R.card : ℝ)^J := pow_le_pow_left₀ (by positivity) h4 J
    _ ≤ _ := by exact_mod_cast digits Z (2^j) J

/-- The law of `y - y₀` modulo `p` in the coordinates of the lattice. -/
def coordLaw (p : ℕ) [Fact p.Prime] (Y : Finset (Fin s → ℤ)) (z : (Fin s → ℤ) → (Fin d → ℤ))
    (x : Fin d → ZMod p) : ℝ := ((Y.filter fun y => red p d (z y) = x).card : ℝ) / Y.card

theorem coordLaw_isLaw {Y : Finset (Fin s → ℤ)} (hY : Y.Nonempty)
    (z : (Fin s → ℤ) → (Fin d → ℤ)) : IsLaw (coordLaw p Y z) := by
  refine ⟨fun x => by unfold coordLaw; positivity, ?_⟩
  unfold coordLaw
  have : (0:ℝ) < Y.card := by exact_mod_cast hY.card_pos
  rw [← Finset.sum_div, div_eq_one_iff_eq this.ne']
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun y => red p d (z y))
    (t := univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).symm

theorem coordLaw_support {Y : Finset (Fin s → ℤ)}
    (z : (Fin s → ℤ) → (Fin d → ℤ)) (x : Fin d → ZMod p) (h : coordLaw p Y z x ≠ 0) :
    x ∈ (Y.image z).image (red p d) := by
  unfold coordLaw at h
  have : (Y.filter fun y => red p d (z y) = x).card ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero this)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_image.mpr ⟨z y, Finset.mem_image_of_mem _ h1, h2⟩

/-- Intrinsic spread in the coordinates of the lattice. -/
theorem coordLaw_spread {Y : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y)
    {y₀ : Fin s → ℤ} {z : (Fin s → ℤ) → (Fin d → ℤ)} (hz : Coords e y₀ z) {K : ℝ}
    (h : LatSpread p K Y y₀) : Spread p K (coordLaw p Y z) := by
  intro H x
  obtain ⟨x', rfl⟩ := red_surjective p d x
  let φ : diffLattice Y →+ (Fin d → ZMod p) := (red p d).comp e.symm.toAddEquiv.toAddMonoidHom
  have hφ : Function.Surjective φ := (red_surjective p d).comp e.symm.surjective
  have hφe : ∀ v, φ (e v) = red p d v := fun v => by
    change red p d (e.symm (e v)) = _; rw [LinearEquiv.symm_apply_apply]
  have key := h (H.toAddSubgroup.comap φ) (fun v => by
    change φ (p • v) ∈ H
    rw [map_nsmul]
    have : p • φ v = 0 := by funext i; simp
    rw [this]; exact H.zero_mem) (e x')
  rw [AddSubgroup.index_comap_of_surjective _ hφ] at key
  have hi : (H.toAddSubgroup.index : ℝ) = (p:ℝ) ^ (finrank (ZMod p) ((Fin d → ZMod p) ⧸ H)) := by
    have h1 : H.toAddSubgroup.index = Nat.card ((Fin d → ZMod p) ⧸ H) := rfl
    rw [h1, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]; push_cast; rfl
  have hp := (Fact.out : p.Prime).two_le
  have hp1 : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [hi, Real.logb_pow, Real.logb_self_eq_one hp1, mul_one] at key
  refine (le_of_eq ?_).trans key
  unfold coordLaw
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  have e1 : (Y.filter fun y => ∃ v ∈ H.toAddSubgroup.comap φ,
      (v : Fin s → ℤ) = y - y₀ - (e x' : diffLattice Y)) =
      Y.filter fun y => red p d (z y) - red p d x' ∈ H := by
    refine Finset.filter_congr fun y hy => ?_
    rw [← hz.eq y hy]
    constructor
    · rintro ⟨v, hv, hv'⟩
      have : v = e (z y) - e x' := Subtype.ext hv'
      rw [this] at hv
      have hv2 : φ (e (z y) - e x') ∈ H := hv
      rwa [map_sub, hφe, hφe] at hv2
    · intro hv
      refine ⟨e (z y) - e x', ?_, rfl⟩
      change φ (e (z y) - e x') ∈ H
      rwa [map_sub, hφe, hφe]
  rw [e1, Finset.card_eq_sum_card_fiberwise (f := fun y => red p d (z y))
    (t := univ.filter fun w => w - red p d x' ∈ H) (fun y hy => by
      have := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩))]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun y _ => ?_
  constructor
  · rintro rfl; exact ⟨(Finset.mem_filter.mp hw).2, rfl⟩
  · exact fun h => h.2

end FiniteMath.SymmNaming
