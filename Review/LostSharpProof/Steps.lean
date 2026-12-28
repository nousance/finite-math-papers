module

public import Review.LostSharpProof.Interpolate
public import Review.LostStableProof.StableOne
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Integrals of polynomials in the coordinates, and interpolation of Lipschitz functions
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostSharp
open LostTypes

/-! ## Interpolation in Euclidean space -/

theorem euclid_le (m : ℕ) (x y : EuclideanSpace ℝ (Fin m)) :
    dist x y ≤ √m * dist x.ofLp y.ofLp := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (Finset.sum_le_card_nsmul _ _ (dist x.ofLp y.ofLp ^ 2) fun i _ =>
    pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x.ofLp y.ofLp i) 2).trans ?_
  simp

theorem sup_le_euclid (m : ℕ) (x y : EuclideanSpace ℝ (Fin m)) :
    dist x.ofLp y.ofLp ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  rw [EuclideanSpace.dist_eq]
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => dist (x.ofLp i) (y.ofLp i) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)

theorem interpolation (m k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ (φ : EuclideanSpace ℝ (Fin m) → ℝ), (∀ x y, |φ x - φ y| ≤ dist x y) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin k → EuclideanSpace ℝ (Fin m),
      (∀ j i, z j i ∈ Set.Icc (0:ℝ) 1) →
      ∃ P : MvPolynomial (Fin m) ℝ, P.totalDegree ≤ k-1 ∧
        (∀ s ≠ 0, |P.coeff s| ≤ C * δ^(2-(k:ℤ))) ∧
        ∀ y : EuclideanSpace ℝ (Fin m), (∀ i, y i ∈ Set.Icc (0:ℝ) 1) →
          |φ y - MvPolynomial.eval y P| ≤ δ + C * δ^(1-(k:ℤ)) * ∏ j, dist y (z j) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  obtain ⟨C, C0, hC⟩ := interpolate (Fin m) (Real.sqrt_nonneg m) j
  set B := 1 + C with hB
  have B1 : 1 ≤ B := by linarith
  have B0 : 0 < B := by linarith
  refine ⟨C * B^j, fun φ hφ δ δ0 δ1 z hz => ?_⟩
  have e1 : δ^(1-((j+1:ℕ):ℤ)) = (1/δ)^j := by
    rw [show (1-((j+1:ℕ):ℤ)) = -(j:ℤ) by push_cast; ring, zpow_neg, zpow_natCast, one_div, inv_pow]
  have e2 : δ^(2-((j+1:ℕ):ℤ)) = δ*(1/δ)^j := by
    rw [← e1, ← zpow_one_add₀ δ0.ne']
    congr 1
    ring
  rw [e1, e2]
  have δ'0 : 0 < δ/B := by positivity
  have δ' : δ/B ≤ δ := div_le_self δ0.le B1
  have q : (1/(δ/B))^j = B^j * (1/δ)^j := by
    rw [← mul_pow]; congr 1; field_simp
  obtain ⟨P, dP, cP, vP⟩ := hC (fun x => φ (WithLp.toLp 2 x))
    (fun x y => (hφ _ _).trans (euclid_le m _ _)) (δ/B) δ'0 (δ'.trans δ1)
    (List.ofFn fun j => (z j).ofLp) (by simp) (by
      intro x hx
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hx
      exact hz j)
  rw [q] at cP
  refine ⟨P, by simpa using dP, fun s hs => (cP s hs).trans ?_, fun y hy => (vP y.ofLp hy).trans ?_⟩
  · calc C * (δ/B * (B^j * (1/δ)^j)) ≤ C * (δ * (B^j * (1/δ)^j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right δ' (by positivity)) C0
      _ = _ := by ring
  · rw [q, mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_div_assoc', div_le_iff₀ B0]
      nlinarith
    · have p : ((List.ofFn fun j => (z j).ofLp).map fun z => dist y.ofLp z).prod ≤
          ∏ j, dist y (z j) := by
        rw [List.map_ofFn, List.prod_ofFn]
        exact Finset.prod_le_prod₀ (fun _ _ => dist_nonneg) fun j _ => sup_le_euclid m y (z j)
      calc _ = C * B^j * (1/δ)^j * ((List.ofFn fun j => (z j).ofLp).map fun z =>
            dist y.ofLp z).prod := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity)

/-! ## Integrals -/

variable {ι κ : Type*} [Fintype ι]

/-- The coordinates: a block and a degree between 1 and the size of the block. -/
def Coord (c : ι → κ) : Type _ := Σ k : κ, Fin (univ.filter fun i => c i = k).card

theorem esymm_rename (c : ι → κ) (k : κ) (j : ℕ) {σ : Equiv.Perm ι} (hσ : ∀ i, c (σ i) = c i)
    (p : ι → ℝ) : LostStable.esymm (univ.filter fun i => c i = k) j (fun i => p (σ i)) =
      LostStable.esymm (univ.filter fun i => c i = k) j p := by
  have e : (univ.filter fun i => c i = k).map σ.toEmbedding = univ.filter fun i => c i = k := by
    ext i
    have h := hσ (σ.symm i)
    rw [Equiv.apply_symm_apply] at h
    simp [Finset.mem_map_equiv, h]
  unfold LostStable.esymm
  conv_rhs => rw [← e, Finset.powersetCard_map]
  simp [Finset.sum_map]

/-- The elementary symmetric polynomials of the blocks, as functions of the type. -/
def coords (c : ι → κ) : Types (LostLabels.renamings c) → Coord c → ℝ :=
  Quotient.lift (fun p x => LostStable.esymm (univ.filter fun i => c i = x.1) (x.2+1) p.1) (by
    rintro p q ⟨σ, hσ, h⟩
    funext x
    have : q.1 = fun i => p.1 (σ i) := funext fun i => (h i).symm
    rw [this]
    exact (esymm_rename c x.1 _ hσ p.1).symm)

instance [Fintype κ] (c : ι → κ) : Fintype (Coord c) :=
  inferInstanceAs (Fintype (Σ k : κ, Fin (univ.filter fun i => c i = k).card))

theorem coords_eq (c : ι → κ) (x : Coord c) :
    ∃ y : ι × Fin (LostLabels.largest c), ∀ t, coords c t x = coordinate c y t := by
  obtain ⟨k, j⟩ := x
  obtain ⟨i, hi⟩ : ∃ i, i ∈ univ.filter fun i => c i = k := Finset.card_pos.mp (by
    have := j.2; omega)
  have hi : c i = k := (Finset.mem_filter.mp hi).2
  subst hi
  refine ⟨(i, ⟨j, j.2.trans_le (LostLabels.block_le c i)⟩), fun t => ?_⟩
  obtain ⟨p, rfl⟩ := typeOf_surjective _ t
  rw [coordinate_apply]
  rfl

theorem integrals_block (k : ℕ) [Fintype κ] (c : ι → κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ),
    LostLabels.largest c * k ≤ n → ∀ (f : MvPolynomial (Coord c) ℝ) (A : ℝ), f.totalDegree ≤ k →
      (∀ s ≠ 0, |f.coeff s| ≤ A) → ∀ (μ ν : Measure (Types (LostLabels.renamings c))),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν → 0 ≤ A →
      |∫ t, MvPolynomial.eval (coords c t) f ∂μ - ∫ t, MvPolynomial.eval (coords c t) f ∂ν| ≤
        C * A * variation _ n μ ν := by
  obtain ⟨C, C0, hC⟩ := words_bound c k
  refine ⟨(exponents (Coord c) k).card * C, by positivity,
    fun n hn f A df hA μ ν pμ pν A0 => ?_⟩
  choose lift hlift using coords_eq c
  let word (s : Coord c →₀ ℕ) : List (ι × Fin (LostLabels.largest c)) :=
    List.ofFn fun j => lift (Classical.choose (monomial_trials (s : Coord c → ℕ)) j)
  have wl (s) : (word s).length = ∑ i, s i := by simp [word]
  have wv (s) (t) : ((word s).map (coordinate c)).prod t = ∏ i, coords c t i ^ s i := by
    rw [← Classical.choose_spec (monomial_trials (s : Coord c → ℕ)) (coords c t)]
    simp only [word, List.map_ofFn, List.prod_ofFn, Function.comp_def, prod_apply, ← hlift]
  let F : C(Types (LostLabels.renamings c), ℝ) :=
    ∑ s ∈ f.support, f.coeff s • ((word s).map (coordinate c)).prod
  have eF (t) : MvPolynomial.eval (coords c t) f = F t := by
    simp only [F, sum_apply, smul_apply, wv, smul_eq_mul]
    rw [MvPolynomial.eval_eq']
  simp only [eF]
  change |difference μ ν F| ≤ _
  have var0 : 0 ≤ variation (LostLabels.renamings c) n μ ν :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (A * (C * variation (LostLabels.renamings c) n μ ν)) fun s hs => ?_).trans ?_)
  · rw [map_smul, smul_eq_mul, abs_mul]
    by_cases h : s = 0
    · subst h
      have : ((word 0).map (coordinate c)).prod = 1 := by
        ext t; rw [wv]; simp
      have z : difference μ ν 1 = 0 := by simp [difference]
      rw [this, z, abs_zero, mul_zero]
      positivity
    · refine mul_le_mul (hA s h) (hC n μ ν pμ pν hn _ ?_) (abs_nonneg _) A0
      rw [wl]
      have := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
      exact this.trans df
  · rw [nsmul_eq_mul]
    calc _ ≤ ((exponents (Coord c) k).card : ℝ) * (A * (C * variation _ n μ ν)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (mem_exponents df))
            (by positivity)
      _ = _ := by ring

theorem integrals (m k : ℕ) (hm : 2 ≤ m) : ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n : ℕ),
    LostLabels.largest c * k ≤ n → ∀ (f : MvPolynomial (Coord c) ℝ) (A : ℝ), f.totalDegree ≤ k →
      (∀ s ≠ 0, |f.coeff s| ≤ A) →
      ∀ (μ ν : Measure (Types (LostLabels.renamings c))) (ε : ℝ),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν → variation _ n μ ν ≤ ε →
      |∫ t, MvPolynomial.eval (coords c t) f ∂μ - ∫ t, MvPolynomial.eval (coords c t) f ∂ν| ≤
        C * A * ε := by
  choose C C0 hC using fun c : Fin m → Fin m => integrals_block k c
  refine ⟨∑ c, C c, fun c n hn f A df hA μ ν ε pμ pν hε => ?_⟩
  have A0 : 0 ≤ A := by
    let i : Fin m := ⟨0, by omega⟩
    let x : Coord c := ⟨c i, ⟨0, Finset.card_pos.mpr ⟨i, by simp⟩⟩⟩
    refine (abs_nonneg _).trans (hA (Finsupp.single x 1) ?_)
    simp
  have var0 : 0 ≤ variation (LostLabels.renamings c) n μ ν :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine (hC c n hn f A df hA μ ν pμ pν A0).trans ?_
  have := Finset.single_le_sum (f := C) (fun c _ => C0 c) (Finset.mem_univ c)
  have CA := mul_nonneg (C0 c) A0
  exact (mul_le_mul_of_nonneg_left hε CA).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this A0) (var0.trans hε))

end LostSharp
