module

public import Review.ExpansionExplicitProof.Modular
public import Review.ExpansionProof.Law

@[expose] public section

/-! # Rational rank failure of a square: normals with small atoms

A rational relation reduces to a primitive relation modulo every prime. We use
one large prime q, so all atoms below are atoms modulo q. -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Finset Matrix Filter FiniteMath.Review.ExpansionIndex
open scoped Classical

variable {m l q : ℕ} {r p b ε : ℝ}

theorem primitive_iff (hq : q.Prime) (v : Fin m → ℤ) :
    primitive q v ↔ ∃ i, (v i : ZMod q) ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  constructor
  · rintro ⟨c, hc⟩
    by_contra! h
    have h₁ := Sparse.primitive_mod q v c hc
    simp [h] at h₁
  · rintro ⟨i, hi⟩
    refine ⟨Pi.single i ((v i : ZMod q)⁻¹).val, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp [hi]

theorem kills_iff (v : Fin m → ℤ) (y : Word m) :
    (q : ℤ) ∣ ∑ i, v i * vector y i ↔ ∑ i, (v i : ZMod q) * (vector y i : ZMod q) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- A rational relation gives an integer relation with a coefficient prime to p. -/
theorem integer_relation {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℤ)
    (h : ¬ Function.Injective fun u : ι → ℚ => u ᵥ* A.map (Int.castRingHom ℚ))
    {s : ℕ} (hs : s.Prime) :
    ∃ w : ι → ℤ, (∃ i, ¬ (s : ℤ) ∣ w i) ∧ ∀ j, ∑ i, w i * A i j = 0 := by
  obtain ⟨u, hu, hu₀⟩ : ∃ u : ι → ℚ, u ᵥ* A.map (Int.castRingHom ℚ) = 0 ∧ u ≠ 0 := by
    by_contra! hn
    refine h fun a c hac => sub_eq_zero.mp (hn (a-c) ?_)
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr hac
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu₀
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (univ.image u)
  have hint (k : ι) : ∃ n : ℤ, (n : ℚ) = (d.val : ℚ) * u k := by
    obtain ⟨n, hn⟩ := hd (u k) (mem_image_of_mem u (mem_univ k))
    exact ⟨n, by simpa [Algebra.smul_def] using hn⟩
  choose n hn using hint
  have hd₀ : (d.val : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.property
  have hni : n i ≠ 0 := by
    intro h₀
    have := hn i
    rw [h₀, Int.cast_zero, eq_comm, mul_eq_zero] at this
    exact this.elim hd₀ hi
  obtain ⟨w, hw, hg⟩ := univ.extract_gcd n ⟨i, mem_univ i⟩
  have hg₀ : univ.gcd n ≠ 0 := fun h₀ => hni ((gcd_eq_zero_iff.mp h₀) i (mem_univ i))
  refine ⟨w, ?_, fun j => ?_⟩
  · by_contra! hall
    have h₁ : (s : ℤ) ∣ univ.gcd w := dvd_gcd fun k _ => hall k
    rw [hg] at h₁
    exact hs.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg s) h₁)
  · have hj := congrFun hu j
    have h₂ : (∑ k, (n k : ℚ) * (A k j : ℚ)) = 0 := by
      simp only [hn, mul_assoc, ← mul_sum]
      exact mul_eq_zero_of_right _ hj
    have h₃ : ∑ k, n k * A k j = 0 := by exact_mod_cast h₂
    have h₄ : univ.gcd n * ∑ k, w k * A k j = 0 := by
      rw [mul_sum, ← h₃]
      exact sum_congr rfl fun k _ => by rw [← mul_assoc, ← hw k (mem_univ k)]
    exact (mul_eq_zero.mp h₄).resolve_left hg₀

/-- A singular sample has a primitive annihilator modulo every prime. -/
theorem singular_mod {x : Sample m l} (hx : ¬ full (mat x)) (hq : q.Prime) :
    ∃ v, primitive q v ∧ kills q v (mat x) := by
  obtain ⟨w, ⟨i, hi⟩, hw⟩ := integer_relation (mat x) hx hq
  refine ⟨w, (primitive_iff hq w).mpr ⟨i, ?_⟩, fun j => ?_⟩
  · rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · rw [hw j]
    exact dvd_zero _

/-- Every annihilator has a small atom. -/
def smallNormals (r p b : ℝ) (q : ℕ) (ε : ℝ) (x : Sample m l) : Prop :=
  (∃ v, primitive q v ∧ kills q v (mat x)) ∧
    ∀ v, primitive q v → kills q v (mat x) → atom r p b q v ≤ ε

private def omitted (r p b : ℝ) (q : ℕ) (ε : ℝ) (y : Sample m l) (c : Word m) : Prop :=
  (∃ v, primitive q v ∧ kills q v (mat y) ∧ atom r p b q v ≤ ε) ∧
    ∀ v, primitive q v → kills q v (mat y) → atom r p b q v ≤ ε →
      (q : ℤ) ∣ ∑ i, v i * vector c i

private theorem omitted_mass (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (y : Sample m l) :
    (∑ c : Word m, if omitted r p b q ε y c then colMass r p b c else 0) ≤ ε := by
  by_cases h : ∃ v, primitive q v ∧ kills q v (mat y) ∧ atom r p b q v ≤ ε
  · obtain ⟨v, hv, hk, ha⟩ := h
    refine le_trans (sum_le_sum fun c _ => ?_) ha
    by_cases hc : omitted r p b q ε y c
    · rw [ite_eq_left hc, ite_eq_left (hc.2 v hv hk ha)]
    · rw [ite_eq_right hc]
      split
      · exact colMass_nonneg hr hp hb c
      · exact le_rfl
  · simpa only [omitted, h, false_and, ite_false, sum_const_zero] using hε

/-- A redundant column must pass the test of a normal chosen from the others. -/
theorem smallNormals_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (h : r + p + b = 1)
    (hε : 0 ≤ ε) (hq : q.Prime) (n : ℕ) :
    prob r p b (smallNormals (m := n+1) (l := n+1) r p b q ε) ≤ (n+1 : ℕ) * ε := by
  have : Fact q.Prime := ⟨hq⟩
  let E (j : Fin (n+1)) (x : Sample (n+1) (n+1)) := omitted r p b q ε (dropCol j x) (x j)
  have hcover (x : Sample (n+1) (n+1)) (hx : smallNormals r p b q ε x) : ∃ j, E j x := by
    obtain ⟨⟨v, hv, hk⟩, hall⟩ := hx
    let M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod q) := (mat x).map (Int.castRingHom (ZMod q))
    have hM : ∃ w ≠ 0, M *ᵥ w = 0 := by
      rw [Matrix.exists_mulVec_eq_zero_iff, ← Matrix.exists_vecMul_eq_zero_iff]
      obtain ⟨i, hi⟩ := (primitive_iff hq v).mp hv
      refine ⟨fun i => (v i : ZMod q), fun h₀ => hi (congrFun h₀ i), funext fun j => ?_⟩
      exact (kills_iff v (x j)).mp (hk j)
    obtain ⟨w, hw, hMw⟩ := hM
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    refine ⟨j, ⟨v, hv, fun k => hk (j.succAbove k), hall v hv hk⟩, ?_⟩
    intro u _ hu _
    rw [kills_iff]
    have hz (k : Fin (n+1)) (hkj : k ≠ j) :
        ∑ i, (u i : ZMod q) * (vector (x k) i : ZMod q) = 0 := by
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
      exact (kills_iff u _).mp (hu k')
    have ht : (fun i => (u i : ZMod q)) ⬝ᵥ (M *ᵥ w) = 0 := by rw [hMw, dotProduct_zero]
    rw [dotProduct_mulVec, dotProduct,
      Finset.sum_eq_single j (fun k _ hkj => ?_) (by simp)] at ht
    · exact (mul_eq_zero.mp ht).resolve_right hj
    · exact mul_eq_zero_of_left (hz k hkj) _
  refine (prob_mono hr hp hb hcover).trans ((prob_exists_le hr hp hb E).trans ?_)
  refine (sum_le_card_nsmul univ _ ε fun j _ => ?_).trans_eq (by simp)
  unfold E
  rw [prob_splitCol j (fun y c => omitted r p b q ε y c)]
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (omitted_mass hr hp hb hε y)
    (weight_nonneg hr hp hb y)).trans_eq ?_
  rw [← sum_mul, weight_sum h, one_mul]

/-! ### Annihilators of bounded support -/

/-- At a prime above L! a short annihilator can be replaced by one modulo three. -/
theorem short_to_three {L : ℕ} (hL : L.factorial < q) (x : Sample m l)
    (v : Fin m → ℤ) (hv : primitive q v) (hk : kills q v (mat x))
    (hs : (Sparse.residueSupport q v).card ≤ L) : Sparse.boundedEvent L 3 x := by
  let S := Sparse.residueSupport q v
  let C : Matrix ↥S (Fin l) ℤ := (mat x).submatrix (fun i : ↥S => i.val) id
  have hC : ¬ Function.Injective fun u : ↥S → ℚ => u ᵥ* C.map (Int.castRingHom ℚ) := by
    intro hinj
    obtain ⟨I, hI⟩ := Triangular.exists_nonzero_minor_of_row_injective C hinj
    let B := C.submatrix id I
    have hd : (q : ℤ) ∣ B.det := by
      apply Cramer.modulus_dvd_det_of_primitive q B (fun i => (v i.val : ZMod q))
      · funext j
        exact (Sparse.support_sum q v (fun i => mat x i (I j))).trans
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hk (I j)))
      · obtain ⟨c, hc⟩ := hv
        exact ⟨fun i => (c i.val : ZMod q), (Sparse.support_sum q v c).trans (by
          simpa only [Int.cast_sum, Int.cast_mul] using Sparse.primitive_mod q v c hc)⟩
    have hb : ∀ i j, |B i j| ≤ ((1 : ℕ) : ℤ) := fun i j => Sparse.abs_letter_le (x (I j) i.val)
    have hdet := Divisors.natAbs_det_le_factorial B hb
    rw [one_pow, mul_one, Fintype.card_coe] at hdet
    exact absurd ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hI))
      (Int.natCast_dvd.mp hd)).trans (hdet.trans (Nat.factorial_le hs))) (not_le.mpr hL)
  obtain ⟨w, ⟨i, hi⟩, hw⟩ := integer_relation C hC Nat.prime_three
  let u : Fin m → ℤ := fun i => if h : i ∈ S then w ⟨i, h⟩ else 0
  have hu (f : Fin m → ℤ) : ∑ i, u i * f i = ∑ i : ↥S, w i * f i.val := by
    rw [← sum_subset (subset_univ S) fun i _ hi => by simp [u, hi], ← sum_coe_sort]
    exact sum_congr rfl fun i _ => by simp [u, i.property]
  refine ⟨3, by norm_num, le_rfl, u, ?_, fun j => ?_, ?_⟩
  · refine (primitive_iff Nat.prime_three u).mpr ⟨i.val, ?_⟩
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [u, i.property] using hi
  · have h₀ : ∑ i, u i * Sparse.sampleMatrix x i j = 0 := (hu _).trans (hw j)
    rw [h₀]
    exact dvd_zero _
  · refine (card_le_card fun i hi => ?_).trans hs
    by_contra h
    exact (mem_filter.mp hi).2 (by simp [u, show i ∉ S from h])

end FiniteMath.Boundary.Explicit
end
