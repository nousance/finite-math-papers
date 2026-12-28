module

public import Review.CorankFastProof.Support

@[expose] public section

/-! # The collection of binary lists

It depends only on the dimensions and on `u`, `v`. -/

noncomputable section
namespace CorankFast
open Finset Sparse
open scoped BigOperators Classical

variable {N k u v d : ℕ}

/-- A single light word, or many words of bounded weight on a common small support. -/
def Listed (N k u v d : ℕ) (w : Fin d → Vec N) : Prop :=
  (d = 1 ∧ ∀ j, (weight (w j) : ℝ) ≤ N/(4*u*v)) ∨
  (4*u ≤ d ∧ ∃ I : Finset (Fin N), (#I : ℝ)*d ≤ 2^51*k^2 ∧
    ∀ j, On I (w j) ∧ (weight (w j) : ℝ) ≤ 2^46*d)

def lists (N k u v d : ℕ) : Finset (Fin d → Vec N) :=
  univ.filter fun w => LinearIndependent (ZMod 2) w ∧ Listed N k u v d w

lemma single_count (hu : 16 ≤ u) (hv : u ≤ 2^v) (hv0 : 4 ≤ v) (A : Finset (Vec N))
    (hA : ∀ w ∈ A, (weight w : ℝ) ≤ N/(4*u*v)) : (#A : ℝ) ≤ (2:ℝ)^((N:ℝ)/u) := by
  have huR : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hvR : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have h1 : (1:ℝ) ≤ 4*u*v := by exact_mod_cast (show 1 ≤ 4*u*v by
    have := Nat.mul_pos (show 0 < u by omega) (show 0 < v by omega); nlinarith)
  refine (ball univ (x := 1/(4*u*v)) (s := N/(4*u*v)) (M := N) (by positivity) ?_ (by simp)
    (le_of_eq (by ring)) A fun w hw => ⟨fun i _ => mem_univ i, hA w hw⟩).trans ?_
  · rw [div_le_one (by positivity)]; exact h1
  have h2 : Real.exp 1 / (1/(4*u*v)) ≤ (2:ℝ)^((4*v : ℕ):ℝ) := by
    rw [Real.rpow_natCast, div_div_eq_mul_div, div_one]
    have h16 : (16:ℝ) ≤ 2^v := by
      have : 2^4 ≤ 2^v := Nat.pow_le_pow_right (by decide) hv0
      exact_mod_cast this
    have hu' : (u:ℝ) ≤ 2^v := by exact_mod_cast hv
    have hv' : (v:ℝ) ≤ 2^v := by exact_mod_cast (Nat.lt_two_pow_self (n := v)).le
    calc Real.exp 1 * (4*u*v) ≤ 4 * (4*u*v) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [Real.exp_one_lt_three]
      _ = 16*(u*v*1) := by ring
      _ ≤ 2^v*(2^v*2^v*2^v) := by
          apply mul_le_mul h16 _ (by positivity) (by positivity)
          apply mul_le_mul _ (by linarith) (by norm_num) (by positivity)
          exact mul_le_mul hu' hv' (by positivity) (by positivity)
      _ = 2^(4*v) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  refine (Real.rpow_le_rpow (by positivity) h2 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  field_simp

lemma supported_count (hd : 1 ≤ d) (hdk : d ≤ k) (I : Finset (Fin N))
    (hI : (#I : ℝ)*d ≤ 2^51*k^2) (A : Finset (Vec N))
    (hA : ∀ w ∈ A, On I w ∧ (weight w : ℝ) ≤ 2^46*d) : (#A : ℝ) ≤ (2:ℝ)^(2^50*(k:ℝ)) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hkR : (0:ℝ) < k := by exact_mod_cast hd.trans hdk
  have hdk' : (d:ℝ) ≤ k := by exact_mod_cast hdk
  refine (ball I (x := d^2/(32*k^2)) (s := 2^46*d) (M := 2^51*k^2/d) (by positivity) ?_
    ((le_div_iff₀ hdR).mpr hI) (le_of_eq (by field_simp; norm_num)) A hA).trans ?_
  · rw [div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ hdR.le hdk' 2]
  have h2 : Real.exp 1 / (d^2/(32*k^2)) ≤ (2:ℝ)^(7 + 2*((k:ℝ)/d)) := by
    have h3 := pow_le_pow_left₀ (by positivity) (le_two_rpow (show 0 < (k:ℝ)/d by positivity)) 2
    rw [Real.rpow_add (by norm_num), mul_comm 2 ((k:ℝ)/d), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
      Real.rpow_mul_natCast (by norm_num)]
    have e : Real.exp 1 / (d^2/(32*k^2)) = 32*Real.exp 1 * ((k:ℝ)/d)^2 := by field_simp
    rw [e]
    apply mul_le_mul _ (by exact_mod_cast h3) (by positivity) (by positivity)
    norm_num
    linarith [Real.exp_one_lt_three]
  refine (Real.rpow_le_rpow (by positivity) h2 (by positivity)).trans ?_
  rw [← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have e : (7 + 2*((k:ℝ)/d))*(2^46*d) = 7*2^46*d + 2*2^46*k := by field_simp
  rw [e]
  linarith

/-- The number of lists of length `d`. -/
theorem lists_card (hu : 16 ≤ u) (hv : u ≤ 2^v) (hv0 : 4 ≤ v) (hd : 1 ≤ d) (hdk : d ≤ k)
    (hk : 2^55*u*k ≤ N) : (#(lists N k u v d) : ℝ) ≤ (2:ℝ)^((N:ℝ)*d/u) := by
  have huR : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  rcases Nat.lt_or_ge d (4*u) with h | h
  · rcases eq_or_ne d 1 with rfl | h1
    · have := single_count (N := N) hu hv hv0 ((lists N k u v 1).image fun w => w 0) (by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        rcases (mem_filter.mp hw).2.2 with h' | h'
        · exact h'.2 0
        · omega)
      rw [card_image_of_injective _ (by
        intro w w' he
        funext j
        rw [Subsingleton.elim j 0]
        exact he)] at this
      simpa using this
    · have : lists N k u v d = ∅ := by
        rw [lists, filter_eq_empty_iff]
        rintro w - ⟨-, h' | h'⟩ <;> omega
      rw [this, card_empty, Nat.cast_zero]
      positivity
  · let 𝓘 : Finset (Finset (Fin N)) := univ.filter fun I => (#I : ℝ)*d ≤ 2^51*k^2
    let B (I : Finset (Fin N)) : Finset (Vec N) :=
      univ.filter fun w => On I w ∧ (weight w : ℝ) ≤ 2^46*d
    have hsub : lists N k u v d ⊆ 𝓘.biUnion fun I => Fintype.piFinset fun _ : Fin d => B I := by
      intro w hw
      rcases (mem_filter.mp hw).2.2 with h' | ⟨-, I, hI, hw'⟩
      · omega
      · exact mem_biUnion.mpr ⟨I, mem_filter.mpr ⟨mem_univ _, hI⟩,
          Fintype.mem_piFinset.mpr fun j => mem_filter.mpr ⟨mem_univ _, hw' j⟩⟩
    have hB : ∀ I ∈ 𝓘, ((#(Fintype.piFinset fun _ : Fin d => B I) : ℕ) : ℝ) ≤
        ((2:ℝ)^(2^50*(k:ℝ)))^d := by
      intro I hI
      rw [Fintype.card_piFinset_const, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (supported_count hd hdk I (mem_filter.mp hI).2 _
        fun w hw => (mem_filter.mp hw).2) _
    calc (#(lists N k u v d) : ℝ) ≤ ∑ I ∈ 𝓘, ((#(Fintype.piFinset fun _ : Fin d => B I) : ℕ) : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _I ∈ 𝓘, ((2:ℝ)^(2^50*(k:ℝ)))^d := sum_le_sum hB
      _ = #𝓘 * ((2:ℝ)^(2^50*(k:ℝ)))^d := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2:ℝ)^(N:ℝ) * ((2:ℝ)^(2^50*(k:ℝ)))^d := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : #𝓘 ≤ 2^N := (card_le_univ _).trans (by simp)
          rw [Real.rpow_natCast]
          exact_mod_cast h1
      _ ≤ _ := by
          rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [le_div_iff₀ huR]
          have h1 : 4*(u:ℝ) ≤ d := by exact_mod_cast h
          have h2 : 2^55*(u:ℝ)*k ≤ N := by exact_mod_cast hk
          have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N : (0:ℝ) ≤ N)
          have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg d : (0:ℝ) ≤ d)
          have h5 : (0:ℝ) ≤ (u:ℝ)*k*d := by positivity
          nlinarith

end CorankFast
