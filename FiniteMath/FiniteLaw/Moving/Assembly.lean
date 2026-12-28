module

public import FiniteMath.FiniteLaw.Moving.Moments

/-! Bonferroni on the fixed set of labels. All bases are separated at a
single law, with one neighbourhood and one eventual cutoff for the bounds.
The next tail supplies the same saving for the exact probability. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Filter Finset JSS.Multiplicity
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] [Algebra ℚ F]
  {w : ι → ℝ} {k : ℕ}

theorem expansion_tail (a : ι → F) (ha : Function.Injective a) (law : Law w)
    (neq : Unequal w) (hk : 0 < k) :
    ∃ B, 0 < B ∧ B < Exact.base a w k ∧ ∀ᶠ p in moving w,
      |Exact.tail a p.1 k p.2 - leading a p.1 k p.2| ≤ B^p.2 := by
  obtain ⟨C,θ,hC,hθ,hθb,hpair⟩ := pair_estimate law neq hk a ha
  obtain ⟨T,hT,hTb,hrest⟩ := complement law neq hk a ha
  let ρ := max θ T
  let A : ℝ := 2 + 2 * ((ratios a).card : ℝ)^k
  have hρ : 0 ≤ ρ := hT.le.trans (le_max_right _ _)
  obtain ⟨B,hρB,hB⟩ := exists_between (max_lt hθb hTb)
  have absorb := Sparse.polynomial_absorption hρ hρB
    (show 0 ≤ A^2*C+1 by positivity) ((k+1)*2)
  refine ⟨B,hρ.trans_lt hρB,hB,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),hpair,hrest,
    tendsto_snd.eventually absorb] with p hv hp hr he
  rcases p with ⟨v,n⟩
  dsimp only at hv hp hr he ⊢
  let E (L : Label (ratios a) n k) (X : Sparse.Square n ι) := labelEvent L (X.map a)
  let tail (X : Sparse.Square n ι) := (X.map a).rank + k ≤ n
  have nonneg (X : Sparse.Square n ι) : 0 ≤ Sparse.weight v X :=
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hv.1 _).le
  have hf := finite_tail_error (Sparse.weight v) nonneg E tail
    (mul_nonneg hC (pow_nonneg hθ.le n)) hp (fun L X => labelEvent_rank L (X.map a))
  have hcard := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _)
    (label_card_polynomial (ratios a) n k) 2
  rw [mul_pow,← pow_mul] at hcard
  have hθn : θ^n ≤ ρ^n := pow_le_pow_left₀ hθ.le (le_max_left _ _) n
  have hTn : T^n ≤ ρ^n := pow_le_pow_left₀ hT.le (le_max_right _ _) n
  have hp1 : (1 : ℝ) ≤ ((n : ℝ)+1)^((k+1)*2) :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  rw [← eventMass_rank_tail, ← label_moment a hv.1 hv.2 n k]
  refine hf.trans ((add_le_add (mul_le_mul hcard (mul_le_mul_of_nonneg_left hθn hC)
    (mul_nonneg hC (pow_nonneg hθ.le n)) (by positivity))
    ((hr.trans hTn).trans (le_mul_of_one_le_left (pow_nonneg hρ n) hp1))).trans ?_)
  unfold A at he
  convert he using 1
  ring

def Accurate (a : ι → F) (v : ι → ℝ) (k n : ℕ) (error : ℝ) :=
  |Exact.tail a v k n - leading a v k n| ≤ error ∧
  |Exact.mass a v k n - leading a v k n| ≤ error

omit [Algebra ℚ F] in
theorem Accurate.mono {a : ι → F} {v : ι → ℝ} {n : ℕ} {e e' : ℝ}
    (h : Accurate a v k n e) (le : e ≤ e') : Accurate a v k n e' :=
  ⟨h.1.trans le,h.2.trans le⟩

theorem expansion_both (a : ι → F) (ha : Function.Injective a) (law : Law w)
    (neq : Unequal w) (hk : 0 < k) :
    ∃ B, 0 < B ∧ B < Exact.base a w k ∧ ∀ᶠ p in moving w,
      Accurate a p.1 k p.2 (B^p.2) := by
  obtain ⟨T,hT,hTb,tail⟩ := expansion_tail a ha law neq hk
  obtain ⟨U,hU,hUb⟩ := exists_between (drop_base law neq.two ha k)
  have next_tail := local_upper a ha law (Nat.succ_pos k) hU
  let ρ := max T U
  have hρ : 0 ≤ ρ := hT.le.trans (le_max_left _ _)
  obtain ⟨B,hρB,hB⟩ := exists_between (max_lt hTb hUb)
  have absorb : ∀ᶠ n : ℕ in atTop, 2 * ρ^n ≤ B^n := by
    simpa using Sparse.polynomial_absorption hρ hρB (by norm_num : (0:ℝ) ≤ 2) 0
  refine ⟨B,hρ.trans_lt hρB,hB,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),tail,next_tail,
    tendsto_snd.eventually absorb] with p hv ht hn he
  rcases p with ⟨v,n⟩
  dsimp only at hv ht hn he ⊢
  have h₁ := ht.trans (pow_le_pow_left₀ hT.le (show T ≤ ρ from le_max_left _ _) n)
  have h₂ := hn.trans (pow_le_pow_left₀ ((law.base_pos a _).trans hU).le
    (show U ≤ ρ from le_max_right _ _) n)
  have h₃ := Exact.tail_nonneg a hv.1 (k+1) n
  rw [Exact.split_tail] at h₁
  obtain ⟨lo,hi⟩ := abs_le.mp h₁
  constructor
  · exact ht.trans (pow_le_pow_left₀ hT.le ((le_max_left T U).trans hρB.le) n)
  · exact abs_le.mpr ⟨by linarith,by linarith⟩

end JSS.Moving
