module

public import Review.Tikhomirov.Averaging.Events

@[expose] public section

/-!
# The union bound in the proof of Proposition 4.5 (TeX 885-934)

* `ManyNoDecay`: for fixed `t ∈ ℤ` and `v ∈ {0,1}ⁿ`, the event that at least
  `r` of the times `i + 1` with `c < i < ℓ` are times at which `t_i` does not
  decay.
* `prob_manyNoDecay_le`: its probability is at most `2ⁿ qʳ`, where `q` is the
  conditional bound from Lemma 4.4 and Markov's inequality (TeX 903-934).
* `exists_manyNoDecay_of_large`: the event of Proposition 4.5 is contained in
  the union of the events `ManyNoDecay` over `t` in a finite set and
  `v ∈ {0,1}ⁿ` (Lemma 4.6 and TeX 853-883).
* `card_biUnion_Icc_le`: the size of that finite set.
-/

namespace Tikhomirov.Averaging

open Finset

noncomputable section

open Classical in
/-- At least `r` of the indices `i` with `c < i < ℓ` are such that `t_i` does
not decay at time `i + 1` (threshold `τ`). -/
def ManyNoDecay (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (A : Fin n → Finset ℤ) (τ c : ℝ) (ℓ r : ℕ) (t : ℤ)
    (v : Fin n → Bool) (X : ∀ i, ↥(A i)) : Prop :=
  r ≤ ((univ.filter fun i : Fin n => (i : ℕ) < ℓ ∧ c < ((i : ℕ) : ℝ)).filter
    fun i => NoDecay p f A τ v t i X).card

open Classical in
/-- TeX 903-934 for one pair `(t, v)`: with `B₁` the bound of Lemma 4.4 for
`δ₀`, the probability that `t_i` fails to decay at `r` or more of the times
`i + 1`, `δ₀ n < i < ℓ`, is at most `2ⁿ (8 B₁ / (N τ))ʳ`. -/
theorem prob_manyNoDecay_le {C : ℝ} (hC : 0 < C) (hlkr : LkrWith C) {p δ₀ δ K τ B₁ : ℝ}
    {N n : ℕ} (ℓ : ℕ) (hp0 : 0 < p) (hp1 : p < 1) (hN : 1 ≤ N) (hn : 1 ≤ δ₀ * n)
    (hδ : δ₀ ≤ δ) (hτ : 0 < τ) (hB₁ : B₁ = 2 * C / Real.sqrt (δ₀ * n * min p (1 - p)))
    {f : ℤ → ℝ} (hf : IsL1Density f) {A : Fin n → Finset ℤ} (hA : Admissible N n K δ A)
    (v : Fin n → Bool) (t : ℤ) (r : ℕ) :
    prob (unifBox A) (ManyNoDecay p f A τ (δ₀ * n) ℓ r t v)
      ≤ (2 : ℝ) ^ n * (8 * B₁ / (N * τ)) ^ r := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hB : 0 ≤ B₁ := by
    rw [hB₁]
    exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hq : 0 ≤ 8 * B₁ / (N * τ) :=
    div_nonneg (mul_nonneg (by norm_num) hB) (mul_pos hNr hτ).le
  have hcard : ∀ i, N ≤ (A i).card := fun i => by
    have := (hA.isTwoIntervals_all i).2
    omega
  have hne : ∀ i, Nonempty ↥(A i) := fun i =>
    (card_pos.mp (lt_of_lt_of_le hN (hcard i))).to_subtype
  have hμ : ∀ i, IsLaw (unif ↥(A i)) := fun i =>
    haveI := hne i
    isLaw_unif ↥(A i)
  refine prob_card_ge_le_two_pow hμ (NoDecay p f A τ v t) hq
    (univ.filter fun i : Fin n => (i : ℕ) < ℓ ∧ δ₀ * n < ((i : ℕ) : ℝ))
    (fun i _ X X' h => noDecay_congr p f A τ v t i h) ?_ r
  intro i hi X
  obtain ⟨-, -, hi2⟩ := mem_filter.mp hi
  have hxN : ∀ j : Fin n, ((j : ℕ) : ℝ) + 1 ≤ δ₀ * n → (N : ℤ) < |((X j : ℤ))| := fun j hj =>
    hA.lt_abs_mem j (hj.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n))) (X j).2
  obtain ⟨h1, h2⟩ := simpleAC_core (C := C) hlkr (ℓ := (i : ℕ)) i.2.le hp0 hp1 hN hn hi2 hf
    (fun j => (X j : ℤ)) hxN
  rw [← hB₁] at h1 h2
  have hsum := sum_shift_two_intervals_le
    (g := fAvg p f (fun j => (X j : ℤ)) i i.2.le)
    (fun s => fAvg_nonneg hp0.le hp1.le hf.1 _ _ _ s) hN hB h1 h2
    (hA.isTwoIntervals_all i).1 (hcard i) (descendant (fun j => (X j : ℤ)) v t i)
  have hc := cond_noDecay_le hp0.le hp1.le hf.1 A hτ v t i (hA.symm i) X hsum
  refine hc.trans (le_of_eq ?_)
  have hW : ((A i).card : ℝ) ≠ 0 := by
    have : 0 < (A i).card := lt_of_lt_of_le hN (hcard i)
    exact_mod_cast this.ne'
  calc 2 * (4 * ((A i).card : ℝ) / N * B₁) / ((A i).card * τ)
      = (A i).card * (2 * (4 * B₁ / N)) / ((A i).card * τ) := by ring
    _ = 2 * (4 * B₁ / N) / τ := mul_div_mul_left _ _ hW
    _ = 8 * B₁ / (N * τ) := by ring

open Classical in
/-- Lemma 4.6 and TeX 853-883, 927-934: a point `X` of the box at which
`‖f_{𝒜,p,ℓ}‖_∞` is large lies in `ManyNoDecay` for some `t` within `2 n · n N`
of a point of `F ⊇ {f > L/(N√n)}` and some `v`; the number of non-decay times
is `⌈η n - δ₀ n - 1⌉`, for any `η` not exceeding the constant of Lemma 4.6. -/
theorem exists_manyNoDecay_of_large {p ε L η δ₀ δ K : ℝ} {N n ℓ : ℕ} (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hε : 0 < ε) (hεp : ε < p) (hL : 0 ≤ L) (hℓ : ℓ ≤ n)
    (hnℓ : (n : ℝ) / 2 ≤ ℓ)
    (hη : η ≤ -Real.log ((1 - p + ε) / (1 - p + ε / 2)) / (2 * Real.log (1 - p + ε / 2)))
    (hδ₀ : 0 ≤ δ₀) {f : ℤ → ℝ} (hf : IsL1Density f) {A : Fin n → Finset ℤ}
    (hA : Admissible N n K δ A) {F : Finset ℤ}
    (hF : ∀ s, L / (N * Real.sqrt n) < f s → s ∈ F) (X : ∀ i, ↥(A i))
    (h : max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f)
      < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ)) :
    ∃ t ∈ F.biUnion (fun s =>
        Icc (s - 2 * (n : ℤ) * ((n : ℤ) * N)) (s + 2 * (n : ℤ) * ((n : ℤ) * N))),
      ∃ v ∈ (univ : Finset (Fin n → Bool)),
        ManyNoDecay p f A (ε * L / (2 * p) / (N * Real.sqrt n)) (δ₀ * n) ℓ
          ⌈η * n - δ₀ * n - 1⌉₊ t v X := by
  have hB : (0 : ℤ) ≤ (n : ℤ) * N := by positivity
  have hx : ∀ j, |((X j : ℤ))| ≤ (n : ℤ) * N := fun j => hA.abs_mem_le j (X j).2
  obtain ⟨t, v, hlarge, hcount⟩ := exists_descendant_of_large (N := N) hp hp2 hε hεp hL hℓ hnℓ
    hf.1 hf.bddAbove (fun i => (X i : ℤ)) h
  have hθ : L / (N * Real.sqrt n)
      < fAvg p f (fun i => (X i : ℤ)) ℓ hℓ (descendant (fun i => (X i : ℤ)) v t ℓ) :=
    lt_of_le_of_lt (le_max_left _ _) hlarge
  obtain ⟨s, hs, hts⟩ := exists_large_near hp.le (by linarith) hℓ hB hx v t hθ
  refine ⟨t, mem_biUnion.mpr ⟨s, hF s hs, ?_⟩, v, mem_univ v, ?_⟩
  · rw [mem_Icc]
    rw [abs_le] at hts
    constructor <;> linarith [hts.1, hts.2]
  · have hηn : η * n ≤ -(n * Real.log ((1 - p + ε) / (1 - p + ε / 2)))
        / (2 * Real.log (1 - p + ε / 2)) := by
      have e : -(n * Real.log ((1 - p + ε) / (1 - p + ε / 2)))
          / (2 * Real.log (1 - p + ε / 2))
          = -Real.log ((1 - p + ε) / (1 - p + ε / 2)) / (2 * Real.log (1 - p + ε / 2)) * n := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg n)
    exact card_tail_ge hℓ
      (fun i : ℕ => ¬Decays p f (fun j => (X j : ℤ)) (ε * L / (2 * p) / (N * Real.sqrt n)) i
        (descendant (fun j => (X j : ℤ)) v t i))
      (fun i : Fin n => NoDecay p f A (ε * L / (2 * p) / (N * Real.sqrt n)) v t i X)
      (fun i hi => hi) (mul_nonneg hδ₀ (Nat.cast_nonneg n)) (hηn.trans hcount)

/-- The size of a union of intervals of radius `m` around the points of `F`. -/
theorem card_biUnion_Icc_le (F : Finset ℤ) {m : ℤ} (hm : 0 ≤ m) :
    ((F.biUnion fun s => Icc (s - m) (s + m)).card : ℝ) ≤ F.card * (2 * (m : ℝ) + 1) := by
  have h1 : (F.biUnion fun s => Icc (s - m) (s + m)).card
      ≤ ∑ s ∈ F, (Icc (s - m) (s + m)).card := card_biUnion_le
  have h2 : ∀ s ∈ F, (Icc (s - m) (s + m)).card = (2 * m + 1).toNat := fun s _ => by
    rw [Int.card_Icc]
    congr 1
    ring
  rw [sum_congr rfl h2, sum_const, smul_eq_mul] at h1
  have h3 : (((2 * m + 1).toNat : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
    have h4 : (((2 * m + 1).toNat : ℕ) : ℤ) = 2 * m + 1 := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast h4
  calc ((F.biUnion fun s => Icc (s - m) (s + m)).card : ℝ)
      ≤ ((F.card * (2 * m + 1).toNat : ℕ) : ℝ) := by exact_mod_cast h1
    _ = F.card * (2 * (m : ℝ) + 1) := by rw [Nat.cast_mul, h3]

end

end Tikhomirov.Averaging
