module

public import Review.SquaresAtomsProof.Split
public import Review.SquaresRouteProof.Ratio

@[expose] public section

/-! # Rows with a small weighted sum in every column -/

noncomputable section
namespace SquaresSh
open Finset SquaresAt SquaresRt
open scoped Classical

/-- The weight of a bit. -/
def bw (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma bw_sum (p : ℝ) : bw p true + bw p false = 1 := by simp [bw]

lemma resample {ι : Type} [Fintype ι] (p : ℝ) (i : ι) (F : (ι → Bool) → ℝ) :
    ∑ x : ι → Bool, F x = ∑ x : ι → Bool, bw p (x i) * ∑ b, F (Function.update x i b) := by
  let e := Equiv.funSplitAt i Bool
  have up : ∀ c y b, Function.update (e.symm (c, y)) i b = e.symm (b, y) := by
    intro c y b; funext j
    by_cases h : j = i
    · subst h; simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, h]
  have at' : ∀ c y, e.symm (c, y) i = c := by intro c y; simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have h1 : ∑ r, F (e.symm r) = ∑ x, F x := Equiv.sum_comp e.symm F
  have h2 : ∑ r, (fun x : ι → Bool => bw p (x i) * ∑ b, F (Function.update x i b)) (e.symm r) = ∑ x : ι → Bool, bw p (x i) * ∑ b, F (Function.update x i b) := Equiv.sum_comp e.symm fun x : ι → Bool => bw p (x i) * ∑ b, F (Function.update x i b)
  rw [← h1, ← h2]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [up, at']
  simp only [Fintype.sum_bool]
  rw [← mul_sum, ← mul_sum, ← add_mul, bw_sum, one_mul, sum_add_distrib]

/-- Two further large coefficients: at most three of the four choices of their bits have a pivot. -/
lemma three_of_four {p η δ α β c : ℝ} (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (δ1 : 2 * δ < 1) (hα : 2 * δ < |α|) (hβ : 2 * δ < |β|) :
    ∑ b₂ : Bool, ∑ b₁ : Bool, ∑ b₀ : Bool, (if |c + (if b₀ then 1 else 0) + (if b₁ then α else 0) + (if b₂ then β else 0)| ≤ δ then bw p b₁ * bw p b₂ else 0) ≤ 1 - η ^ 2 := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have w1 : η ^ 2 ≤ p * p := by nlinarith
  have w2 : η ^ 2 ≤ p * (1 - p) := by nlinarith
  have w3 : η ^ 2 ≤ (1 - p) * (1 - p) := by nlinarith
  have uni : ∀ s : ℝ, ¬ (|c + 1 + s| ≤ δ ∧ |c + 0 + s| ≤ δ) := by
    rintro s ⟨h1, h2⟩
    rw [abs_le] at h1 h2; linarith
  let G : ℝ → ℝ := fun s => (if |c + 1 + s| ≤ δ then 1 else 0) + if |c + 0 + s| ≤ δ then 1 else 0
  have G0 : ∀ s, 0 ≤ G s := fun s => by simp only [G]; split_ifs <;> norm_num
  have G1 : ∀ s, G s ≤ 1 := fun s => by
    by_cases h1 : |c + 1 + s| ≤ δ
    · have h2 : ¬ |c + 0 + s| ≤ δ := fun h2 => uni s ⟨h1, h2⟩
      show (if |c + 1 + s| ≤ δ then (1 : ℝ) else 0) + (if |c + 0 + s| ≤ δ then 1 else 0) ≤ 1
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    · show (if |c + 1 + s| ≤ δ then (1 : ℝ) else 0) + (if |c + 0 + s| ≤ δ then 1 else 0) ≤ 1
      rw [ite_eq_right h1, zero_add]; split_ifs <;> norm_num
  have near : ∀ s, G s ≠ 0 → |c + 1 + s| ≤ δ ∨ |c + 0 + s| ≤ δ := by
    intro s h
    by_contra hc
    push Not at hc
    exact h (by simp only [G]; rw [ite_eq_right (not_le.2 hc.1), ite_eq_right (not_le.2 hc.2), add_zero])
  have some : G (α + β) = 0 ∨ G α = 0 ∨ G β = 0 ∨ G 0 = 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have h1 := near _ h1
    have h2 := near _ h2
    have h3 := near _ h3
    have h4 := near _ h4
    simp only [abs_le] at h1 h2 h3 h4
    rw [lt_abs] at hα hβ
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rcases hα with hα | hα <;> rcases hβ with hβ | hβ <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have e : ∑ b₂ : Bool, ∑ b₁ : Bool, ∑ b₀ : Bool, (if |c + (if b₀ then 1 else 0) + (if b₁ then α else 0) + (if b₂ then β else 0)| ≤ δ then bw p b₁ * bw p b₂ else 0) =
      p * p * G (α + β) + p * (1 - p) * G α + p * (1 - p) * G β + (1 - p) * (1 - p) * G 0 := by
    have m : ∀ (q : Prop) [Decidable q] (y : ℝ), (if q then y else 0) = y * if q then 1 else 0 := by intro q _ y; split_ifs <;> simp
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, bw, G]
    rw [m _ (p * p), m _ (p * p), m _ ((1 - p) * p), m _ ((1 - p) * p), m _ (p * (1 - p)), m _ (p * (1 - p)), m _ ((1 - p) * (1 - p)), m _ ((1 - p) * (1 - p))]
    have a1 : ∀ x : ℝ, c + x + α + β = c + x + (α + β) := by intro x; ring
    have a2 : ∀ x : ℝ, c + x + 0 + β = c + x + β := by intro x; ring
    have a3 : ∀ x : ℝ, c + x + α + 0 = c + x + α := by intro x; ring
    have a4 : ∀ x : ℝ, c + x + 0 + 0 = c + x + 0 := by intro x; ring
    simp only [a1, a2, a3, a4]
    ring
  rw [e]
  have pp : 0 ≤ p * p := by positivity
  have pq : 0 ≤ p * (1 - p) := by positivity
  have qq : 0 ≤ (1 - p) * (1 - p) := by positivity
  have b1 := mul_le_mul_of_nonneg_left (G1 (α + β)) pp
  have b2 := mul_le_mul_of_nonneg_left (G1 α) pq
  have b3 := mul_le_mul_of_nonneg_left (G1 β) pq
  have b4 := mul_le_mul_of_nonneg_left (G1 0) qq
  rcases some with h | h | h | h <;> rw [h] <;> nlinarith

/-- One column. -/
theorem one_column {ι : Type} [Fintype ι] {p η δ : ℝ} (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (δ1 : 2 * δ < 1) (r : ι → ℝ) {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (r₀ : r i₀ = 1) (hα : 2 * δ < |r i₁|) (hβ : 2 * δ < |r i₂|) :
    ∑ x : ι → Bool, (if |∑ i, r i * ((if x i then 1 else 0) - p)| ≤ δ then ∏ i ∈ univ.erase i₀, bw p (x i) else 0) ≤ 1 - η ^ 2 := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have b0 : ∀ b, 0 ≤ bw p b := fun b => by unfold bw; split_ifs <;> linarith
  let R : Finset ι := ((univ.erase i₀).erase i₁).erase i₂
  have m1 : i₁ ∈ univ.erase i₀ := mem_erase.2 ⟨h01.symm, mem_univ _⟩
  have m2 : i₂ ∈ (univ.erase i₀).erase i₁ := mem_erase.2 ⟨h12.symm, mem_erase.2 ⟨h02.symm, mem_univ _⟩⟩
  let U : (ι → Bool) → Bool → Bool → Bool → ι → Bool := fun x b₂ b₁ b₀ => Function.update (Function.update (Function.update x i₂ b₂) i₁ b₁) i₀ b₀
  let g : (ι → Bool) → ℝ := fun x => if |∑ i, r i * ((if x i then 1 else 0) - p)| ≤ δ then ∏ i ∈ univ.erase i₀, bw p (x i) else 0
  have step : ∑ x : ι → Bool, g x = ∑ x : ι → Bool, bw p (x i₂) * (bw p (x i₁) * (bw p (x i₀) * ∑ b₂, ∑ b₁, ∑ b₀, g (U x b₂ b₁ b₀))) := by
    rw [resample p i₀, resample p i₁, resample p i₂]
    refine sum_congr rfl fun x _ => ?_
    have a : ∀ b₂ b₁, Function.update (Function.update x i₂ b₂) i₁ b₁ i₀ = x i₀ := fun b₂ b₁ => by rw [Function.update_of_ne h01, Function.update_of_ne h02]
    have b : ∀ b₂, Function.update x i₂ b₂ i₁ = x i₁ := fun b₂ => by rw [Function.update_of_ne h12]
    simp only [a, b, U, mul_sum]
  have pt : ∀ x : ι → Bool, ∑ b₂, ∑ b₁, ∑ b₀, g (U x b₂ b₁ b₀) ≤ (∏ i ∈ R, bw p (x i)) * (1 - η ^ 2) := by
    intro x
    have UR : ∀ b₂ b₁ b₀, ∀ i ∈ R, U x b₂ b₁ b₀ i = x i := by
      intro b₂ b₁ b₀ i hi
      obtain ⟨n2, hi⟩ := mem_erase.1 hi
      obtain ⟨n1, hi⟩ := mem_erase.1 hi
      obtain ⟨n0, -⟩ := mem_erase.1 hi
      simp only [U]; rw [Function.update_of_ne n0, Function.update_of_ne n1, Function.update_of_ne n2]
    have U0 : ∀ b₂ b₁ b₀, U x b₂ b₁ b₀ i₀ = b₀ := fun b₂ b₁ b₀ => Function.update_self _ _ _
    have U1 : ∀ b₂ b₁ b₀, U x b₂ b₁ b₀ i₁ = b₁ := fun b₂ b₁ b₀ => by simp only [U]; rw [Function.update_of_ne h01.symm, Function.update_self]
    have U2 : ∀ b₂ b₁ b₀, U x b₂ b₁ b₀ i₂ = b₂ := fun b₂ b₁ b₀ => by simp only [U]; rw [Function.update_of_ne h02.symm, Function.update_of_ne h12.symm, Function.update_self]
    have R0 : 0 ≤ ∏ i ∈ R, bw p (x i) := prod_nonneg fun _ _ => b0 _
    obtain ⟨c, hc⟩ : ∃ c, c = ∑ i ∈ R, r i * ((if x i then 1 else 0) - p) - p - r i₁ * p - r i₂ * p := ⟨_, rfl⟩
    have each : ∀ b₂ b₁ b₀, g (U x b₂ b₁ b₀) = (∏ i ∈ R, bw p (x i)) * (if |c + (if b₀ then 1 else 0) + (if b₁ then r i₁ else 0) + (if b₂ then r i₂ else 0)| ≤ δ then bw p b₁ * bw p b₂ else 0) := by
      intro b₂ b₁ b₀
      have s : ∑ i, r i * ((if U x b₂ b₁ b₀ i then 1 else 0) - p) = c + (if b₀ then 1 else 0) + (if b₁ then r i₁ else 0) + (if b₂ then r i₂ else 0) := by
        rw [← add_sum_erase _ _ (mem_univ i₀), ← add_sum_erase _ _ m1, ← add_sum_erase _ _ m2, U0, U1, U2, r₀, hc]
        rw [sum_congr rfl fun i hi => by rw [UR b₂ b₁ b₀ i hi]]
        split_ifs <;> ring
      have q : ∏ i ∈ univ.erase i₀, bw p (U x b₂ b₁ b₀ i) = (∏ i ∈ R, bw p (x i)) * (bw p b₁ * bw p b₂) := by
        rw [← mul_prod_erase _ _ m1, ← mul_prod_erase _ _ m2, U1, U2, prod_congr rfl fun i hi => by rw [UR b₂ b₁ b₀ i hi]]
        ring
      simp only [g]
      rw [s, q]
      split_ifs <;> simp
    simp only [each, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (three_of_four hη p1 p2 δ1 hα hβ) R0
  have tot : ∑ x : ι → Bool, ∏ i, bw p (x i) = 1 := by
    have h := (Finset.prod_univ_sum (fun _ : ι => (univ : Finset Bool)) (fun _ b => bw p b)).symm
    rw [Fintype.piFinset_univ] at h
    rw [h]; simp only [Fintype.sum_bool, bw_sum, prod_const_one]
  show ∑ x, g x ≤ _
  rw [step]
  calc _ ≤ ∑ x : ι → Bool, bw p (x i₂) * (bw p (x i₁) * (bw p (x i₀) * ((∏ i ∈ R, bw p (x i)) * (1 - η ^ 2)))) := by
        gcongr with x _
        · exact b0 _
        · exact b0 _
        · exact b0 _
        · exact pt x
    _ = (∑ x : ι → Bool, ∏ i, bw p (x i)) * (1 - η ^ 2) := by
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_prod_erase _ _ (mem_univ i₀), ← mul_prod_erase _ _ m1, ← mul_prod_erase _ _ m2]; ring
    _ = _ := by rw [tot, one_mul]

/-- The rows with weight a and small weighted sums in all columns. -/
theorem pivot_rows {ι : Type} [Fintype ι] {n a : ℕ} {p η δ : ℝ} (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (δ1 : 2 * δ < 1) (r : ι → ℝ) {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (r₀ : r i₀ = 1) (hα : 2 * δ < |r i₁|) (hβ : 2 * δ < |r i₂|) :
    (#{A : ι → Fin n → Bool | (∀ i, #{k | A i k = true} = a) ∧ ∀ k, |∑ i, r i * ((if A i k then 1 else 0) - p)| ≤ δ} : ℝ) * MarginLower.rowWeight p n a ^ Fintype.card ι ≤
      MarginLower.rowWeight p n a * (1 - η ^ 2) ^ n := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have b0 : ∀ b, 0 ≤ bw p b := fun b => by unfold bw; split_ifs <;> linarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; unfold MarginLower.rowWeight; positivity
  rw [← hω]
  let g : (ι → Bool) → ℝ := fun x => if |∑ i, r i * ((if x i then 1 else 0) - p)| ≤ δ then ∏ i ∈ univ.erase i₀, bw p (x i) else 0
  have g0 : ∀ x, 0 ≤ g x := fun x => by simp only [g]; split_ifs; exacts [prod_nonneg fun _ _ => b0 _, le_rfl]
  have card : ω ^ Fintype.card ι = ω * ω ^ #(univ.erase i₀) := by rw [← pow_succ', card_erase_of_mem (mem_univ _), card_univ, Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i₀⟩)]
  calc _ = ω * ∑ A ∈ univ.filter (fun A : ι → Fin n → Bool => (∀ i, #{k | A i k = true} = a) ∧ ∀ k, |∑ i, r i * ((if A i k then 1 else 0) - p)| ≤ δ), ω ^ #(univ.erase i₀) := by
        rw [card, sum_const, nsmul_eq_mul]; ring
    _ ≤ ω * ∑ A ∈ univ.filter (fun A : ι → Fin n → Bool => (∀ i, #{k | A i k = true} = a) ∧ ∀ k, |∑ i, r i * ((if A i k then 1 else 0) - p)| ≤ δ), ∏ k, g (fun i => A i k) := by
        gcongr with A hA
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hA
        have e : ∀ k, g (fun i => A i k) = ∏ i ∈ univ.erase i₀, bw p (A i k) := fun k => ite_eq_left (h2 k)
        simp only [e]
        rw [prod_comm, ← prod_const]
        refine le_of_eq (prod_congr rfl fun i _ => ?_)
        have h3 := wt_weight p (x := A i) (h1 i)
        rw [hω, ← h3]; rfl
    _ ≤ ω * ∑ A : ι → Fin n → Bool, ∏ k, g (fun i => A i k) := by
        refine mul_le_mul_of_nonneg_left ?_ ω0.le
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ => prod_nonneg fun k _ => g0 _
    _ = ω * (∑ x, g x) ^ n := by
        congr 1
        have h1 : ∑ B : Fin n → ι → Bool, ∏ k, g (B k) = ∑ A : ι → Fin n → Bool, ∏ k, g (fun i => A i k) :=
          Equiv.sum_comp (Equiv.piComm fun (_ : Fin n) (_ : ι) => Bool) fun A : ι → Fin n → Bool => ∏ k, g fun i => A i k
        rw [← h1]
        have h := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (ι → Bool))) (fun _ x => g x)).symm
        rw [Fintype.piFinset_univ] at h
        refine h.trans ?_
        rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := by
        gcongr
        · exact sum_nonneg fun x _ => g0 x
        · exact one_column hη p1 p2 δ1 r h01 h02 h12 r₀ hα hβ

end SquaresSh
