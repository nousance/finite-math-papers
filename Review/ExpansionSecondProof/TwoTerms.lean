module

public import Review.ExpansionSecondProof.Union

@[expose] public section

/-! # The two leading terms -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n : ℕ}

/-- Some k rows, or k columns, sum to zero after sign changes. -/
def Signed (k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ((∀ j, ∑ i ∈ S, ε i * A i j = 0) ∨ ∀ i, ∑ j ∈ S, ε j * A i j = 0)

theorem hits_iff {k : ℕ} (hk : 1 ≤ k) (M : Fin n → Fin n → Fin 3) :
    Hits (Q n k) M ↔ Signed k (rowMat M) := by
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨q.1, (mem_Q.mp hq).1, fun i => if i ∈ q.2 then -1 else 1, fun i => ?_, ?_⟩
    · by_cases h : i ∈ q.2
      · right; exact ite_eq_left h
      · left; exact ite_eq_right h
    · have key (y : Fin n → Fin 3) : ∑ i ∈ q.1, (if i ∈ q.2 then -1 else 1) * letter3 (y i) =
          dot3 (lv q) y := by
        unfold dot3 lv
        rw [← sum_subset (subset_univ q.1) fun j _ hj => by rw [sv, ite_eq_right hj, zero_mul]]
        exact sum_congr rfl fun i hi => by rw [sv, ite_eq_left hi]
      rcases h with h | h
      · right; intro i; exact (key (M i)).trans (h i)
      · left; intro j; exact (key (flip3 M j)).trans (h j)
  · rintro ⟨S, hS, ε, hε, h⟩
    let z (i : Fin n) : ℤ := if i ∈ S then ε i else 0
    have hz₀ (i) : z i ≠ 0 ↔ i ∈ S := by
      by_cases h : i ∈ S
      · simp only [z, ite_eq_left h, h, iff_true]
        rcases hε i with h | h <;> rw [h] <;> norm_num
      · simp [z, h]
    have hsz : sz z = k := by
      unfold sz
      simp only [hz₀]
      rw [filter_mem_eq_inter, univ_inter, hS]
    have key (y : Fin n → Fin 3) : ∑ i ∈ S, ε i * letter3 (y i) = dot3 z y := by
      unfold dot3
      rw [← sum_subset (subset_univ S) fun j _ hj => by
        simp only [z]; rw [ite_eq_right hj, zero_mul]]
      exact sum_congr rfl fun i hi => by simp only [z]; rw [ite_eq_left hi]
    obtain ⟨q, hq, a, ha, hqa⟩ := exists_lab hk hsz (c := 1) one_pos fun j hj => by
      have hj := (hz₀ j).mp hj
      simp only [z]; rw [ite_eq_left hj]
      rcases hε j with h | h <;> rw [h] <;> norm_num
    have hdot (y : Fin n → Fin 3) (h0 : dot3 z y = 0) : dot3 (lv q) y = 0 := by
      have : dot3 z y = a * dot3 (lv q) y := by
        unfold dot3
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [hqa]; ring
      rw [this] at h0
      exact (mul_eq_zero.mp h0).resolve_left ha
    refine ⟨q, hq, ?_⟩
    rcases h with h | h
    · right; intro j; exact hdot _ ((key (flip3 M j)).symm.trans (h j))
    · left; intro i; exact hdot _ ((key (M i)).symm.trans (h i))

theorem hits_union (M : Fin n → Fin n → Fin 3) :
    Hits (Q n 2 ∪ Q n 4) M ↔ Hits (Q n 2) M ∨ Hits (Q n 4) M := by
  unfold Hits
  simp only [mem_union]
  constructor
  · rintro ⟨q, h | h, h'⟩
    · exact Or.inl ⟨q, h, h'⟩
    · exact Or.inr ⟨q, h, h'⟩
  · rintro (⟨q, h, h'⟩ | ⟨q, h, h'⟩)
    · exact ⟨q, Or.inl h, h'⟩
    · exact ⟨q, Or.inr h, h'⟩

theorem hits_of_paired {M : Fin n → Fin n → Fin 3} {z : Fin n → ℤ} (hp : Paired z)
    (h : Rel M z ∨ Rel (flip3 M) z) : Hits (Q n 2 ∪ Q n 4) M := by
  obtain ⟨hc, c, hc₀, hc'⟩ := hp
  have main (k : ℕ) (hk : 1 ≤ k) (hz : sz z = k) : ∃ q ∈ Q n k, Rel M (lv q) ∨ Rel (flip3 M) (lv q) := by
    obtain ⟨q, hq, a, ha, hqa⟩ := exists_lab hk hz hc₀ hc'
    have hrel (M : Fin n → Fin n → Fin 3) (h : Rel M z) : Rel M (lv q) := by
      intro i
      have : dot3 z (M i) = a * dot3 (lv q) (M i) := by
        unfold dot3
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [hqa]; ring
      have h0 := h i
      rw [this] at h0
      exact (mul_eq_zero.mp h0).resolve_left ha
    exact ⟨q, hq, h.imp (hrel _) (hrel _)⟩
  rcases hc with hc | hc
  · obtain ⟨q, hq, h⟩ := main 2 (by norm_num) hc
    exact ⟨q, mem_union_left _ hq, h⟩
  · obtain ⟨q, hq, h⟩ := main 4 (by norm_num) hc
    exact ⟨q, mem_union_right _ hq, h⟩

theorem singular_of_hits {M : Fin n → Fin n → Fin 3} (h : Hits (Q n 2 ∪ Q n 4) M) : rk M < n := by
  obtain ⟨q, hq, h⟩ := h
  have hne : lv q ≠ 0 := by
    rcases mem_union.mp hq with h | h
    · exact lv_ne_zero (by norm_num) h
    · exact lv_ne_zero (by norm_num) h
  rcases h with h | h
  · exact rk_lt_iff.mpr ⟨_, hne, h⟩
  · rw [← rk_flip]; exact rk_lt_iff.mpr ⟨_, hne, h⟩

theorem mass_split {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (E F : Ω → Prop) :
    mass p E = mass p (fun x => E x ∧ F x) + mass p (fun x => E x ∧ ¬ F x) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : E x <;> by_cases h' : F x <;> simp [h, h']

/-- The assertions of the two theorems for a window of laws. -/
theorem two_terms_window (T : ℝ) : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w →
    |δ| ≤ w → (n:ℝ) * δ^2 ≤ T →
    let P := mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
    |P (fun M => rk M < n) - (pairs ρ δ n + fours ρ δ n)| ≤ 3 * theta^n ∧
    |P (fun M => rk M + 1 = n) - (pairs ρ δ n + fours ρ δ n)| ≤ 3 * theta^n ∧
    |P (fun M => rk M < n ∧ ¬ Hits (Q n 2) M) - fours ρ δ n| ≤ 3 * theta^n ∧
    |P (fun M => rk M < n ∧ ¬ Hits (Q n 2 ∪ Q n 4) M)| ≤ 3 * theta^n := by
  obtain ⟨w₁, hw₁, h₁⟩ := outside_window T
  obtain ⟨w₂, hw₂, h₂⟩ := low_rank T (c := 0.3) (by norm_num)
  obtain ⟨w₃, hw₃, h₃⟩ := hits_window
  refine ⟨min (min w₁ w₂) (min w₃ (1/2)), lt_min (lt_min hw₁ hw₂) (lt_min hw₃ (by norm_num)), ?_⟩
  filter_upwards [h₁, h₂, h₃] with n h₁ h₂ h₃ ρ δ hρ hρ' hδ hT
  simp only [le_min_iff] at hρ' hδ
  obtain ⟨⟨r₁, r₂⟩, r₃, r₄⟩ := hρ'
  obtain ⟨⟨d₁, d₂⟩, d₃, d₄⟩ := hδ
  have hl : Law (entry3 ρ δ) := law3 hρ (by linarith) d₄
  have hlaw := Law.weight (ι := Fin n) fun _ => Law.weight (ι := Fin n) fun _ => hl
  intro P
  have g₁ := h₁ ρ δ hρ r₁ d₁ hT
  have g₂ := h₂ ρ δ hρ r₂ d₂ hT
  obtain ⟨g₃, g₄⟩ := h₃ ρ δ hρ r₃ d₃
  have h03 : (0.3:ℝ)^n ≤ theta^n := pow_le_pow_left₀ (by norm_num) (by linarith [theta_gt]) n
  have e₀ : P (fun M => rk M < n ∧ ¬ Hits (Q n 2 ∪ Q n 4) M) ≤ theta^n := by
    refine (mass_mono hlaw.nonneg fun M hM => ⟨hM.1, fun z hz hp => ?_, fun z hz hp => ?_⟩).trans g₁
    · exact hM.2 (hits_of_paired hp (Or.inl hz))
    · exact hM.2 (hits_of_paired hp (Or.inr hz))
  have p₀ : 0 ≤ P (fun M => rk M < n ∧ ¬ Hits (Q n 2 ∪ Q n 4) M) := mass_nonneg hlaw.nonneg _
  have p₂ : 0 ≤ P (fun M => rk M + 2 ≤ n) := mass_nonneg hlaw.nonneg _
  have e₁ : P (fun M => rk M < n) = P (Hits (Q n 2 ∪ Q n 4)) +
      P (fun M => rk M < n ∧ ¬ Hits (Q n 2 ∪ Q n 4) M) := by
    refine (mass_split _ (Hits (Q n 2 ∪ Q n 4))).trans ?_
    congr 1
    exact mass_congr fun M => ⟨fun h => h.2, fun h => ⟨singular_of_hits h, h⟩⟩
  have e₂ : P (fun M => rk M < n) = P (fun M => rk M + 1 = n) + P (fun M => rk M + 2 ≤ n) := by
    refine (mass_split _ (fun M => rk M + 1 = n)).trans ?_
    congr 1
    · exact mass_congr fun M => by omega
    · exact mass_congr fun M => by omega
  have e₃ : P (Hits (Q n 2 ∪ Q n 4)) = P (Hits (Q n 2)) +
      P (fun M => Hits (Q n 2 ∪ Q n 4) M ∧ ¬ Hits (Q n 2) M) := by
    refine (mass_split _ (Hits (Q n 2))).trans ?_
    congr 1
    exact mass_congr fun M => ⟨fun h => h.2, fun h => ⟨(hits_union M).mpr (Or.inl h), h⟩⟩
  have e₄ : P (fun M => rk M < n ∧ ¬ Hits (Q n 2) M) =
      P (fun M => Hits (Q n 2 ∪ Q n 4) M ∧ ¬ Hits (Q n 2) M) +
        P (fun M => rk M < n ∧ ¬ Hits (Q n 2 ∪ Q n 4) M) := by
    refine (mass_split _ (Hits (Q n 2 ∪ Q n 4))).trans ?_
    congr 1
    · exact mass_congr fun M => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨singular_of_hits h.1, h.2⟩, h.1⟩⟩
    · refine mass_congr fun M => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => ?_⟩, h.2⟩⟩
      exact h.2 ((hits_union M).mpr (Or.inl h'))
  change |P (Hits (Q n 2)) - _| ≤ _ at g₃
  change |P (Hits (Q n 2 ∪ Q n 4)) - _| ≤ _ at g₄
  change P (fun M => rk M + 2 ≤ n) ≤ _ at g₂
  rw [abs_le] at g₃ g₄
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-! ## Fair signs -/

/-- Fair signs count arrays. -/
theorem fair_mass {ι : Type} [Fintype ι] [DecidableEq ι] (E : (ι → Fin 3) → Prop) :
    mass (weight fun _ : ι => entry3 0 0) E =
      ((univ.filter fun b : ι → Bool => E fun i => sg (b i)).card : ℝ) * (1/2)^Fintype.card ι := by
  have hinj : Injective fun (b : ι → Bool) (i : ι) => sg (b i) := by
    intro b b' h
    funext i
    exact (by decide : Injective sg) (congrFun h i)
  have hw (b : ι → Bool) : weight (fun _ : ι => entry3 0 0) (fun i => sg (b i)) =
      (1/2)^Fintype.card ι := by
    unfold weight
    have : ∀ i, entry3 0 0 (sg (b i)) = 1/2 := by
      intro i; cases b i <;> simp [sg, entry3]
    simp [this]
  unfold mass
  have h₁ : ∑ x ∈ univ.image (fun (b : ι → Bool) (i : ι) => sg (b i)),
      (if E x then weight (fun _ : ι => entry3 0 0) x else 0) =
      ∑ x, if E x then weight (fun _ : ι => entry3 0 0) x else 0 := by
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    have : ∃ i, x i = 0 := by
      by_contra! h
      refine hx (mem_image.mpr ⟨fun i => decide (x i = 1), mem_univ _, funext fun i => ?_⟩)
      have := h i
      dsimp only
      revert this
      generalize x i = a
      fin_cases a <;> simp [sg]
    obtain ⟨i, hi⟩ := this
    have h0 : weight (fun _ : ι => entry3 0 0) x = 0 := by
      unfold weight
      exact prod_eq_zero (mem_univ i) (by rw [hi]; simp [entry3])
    rw [h0, ite_self]
  rw [← h₁, sum_image fun a _ b _ h => hinj h]
  simp only [hw]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem vk_fair (k j : ℕ) : vk 0 0 k j = ((univ.filter fun b : Fin k → Bool =>
    ∑ i : Fin k, (if (i:ℕ) < j then -1 else 1) * bv (b i) = 0).card : ℝ) * (1/2)^k := by
  unfold vk
  rw [fair_mass, Fintype.card_fin]
  simp only [letter3_sg]

theorem pairs_fair (n : ℕ) : pairs 0 0 n = 4 * n.choose 2 * (1/2)^n := by
  have h₀ : (univ.filter fun b : Fin 2 → Bool =>
    ∑ i : Fin 2, (if (i:ℕ) < 0 then -1 else 1) * bv (b i) = 0).card = 2 := by decide
  have h₁ : (univ.filter fun b : Fin 2 → Bool =>
    ∑ i : Fin 2, (if (i:ℕ) < 1 then -1 else 1) * bv (b i) = 0).card = 2 := by decide
  unfold pairs
  rw [vk_fair, vk_fair, h₀, h₁]
  norm_num; ring

theorem fours_fair (n : ℕ) : fours 0 0 n = 16 * n.choose 4 * (3/8)^n := by
  have h₀ : (univ.filter fun b : Fin 4 → Bool =>
    ∑ i : Fin 4, (if (i:ℕ) < 0 then -1 else 1) * bv (b i) = 0).card = 6 := by decide
  have h₁ : (univ.filter fun b : Fin 4 → Bool =>
    ∑ i : Fin 4, (if (i:ℕ) < 1 then -1 else 1) * bv (b i) = 0).card = 6 := by decide
  have h₂ : (univ.filter fun b : Fin 4 → Bool =>
    ∑ i : Fin 4, (if (i:ℕ) < 2 then -1 else 1) * bv (b i) = 0).card = 6 := by decide
  unfold fours
  rw [vk_fair, vk_fair, vk_fair, h₀, h₁, h₂]
  norm_num; ring

end FiniteMath.SecondTerm
end
