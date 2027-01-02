module

public import Review.BallsGroupsProof.Basic
public import Review.BallsGumbelProof.Rates
public import Review.BallsFillingProof.Words

@[expose] public section

/-! # Frequencies of patterns on a growing number of rows -/

noncomputable section
namespace BallsGroup
open Finset
open BallsStrip (lined card_lined mode_real tables Segments segments corner conditional independent fillings turn fillings_card fill)
open scoped Classical

/-- The probability of a word of independent bits. -/
def word {L : Type} [Fintype L] (p : ℝ) (x : L → Bool) : ℝ := ∏ l, if x l then p else 1 - p

lemma word_nonneg {L : Type} [Fintype L] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : L → Bool) : 0 ≤ word p x :=
  prod_nonneg fun l _ => by split_ifs <;> linarith

lemma word_sum {L : Type} [Fintype L] (p : ℝ) : ∑ x : L → Bool, word p x = 1 := by
  unfold word
  rw [← Fintype.prod_sum (fun (_ : L) (b : Bool) => if b then p else 1 - p)]
  exact prod_eq_one fun l _ => by simp

lemma lined_tail {K L : Type} [Fintype K] [Fintype L] (d : ℕ) (hw : d ≤ Fintype.card K)
    (φ : (L → Bool) → ℝ) (φ0 : ∀ x, 0 ≤ φ x) (φ1 : ∀ x, φ x ≤ 1) (k0 : 0 < Fintype.card K) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 2 * Fintype.card K) :
      (#{y ∈ lined (K := K) (fun _ : L => d) | l < |∑ j, φ (y j) - Fintype.card K * ∑ x, word (d / Fintype.card K) x * φ x|} : ℝ) ≤
        ((Fintype.card K : ℝ) + 1) ^ Fintype.card L *
          (2 * Real.exp (-(l ^ 2 / (4 * Fintype.card K)))) * #(lined (K := K) (fun _ : L => d)) := by
  set k : ℕ := Fintype.card K with hk
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  set p : ℝ := d / k
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 := by simp only [p]; rw [div_le_one k0']; exact_mod_cast hw
  set c : ℝ := ∏ _l : L, (p ^ d * (1 - p) ^ (k - d)) with hc
  have weight : ∀ y ∈ lined (K := K) (fun _ : L => d), ∏ j, word p (y j) = c := by
    intro y hy
    have hy : ∀ l, ∑ j, (y j l).toNat = d := by simpa [lined] using hy
    simp only [word, hc]
    rw [prod_comm]
    refine prod_congr rfl fun l _ => ?_
    rw [prod_ite, prod_const, prod_const]
    have h1 : #{j | y j l = true} = d := by rw [← hy l, BallsStrip.ones_eq (fun j => y j l)]
    have h2 : #{j | ¬ y j l = true} = k - d := by
      have := card_filter_add_card_filter_not (s := (univ : Finset K)) (fun j => y j l = true)
      rw [card_univ, ← hk] at this; omega
    rw [h1, h2]
  have total : 1 ≤ ((k : ℝ) + 1) ^ Fintype.card L * (#(lined (K := K) (fun _ : L => d)) * c) := by
    rw [card_lined, ← hk, hc]
    push_cast
    rw [← prod_mul_distrib, ← card_univ (α := L), ← prod_const, ← prod_mul_distrib]
    exact prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun l _ => mode_real hw k0
  have ht := BallsStrip.tail (K := K) (word (L := L) p) φ (word_nonneg p0 p1) (word_sum p) φ0 φ1 l0 (by rw [← hk]; exact k0) (by rw [← hk]; exact l1)
  rw [← hk] at ht
  set B := {y ∈ lined (K := K) (fun _ : L => d) | l < |∑ j, φ (y j) - k * ∑ x, word p x * φ x|}
  have h1 : (#B : ℝ) * c ≤ 2 * Real.exp (-(l ^ 2 / (4 * k))) := by
    refine le_trans ?_ ht
    rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun y hy => weight y (mem_filter.1 hy).1]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => prod_nonneg fun j _ => word_nonneg p0 p1 _
    intro y hy
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩
  calc (#B : ℝ) = #B * 1 := (mul_one _).symm
    _ ≤ #B * (((k : ℝ) + 1) ^ Fintype.card L * (#(lined (K := K) (fun _ : L => d)) * c)) := by gcongr
    _ = ((k : ℝ) + 1) ^ Fintype.card L * (#B * c) * #(lined (K := K) (fun _ : L => d)) := by ring
    _ ≤ _ := by gcongr

variable {n : ℕ}

lemma lined_ratio {K L β : Type} [Fintype K] [Fintype L] (hK : Fintype.card K = n) {d : ℕ} (hw : d ≤ n)
    (φ : (L → Bool) → ℝ) (φ0 : ∀ x, 0 ≤ φ x) (φ1 : ∀ x, φ x ≤ 1) (n0 : 0 < n) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 2 * n) (R : Finset β) :
    (#({y ∈ lined (K := K) (fun _ : L => d) | l < |∑ j, φ (y j) - n * ∑ x, word (d / n) x * φ x|} ×ˢ R) : ℝ) /
      #(lined (K := K) (fun _ : L => d) ×ˢ R) ≤ ((n : ℝ) + 1) ^ Fintype.card L * (2 * Real.exp (-(l ^ 2 / (4 * n)))) := by
  subst hK
  rw [card_product, card_product]
  push_cast
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lined_tail (K := K) (L := L) d hw φ φ0 φ1 n0 l0 l1) (Nat.cast_nonneg _)

/-- Deviation of the number of columns with a property that depends on few rows. -/
theorem rows_tail {η : ℝ} (hη : 0 < η) : ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∃ n₀ : ℕ, ∀ n d m : ℕ, n₀ ≤ n → 0 < n →
    η * n ≤ d → d ≤ (1 - η) * n → m ≤ κ * n → m ≤ d → (tables n d).Nonempty → ∀ I : Finset (Fin n), #I ≤ m →
      ∀ φ : (I → Bool) → ℝ, (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) → ∀ l : ℝ, 0 ≤ l → l ≤ 2 * n →
        BallsNormal.prob n d (fun X => l < |∑ j, φ (fun i => X i j) - n * ∑ x, word (d / n) x * φ x|) ≤
          Real.exp (C * m ^ 2) * (((n : ℝ) + 1) ^ m * (2 * Real.exp (-(l ^ 2 / (4 * n))))) := by
  obtain ⟨C, κ, k0, n₀, h⟩ := BallsStrip.many hη
  refine ⟨|C|, κ, abs_nonneg C, k0, n₀, fun n d m hn n0 h1 h2 hm hd ne I hI φ φ0 φ1 l l0 l1 => ?_⟩
  let J : Finset (Fin n) := ∅
  let KK := {j : Fin n // j ∉ J}
  have cK : Fintype.card KK = n := by
    rw [Fintype.card_subtype]; simp [J]
  have dn : d ≤ n := by
    have : (d : ℝ) ≤ n := h2.trans (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact_mod_cast this
  have sumK : ∀ g : Fin n → ℝ, ∑ j : KK, g j = ∑ j, g j := fun g => by
    symm; exact Finset.sum_subtype _ (fun x => by simp [J]) g
  let A : Segments I J → Prop := fun s => l < |∑ j : KK, φ (fun i => s.1 i j) - n * ∑ x, word (d / n) x * φ x|
  refine BallsNormal.prob_le (I := I) (J := J) (A := A) ne (fun X _ hX => ?_) fun z hz => ?_
  · simp only [A, segments]
    rw [sumK fun j => φ fun i => X i j]; exact hX
  · refine ((h n d m hn h1 h2 hm I J hI (by simp [J]) z hz A).2).trans ?_
    have e1 : Real.exp (C * m ^ 2) ≤ Real.exp (|C| * m ^ 2) := Real.exp_le_exp.2 (by gcongr; exact le_abs_self C)
    refine mul_le_mul e1 ?_ (BallsStrip.independent_nonneg z A) (Real.exp_pos _).le
    unfold independent
    let P : ({j // j ∉ J} → I → Bool) × ({i // i ∉ I} → J → Bool) → Prop := fun t => l < |∑ j : KK, φ (t.1 j) - n * ∑ x, word (d / n) x * φ x|
    have c1 := fillings_card (d := d) (m := m) hI (by simp [J]) hd z P
    have c2 := fillings_card (d := d) (m := m) hI (by simp [J]) hd z (fun _ => True)
    simp only [filter_true] at c2
    have c1' : #{s ∈ fillings d z | A s} = #{t ∈ fill {i // i ∉ I} {j // j ∉ J} d z | P t} := by rw [← c1]; rfl
    rw [c1', c2]
    unfold fill
    have z0 : (fun a : I => d - ∑ b, (z a b).toNat) = fun _ => d := by
      funext a
      rw [sum_eq_zero fun (x : J) _ => absurd x.2 (Finset.notMem_empty x.1)]; rfl
    rw [z0]
    set R := lined (K := {i // i ∉ I}) (fun b : J => d - ∑ a, (z a b).toNat)
    have e2 : ({t ∈ lined (K := {j // j ∉ J}) (fun _ : I => d) ×ˢ R | P t}) =
        ({y ∈ lined (K := KK) (fun _ : I => d) | l < |∑ j : KK, φ (y j) - n * ∑ x, word (d / n) x * φ x|}) ×ˢ R := by
      ext t; simp only [mem_filter, mem_product, P]; tauto
    rw [e2]
    have key := lined_ratio (K := KK) (L := I) cK dn φ φ0 φ1 n0 l0 l1 R
    rw [Fintype.card_coe] at key
    refine le_trans (le_of_eq ?_) (key.trans ?_)
    · congr!
    have r1 : ((n : ℝ) + 1) ^ #I ≤ ((n : ℝ) + 1) ^ m := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hI
    gcongr

/-- The probability of prescribed numbers of ones in each class. -/
lemma pattern_prob {S Γ : Type} [Fintype S] [Fintype Γ] (ρ : S → Γ) (t : Γ → ℕ) (p : ℝ) (c : Γ → ℕ) (hc : ∀ g, Fintype.card {i // ρ i = g} = c g) :
    ∑ x : S → Bool with ∀ g, #{i | ρ i = g ∧ x i = true} = t g, word p x =
      ∏ g, ((c g).choose (t g) : ℝ) * p ^ t g * (1 - p) ^ (c g - t g) := by
  have one : ∀ g, ∑ y : {i // ρ i = g} → Bool with #{i | y i = true} = t g, word p y =
      ((c g).choose (t g) : ℝ) * p ^ t g * (1 - p) ^ (c g - t g) := by
    intro g
    have hcg := hc g
    have : ∀ y ∈ ({y : {i // ρ i = g} → Bool | #{i | y i = true} = t g} : Finset _), word p y = p ^ t g * (1 - p) ^ (c g - t g) := by
      intro y hy
      have hy := (mem_filter.1 hy).2
      unfold word
      rw [prod_ite, prod_const, prod_const, hy]
      congr 2
      have := card_filter_add_card_filter_not (s := (univ : Finset {i // ρ i = g})) (fun j => y j = true)
      rw [card_univ, hcg] at this; omega
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 3
    have := BallsFill.card_words (H := {i // ρ i = g}) (t g)
    rw [hcg] at this; rw [← this]; unfold BallsFill.words; congr!
  rw [prod_congr rfl fun g _ => (one g).symm, prod_univ_sum]
  let e : (S → Bool) ≃ (∀ g, {i // ρ i = g} → Bool) :=
    ⟨fun x g i => x i, fun y i => y (ρ i) ⟨i, rfl⟩, fun x => rfl, fun y => by
      funext g i; obtain ⟨i, rfl⟩ := i; rfl⟩
  refine sum_equiv e (fun x => ?_) fun x _ => ?_
  · simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun g => ?_
    have : #{i : {i // ρ i = g} | e x g i = true} = #{i | ρ i = g ∧ x i = true} := by
      rw [← card_map (Function.Embedding.subtype _)]
      congr 1; ext i; simp [e, and_comm]
    rw [this]
  · unfold word
    rw [← prod_fiberwise univ ρ]
    refine prod_congr rfl fun g _ => ?_
    symm; exact (Finset.prod_subtype _ (fun x => by simp) fun i => if x i = true then p else 1 - p).symm

end BallsGroup
