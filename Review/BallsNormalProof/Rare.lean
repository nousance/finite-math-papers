module

public import Review.BallsNormalProof.Sandwich
public import Review.BallsStripProof.Tail

@[expose] public section

/-! # Unusual coordinates are rare -/

noncomputable section
namespace BallsNormal
open Finset
open BallsStrip (lined mode_real tail card_lined ones_eq)
open scoped Classical

/-- The number of places with a given property is concentrated about its mean for independent
bits. -/
theorem lined_center {K L : Type} [Fintype K] [Fintype L] (w : L → ℕ) (hw : ∀ l, w l ≤ Fintype.card K)
    (φ : (L → Bool) → ℝ) (φ0 : ∀ x, 0 ≤ φ x) (φ1 : ∀ x, φ x ≤ 1) (k0 : 0 < Fintype.card K) :
    ∀ l : ℝ, 0 ≤ l → l ≤ 2 * Fintype.card K →
      (#{y ∈ lined (K := K) w | l < |∑ j, φ (y j) - Fintype.card K *
          ∑ x : L → Bool, (∏ i, if x i then (w i : ℝ) / Fintype.card K else 1 - (w i : ℝ) / Fintype.card K) * φ x|} : ℝ) ≤
        ((Fintype.card K : ℝ) + 1) ^ Fintype.card L *
          (2 * Real.exp (-(l ^ 2 / (4 * Fintype.card K)))) * #(lined (K := K) w) := by
  set k : ℕ := Fintype.card K with hk
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  set p : L → ℝ := fun l => w l / k
  have p0 : ∀ l, 0 ≤ p l := fun l => by positivity
  have p1 : ∀ l, 0 ≤ 1 - p l := fun l => by
    have : p l ≤ 1 := by
      simp only [p]; rw [div_le_one k0']; exact_mod_cast hw l
    linarith
  set ν : (L → Bool) → ℝ := fun x => ∏ l, if x l then p l else 1 - p l with hν
  have ν0 : ∀ x, 0 ≤ ν x := fun x => prod_nonneg fun l _ => by split_ifs; exacts [p0 l, p1 l]
  have ν1 : ∑ x, ν x = 1 := by
    simp only [hν]
    rw [← Fintype.prod_sum (fun l (b : Bool) => if b then p l else 1 - p l)]
    refine prod_eq_one fun l _ => ?_
    simp
  set c : ℝ := ∏ l, (p l ^ w l * (1 - p l) ^ (k - w l)) with hc
  have weight : ∀ y ∈ lined (K := K) w, ∏ j, ν (y j) = c := by
    intro y hy
    have hy : ∀ l, ∑ j, (y j l).toNat = w l := by simpa [lined] using hy
    simp only [hν, hc]
    rw [prod_comm]
    refine prod_congr rfl fun l _ => ?_
    rw [prod_ite, prod_const, prod_const]
    have h1 : #{j | y j l = true} = w l := by rw [← hy l, ones_eq (fun j => y j l)]
    have h2 : #{j | ¬ y j l = true} = k - w l := by
      have := card_filter_add_card_filter_not (s := (univ : Finset K)) (fun j => y j l = true)
      rw [card_univ, ← hk] at this; omega
    rw [h1, h2]
  have total : 1 ≤ ((k : ℝ) + 1) ^ Fintype.card L * (#(lined (K := K) w) * c) := by
    rw [card_lined, ← hk, hc]
    push_cast
    rw [← prod_mul_distrib, ← card_univ (α := L), ← prod_const, ← prod_mul_distrib]
    exact prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun l _ => mode_real (hw l) k0
  intro l l0 l1
  have ht := tail (K := K) ν φ ν0 ν1 φ0 φ1 l0 (by rw [← hk]; exact k0) (by rw [← hk]; exact l1)
  rw [← hk] at ht
  set B := {y ∈ lined (K := K) w | l < |∑ j, φ (y j) - k * ∑ x, ν x * φ x|}
  have h1 : (#B : ℝ) * c ≤ 2 * Real.exp (-(l ^ 2 / (4 * k))) := by
    refine le_trans ?_ ht
    rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun y hy => weight y (mem_filter.1 hy).1]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => prod_nonneg fun j _ => ν0 _
    intro y hy
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩
  calc (#B : ℝ) = #B * 1 := (mul_one _).symm
    _ ≤ #B * (((k : ℝ) + 1) ^ Fintype.card L * (#(lined (K := K) w) * c)) := by gcongr
    _ = ((k : ℝ) + 1) ^ Fintype.card L * (#B * c) * #(lined (K := K) w) := by ring
    _ ≤ _ := by gcongr


variable {S : Type} [Fintype S]

lemma prod_diff {ι : Type} (T : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ T, 0 ≤ b i ∧ b i ≤ 1) : |∏ i ∈ T, a i - ∏ i ∈ T, b i| ≤ ∑ i ∈ T, |a i - b i| := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have h1 := ih (fun j hj => ha j (mem_insert_of_mem hj)) (fun j hj => hb j (mem_insert_of_mem hj))
    obtain ⟨a0, a1⟩ := ha i (mem_insert_self _ _)
    have p0 : 0 ≤ ∏ i ∈ T, b i := prod_nonneg fun j hj => (hb j (mem_insert_of_mem hj)).1
    have p1 : ∏ i ∈ T, b i ≤ 1 := prod_le_one₀ (fun j hj => (hb j (mem_insert_of_mem hj)).1)
      fun j hj => (hb j (mem_insert_of_mem hj)).2
    have e : a i * ∏ i ∈ T, a i - b i * ∏ i ∈ T, b i =
        a i * (∏ i ∈ T, a i - ∏ i ∈ T, b i) + (a i - b i) * ∏ i ∈ T, b i := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg p0, add_comm]
    refine add_le_add (mul_le_of_le_one_right (abs_nonneg _) p1) ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) a1).trans h1

lemma bit_mean {p : ℝ} (p0 : 0 < p) (p1 : p < 1) : p * bit p True + (1 - p) * bit p False = 0 := by
  have h := complete (S := Unit) p0 p1 {()} ∅
  have q0 : 0 < 1 - p := by linarith
  unfold bit
  simp only [ite_true, ite_false]
  have s1 : Real.sqrt ((1 - p) / p) = Real.sqrt (1 - p) / Real.sqrt p := Real.sqrt_div q0.le p
  have s2 : Real.sqrt (p / (1 - p)) = Real.sqrt p / Real.sqrt (1 - p) := Real.sqrt_div p0.le _
  have a0 : 0 < Real.sqrt p := Real.sqrt_pos.2 p0
  have b0 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.2 q0
  have a1 : Real.sqrt p ^ 2 = p := Real.sq_sqrt p0.le
  have b1 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt q0.le
  rw [s1, s2]
  field_simp
  rw [a1, b1]; ring

lemma lam_chi {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {A : Finset S} (hA : A.Nonempty) :
    ∑ x : Finset S, lam p x * chi p A x = 0 := by
  have e : ∀ x : Finset S, lam p x * chi p A x =
      (∏ i ∈ x, p * (if i ∈ A then bit p True else 1)) *
        ∏ i ∈ univ \ x, (1 - p) * (if i ∈ A then bit p False else 1) := by
    intro x
    have h1 : chi p A x = ∏ i, if i ∈ A then bit p (i ∈ x) else 1 := by unfold chi; simp
    rw [h1]; unfold lam
    rw [← prod_mul_distrib, ← prod_mul_prod_compl x, compl_eq_univ_sdiff]
    congr 1
    · refine prod_congr rfl fun i hi => ?_; simp [hi]
    · refine prod_congr rfl fun i hi => ?_
      have : i ∉ x := (mem_sdiff.1 hi).2
      simp [this]
  simp only [e]
  rw [← powerset_univ, ← prod_add]
  obtain ⟨i, hi⟩ := hA
  refine prod_eq_zero (mem_univ i) ?_
  simp only [hi, ite_true]
  exact bit_mean p0 p1

/-- Any polynomial times exp(- c rad(k)^2) is small. -/
lemma small_exp (a D : ℕ) {c : ℝ} (c0 : 0 < c) : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, 1 ≤ k →
    ((k : ℝ) + 1) ^ a * Real.exp (-(c * rad k ^ 2)) ≤ M / k ^ D := by
  set j := 4 * (a + D) with hj
  refine ⟨2 ^ a * (j.factorial / c ^ j), by positivity, fun k hk => ?_⟩
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have h1 := Real.pow_div_factorial_le_exp (c * rad k ^ 2) (by positivity) j
  have h2 : (c * rad k ^ 2) ^ j = c ^ j * (k : ℝ) ^ (a + D) := by
    rw [mul_pow, ← pow_mul, hj, show 2 * (4 * (a + D)) = 8 * (a + D) by ring, pow_mul (rad k), (rad_pow k).2]
  rw [h2] at h1
  have h3 : Real.exp (-(c * rad k ^ 2)) ≤ j.factorial / c ^ j / k ^ (a + D) := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) h1).trans (le_of_eq ?_)
    field_simp
  calc _ ≤ (2 * (k : ℝ)) ^ a * (j.factorial / c ^ j / k ^ (a + D)) := by gcongr; linarith
    _ = _ := by rw [mul_pow, pow_add]; field_simp

/-- Large coordinates are rare. -/
lemma rare (s : ℕ) {η m : ℝ} (η0 : 0 < η) (m0 : 0 ≤ m) (D : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧
    ∀ (S : Type) [Fintype S], Fintype.card S = s → ∀ (K : Type) [Fintype K], k₀ ≤ Fintype.card K → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ w : S → ℕ, (∀ i, |(w i : ℝ) - Fintype.card K * p| ≤ m) → (∀ i, w i ≤ Fintype.card K) →
        (#{f ∈ linesF K w | ¬ ∀ A, |vec p f A| ≤ rad (Fintype.card K)} : ℝ) ≤
          M / (Fintype.card K : ℝ) ^ D * #(linesF K w) := by
  set B : ℝ := 2 ^ s * (1 / η) ^ s with hB
  have B0 : 0 < B := by positivity
  set c : ℝ := (1 / (2 * B)) ^ 2 / 4 with hc
  have c0 : 0 < c := by positivity
  obtain ⟨M, M0, hM⟩ := small_exp s D c0
  obtain ⟨k₀, k1, hR⟩ := rad_large (max (max 1 (1 / (2 * B))) (2 * (B * (s * m))))
  refine ⟨2 ^ s * (2 * M), by positivity, k₀, k1, fun S _ hs K _ hK p p0 p1 w hw hwk => ?_⟩
  subst hs
  set k := Fintype.card K with hk
  have kk : 1 ≤ k := k1.trans hK
  have k0 : (0 : ℝ) < k := by exact_mod_cast kk
  have hRk := hR k hK
  set R := rad k with hRd
  have R1 : 1 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hRk
  have RB : 1 / (2 * B) ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hRk
  have Rm : 2 * (B * (Fintype.card S * m)) ≤ R := (le_max_right _ _).trans hRk
  have R0 : 0 < R := by linarith
  obtain ⟨R4, R8⟩ := rad_pow k
  rw [← hRd] at R4 R8
  have r0 : 0 < Real.sqrt k := Real.sqrt_pos.2 k0
  have pp : 0 < p := by linarith
  have pp1 : p < 1 := by linarith
  set l : ℝ := 1 / (2 * B) * R * R ^ 4 with hl
  have l0 : 0 ≤ l := by positivity
  have l1 : l ≤ 2 * k := by
    calc l ≤ R * R * R ^ 4 := by rw [hl]; gcongr
      _ = R ^ 6 := by ring
      _ ≤ R ^ 8 := pow_le_pow_right₀ R1 (by norm_num)
      _ ≤ 2 * k := by rw [R8]; linarith
  have lexp : l ^ 2 / (4 * k) = c * R ^ 2 := by rw [hl, hc, ← R8]; field_simp
  set supp : (S → Bool) → Finset S := fun x => univ.filter fun i => x i = true with hsupp
  set φ : Finset S → (S → Bool) → ℝ := fun x z => if supp z = x then 1 else 0 with hφ
  set q : Finset S → ℝ := fun x => k * ∑ z : S → Bool, (∏ i, if z i then (w i : ℝ) / k else 1 - (w i : ℝ) / k) * φ x z with hq
  have qe : ∀ x, |q x - k * lam p x| ≤ Fintype.card S * m := by
    intro x
    have e : ∑ z : S → Bool, (∏ i, if z i then (w i : ℝ) / k else 1 - (w i : ℝ) / k) * φ x z =
        ∏ i, if i ∈ x then (w i : ℝ) / k else 1 - (w i : ℝ) / k := by
      rw [sum_eq_single (fun i => decide (i ∈ x))]
      · simp [hφ, hsupp]
      · intro z _ hz
        have : supp z ≠ x := by
          rintro rfl
          exact hz (by funext i; simp [hsupp])
        simp [hφ, this]
      · intro h; exact absurd (mem_univ _) h
    simp only [hq]
    rw [e, ← mul_sub, abs_mul, abs_of_pos k0]
    have w1 : ∀ i, 0 ≤ (w i : ℝ) / k ∧ (w i : ℝ) / k ≤ 1 := fun i =>
      ⟨by positivity, by rw [div_le_one k0]; exact_mod_cast hwk i⟩
    have h := prod_diff (univ : Finset S) (fun i => if i ∈ x then (w i : ℝ) / k else 1 - (w i : ℝ) / k)
      (fun i => if i ∈ x then p else 1 - p)
      (fun i _ => by have := w1 i; split_ifs <;> constructor <;> linarith [this.1, this.2])
      (fun i _ => by split_ifs <;> constructor <;> linarith)
    have h2 : ∑ i, |(if i ∈ x then (w i : ℝ) / k else 1 - (w i : ℝ) / k) - (if i ∈ x then p else 1 - p)| ≤ Fintype.card S * (m / k) := by
      calc _ ≤ ∑ _i : S, m / k := by
            refine sum_le_sum fun i _ => ?_
            have h3 : |(w i : ℝ) / k - p| ≤ m / k := by
              have : (w i : ℝ) / k - p = ((w i : ℝ) - k * p) / k := by field_simp
              rw [this, abs_div, abs_of_pos k0]; gcongr; exact hw i
            split_ifs
            · exact h3
            · rw [show 1 - (w i : ℝ) / k - (1 - p) = -((w i : ℝ) / k - p) by ring, abs_neg]; exact h3
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    unfold lam
    calc _ ≤ (k : ℝ) * (Fintype.card S * (m / k)) := by gcongr; exact h.trans h2
      _ = _ := by field_simp
  -- a large coordinate needs a large deviation
  have dev : ∀ f : K → Finset S, (∀ x, |(times f x : ℝ) - q x| ≤ l) → ∀ A : Free S, |vec p f A| ≤ R := by
    intro f hf A
    have hA : (A.1).Nonempty := card_pos.1 (by have := A.2; omega)
    have e : ∑ j, chi p A.1 (f j) = ∑ x, ((times f x : ℝ) - k * lam p x) * chi p A.1 x := by
      simp only [sub_mul, sum_sub_distrib, mul_assoc]
      rw [← mul_sum, lam_chi pp pp1 hA, mul_zero, sub_zero, sum_times f (fun x => chi p A.1 x)]
    unfold vec
    rw [← hk, e, abs_div, abs_of_pos r0, div_le_iff₀ r0]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _x : Finset S, (l + Fintype.card S * m) * (1 / η) ^ Fintype.card S := by
          refine sum_le_sum fun x _ => ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (chi_bound η0 p0 p1 _ _) (abs_nonneg _) (by positivity)
          have := abs_add_le ((times f x : ℝ) - q x) (q x - k * lam p x)
          rw [sub_add_sub_cancel] at this
          linarith [hf x, qe x]
      _ = B * (l + Fintype.card S * m) := by rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, hB]; push_cast; ring
      _ ≤ R * R ^ 4 := by
          have h1 : B * l = R * R ^ 4 / 2 := by rw [hl]; field_simp
          have h2 : B * (Fintype.card S * m) ≤ R / 2 := by linarith
          have h3 : R ≤ R * R ^ 4 := le_mul_of_one_le_right R0.le (one_le_pow₀ R1)
          rw [mul_add, h1]; linarith
      _ = _ := by rw [R4]
  -- transport to words with bits
  have card : ∀ P : (K → Finset S) → Prop, #{f ∈ linesF K w | P f} = #{y ∈ lined (K := K) w | P fun j => supp (y j)} := by
    intro P
    refine card_nbij' (fun f j i => decide (i ∈ f j)) (fun y j => supp (y j)) ?_ ?_ ?_ ?_
    · intro f hf
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hf)
      have e : (fun j => supp fun i => decide (i ∈ f j)) = f := by funext j; simp [hsupp]
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, by rw [e]; exact h2⟩)
      rw [ones_eq (fun j => decide (i ∈ f j)), ← (mem_filter.1 h1).2 i]; simp
    · intro y hy
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hy)
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, h2⟩)
      rw [← (mem_filter.1 h1).2 i, ones_eq (fun j => y j i)]; simp [hsupp]
    · intro f _; funext j; simp [hsupp]
    · intro y _; funext j i; simp [hsupp]
  have tot : #(linesF K w) = #(lined (K := K) w) := by
    have := card (fun _ => True); simpa using this
  have h1 : (#{f ∈ linesF K w | ¬ ∀ A, |vec p f A| ≤ R} : ℝ) ≤
      ∑ x : Finset S, (#{y ∈ lined (K := K) w | l < |∑ j, φ x (y j) - q x|} : ℝ) := by
    have : #{f ∈ linesF K w | ¬ ∀ A, |vec p f A| ≤ R} ≤
        ∑ x : Finset S, #{y ∈ lined (K := K) w | l < |∑ j, φ x (y j) - q x|} := by
      have e0 : #{f ∈ linesF K w | ¬ ∀ A, |vec p f A| ≤ R} =
          #{y ∈ lined (K := K) w | ¬ ∀ A, |vec p (fun j => supp (y j)) A| ≤ R} :=
        Eq.trans (by congr) (Eq.trans (card fun f => ¬ ∀ A, |vec p f A| ≤ R) (by congr))
      rw [e0]
      refine le_trans (card_le_card ?_) card_biUnion_le
      intro y hy
      rw [mem_filter] at hy
      obtain ⟨h1, h2⟩ := hy
      have : ¬ ∀ x, |(times (fun j => supp (y j)) x : ℝ) - q x| ≤ l := fun h => h2 (dev _ h)
      push Not at this
      obtain ⟨x, hx⟩ := this
      refine mem_biUnion.2 ⟨x, mem_univ _, mem_filter.2 ⟨h1, ?_⟩⟩
      have e : (times (fun j => supp (y j)) x : ℝ) = ∑ j, φ x (y j) := by
        unfold times; rw [card_filter]; push_cast; rfl
      rwa [e] at hx
    exact_mod_cast this
  refine h1.trans ?_
  have h2 : ∀ x : Finset S, (#{y ∈ lined (K := K) w | l < |∑ j, φ x (y j) - q x|} : ℝ) ≤
      ((k : ℝ) + 1) ^ Fintype.card S * (2 * Real.exp (-(l ^ 2 / (4 * k)))) * #(lined (K := K) w) := fun x =>
    lined_center (K := K) w hwk (φ x) (fun z => by simp only [hφ]; positivity)
      (fun z => by simp only [hφ]; split_ifs <;> norm_num) (by omega) l l0 l1
  calc _ ≤ ∑ _x : Finset S, ((k : ℝ) + 1) ^ Fintype.card S * (2 * Real.exp (-(l ^ 2 / (4 * k)))) * #(lined (K := K) w) :=
        sum_le_sum fun x _ => h2 x
    _ = 2 ^ Fintype.card S * (2 * (((k : ℝ) + 1) ^ Fintype.card S * Real.exp (-(c * R ^ 2)))) * #(lined (K := K) w) := by
        rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, lexp]; push_cast; ring
    _ ≤ 2 ^ Fintype.card S * (2 * (M / k ^ D)) * #(lined (K := K) w) := by gcongr; exact hM k kk
    _ = _ := by rw [tot]; ring

end BallsNormal
