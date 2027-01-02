module

public import Review.BallsFillingProof.Fiber
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section

/-! Sampling with and without replacement: the average score. -/

noncomputable section
namespace BallsFill
open Finset
open scoped Classical

variable {n : ℕ}

/-- Mean of f under the binomial law. -/
def mean (h : ℕ) (p : ℝ) : ℝ :=
  ∑ t ∈ range (h + 1), (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) * Real.log (h.choose t)

lemma sum_all (h : ℕ) (A : Finset (Fin n)) (f : ℕ → ℝ) :
    ∑ g : Fin h → Fin n, f #{i | g i ∈ A} =
      ∑ t ∈ range (h + 1), (h.choose t : ℝ) * ((#A : ℝ) ^ t * (#Aᶜ : ℝ) ^ (h - t) * f t) := by
  have h1 := Finset.sum_fiberwise (s := (univ : Finset (Fin h → Fin n))) (g := fun g => univ.filter fun i => g i ∈ A)
    (f := fun g => f #{i | g i ∈ A})
  rw [← h1]
  have h2 : ∀ B : Finset (Fin h), ∑ g : Fin h → Fin n with (univ.filter fun i => g i ∈ A) = B, f #{i | g i ∈ A} =
      (#A : ℝ) ^ #B * (#Aᶜ : ℝ) ^ (h - #B) * f #B := by
    intro B
    rw [Finset.sum_congr rfl (g := fun _ => f #B) (fun g hg => by rw [(mem_filter.1 hg).2]), sum_const, nsmul_eq_mul]
    congr 1
    have : (univ.filter fun g : Fin h → Fin n => (univ.filter fun i => g i ∈ A) = B) =
        Fintype.piFinset (fun i => if i ∈ B then A else Aᶜ) := by
      ext g
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro rfl i
        by_cases hi : g i ∈ A <;> simp [hi]
      · intro h; ext i
        have := h i
        by_cases hi : i ∈ B
        · simpa [hi] using this
        · simp only [hi, if_neg, not_false_iff, mem_compl] at this
          simp [hi, this]
    rw [this, Fintype.card_piFinset]
    have e : ∀ i, #(if i ∈ B then A else Aᶜ) = if i ∈ B then #A else #Aᶜ := fun i => by split_ifs <;> rfl
    simp only [e]
    rw [Finset.prod_ite]
    simp only [prod_const]
    have e1 : #{i | i ∈ B} = #B := by simp
    have e2 : #{i : Fin h | i ∉ B} = h - #B := by
      have : (univ.filter fun i : Fin h => i ∉ B) = Bᶜ := by ext; simp
      rw [this, card_compl]; simp
    rw [e1, e2]; push_cast; rfl
  rw [Finset.sum_congr rfl fun B _ => h2 B]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun k => (#A : ℝ) ^ k * (#Aᶜ : ℝ) ^ (h - k) * f k)]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma sum_inj (h : ℕ) (F : Finset (Fin n) → ℝ) :
    ∑ g : Fin h → Fin n with Function.Injective g, F (univ.image g) = h.factorial * ∑ I ∈ powersetCard h univ, F I := by
  have hmap : ∀ g ∈ univ.filter (fun g : Fin h → Fin n => Function.Injective g), univ.image g ∈ powersetCard h univ := by
    intro g hg
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_image_of_injective _ (mem_filter.1 hg).2]; simp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Finset.sum_congr rfl (g := fun _ => F I) (fun g hg => by rw [(mem_filter.1 hg).2]), sum_const, nsmul_eq_mul]
  congr 1
  have hc := (mem_powersetCard.1 hI).2
  have : ((univ.filter (fun g : Fin h → Fin n => Function.Injective g)).filter fun g => univ.image g = I) =
      (univ : Finset (Fin h ↪ ↥I)).image (fun e i => (e i).1) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun i => ⟨g i, h2 ▸ mem_image_of_mem g (mem_univ i)⟩, fun i j hij => h1 (by simpa using hij)⟩, rfl⟩
    · rintro ⟨e, rfl⟩
      have hinj : Function.Injective fun i => (e i).1 := fun i j hij => e.injective (Subtype.ext hij)
      refine ⟨hinj, Finset.eq_of_subset_of_card_le ?_ ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := mem_image.1 hx
        exact (e i).2
      · rw [card_image_of_injective _ hinj, hc]; simp
  rw [this, card_image_of_injective]
  · rw [card_univ, Fintype.card_embedding_eq]; simp [hc, Nat.descFactorial_self]
  · intro e e' h; ext i; exact congrArg Fin.val (congrFun h i)

lemma card_inj (h : ℕ) : #(univ.filter fun g : Fin h → Fin n => Function.Injective g) = n.descFactorial h := by
  have := sum_inj (n := n) h (fun _ => 1)
  simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact_mod_cast this

/-- Most tuples are injective. -/
lemma desc_lower (h : ℕ) (hn : h ≤ n) (hpos : 1 ≤ n) :
    (n : ℝ) ^ h * (1 - (h : ℝ) ^ 2 / n) ≤ n.descFactorial h := by
  have h1 : ((n + 1 - h) ^ h : ℕ) ≤ n.descFactorial h := Nat.pow_sub_le_descFactorial n h
  have h2 : (((n + 1 - h : ℕ) : ℝ)) ^ h ≤ n.descFactorial h := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  refine le_trans ?_ h2
  have h3 : (n : ℝ) * (1 + -(h / n : ℝ)) ≤ ((n + 1 - h : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; linarith
  have h4 : (0 : ℝ) ≤ 1 + -(h / n : ℝ) := by
    have : (h : ℝ) ≤ n := by exact_mod_cast hn
    have : (h / n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact this
    linarith
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg hn0.le h4) h3 h)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h5 := one_add_mul_le_pow (a := -(h / n : ℝ)) (by linarith) h
  refine le_trans (le_of_eq ?_) h5
  ring

/-- Drawing without replacement compared with drawing with replacement. -/
lemma draws (h : ℕ) (hn : h ≤ n) (hpos : 1 ≤ n) (A : Finset (Fin n)) (f : ℕ → ℝ) (M : ℝ) (hM : ∀ t ≤ h, |f t| ≤ M) :
    |(∑ I ∈ powersetCard h univ, f #{i ∈ I | i ∈ A}) / (n.choose h : ℝ) -
      ∑ t ∈ range (h + 1), (h.choose t : ℝ) * ((#A : ℝ) / n) ^ t * (1 - (#A : ℝ) / n) ^ (h - t) * f t| ≤
      2 * M * h ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _))
  set Sa := ∑ g : Fin h → Fin n, f #{i | g i ∈ A} with hSa
  set Si := ∑ g : Fin h → Fin n with Function.Injective g, f #{i | g i ∈ A} with hSi
  have hfac : (0 : ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
  have hch : (0 : ℝ) < n.choose h := by exact_mod_cast Nat.choose_pos hn
  have hdesc : (n.descFactorial h : ℝ) = h.factorial * n.choose h := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; rfl
  have e1 : (∑ I ∈ powersetCard h univ, f #{i ∈ I | i ∈ A}) / (n.choose h : ℝ) = Si / n.descFactorial h := by
    have := sum_inj (n := n) h (fun I => f #{i ∈ I | i ∈ A})
    have h2 : Si = ∑ g : Fin h → Fin n with Function.Injective g, f #{i ∈ univ.image g | i ∈ A} := by
      refine Finset.sum_congr rfl fun g hg => ?_
      congr 1
      rw [Finset.filter_image, card_image_of_injective _ (mem_filter.1 hg).2]
    rw [h2, this, hdesc]; field_simp
  have e2 : ∑ t ∈ range (h + 1), (h.choose t : ℝ) * ((#A : ℝ) / n) ^ t * (1 - (#A : ℝ) / n) ^ (h - t) * f t = Sa / (n : ℝ) ^ h := by
    rw [hSa, sum_all, Finset.sum_div]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hc : (#Aᶜ : ℝ) = n - #A := by
      rw [card_compl, Nat.cast_sub (card_le_univ A)]; simp
    have ht' : t ≤ h := by simpa [Nat.lt_succ_iff] using ht
    have : (1 - (#A : ℝ) / n) = (#Aᶜ : ℝ) / n := by rw [hc]; field_simp
    rw [this, div_pow, div_pow]
    have h3 : (n : ℝ) ^ h = n ^ t * n ^ (h - t) := by rw [← pow_add]; congr 1; omega
    rw [h3]; field_simp
  rw [e1, e2]
  have hD : (0 : ℝ) < n.descFactorial h := by rw [hdesc]; positivity
  have hb : ∀ g : Fin h → Fin n, |f #{i | g i ∈ A}| ≤ M := fun g => hM _ ((card_filter_le _ _).trans (by simp))
  have b1 : |Si| ≤ n.descFactorial h * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun g _ => hb g).trans ?_)
    rw [nsmul_eq_mul, card_inj]
  have hall : #(univ : Finset (Fin h → Fin n)) = n ^ h := by simp
  have hcount : (#(univ.filter fun g : Fin h → Fin n => ¬ Function.Injective g) : ℝ) = (n : ℝ) ^ h - n.descFactorial h := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin h → Fin n))) (fun g => Function.Injective g)
    rw [hall, card_inj] at this
    have := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at this; linarith
  have b2 : |Sa - Si| ≤ ((n : ℝ) ^ h - n.descFactorial h) * M := by
    have : Sa - Si = ∑ g : Fin h → Fin n with ¬ Function.Injective g, f #{i | g i ∈ A} := by
      rw [hSa, hSi, ← Finset.sum_filter_add_sum_filter_not univ (fun g : Fin h → Fin n => Function.Injective g)]; ring
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun g _ => hb g).trans ?_)
    rw [nsmul_eq_mul, hcount]
  have hP : (0 : ℝ) < (n : ℝ) ^ h := by positivity
  have hgap : (n : ℝ) ^ h - n.descFactorial h ≤ n ^ h * (h ^ 2 / n) := by
    have := desc_lower h hn hpos; linarith
  have hle : (0 : ℝ) ≤ (n : ℝ) ^ h - n.descFactorial h := by rw [← hcount]; positivity
  have key : Si / n.descFactorial h - Sa / (n : ℝ) ^ h =
      (Si / n.descFactorial h * ((n : ℝ) ^ h - n.descFactorial h) - (Sa - Si)) / (n : ℝ) ^ h := by
    field_simp; ring
  rw [key, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  have b3 : |Si / n.descFactorial h| ≤ M := by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]; linarith
  calc _ ≤ |Si / n.descFactorial h * ((n : ℝ) ^ h - n.descFactorial h)| + |Sa - Si| := abs_sub _ _
    _ ≤ M * ((n : ℝ) ^ h - n.descFactorial h) + ((n : ℝ) ^ h - n.descFactorial h) * M := by
      rw [abs_mul, abs_of_nonneg hle]
      exact add_le_add (mul_le_mul_of_nonneg_right b3 hle) b2
    _ = 2 * M * ((n : ℝ) ^ h - n.descFactorial h) := by ring
    _ ≤ 2 * M * (n ^ h * (h ^ 2 / n)) := mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = _ := by ring

theorem average (h : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (X : Table n), 1 ≤ n → h ≤ n → Regular X d →
    |(∑ I ∈ powersetCard h univ, score I X) / (n.choose h : ℝ) - n * mean h (d / n)| ≤ C := by
  set M : ℝ := ∑ t ∈ range (h + 1), |Real.log (h.choose t)| with hMdef
  have hM : ∀ t ≤ h, |Real.log (h.choose t)| ≤ M := fun t ht =>
    Finset.single_le_sum (f := fun t => |Real.log (h.choose t)|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 * M * h ^ 2 + 1, by positivity, fun n d X hpos hn hX => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have e1 : (∑ I ∈ powersetCard h univ, score I X) =
      ∑ j, ∑ I ∈ powersetCard h univ, Real.log (h.choose #{i ∈ I | i ∈ univ.filter fun i => X i j = true}) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I hI => ?_
    unfold score ones
    rw [(mem_powersetCard.1 hI).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have e2 : (n : ℝ) * mean h (d / n) = ∑ _j : Fin n, mean h (d / n) := by simp
  rw [e1, Finset.sum_div, e2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ j ∈ (univ : Finset (Fin n)), |(∑ I ∈ powersetCard h univ, Real.log (h.choose #{i ∈ I | i ∈ univ.filter fun i => X i j = true})) / (n.choose h : ℝ)
      - mean h (d / n)| ≤ 2 * M * h ^ 2 / n := by
    intro j _
    have := draws h hn hpos (univ.filter fun i => X i j = true) (fun t => Real.log (h.choose t)) M hM
    rw [hX.2 j] at this
    exact this
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) * (2 * M * h ^ 2 / n) = 2 * M * h ^ 2 := by field_simp
  linarith

/-- The packing bound from the row fibers alone. -/
theorem quick (h : ℕ) (hh : 1 ≤ h) : ∃ C : ℝ, 0 < C ∧ ∀ (n d M : ℕ) (K : Finset (Table n)), h ≤ n → K ⊆ tables n d →
    (∀ X ∈ tables n d, ∀ I : Finset (Fin n), #I = h → #{Y ∈ K | Y ∈ rowFiber d I X} ≤ M) →
    (#K : ℝ) ≤ M * C * (n : ℝ) ^ (((h : ℝ) - 1) / 2) * Real.exp (-(n * mean h (d / n))) * #(tables n d) := by
  obtain ⟨c, hc, hfill⟩ := filling_size h hh
  obtain ⟨C, hC, havg⟩ := average h
  refine ⟨Real.exp C / c, by positivity, fun n d M K hn hK hM => ?_⟩
  have hpos : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have hch : (0 : ℝ) < n.choose h := by exact_mod_cast Nat.choose_pos hn
  set s : ℝ := (n : ℝ) ^ (((h : ℝ) - 1) / 2) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hn0 _
  have hneg : (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) = s⁻¹ := Real.rpow_neg hn0.le _
  -- one row set
  have one : ∀ I ∈ powersetCard h (univ : Finset (Fin n)), ∑ X ∈ K, c * s⁻¹ * Real.exp (score I X) ≤ M * #(tables n d) := by
    intro I hI
    have hI := (mem_powersetCard.1 hI).2
    have h1 : ∑ X ∈ K, #(rowFiber d I X) ≤ M * #(tables n d) := by
      have h2 : ∀ X ∈ K, #(rowFiber d I X) = ∑ Y ∈ tables n d, if X ∈ rowFiber d I Y then 1 else 0 := by
        intro X hX
        rw [← Finset.card_filter]
        congr 1; ext Y
        have hXr := mem_tables.1 (hK hX)
        simp only [mem_filter, mem_rowFiber, mem_tables]
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, hXr, fun i hi j => (b i hi j).symm⟩
        · rintro ⟨a, _, b⟩; exact ⟨a, fun i hi j => (b i hi j).symm⟩
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ M fun Y hY => ?_).trans (by rw [smul_eq_mul, mul_comm])
      rw [← Finset.card_filter]
      exact hM Y hY I hI
    refine le_trans (Finset.sum_le_sum fun X hX => ?_) (by exact_mod_cast h1 : (∑ X ∈ K, (#(rowFiber d I X) : ℝ)) ≤ M * #(tables n d))
    have := (hfill n d X (mem_tables.1 (hK hX)) I hI).1.1
    rwa [hneg] at this
  -- Jensen at each table
  have jensen : ∀ X ∈ K, (n.choose h : ℝ) * Real.exp (n * mean h (d / n) - C) ≤ ∑ I ∈ powersetCard h univ, Real.exp (score I X) := by
    intro X hX
    have h1 := (abs_le.1 (havg n d X hpos hn (mem_tables.1 (hK hX)))).1
    set a := (∑ I ∈ powersetCard h univ, score I X) / (n.choose h : ℝ) with ha
    have h2 : ∑ I ∈ powersetCard h univ, score I X = n.choose h * a := by rw [ha]; field_simp
    calc (n.choose h : ℝ) * Real.exp (n * mean h (d / n) - C) ≤ n.choose h * Real.exp a :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hch.le
      _ = ∑ I ∈ powersetCard h (univ : Finset (Fin n)), Real.exp a * (1 + (score I X - a)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2]
          simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun I _ => ?_
          have h3 := Real.add_one_le_exp (score I X - a)
          have h4 : Real.exp (score I X) = Real.exp a * Real.exp (score I X - a) := by rw [← Real.exp_add]; congr 1; ring
          rw [h4]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have tot := Finset.sum_le_card_nsmul _ _ _ one
  rw [Finset.sum_comm, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul] at tot
  have low : (#K : ℝ) * (c * s⁻¹ * (n.choose h * Real.exp (n * mean h (d / n) - C))) ≤
      ∑ X ∈ K, ∑ I ∈ powersetCard h univ, c * s⁻¹ * Real.exp (score I X) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun X hX => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (jensen X hX) (by positivity)
  have fin := low.trans tot
  have e3 : Real.exp (n * mean h (d / n) - C) = (Real.exp (-(n * mean h (d / n))) * Real.exp C)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  rw [e3] at fin
  set u := Real.exp (-(n * mean h (d / n)))
  have hu : 0 < u := Real.exp_pos _
  have hCe := Real.exp_pos C
  have : (#K : ℝ) * (n.choose h * c) ≤ (M * Real.exp C * s * u * #(tables n d)) * n.choose h := by
    have h5 := mul_le_mul_of_nonneg_right fin (show 0 ≤ s * (u * Real.exp C) by positivity)
    calc _ = (#K : ℝ) * (c * s⁻¹ * (n.choose h * (u * Real.exp C)⁻¹)) * (s * (u * Real.exp C)) := by field_simp
      _ ≤ _ := h5
      _ = _ := by ring
  have h6 : (#K : ℝ) * c ≤ M * Real.exp C * s * u * #(tables n d) := by
    refine le_of_mul_le_mul_right (a := (n.choose h : ℝ)) ?_ hch
    linarith
  rw [show (M : ℝ) * (Real.exp C / c) * s * u * #(tables n d) = (M * Real.exp C * s * u * #(tables n d)) / c by ring]
  rw [le_div_iff₀ hc]; exact h6

theorem separated_bound (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (K : Finset (Table n)), r + 1 ≤ n → K ⊆ tables n d →
    (∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → r < (difference Y X).rank) →
    (#K : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) / 2) * Real.exp (-(n * mean (r + 1) (d / n))) * #(tables n d) := by
  obtain ⟨C, hC, hq⟩ := quick (r + 1) (by omega)
  refine ⟨C, hC, fun n d K hn hK hsep => ?_⟩
  have := hq n d 1 K hn hK ?_
  · push_cast at this
    rw [one_mul, add_sub_cancel_right] at this
    exact this
  · intro X hX I hI
    refine Finset.card_le_one.2 fun Y hY Z hZ => ?_
    rw [mem_filter, mem_rowFiber] at hY hZ
    by_contra hne
    have h1 := hsep Y hY.1 Z hZ.1 hne
    have h2 := row_rank hY.2.1 hZ.2.1 I hI (fun i hi j => by rw [hZ.2.2 i hi j, hY.2.2 i hi j])
    omega

end BallsFill
