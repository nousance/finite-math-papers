module

public import Review.BallsAlgorithmProof.Count
public import Review.BallsConstantSquareProof.Moment

@[expose] public section

/-! The number of cases and of table entries. -/

noncomputable section
namespace BallsAlg
open Finset
open scoped Classical

variable {m n a b : ℕ}

/-- One case: one check and the entries (i, u) of the two tables, i lines used and u at most the sizes. -/
def caseWork (c : Case m n a b) : ℕ :=
  1 + (m + 1) * ∏ s, ((c.rowSize s : ℕ) + 1) + (n + 1) * ∏ t, ((c.colSize t : ℕ) + 1)

def work (X : Table m n) (ρ : ℕ) : ℕ :=
  ∑ a ∈ range (3 ^ ρ + 1), ∑ b ∈ range (3 ^ ρ + 1), ∑ c ∈ listed m n a b (least X), caseWork c

lemma small_subsets (l k : ℕ) : #{S : Finset (Fin l) | #S < k} ≤ (l + 1) ^ k := by
  have hc : Fintype.card (Fin k → Option (Fin l)) = (l + 1) ^ k := by simp
  rw [← hc, ← card_univ]
  refine card_le_card_of_surjOn (fun g => univ.filter fun i => ∃ x, g x = some i) ?_
  intro S hS
  have hS : #S < k := (mem_filter.1 hS).2
  refine ⟨fun x => if h : x.1 < #S then some (S.equivFin.symm ⟨x.1, h⟩).1 else none, mem_univ _, ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    split_ifs at hx with h
    rw [← Option.some.inj hx]; exact (S.equivFin.symm ⟨x.1, h⟩).2
  · intro hi
    refine ⟨⟨(S.equivFin ⟨i, hi⟩).1, (S.equivFin ⟨i, hi⟩).2.trans hS⟩, ?_⟩
    rw [dite_eq_left (S.equivFin ⟨i, hi⟩).2]; simp

lemma placements (l a k : ℕ) : #{P : Fin l → Option (Fin a) | ∀ s, #{i | P i = some s} < k} ≤ (l + 1) ^ (a * k) := by
  have h : #{P : Fin l → Option (Fin a) | ∀ s, #{i | P i = some s} < k} ≤
      #(Fintype.piFinset fun _ : Fin a => univ.filter fun S : Finset (Fin l) => #S < k) := by
    refine card_le_card_of_injOn (fun P s => univ.filter fun i => P i = some s) ?_ ?_
    · intro P hP
      exact Fintype.mem_piFinset.2 fun s => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hP).2 s⟩
    · intro P _ P' _ h
      funext i
      have h1 : ∀ s, P i = some s ↔ P' i = some s := by
        intro s; have := congrArg (fun S : Finset (Fin l) => i ∈ S) (congrFun h s); simpa using this
      exact Option.ext h1
  refine h.trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, mul_comm a k, pow_mul]
  exact Nat.pow_le_pow_left (small_subsets l k) a

lemma listed_card (m n a b k : ℕ) :
    #(listed m n a b k) ≤ 3 ^ (a * b) * ((m + 1) ^ a * ((n + 1) ^ b * ((m + 1) ^ (a * k) * (n + 1) ^ (b * k)))) := by
  have h : #(listed m n a b k) ≤ #((univ : Finset (Fin a → Fin b → SignType)) ×ˢ (univ : Finset (Fin a → Fin (m + 1))) ×ˢ
      (univ : Finset (Fin b → Fin (n + 1))) ×ˢ (univ.filter fun P : Fin m → Option (Fin a) => ∀ s, #{i | P i = some s} < k) ×ˢ
        (univ.filter fun P : Fin n → Option (Fin b) => ∀ s, #{i | P i = some s} < k)) := by
    refine card_le_card_of_injOn (fun c => (c.pattern, c.rowSize, c.colSize, c.rowPlace, c.colPlace)) ?_ ?_
    · intro c hc
      have hc := (mem_filter.1 hc).2
      simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, true_and, mem_filter]
      exact hc
    · intro c _ c' _ h
      simp only [Prod.mk.injEq] at h
      exact case_ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  refine h.trans ?_
  rw [card_product, card_product, card_product, card_product]
  have e1 : #(univ : Finset (Fin a → Fin b → SignType)) = 3 ^ (a * b) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm a b, pow_mul]; rfl
  have e2 : ∀ x y, #(univ : Finset (Fin x → Fin (y + 1))) = (y + 1) ^ x := by intro x y; simp
  rw [e1, e2, e2]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (placements _ _ _) (placements _ _ _))))

theorem work_le (hm : 1 ≤ m) (hn : 1 ≤ n) (X : Table m n) (ρ : ℕ) :
    work X ρ ≤ (m + n) ^ ((2 * 9 ^ ρ + 7 * 3 ^ ρ + 3) * least X) := by
  obtain ⟨k, hk⟩ : ∃ k, k = least X := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 3 ^ ρ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = m + n := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ (least_spec X).1
  have hR1 : 1 ≤ R := by rw [hR]; exact Nat.one_le_pow _ _ (by norm_num)
  have hN2 : 2 ≤ N := by omega
  have h9 : 9 ^ ρ = R * R := by rw [hR, ← mul_pow]; norm_num
  have hmN : m + 1 ≤ N := by omega
  have hnN : n + 1 ≤ N := by omega
  have mono : ∀ x y, x ≤ y → N ^ x ≤ N ^ y := fun x y h => Nat.pow_le_pow_right (by omega) h
  unfold work
  rw [← hk, ← hR, ← hN, h9]
  have inner : ∀ a ∈ range (R + 1), ∀ b ∈ range (R + 1), ∑ c ∈ listed m n a b k, caseWork c ≤ N ^ (2 * (R * R) + 2 * R + 2 * R * k + (R + 3)) := by
    intro a ha b hb
    have ha : a ≤ R := by have := mem_range.1 ha; omega
    have hb : b ≤ R := by have := mem_range.1 hb; omega
    have h1 : #(listed m n a b k) ≤ N ^ (2 * (R * R) + 2 * R + 2 * R * k) := by
      refine (listed_card m n a b k).trans ?_
      have c1 : 3 ^ (a * b) ≤ N ^ (2 * (R * R)) := by
        rw [pow_mul N 2]
        refine (Nat.pow_le_pow_right (n := 3) (by norm_num) (Nat.mul_le_mul ha hb)).trans (Nat.pow_le_pow_left ?_ _)
        nlinarith
      have c2 : (m + 1) ^ a ≤ N ^ R := (Nat.pow_le_pow_left hmN a).trans (mono _ _ ha)
      have c3 : (n + 1) ^ b ≤ N ^ R := (Nat.pow_le_pow_left hnN b).trans (mono _ _ hb)
      have c4 : (m + 1) ^ (a * k) ≤ N ^ (R * k) := (Nat.pow_le_pow_left hmN _).trans (mono _ _ (Nat.mul_le_mul_right _ ha))
      have c5 : (n + 1) ^ (b * k) ≤ N ^ (R * k) := (Nat.pow_le_pow_left hnN _).trans (mono _ _ (Nat.mul_le_mul_right _ hb))
      refine (Nat.mul_le_mul c1 (Nat.mul_le_mul c2 (Nat.mul_le_mul c3 (Nat.mul_le_mul c4 c5)))).trans (le_of_eq ?_)
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have h2 : ∀ c ∈ listed m n a b k, caseWork c ≤ N ^ (R + 3) := by
      intro c _
      unfold caseWork
      have p1 : ∏ s, ((c.rowSize s : ℕ) + 1) ≤ N ^ R := by
        refine (prod_le_pow_card _ _ N fun s _ => ?_).trans ?_
        · have := (c.rowSize s).2; omega
        · rw [card_univ, Fintype.card_fin]; exact mono _ _ ha
      have p2 : ∏ s, ((c.colSize s : ℕ) + 1) ≤ N ^ R := by
        refine (prod_le_pow_card _ _ N fun s _ => ?_).trans ?_
        · have := (c.colSize s).2; omega
        · rw [card_univ, Fintype.card_fin]; exact mono _ _ hb
      have p3 := Nat.mul_le_mul hmN p1
      have p4 := Nat.mul_le_mul hnN p2
      have p5 : 1 ≤ N * N ^ R := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      calc _ ≤ 4 * (N * N ^ R) := by omega
        _ ≤ (N * N) * (N * N ^ R) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by ring
    refine (sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [smul_eq_mul]
    refine (Nat.mul_le_mul_right _ h1).trans (le_of_eq (pow_add _ _ _).symm)
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb => inner a ha b hb).trans ?_
  rw [sum_const, sum_const, card_range, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hR2 : R + 1 ≤ N ^ R := (Nat.lt_two_pow_self (n := R)).trans_le (Nat.pow_le_pow_left hN2 R)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hR2 hR2)).trans ?_
  rw [← pow_add, ← pow_add]
  refine mono _ _ ?_
  nlinarith [Nat.mul_le_mul_left (R * R) hk1, Nat.mul_le_mul_left R hk1]

lemma ways_le (l : ℕ) (A : Fin l → Finset (Fin a)) (u : Fin a → ℕ) : ways l A u ≤ a ^ l := by
  rw [ways_eq]
  refine (card_filter_le _ _).trans ?_
  simp

lemma divides (X : Table m n) (ρ : ℕ) (q : Prescription m n) (a b : ℕ) :
    a.factorial * b.factorial ∣ ∑ c ∈ listed m n a b (least X) with Passes X ρ q (least X) c, caseCount X q (least X) c := by
  rw [cases_eq, card_good]; exact Dvd.intro_left _ rfl

lemma case_sum_le (X : Table m n) (ρ : ℕ) (q : Prescription m n) (a b : ℕ) :
    ∑ c ∈ listed m n a b (least X) with Passes X ρ q (least X) c, caseCount X q (least X) c ≤ a.factorial * b.factorial * 2 ^ (m * n) := by
  rw [cases_eq, card_good, mul_comm]
  refine Nat.mul_le_mul_left _ ((card_le_univ _).trans ?_)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, mul_comm m n, pow_mul]

def mean (r : Fin m → ℕ) (c : Fin n → ℕ) (F : Table m n → ℝ) : ℝ := (∑ X ∈ BallsSq.tables r c, F X) / #(BallsSq.tables r c)

lemma mean_work (hm : 1 ≤ m) (hn : 1 ≤ n) (r : Fin m → ℕ) (c : Fin n → ℕ) (ρ : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    mean r c (fun X => (work X ρ : ℝ) ^ s) ≤
      BallsSq.mean r c fun X => ((m : ℝ) + n) ^ (((2 * 9 ^ ρ + 7 * 3 ^ ρ + 3 : ℕ) * s) * BallsSq.least X) := by
  unfold mean BallsSq.mean
  refine div_le_div_of_nonneg_right (sum_le_sum fun X _ => ?_) (Nat.cast_nonneg _)
  have h : (work X ρ : ℝ) ≤ ((m : ℝ) + n) ^ ((2 * 9 ^ ρ + 7 * 3 ^ ρ + 3) * least X) := by exact_mod_cast work_le hm hn X ρ
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h hs).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  change _ = _ * (least X : ℝ)
  push_cast; ring

theorem moments (ρ : ℕ) {η : ℝ} (hη : 0 < η) (C : ℝ) {s : ℝ} (hs : 0 ≤ s) : ∃ K : ℝ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    ∀ (r : Fin m → ℕ) (c : Fin n → ℕ), (BallsSq.tables r c).Nonempty →
      ((∀ i j, (r i : ℝ) ≤ r j + C * Real.log (m + n)) ∧ (∀ j, η * m ≤ c j ∧ (c j : ℝ) ≤ (1 - η) * m) ∨
        (∀ i j, (c i : ℝ) ≤ c j + C * Real.log (m + n)) ∧ (∀ i, η * n ≤ r i ∧ (r i : ℝ) ≤ (1 - η) * n)) →
        mean r c (fun X => (work X ρ : ℝ) ^ s) ≤ Real.exp (K * Real.log (m + n) ^ 2) := by
  obtain ⟨K1, h1⟩ := BallsSq.moment hη C ((2 * 9 ^ ρ + 7 * 3 ^ ρ + 3 : ℕ) * s)
  obtain ⟨K2, h2⟩ := BallsSq.moment_columns hη C ((2 * 9 ^ ρ + 7 * 3 ^ ρ + 3 : ℕ) * s)
  refine ⟨max K1 K2, fun m n hm hn r c hT h => (mean_work hm hn r c ρ hs).trans ?_⟩
  rcases h with h | h
  · exact (h1 m n hm hn r c hT h.1 h.2).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  · exact (h2 m n hm hn r c hT h.1 h.2).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

end BallsAlg
