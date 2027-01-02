module

public import Review.SquaresSharpProof.Gap
public import Review.SquaresRouteProof.Mid

@[expose] public section

/-! # Keeping a large coefficient difference: the count -/

noncomputable section
namespace SquaresSh
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt SquaresRt
open scoped Classical

/-- The number of rows set aside, h = ⌊n / l^2⌋. -/
def hh (n : ℕ) : ℕ := ⌊(n : ℝ) / Real.log n ^ 2⌋₊

/-- All entries outside some 4h positions lie in a range of length n^(-5) times a difference of two entries. -/
def Narrow {n : ℕ} (u : Fin n → ℤ) : Prop :=
  ∃ S : Finset (Fin n), #S ≤ 4 * hh n ∧ ∃ k l, u k ≠ u l ∧ ∀ i ∉ S, ∀ j ∉ S, (n : ℝ) ^ 5 * |(u i : ℝ) - u j| ≤ |(u k : ℝ) - u l|

lemma small_count {n a : ℕ} {p η : ℝ} (hn : 5 ≤ n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (S : Finset (Fin n)) (m : Fin n → ℤ)
    (h : ∃ X : Table n n, Small p S m X) :
    ∃ Ev : Finset ({i // i ∈ S} → Fin n → Bool), (∀ X : Table n n, Reg a a X → Small p S m X → (fun i : {i // i ∈ S} => X i) ∈ Ev) ∧
      (#Ev : ℝ) * MarginLower.rowWeight p n a ^ #S ≤ MarginLower.rowWeight p n a * (1 - η ^ 2) ^ n := by
  obtain ⟨-, ⟨i₀, s0, i₁, s1, i₂, s2, h01, h02, h12, r0, r1, r2⟩, -⟩ := h
  have nr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have n3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have δ1 : 2 * (1 / (n : ℝ) ^ 3) < 1 / (n : ℝ) ^ 2 := by
    rw [mul_one_div, div_lt_div_iff₀ n3 (by positivity)]
    have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith
  have δ2 : 1 / (n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
  refine ⟨univ.filter fun A => (∀ i, #{k | A i k = true} = a) ∧ ∀ k, |∑ i : {i // i ∈ S}, rc m i * ((if A i k then 1 else 0) - p)| ≤ 1 / (n : ℝ) ^ 3, fun X reg hX => ?_, ?_⟩
  · refine mem_filter.2 ⟨mem_univ _, fun i => ?_, fun k => ?_⟩
    · have := reg.1 i
      rw [← this, MarginCost.Answer.ones]
    · have := hX.2 k
      rw [← sum_coe_sort S] at this
      exact this
  · have := pivot_rows (n := n) (a := a) (δ := 1 / (n : ℝ) ^ 3) hη p1 p2 (by linarith) (fun i : {i // i ∈ S} => rc m i) (i₀ := ⟨i₀, s0⟩) (i₁ := ⟨i₁, s1⟩) (i₂ := ⟨i₂, s2⟩)
      (fun h => h01 (congrArg Subtype.val h)) (fun h => h02 (congrArg Subtype.val h)) (fun h => h12 (congrArg Subtype.val h)) r0 (δ1.trans_le r1) (δ1.trans_le r2)
    rw [Fintype.card_coe] at this
    refine le_trans (le_of_eq ?_) this
    congr!

lemma gap_numbers {n H : ℕ} {l η : ℝ} (n0 : 0 < n) (hl : l = Real.log n) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (l1 : 10 ≤ l) (lη : 200 / η ^ 2 ≤ l) (hH : (H : ℝ) ≤ 4 * (n / l ^ 2)) :
    (((H + 1) * n ^ H : ℕ) : ℝ) * (((2 * n ^ 5 + 1) ^ H : ℕ) : ℝ) * ((1 - η ^ 2) ^ n * (Real.exp (2 * (η ^ 2 / 8) * n) * (Real.exp (2 * H) * (n : ℝ) ^ H))) ≤ Real.exp (-(η ^ 2 / 4 * n)) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have nl : (n : ℝ) = Real.exp l := by rw [hl, Real.exp_log nr]
  have H0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have η2 : η ^ 2 ≤ 1 := by nlinarith
  have e0 : 0 ≤ 1 - η ^ 2 := by linarith
  have e1 : (1 - η ^ 2) ^ n ≤ Real.exp (-(η ^ 2 * n)) := by
    rw [show -(η ^ 2 * n) = n * (-(η ^ 2)) by ring, Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp (-(η ^ 2))]
  have e2 : (H : ℝ) + 1 ≤ Real.exp H := Real.add_one_le_exp _
  have e3 : (2 * n ^ 5 + 1 : ℝ) ≤ Real.exp (2 + 5 * l) := by
    have h5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ n1
    have : (n : ℝ) ^ 5 = Real.exp (5 * l) := by rw [nl, ← Real.exp_nat_mul]; norm_num
    rw [Real.exp_add, ← this]
    nlinarith [Real.add_one_le_exp (2 : ℝ)]
  push_cast
  calc _ ≤ (Real.exp H * Real.exp l ^ H) * Real.exp (2 + 5 * l) ^ H * (Real.exp (-(η ^ 2 * n)) * (Real.exp (2 * (η ^ 2 / 8) * n) * (Real.exp (2 * H) * Real.exp l ^ H))) := by
        rw [← nl]; gcongr
    _ = Real.exp ((H + H * l) + H * (2 + 5 * l) + (-(η ^ 2 * n) + (2 * (η ^ 2 / 8) * n + (2 * H + H * l)))) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have a1 : H * (5 + 7 * l) ≤ 4 * (n / l ^ 2) * (8 * l) := by gcongr; linarith
        have a2 : 4 * (n / l ^ 2) * (8 * l) = 32 * (n / l) := by field_simp; ring
        have a3 : (n : ℝ) / l ≤ η ^ 2 * n / 200 := by
          rw [div_le_iff₀ (by positivity)] at lη
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        nlinarith

lemma union_count {α β γ : Type} [DecidableEq α] (A : Finset α) (Ss : Finset β) (Ms : β → Finset γ) (F : β → γ → Finset α) (sub : A ⊆ Ss.biUnion fun S => (Ms S).biUnion (F S))
    {N₁ N₂ : ℕ} {b : ℝ} (b0 : 0 ≤ b) (c1 : #Ss ≤ N₁) (c2 : ∀ S ∈ Ss, #(Ms S) ≤ N₂) (each : ∀ S ∈ Ss, ∀ m, (#(F S m) : ℝ) ≤ b) : (#A : ℝ) ≤ N₁ * (N₂ * b) := by
  calc (#A : ℝ) ≤ ((∑ S ∈ Ss, ∑ m ∈ Ms S, #(F S m) : ℕ) : ℝ) :=
        Nat.cast_le.2 ((card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun S _ => card_biUnion_le)))
    _ = ∑ S ∈ Ss, ∑ m ∈ Ms S, (#(F S m) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _S ∈ Ss, (N₂ : ℝ) * b := by
        refine sum_le_sum fun S hS => (sum_le_sum fun m _ => each S hS m).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (c2 S hS)) b0
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 c1) (by positivity)

/-- The rounded coefficients supported on S. -/
def Mm {n : ℕ} (B : ℕ) (S : Finset (Fin n)) : Finset (Fin n → ℤ) := Fintype.piFinset fun i => if i ∈ S then Icc (-(B : ℤ)) B else {0}

lemma Mm_card {n B H : ℕ} {S : Finset (Fin n)} (hS : #S ≤ H) : #(Mm B S) ≤ (2 * B + 1) ^ H := by
  unfold Mm
  rw [Fintype.card_piFinset]
  have : ∀ i, #(if i ∈ S then Icc (-(B : ℤ)) B else {0}) = if i ∈ S then 2 * B + 1 else 1 := by
    intro i
    split_ifs
    · rw [Int.card_Icc]; omega
    · simp
  simp only [this]
  rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter, univ_inter]
  exact Nat.pow_le_pow_right (by omega) hS

/-- One support and one array of coefficients. -/
lemma one_support {n a H : ℕ} {p η E : ℝ} (n5 : 5 ≤ n) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (S : Finset (Fin n)) (cS : #S ≤ H) (E0 : 0 ≤ E)
    (H1 : ∀ Ev : Finset ({i // i ∈ S} → Fin n → Bool), (#{X : Table n n | Reg a a X ∧ (fun i : {i // i ∈ S} => X i) ∈ Ev} : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) *
        ((#Ev * MarginLower.rowWeight p n a ^ #S) * (E * (Real.exp (2 * #S) * (n : ℝ) ^ #S)))) (m : Fin n → ℤ) :
    (#{X : Table n n | Reg a a X ∧ Small p S m X} : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) * (MarginLower.rowWeight p n a * (1 - η ^ 2) ^ n * (E * (Real.exp (2 * H) * (n : ℝ) ^ H))) := by
  have q0 : 0 < 1 - p := by linarith
  have p0 : 0 < p := by linarith
  have q2 : 0 ≤ 1 - η ^ 2 := by nlinarith
  have w0 : 0 ≤ MarginLower.rowWeight p n a * (1 - η ^ 2) ^ n := by unfold MarginLower.rowWeight; positivity
  by_cases h : ∃ X : Table n n, Small p S m X
  · obtain ⟨Ev, h1, h2⟩ := small_count (a := a) n5 hη p1 p2 S m h
    refine le_trans (Nat.cast_le.2 (card_le_card fun X hX => ?_)) ((H1 Ev).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    · obtain ⟨-, reg, hs⟩ := mem_flt.1 hX
      exact mem_flt.2 ⟨mem_univ _, reg, h1 X reg hs⟩
    · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have cS' : (#S : ℝ) ≤ H := by exact_mod_cast cS
      gcongr
  · push Not at h
    rw [card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => h X (mem_flt.1 hX).2.2), Nat.cast_zero]
    positivity

/-- Section A.2: the middle range is at least n^(-5) times the diameter. -/
theorem gap_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun n _ _ X => ∃ u, SquaresLn.Rel X u ∧ Narrow u := by
  obtain ⟨n₁, H1⟩ := expose_set hη (show 0 < η ^ 2 / 8 by positivity)
  obtain ⟨n₂, H2⟩ := sizes (max 10 (200 / η ^ 2)) (le_max_left _ _)
  refine ⟨η ^ 2 / 4, by positivity, max n₁ (max n₂ 5), fun n hn p p1 p2 a ha => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n5 : 5 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  clear hn
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨s1, -, -, -⟩ := H2 n hn2
  clear H2
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hl] at s1
  have l1 : 10 ≤ l := (le_max_left _ _).trans s1
  have lη := (le_max_right _ _).trans s1
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  obtain ⟨H, hH⟩ : ∃ H, H = 4 * hh n := ⟨_, rfl⟩
  have Hn : (H : ℝ) ≤ 4 * (n / l ^ 2) := by
    rw [hH, hl]; push_cast
    have : (hh n : ℝ) ≤ n / Real.log n ^ 2 := Nat.floor_le (by positivity)
    linarith
  have H2n : 2 * H ≤ n := by
    have : (n : ℝ) / l ^ 2 ≤ n / 100 := by gcongr; nlinarith
    have : (2 * H : ℝ) ≤ n := by linarith
    exact_mod_cast this
  apply MarginGain.Answer.pr_bound (Real.exp_pos _).le
  have num := gap_numbers n0 hl hη hη1 l1 lη Hn
  obtain ⟨N₁, hN₁⟩ : ∃ N, N = (H + 1) * n ^ H := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N, N = (2 * n ^ 5 + 1) ^ H := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = n ^ 5 := ⟨_, rfl⟩
  have cS : #((univ : Finset (Finset (Fin n))).filter fun S => #S ≤ H) ≤ N₁ := hN₁ ▸ few_sets n H n0
  have cM : ∀ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => #S ≤ H), #(Mm B S) ≤ N₂ := fun S hS => by rw [hN₂, ← hB]; exact Mm_card (mem_filter.1 hS).2
  rw [← hN₁, ← hN₂] at num
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 * (η ^ 2 / 8) * n) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := hE ▸ (Real.exp_pos _).le
  have H1 := H1 n hn1 p p1 p2 a ha
  rw [← hE] at H1 num
  have q0 : 0 < 1 - p := by linarith
  have q2 : 0 ≤ 1 - η ^ 2 := by nlinarith
  have ωe := weight_exp p0 p3 ha
  have ω0 : 0 ≤ MarginLower.rowWeight p n a := by unfold MarginLower.rowWeight; positivity
  have each : ∀ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => #S ≤ H), ∀ m, _ := fun S hS m =>
    one_support (E := E) n5 hη hη1 p1 p2 S (mem_filter.1 hS).2 E0 (fun Ev => H1 S Ev (by have := (mem_filter.1 hS).2; omega)) m
  have sub : (univ.filter fun X : Table n n => MarginLowRank.Answer.Regular a a X ∧ Core p X ∧ ∃ u, SquaresLn.Rel X u ∧ Narrow u) ⊆
      ((univ : Finset (Finset (Fin n))).filter fun S => #S ≤ H).biUnion fun S => (Mm B S).biUnion fun m => univ.filter fun X : Table n n => Reg a a X ∧ Small p S m X := by
    intro X hX
    obtain ⟨-, reg, core, u, hu, S, cS, k, l', kl, mid⟩ := mem_flt.1 hX
    have cS' : #S ≤ H := by rw [hH]; exact cS
    have reg' : Reg a a X := ⟨fun i => by rw [← MarginCost.Answer.ones]; exact reg.1 i, fun j => by rw [← MarginCost.Answer.ones]; exact reg.2 j⟩
    obtain ⟨m, m1, m2, m3⟩ := rounded n5 p0 p3 ha reg core hu S (by omega) ⟨k, l', le_rfl⟩ (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast kl))) mid
    refine mem_biUnion.2 ⟨S, mem_filter.2 ⟨mem_univ _, cS'⟩, mem_biUnion.2 ⟨m, Fintype.mem_piFinset.2 fun i => ?_, mem_flt.2 ⟨mem_univ _, reg', m3⟩⟩⟩
    split_ifs with hi
    · have := abs_le.1 (m1 i)
      rw [hB]; push_cast; exact mem_Icc.2 this
    · exact mem_singleton.2 (m2 i hi)
  have tot := union_count _ _ (Mm B) _ sub (by positivity) cS cM each
  obtain ⟨Rg, hRg⟩ : ∃ x : ℝ, x = #{X : Table n n | Reg a a X} := ⟨_, rfl⟩
  have Rg0 : 0 ≤ Rg := by rw [hRg]; exact Nat.cast_nonneg _
  rw [← hRg] at tot
  obtain ⟨ω, hω⟩ : ∃ ω, ω = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  rw [← hω] at ω0 ωe tot
  have fin : (N₁ : ℝ) * (N₂ * (Rg * (ω * (1 - η ^ 2) ^ n * (E * (Real.exp (2 * H) * (n : ℝ) ^ H))))) ≤ Rg * Real.exp (-(n * Real.binEntropy p) - η ^ 2 / 4 * n) := by
   calc _ = Rg * (ω * ((N₁ : ℝ) * (N₂ : ℝ) * ((1 - η ^ 2) ^ n * (E * (Real.exp (2 * H) * (n : ℝ) ^ H))))) := by ring
    _ ≤ Rg * (ω * Real.exp (-(η ^ 2 / 4 * n))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left num ω0) Rg0
    _ = Rg * Real.exp (-(n * Real.binEntropy p) - η ^ 2 / 4 * n) := by rw [ωe, ← Real.exp_add, ← sub_eq_add_neg]
  have top := tot.trans fin
  rw [hRg] at top
  refine le_trans (Nat.cast_le.2 (card_le_card fun X hX => ?_)) (top.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun X hX => ?_)) (Real.exp_pos _).le))
  · obtain ⟨-, h1, h2⟩ := mem_flt.1 hX
    exact mem_flt.2 ⟨mem_univ _, ⟨fun i => by rw [MarginCost.Answer.ones]; exact h1.1 i, fun j => by rw [MarginCost.Answer.ones]; exact h1.2 j⟩, h2⟩
  · obtain ⟨-, h1⟩ := mem_flt.1 hX
    exact mem_flt.2 ⟨mem_univ _, h1⟩

/-- The same for the sorted entries. -/
theorem middle_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun n _ _ X => ∃ u, SquaresLn.Rel X u ∧ ∃ σ : Equiv.Perm (Fin n), Monotone (fun k => u (σ k)) ∧
    ∃ i j k l : Fin n, (i : ℕ) = 2 * hh n ∧ (j : ℕ) + 2 * hh n + 1 = n ∧ (k : ℕ) = 0 ∧ (l : ℕ) + 1 = n ∧
      (n : ℝ) ^ 5 * ((u (σ j) : ℝ) - u (σ i)) < (u (σ l) : ℝ) - u (σ k) := by
  obtain ⟨n₂, H2⟩ := sizes 10 le_rfl
  refine negl_mono (gap_rare hη hη1) (max n₂ 2) fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨s1, -, -, -⟩ := H2 n ((le_max_left _ _).trans hn)
  have n2 : 2 ≤ n := (le_max_right _ _).trans hn
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨u, hu, σ, mono, i, j, k, l, hi, hj, hk, hl, lt⟩ := hE
  have h4 : 4 * hh n + 1 ≤ n := by
    have h1 : (hh n : ℝ) ≤ n / Real.log n ^ 2 := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) / Real.log n ^ 2 ≤ n / 100 := by gcongr; nlinarith
    have h3 : (4 * hh n : ℝ) < n := by linarith
    have h3 : 4 * hh n < n := by exact_mod_cast h3
    omega
  have mr : ∀ x y : Fin n, (x : ℕ) ≤ y → (u (σ x) : ℝ) ≤ u (σ y) := fun x y h => by exact_mod_cast mono (show x ≤ y from h)
  have ij := mr i j (by omega)
  have N5 : 0 < (n : ℝ) ^ 5 := by positivity
  have pos : 0 < (u (σ l) : ℝ) - u (σ k) := lt_of_le_of_lt (mul_nonneg N5.le (by linarith)) lt
  refine ⟨u, hu, (univ.filter fun x : Fin n => (x : ℕ) < 2 * hh n ∨ n ≤ (x : ℕ) + 2 * hh n).map σ.toEmbedding, ?_, σ l, σ k, fun h => by rw [h] at pos; simp at pos, fun x hx y hy => ?_⟩
  · rw [card_map]
    calc _ ≤ #(((range (2 * hh n)) ∪ Ico (n - 2 * hh n) n) : Finset ℕ) := by
          refine card_le_card_of_injOn (fun x : Fin n => (x : ℕ)) (fun x hx => ?_) fun x _ y _ h => Fin.ext h
          have hx := (mem_filter.1 (mem_coe.1 hx)).2
          rw [mem_coe, mem_union, mem_range, mem_Ico]; dsimp only; omega
      _ ≤ 2 * hh n + (n - (n - 2 * hh n)) := (card_union_le _ _).trans (by rw [card_range, Nat.card_Ico])
      _ ≤ _ := by omega
  · have out : ∀ x ∉ (univ.filter fun x : Fin n => (x : ℕ) < 2 * hh n ∨ n ≤ (x : ℕ) + 2 * hh n).map σ.toEmbedding, (u (σ i) : ℝ) ≤ u x ∧ (u x : ℝ) ≤ u (σ j) := by
      intro x hx
      have h : ¬ ((σ.symm x : ℕ) < 2 * hh n ∨ n ≤ (σ.symm x : ℕ) + 2 * hh n) := fun h => hx (mem_map.2 ⟨σ.symm x, mem_filter.2 ⟨mem_univ _, h⟩, σ.apply_symm_apply x⟩)
      have a1 := mr i (σ.symm x) (by omega)
      have a2 := mr (σ.symm x) j (by omega)
      rw [σ.apply_symm_apply] at a1 a2
      exact ⟨a1, a2⟩
    obtain ⟨x1, x2⟩ := out x hx
    obtain ⟨y1, y2⟩ := out y hy
    rw [abs_of_pos pos]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ N5.le) lt.le
    rw [abs_le]; constructor <;> linarith

end SquaresSh
