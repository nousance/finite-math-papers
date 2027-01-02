module

public import Review.SquaresFarProof.Wide
public import Review.SquaresSharpProof.AtomRate

@[expose] public section

/-! # Few rows are correlated with a given one -/

noncomputable section
namespace SquaresFar
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresRt
open scoped Classical Real

lemma union_le {α β : Type} [DecidableEq α] (A : Finset α) (I : Finset β) (F : β → Finset α) (sub : A ⊆ I.biUnion F) {N b : ℝ} (b0 : 0 ≤ b) (c : (#I : ℝ) ≤ N)
    (each : ∀ i ∈ I, (#(F i) : ℝ) ≤ b) : (#A : ℝ) ≤ N * b := by
  calc (#A : ℝ) ≤ ((∑ i ∈ I, #(F i) : ℕ) : ℝ) := Nat.cast_le.2 ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ i ∈ I, (#(F i) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ I, b := sum_le_sum each
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr

lemma width_le {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) {n : ℕ} (hn : 2 ≤ n) : width p n ≤ n := by
  have nr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold width
  rw [Real.sqrt_le_left (by positivity)]
  have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have : 2 * π * (p * (1 - p)) ≤ 2 * 4 * (1 / 4) := by
    have := Real.pi_le_four; have := Real.pi_pos; gcongr
  nlinarith

/-- The threshold of the correlations. -/
def rho (n : ℕ) (p : ℝ) : ℝ := p * (1 - p) * n / Real.log n ^ 2

/-- Row i is correlated with more than l^6 others. -/
def Crowded {n : ℕ} (p : ℝ) (X : Table n n) : Prop := ∃ i, Real.log n ^ 6 < #{j | j ≠ i ∧ rho n p < |inn p (X i) (X j)|}

lemma bad_weight {n a : ℕ} {p t : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (y : Fin n → Bool) (t0 : 0 ≤ t) (t1 : t ≤ n) :
    (#{x : Fin n → Bool | ones x = a ∧ t < |inn p y x|} : ℝ) * MarginLower.rowWeight p n a ≤ 2 * Real.exp (-(t ^ 2 / (8 * n))) := by
  refine le_trans ?_ (tail_two p0 p1 y t0 t1)
  rw [← sum_filter, ← nsmul_eq_mul, ← sum_const]
  calc _ = ∑ x ∈ univ.filter (fun x : Fin n → Bool => ones x = a ∧ t < |inn p y x|), wt p x := sum_congr rfl fun x hx => (wt_weight p (mem_filter.1 hx).2.1).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩) fun x _ _ => wt_nonneg p0 p1 x

lemma crowd_event {n a k : ℕ} {p t : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ n) (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) (cS : #S = k) :
    ∃ Ev : Finset ({j // j ∈ insert i S} → Fin n → Bool), (∀ X : Table n n, Reg a a X → (∀ j ∈ S, t < |inn p (X i) (X j)|) → (fun j : {j // j ∈ insert i S} => X j) ∈ Ev) ∧
      (#Ev : ℝ) * MarginLower.rowWeight p n a ^ #(insert i S) ≤ (2 * Real.exp (-(t ^ 2 / (8 * n)))) ^ k := by
  have i0 : i ∈ insert i S := mem_insert_self _ _
  let Bad : (Fin n → Bool) → Finset (Fin n → Bool) := fun y => univ.filter fun x => ones x = a ∧ t < |inn p y x|
  let F : (Fin n → Bool) → Finset ({j // j ∈ insert i S} → Fin n → Bool) := fun y => Fintype.piFinset fun j => if j.1 = i then {y} else Bad y
  have ω0 : 0 ≤ MarginLower.rowWeight p n a := mul_nonneg (pow_nonneg p0 _) (pow_nonneg (by linarith) _)
  refine ⟨(univ.filter fun y : Fin n → Bool => ones y = a).biUnion F, fun X reg hX => ?_, ?_⟩
  · have row : ∀ j, ones (X j) = a := fun j => by have := reg.1 j; unfold ones; rw [← this, MarginCost.Answer.ones]
    refine mem_biUnion.2 ⟨X i, mem_filter.2 ⟨mem_univ _, row i⟩, Fintype.mem_piFinset.2 fun j => ?_⟩
    split_ifs with h
    · rw [h]; exact mem_singleton_self _
    · exact mem_filter.2 ⟨mem_univ _, row _, hX _ ((mem_insert.1 j.2).resolve_left h)⟩
  · have cF : ∀ y, #(F y) = #(Bad y) ^ k := by
      intro y
      simp only [F]
      rw [Fintype.card_piFinset, prod_coe_sort (insert i S) (fun j => #(if j = i then {y} else Bad y)), prod_insert hi, ite_eq_left rfl, card_singleton, one_mul, ← cS, ← prod_const]
      exact prod_congr rfl fun j hj => by rw [ite_eq_right (fun h : j = i => hi (h ▸ hj))]
    have cU : (#(univ.filter fun y : Fin n → Bool => ones y = a) : ℝ) * MarginLower.rowWeight p n a ≤ 1 := by
      have tot : ∑ x : Fin n → Bool, wt p x = 1 := by
        have := Lr_one (n := n) p (fun _ => 0)
        simpa [Lr] using this
      rw [← tot, ← nsmul_eq_mul, ← sum_const]
      calc _ = ∑ x ∈ univ.filter (fun x : Fin n → Bool => ones x = a), wt p x := sum_congr rfl fun x hx => (wt_weight p (mem_filter.1 hx).2).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => wt_nonneg p0 p1 x
    have b0 : 0 ≤ 2 * Real.exp (-(t ^ 2 / (8 * n))) := by positivity
    rw [card_insert_of_notMem hi, cS]
    obtain ⟨ω, hω⟩ : ∃ x, x = MarginLower.rowWeight p n a := ⟨_, rfl⟩
    rw [← hω] at ω0 cU ⊢
    calc _ ≤ ((∑ y ∈ univ.filter (fun y : Fin n → Bool => ones y = a), #(F y) : ℕ) : ℝ) * ω ^ (k + 1) := by
          gcongr; exact card_biUnion_le
      _ = ∑ y ∈ univ.filter (fun y : Fin n → Bool => ones y = a), ω * (#(Bad y) * ω) ^ k := by
          push_cast; rw [sum_mul]; exact sum_congr rfl fun y _ => by rw [cF]; push_cast; rw [mul_pow, pow_succ]; ring
      _ ≤ ∑ _y ∈ univ.filter (fun y : Fin n → Bool => ones y = a), ω * (2 * Real.exp (-(t ^ 2 / (8 * n)))) ^ k := by
          refine sum_le_sum fun y _ => ?_
          have := bad_weight (a := a) p0 p1 y t0 t1
          rw [← hω] at this
          gcongr
      _ = (#(univ.filter fun y : Fin n → Bool => ones y = a) * ω) * (2 * Real.exp (-(t ^ 2 / (8 * n)))) ^ k := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * _ := by gcongr
      _ = _ := one_mul _

lemma crowd_numbers {n k : ℕ} {l η s : ℝ} (n0 : 0 < n) (hl : l = Real.log n) (hη : 0 < η) (l1 : 10 ≤ l) (lη : 200 / η ^ 2 ≤ l) (ln : 1000 * l ^ 100 ≤ n)
    (k1 : l ^ 6 ≤ k) (k2 : (k : ℝ) ≤ l ^ 6 + 1) (hs : η / 2 ≤ s) :
    ((n : ℝ) * n ^ k) * ((2 * Real.exp (-((s * n / l ^ 2) ^ 2 / (8 * n)))) ^ k * (n : ℝ) ^ (k + 1) * Real.exp (2 * n)) ≤ Real.exp (-(4 / 5 * n)) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have nl : (n : ℝ) = Real.exp l := by rw [hl, Real.exp_log nr]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have l0 : 0 < l := by linarith
  have e0 : (s * n / l ^ 2) ^ 2 / (8 * n) = s ^ 2 * n / (8 * l ^ 4) := by field_simp
  rw [e0]
  have pw : ∀ m : ℕ, (n : ℝ) ^ m = Real.exp (m * l) := fun m => by rw [Real.exp_nat_mul, ← nl]
  calc _ ≤ (Real.exp l * Real.exp (k * l)) * ((Real.exp 1 * Real.exp (-(s ^ 2 * n / (8 * l ^ 4)))) ^ k * Real.exp ((k + 1 : ℕ) * l) * Real.exp (2 * n)) := by
        rw [pw k, pw (k + 1), ← nl]; gcongr
    _ = Real.exp ((l + k * l) + (k * (1 - s ^ 2 * n / (8 * l ^ 4)) + (k + 1 : ℕ) * l + 2 * n)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        push_cast
        have η2 : 200 ≤ l * η ^ 2 := by rwa [div_le_iff₀ (by positivity)] at lη
        have big : 4 * (n : ℝ) ≤ k * (s ^ 2 * n / (8 * l ^ 4)) := by
          calc 4 * (n : ℝ) ≤ (l ^ 2 * (η / 2) ^ 2 / 8) * n := by
                gcongr
                nlinarith
            _ = l ^ 6 * ((η / 2) ^ 2 * n / (8 * l ^ 4)) := by field_simp
            _ ≤ _ := by gcongr
        have a1 : l ^ 7 ≤ l ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have a2 : l ^ 6 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have a3 : l ≤ l ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
        have a4 : (1 : ℝ) ≤ l ^ 6 := one_le_pow₀ (by linarith)
        have a5 : k * l ≤ l ^ 7 + l := by
          calc _ ≤ (l ^ 6 + 1) * l := by gcongr
            _ = _ := by ring
        nlinarith

theorem crowd_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun _ p _ X => Crowded p X := by
  obtain ⟨n₁, H1⟩ := expose_wide hη (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨n₂, H2⟩ := SquaresSh.sizes (max 1000 (200 / η ^ 2)) (le_trans (by norm_num) (le_max_left _ _))
  refine negl_count _ (max n₁ (max n₂ 2)) fun n hn p p1 p2 a ha => ?_
  obtain ⟨s1, -, s3, -⟩ := H2 n (by omega)
  have n2 : 2 ≤ n := by omega
  have H1 := H1 n (by omega) p p1 p2 a ha
  clear H2 hn
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hl] at s1 s3
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  have l1 : 1000 ≤ l := (le_max_left _ _).trans s1
  have l0 : 0 < l := by linarith
  have ln : 1000 * l ^ 100 ≤ n := le_trans (by gcongr; exact le_max_left _ _) s3
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈l ^ 6⌉₊ := ⟨_, rfl⟩
  have k1 : l ^ 6 ≤ k := hk ▸ Nat.le_ceil _
  have k2 : (k : ℝ) ≤ l ^ 6 + 1 := by rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have kn : 2 * (k + 1) ≤ n := by
    have a1 : l ^ 6 ≤ l ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have a2 : (1 : ℝ) ≤ l ^ 6 := one_le_pow₀ (by linarith)
    have : (2 * (k + 1) : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have sη : η / 2 ≤ p * (1 - p) := by nlinarith
  have s1' : p * (1 - p) ≤ 1 := by nlinarith
  have s0 : 0 < p * (1 - p) := by linarith
  have ρ0 : 0 ≤ rho n p := by unfold rho; positivity
  have ρ1 : rho n p ≤ n := by
    unfold rho; rw [← hl, div_le_iff₀ (by positivity)]
    calc p * (1 - p) * n ≤ 1 * n := by gcongr
      _ ≤ n * l ^ 2 := by rw [one_mul]; exact le_mul_of_one_le_right nr.le (one_le_pow₀ (by linarith))
  have num := crowd_numbers (k := k) (s := p * (1 - p)) (by omega : 0 < n) hl hη (by linarith) ((le_max_right _ _).trans s1) ln k1 k2 sη
  have W0 : 0 ≤ width p n := Real.sqrt_nonneg _
  have W1 := width_le p0.le p3.le n2
  obtain ⟨Rg, hRg⟩ : ∃ x : ℝ, x = #{X : Table n n | Reg a a X} := ⟨_, rfl⟩
  have Rg0 : 0 ≤ Rg := by rw [hRg]; exact Nat.cast_nonneg _
  rw [← hRg] at H1 ⊢
  let I : Finset (Fin n × Finset (Fin n)) := (univ ×ˢ powersetCard k univ).filter fun q => q.1 ∉ q.2
  have cI : (#I : ℝ) ≤ (n : ℝ) * n ^ k := by
    have : #I ≤ n * n ^ k := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_pow n k)
    exact_mod_cast this
  have := union_le (univ.filter fun X : Table n n => Reg a a X ∧ Crowded p X) I (fun q => univ.filter fun X : Table n n => Reg a a X ∧ ∀ j ∈ q.2, rho n p < |inn p (X q.1) (X j)|)
    (fun X hX => by
      obtain ⟨-, reg, i, hi⟩ := SquaresRt.mem_flt.1 hX
      rw [← hl] at hi
      obtain ⟨S, S1, S2⟩ := exists_subset_card_eq (show k ≤ #{j | j ≠ i ∧ rho n p < |inn p (X i) (X j)|} from by rw [hk]; exact Nat.ceil_le.2 hi.le)
      refine mem_biUnion.2 ⟨(i, S), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨subset_univ _, S2⟩⟩, fun h => (mem_filter.1 (S1 h)).2.1 rfl⟩, mem_filter.2 ⟨mem_univ _, reg, fun j hj => (mem_filter.1 (S1 hj)).2.2⟩⟩)
    (N := (n : ℝ) * n ^ k) (b := Rg * ((2 * Real.exp (-((p * (1 - p) * n / l ^ 2) ^ 2 / (8 * n)))) ^ k * (n : ℝ) ^ (k + 1) * Real.exp (2 * n))) (by positivity) cI (by
      rintro ⟨i, S⟩ hq
      obtain ⟨hq, hi⟩ := mem_filter.1 hq
      have cS := (mem_powersetCard.1 (mem_product.1 hq).2).2
      obtain ⟨Ev, e1, e2⟩ := crowd_event (a := a) p0.le p3.le ρ0 ρ1 i S hi cS
      have h := H1 (insert i S) Ev (by rw [card_insert_of_notMem hi, cS]; exact kn)
      refine le_trans (Nat.cast_le.2 (card_le_card fun X hX => ?_)) (h.trans (mul_le_mul_of_nonneg_left ?_ Rg0))
      · obtain ⟨-, reg, hx⟩ := SquaresRt.mem_flt.1 hX
        exact SquaresRt.mem_flt.2 ⟨mem_univ _, reg, e1 X reg hx⟩
      · rw [mul_pow, ← mul_assoc, show (2 * (1 / 2) + 1 : ℝ) = 2 by norm_num]
        unfold rho at e2
        rw [← hl] at e2
        have : width p n ^ #(insert i S) ≤ (n : ℝ) ^ (k + 1) := by rw [card_insert_of_notMem hi, cS]; gcongr
        have : 0 ≤ (#Ev : ℝ) * MarginLower.rowWeight p n a ^ #(insert i S) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (pow_nonneg p0.le _) (pow_nonneg (by linarith) _)) _)
        gcongr)
  refine le_trans (le_trans (le_of_eq ?_) this) ?_
  · congr!
  · calc _ = Rg * (((n : ℝ) * n ^ k) * ((2 * Real.exp (-((p * (1 - p) * n / l ^ 2) ^ 2 / (8 * n)))) ^ k * (n : ℝ) ^ (k + 1) * Real.exp (2 * n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left num Rg0

end SquaresFar
