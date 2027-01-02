module

public import Review.SquaresFarProof.Corr
public import Review.SquaresSharpProof.GapRate
public import Review.SquaresSharpProof.Select

@[expose] public section

/-! # Finding rows far apart -/

noncomputable section
namespace SquaresFar
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresRt
open SquaresSh (hh sizes)
open scoped Classical Real

/-- The number of groups that are far from the row x. -/
def hits {n h b : ℕ} (p z : ℝ) (y : Fin h → Fin b → Fin n → Bool) (x : Fin n → Bool) : ℕ :=
  #{g | ∀ i, farLo n p z ≤ ham x (y g i) ∧ ham x (y g i) ≤ farLo n p (z + 2)}

/-- More than a quarter of the other rows are far from too few of some h disjoint groups of b rows. -/
def Missing {n : ℕ} (b : ℕ) (p z q : ℝ) (X : Table n n) : Prop :=
  ∃ φ : Fin (hh n) → Fin b → Fin n, (Function.Injective fun t : Fin (hh n) × Fin b => φ t.1 t.2) ∧
    (∀ g i i', i ≠ i' → |inn p (X (φ g i)) (X (φ g i'))| ≤ rho n p) ∧
      (n : ℝ) / 4 ≤ #{k | (∀ g i, φ g i ≠ k) ∧ (hits p z (fun g i => X (φ g i)) (X k) : ℝ) < hh n / (2 * Real.exp (q * Real.log n))}

/-- The admissible groups of rows. -/
def Adm {n h b : ℕ} (p : ℝ) (a : ℕ) (K : ℝ) (y : Fin h → Fin b → Fin n → Bool) : Prop :=
  (∀ g i, ones (y g i) = a) ∧ (∀ g i i', i ≠ i' → |inn p (y g i) (y g i')| ≤ rho n p) ∧
    ∀ g, (#{g' | ∃ i i', rho n p < |inn p (y g i) (y g' i')|} : ℝ) ≤ K

/-- One choice of the groups and of the rows that miss them. -/
lemma miss_event {n a h b m : ℕ} {p z K δ τ : ℝ} (δ0 : 0 ≤ δ)
    (fresh : ∀ y : Fin h → Fin b → Fin n → Bool, Adm p a K y → frac a (fun x => (hits p z y x : ℝ) < τ) ≤ δ) (an : a ≤ n)
    (φ : Fin h → Fin b → Fin n) (inj : Function.Injective fun t : Fin h × Fin b => φ t.1 t.2) (S : Finset (Fin n)) (cS : #S = m) (dis : ∀ k ∈ S, ∀ g i, φ g i ≠ k) :
    ∃ (U : Finset (Fin n)) (Ev : Finset ({j // j ∈ U} → Fin n → Bool)), #U = h * b + m ∧
      (∀ X : Table n n, Reg a a X → Adm p a K (fun g i => X (φ g i)) → (∀ k ∈ S, (hits p z (fun g i => X (φ g i)) (X k) : ℝ) < τ) → (fun j : {j // j ∈ U} => X j) ∈ Ev) ∧
      (#Ev : ℝ) ≤ (n.choose a : ℝ) ^ (h * b + m) * δ ^ m := by
  let R : Finset (Fin n) := univ.image fun t : Fin h × Fin b => φ t.1 t.2
  have cR : #R = h * b := by rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have dRS : Disjoint R S := by
    rw [disjoint_left]; intro k hk hS
    obtain ⟨t, -, ht⟩ := mem_image.1 hk
    exact dis k hS t.1 t.2 ht
  let Bad : (Fin h → Fin b → Fin n → Bool) → Finset (Fin n → Bool) := fun y => univ.filter fun x => ones x = a ∧ (hits p z y x : ℝ) < τ
  let F : (Fin h → Fin b → Fin n → Bool) → Finset ({j // j ∈ R ∪ S} → Fin n → Bool) := fun y =>
    Fintype.piFinset fun j => if j.1 ∈ S then Bad y else univ.filter fun x => ∀ g i, φ g i = j.1 → x = y g i
  let Y : Finset (Fin h → Fin b → Fin n → Bool) := univ.filter fun y => Adm p a K y
  have c0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  refine ⟨R ∪ S, Y.biUnion F, by rw [card_union_of_disjoint dRS, cR, cS], fun X reg adm hX => ?_, ?_⟩
  · have row : ∀ j, ones (X j) = a := fun j => by have := reg.1 j; unfold ones; rw [← this, MarginCost.Answer.ones]
    refine mem_biUnion.2 ⟨fun g i => X (φ g i), mem_filter.2 ⟨mem_univ _, adm⟩, Fintype.mem_piFinset.2 fun j => ?_⟩
    split_ifs with hj
    · exact mem_filter.2 ⟨mem_univ _, row _, hX _ hj⟩
    · exact mem_filter.2 ⟨mem_univ _, fun g i e => (congrArg X e).symm⟩
  · have cB : ∀ y ∈ Y, (#(Bad y) : ℝ) ≤ n.choose a * δ := by
      intro y hy
      have := fresh y (mem_filter.1 hy).2
      unfold frac at this
      rw [div_le_iff₀ c0] at this
      rw [mul_comm]; exact this
    have cF : ∀ y ∈ Y, (#(F y) : ℝ) ≤ (n.choose a * δ) ^ m := by
      intro y hy
      simp only [F]
      rw [Fintype.card_piFinset, prod_coe_sort (R ∪ S) (fun j => #(if j ∈ S then Bad y else univ.filter fun x => ∀ g i, φ g i = j → x = y g i)), prod_union dRS]
      have r1 : ∏ j ∈ R, #(if j ∈ S then Bad y else univ.filter fun x => ∀ g i, φ g i = j → x = y g i) ≤ 1 := by
        refine Finset.prod_le_one' fun j hj => ?_
        rw [ite_eq_right (disjoint_left.1 dRS hj)]
        obtain ⟨t, -, ht⟩ := mem_image.1 hj
        refine card_le_one.2 fun x hx x' hx' => ?_
        rw [(mem_filter.1 hx).2 t.1 t.2 ht, (mem_filter.1 hx').2 t.1 t.2 ht]
      have r2 : ∏ j ∈ S, #(if j ∈ S then Bad y else univ.filter fun x => ∀ g i, φ g i = j → x = y g i) = #(Bad y) ^ m := by
        rw [← cS, ← prod_const]; exact prod_congr rfl fun j hj => by rw [ite_eq_left hj]
      rw [r2]
      calc _ ≤ ((1 * #(Bad y) ^ m : ℕ) : ℝ) := Nat.cast_le.2 (Nat.mul_le_mul_right _ r1)
        _ = (#(Bad y) : ℝ) ^ m := by push_cast; rw [one_mul]
        _ ≤ _ := by have := cB y hy; gcongr
    have cY : (#Y : ℝ) ≤ (n.choose a : ℝ) ^ (h * b) := by
      have cc : #{x : Fin n → Bool | ones x = a} = n.choose a := by
        have : #(powersetCard a (univ : Finset (Fin n))) = n.choose a := by rw [card_powersetCard, card_univ, Fintype.card_fin]
        rw [← this]
        refine card_nbij (fun x => univ.filter fun j => x j = true) (fun x hx => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hx).2⟩) ?_ ?_
        · intro x _ y _ e
          funext j
          have := congrArg (fun s : Finset (Fin n) => j ∈ s) e
          simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
          exact Bool.eq_iff_iff.2 this
        · intro s hs
          refine ⟨fun j => decide (j ∈ s), mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), ?_⟩
          · unfold ones; simpa using (mem_powersetCard.1 (mem_coe.1 hs)).2
          · ext j; simp
      have : #Y ≤ n.choose a ^ (h * b) := by
        calc #Y ≤ #(Fintype.piFinset fun _ : Fin h => Fintype.piFinset fun _ : Fin b => univ.filter fun x : Fin n → Bool => ones x = a) :=
              card_le_card fun y hy => Fintype.mem_piFinset.2 fun g => Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2.1 g i⟩
          _ = _ := by simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, cc]; rw [← pow_mul, mul_comm]
      exact_mod_cast this
    calc _ ≤ ((∑ y ∈ Y, #(F y) : ℕ) : ℝ) := Nat.cast_le.2 card_biUnion_le
      _ = ∑ y ∈ Y, (#(F y) : ℝ) := by push_cast; rfl
      _ ≤ ∑ _y ∈ Y, (n.choose a * δ) ^ m := sum_le_sum cF
      _ = #Y * (n.choose a * δ) ^ m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (n.choose a : ℝ) ^ (h * b) * (n.choose a * δ) ^ m := by gcongr
      _ = _ := by rw [mul_pow, pow_add]; ring

/-- Without crowded rows every choice of groups is admissible. -/
lemma adm_of {n a h b : ℕ} {p : ℝ} {X : Table n n} (reg : Reg a a X) (nc : ¬ Crowded p X) (φ : Fin h → Fin b → Fin n) (inj : Function.Injective fun t : Fin h × Fin b => φ t.1 t.2)
    (corr : ∀ g i i', i ≠ i' → |inn p (X (φ g i)) (X (φ g i'))| ≤ rho n p) : Adm p a ((b : ℝ) ^ 2 * (Real.log n ^ 6 + 1)) fun g i => X (φ g i) := by
  refine ⟨fun g i => by have := reg.1 (φ g i); unfold ones; rw [← this, MarginCost.Answer.ones], corr, fun g => ?_⟩
  unfold Crowded at nc
  push Not at nc
  have one : ∀ i i', (#{g' | rho n p < |inn p (X (φ g i)) (X (φ g' i'))|} : ℝ) ≤ Real.log n ^ 6 + 1 := by
    intro i i'
    have : #{g' | rho n p < |inn p (X (φ g i)) (X (φ g' i'))|} ≤ #{j | j ≠ φ g i ∧ rho n p < |inn p (X (φ g i)) (X j)|} + 1 := by
      refine le_trans (card_le_card_of_injOn (t := insert (φ g i) (univ.filter fun j => j ≠ φ g i ∧ rho n p < |inn p (X (φ g i)) (X j)|)) (fun g' => φ g' i') (fun g' hg' => ?_) fun x _ y _ e => ?_) (card_insert_le _ _)
      · by_cases e : φ g' i' = φ g i
        · exact mem_coe.2 (mem_insert.2 (Or.inl e))
        · exact mem_coe.2 (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, e, (mem_filter.1 (mem_coe.1 hg')).2⟩))
      · have := inj (a₁ := (x, i')) (a₂ := (y, i')) e
        exact (Prod.mk.inj this).1
    have : (#{g' | rho n p < |inn p (X (φ g i)) (X (φ g' i'))|} : ℝ) ≤ #{j | j ≠ φ g i ∧ rho n p < |inn p (X (φ g i)) (X j)|} + 1 := by exact_mod_cast this
    linarith [nc (φ g i)]
  calc _ ≤ ((∑ t : Fin b × Fin b, #{g' | rho n p < |inn p (X (φ g t.1)) (X (φ g' t.2))|} : ℕ) : ℝ) := by
        refine Nat.cast_le.2 (le_trans (card_le_card fun g' hg' => ?_) card_biUnion_le)
        obtain ⟨i, i', h⟩ := (mem_filter.1 hg').2
        exact mem_biUnion.2 ⟨(i, i'), mem_univ _, mem_filter.2 ⟨mem_univ _, h⟩⟩
    _ = ∑ t : Fin b × Fin b, (#{g' | rho n p < |inn p (X (φ g t.1)) (X (φ g' t.2))|} : ℝ) := by push_cast; rfl
    _ ≤ ∑ _t : Fin b × Fin b, (Real.log n ^ 6 + 1) := sum_le_sum fun t _ => one t.1 t.2
    _ = _ := by simp; ring

lemma log_power {κ : ℝ} (hκ : 0 < κ) (A : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * Real.log n ^ 30 ≤ Real.exp (κ * Real.log n) := by
  refine ⟨⌈Real.exp (max 1 (|A| * (31).factorial / κ ^ 31))⌉₊, fun n hn => ?_⟩
  have h : Real.exp (max 1 (|A| * (31).factorial / κ ^ 31)) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have nr : (0 : ℝ) < n := (Real.exp_pos _).trans_le h
  rw [← Real.le_log_iff_exp_le nr] at h
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hl] at h ⊢
  have l1 := (le_max_left _ _).trans h
  have l2 := (le_max_right _ _).trans h
  have l0 : 0 < l := by linarith
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (κ * l) (by positivity) 31)
  have f0 : (0 : ℝ) < (31).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ (by positivity)] at l2
  rw [le_div_iff₀ f0]
  calc A * l ^ 30 * (31).factorial ≤ |A| * l ^ 30 * (31).factorial := by gcongr; exact le_abs_self _
    _ = (|A| * (31).factorial) * l ^ 30 := by ring
    _ ≤ (l * κ ^ 31) * l ^ 30 := by gcongr
    _ = _ := by ring

theorem missing_rare {η z q : ℝ} {b : ℕ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (z0 : 0 < z) (b0 : 0 < b) (hq : b * z ^ 2 / 2 < q) (hq1 : q < 1) :
    Negl η fun _ p _ X => ¬ Crowded p X ∧ Missing b p z q X := by
  obtain ⟨n₁, H1⟩ := expose_wide hη (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨n₂, H2⟩ := sizes (max 1000 (10 * b)) (le_trans (by norm_num) (le_max_left _ _))
  obtain ⟨δ₁, d1, n₃, H3⟩ := fresh_rare (δ := Real.exp (-24)) hη hη1 z0 b0 hq (Real.exp_pos _)
  obtain ⟨n₄, H4⟩ := log_power (show 0 < 1 - q by linarith) (4 * b ^ 2 / δ₁)
  refine negl_count _ (max n₁ (max n₂ (max n₃ (max n₄ 16)))) fun n hn p p1 p2 a ha => ?_
  obtain ⟨s1, -, s3, -⟩ := H2 n (by omega)
  have H1 := H1 n (by omega) p p1 p2 a ha
  have H3 := H3 n (by omega) p p1 p2 a ha (Fin (hh n))
  have H4 := H4 n (by omega)
  have n16 : 16 ≤ n := by omega
  clear H2 hn
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hl] at s1 s3 H4
  have br : (1 : ℝ) ≤ b := by exact_mod_cast b0
  have nr : (16 : ℝ) ≤ n := by exact_mod_cast n16
  have n0 : (0 : ℝ) < n := by linarith
  have nl : (n : ℝ) = Real.exp l := by rw [hl, Real.exp_log n0]
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  have l1 : 1000 ≤ l := (le_max_left _ _).trans s1
  have lb : 10 * b ≤ l := (le_max_right _ _).trans s1
  have l0 : 0 < l := by linarith
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; exact mul_le_of_le_one_left n0.le p3.le
    exact_mod_cast this
  obtain ⟨h, hh'⟩ : ∃ h, h = hh n := ⟨_, rfl⟩
  have h1 : (h : ℝ) ≤ n / l ^ 2 := by rw [hh', hl]; exact Nat.floor_le (by positivity)
  have h2 : (n : ℝ) / l ^ 2 ≤ 2 * h := by
    have a1 : (n : ℝ) / l ^ 2 < h + 1 := by rw [hh', hl]; exact Nat.lt_floor_add_one _
    have a2 : (2 : ℝ) ≤ n / l ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : l ^ 2 ≤ l ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : 1000 * l ^ 100 ≤ n := le_trans (by gcongr; exact le_max_left _ _) s3
      have : 0 ≤ l ^ 100 := by positivity
      linarith
    linarith
  have h0 : 0 < h := by
    have : (0 : ℝ) < h := by have : 0 < (n : ℝ) / l ^ 2 := by positivity
                             linarith
    exact_mod_cast this
  have hb : (h * b : ℝ) * l ≤ n / 10 := by
    calc _ ≤ n / l ^ 2 * b * l := by gcongr
      _ = n * (10 * b) / (10 * l) := by field_simp
      _ ≤ n * l / (10 * l) := by gcongr
      _ = _ := by field_simp
  have hb' : (h * b : ℝ) ≤ n / 10000 := by
    have : (h * b : ℝ) * 1000 ≤ (h * b : ℝ) * l := by gcongr
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈(n : ℝ) / 4⌉₊ := ⟨_, rfl⟩
  have m1 : (n : ℝ) / 4 ≤ m := hm ▸ Nat.le_ceil _
  have m2 : (m : ℝ) ≤ n / 4 + 1 := by rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have half : 2 * (h * b + m) ≤ n := by
    have : (2 * (h * b + m) : ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (b : ℝ) ^ 2 * (Real.log n ^ 6 + 1) := ⟨_, rfl⟩
  have K1 : K * Real.exp (q * Real.log n) ≤ δ₁ * h := by
    rw [hK, ← hl]
    have e : Real.exp ((1 - q) * l) * Real.exp (q * l) = n := by rw [← Real.exp_add, nl]; congr 1; ring
    have a1 : l ^ 6 + 1 ≤ 2 * l ^ 6 := by have : (1 : ℝ) ≤ l ^ 6 := one_le_pow₀ (by linarith)
                                          linarith
    have a2 : l ^ 8 ≤ l ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have a3 : 4 * (b : ℝ) ^ 2 * l ^ 8 ≤ δ₁ * Real.exp ((1 - q) * l) := by
      have : 4 * (b : ℝ) ^ 2 / δ₁ * l ^ 8 ≤ Real.exp ((1 - q) * l) := le_trans (by gcongr) H4
      calc _ = δ₁ * (4 * (b : ℝ) ^ 2 / δ₁ * l ^ 8) := by field_simp
        _ ≤ _ := by gcongr
    have l2 : 0 < l ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ l2
    calc (b : ℝ) ^ 2 * (l ^ 6 + 1) * Real.exp (q * l) * l ^ 2 ≤ (b : ℝ) ^ 2 * (2 * l ^ 6) * Real.exp (q * l) * l ^ 2 := by gcongr
      _ = (4 * (b : ℝ) ^ 2 * l ^ 8) * Real.exp (q * l) / 2 := by ring
      _ ≤ (δ₁ * Real.exp ((1 - q) * l)) * Real.exp (q * l) / 2 := by gcongr
      _ = δ₁ * n / 2 := by rw [mul_assoc, e]
      _ ≤ δ₁ * (2 * h * l ^ 2) / 2 := by rw [div_le_iff₀ l2] at h2; gcongr
      _ = _ := by ring
  rw [← hh'] at H3
  have fresh : ∀ y : Fin h → Fin b → Fin n → Bool, Adm p a K y → frac a (fun x => (hits p z y x : ℝ) < h / (2 * Real.exp (q * Real.log n))) ≤ Real.exp (-24) := by
    intro y ⟨y1, y2, y3⟩
    have := H3 y K (by rw [Fintype.card_fin]; exact h0) y1 y2 y3 (by rw [Fintype.card_fin]; exact K1)
    rw [Fintype.card_fin] at this
    exact this
  clear H3 H4
  obtain ⟨Rg, hRg⟩ : ∃ x : ℝ, x = #{X : Table n n | Reg a a X} := ⟨_, rfl⟩
  have Rg0 : 0 ≤ Rg := by rw [hRg]; exact Nat.cast_nonneg _
  rw [← hRg] at H1 ⊢
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (h : ℝ) / (2 * Real.exp (q * Real.log n)) := ⟨_, rfl⟩
  rw [← hτ] at fresh
  let I : Finset ((Fin h → Fin b → Fin n) × Finset (Fin n)) :=
    univ.filter fun t => (Function.Injective fun u : Fin h × Fin b => t.1 u.1 u.2) ∧ #t.2 = m ∧ ∀ k ∈ t.2, ∀ g i, t.1 g i ≠ k
  have cI : (#I : ℝ) ≤ (n : ℝ) ^ (h * b) * 2 ^ n := by
    have : #I ≤ n ^ (h * b) * 2 ^ n := by
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm b h]
    exact_mod_cast this
  have := union_le (univ.filter fun X : Table n n => Reg a a X ∧ ¬ Crowded p X ∧ Missing b p z q X) I
    (fun t => univ.filter fun X : Table n n => Reg a a X ∧ Adm p a K (fun g i => X (t.1 g i)) ∧ ∀ k ∈ t.2, (hits p z (fun g i => X (t.1 g i)) (X k) : ℝ) < τ)
    (fun X hX => by
      obtain ⟨-, reg, nc, hM⟩ := SquaresRt.mem_flt.1 hX
      unfold Missing at hM
      rw [← hh', ← hτ] at hM
      obtain ⟨φ, inj, corr, big⟩ := hM
      obtain ⟨S, S1, S2⟩ := exists_subset_card_eq (show m ≤ #{k | (∀ g i, φ g i ≠ k) ∧ (hits p z (fun g i => X (φ g i)) (X k) : ℝ) < τ} from by rw [hm]; exact Nat.ceil_le.2 big)
      refine mem_biUnion.2 ⟨(φ, S), mem_filter.2 ⟨mem_univ _, inj, S2, fun k hk => (mem_filter.1 (S1 hk)).2.1⟩, mem_filter.2 ⟨mem_univ _, reg, ?_, fun k hk => (mem_filter.1 (S1 hk)).2.2⟩⟩
      rw [hK]; exact adm_of reg nc φ inj corr)
    (N := (n : ℝ) ^ (h * b) * 2 ^ n) (b := Rg * (2 ^ (h * b + m) * Real.exp (-24) ^ m * Real.exp (2 * n))) (by positivity) cI (by
      rintro ⟨φ, S⟩ hq
      obtain ⟨-, inj, cS, dis⟩ := mem_filter.1 hq
      obtain ⟨U, Ev, cU, e1, e2⟩ := miss_event (Real.exp_pos (-24)).le fresh an φ inj S cS dis
      have hh := H1 U Ev (by rw [cU]; exact half)
      refine le_trans (Nat.cast_le.2 (card_le_card fun X hX => ?_)) (hh.trans (mul_le_mul_of_nonneg_left ?_ Rg0))
      · obtain ⟨-, reg, hx, hy⟩ := SquaresRt.mem_flt.1 hX
        exact SquaresRt.mem_flt.2 ⟨mem_univ _, reg, e1 X reg hx hy⟩
      · rw [show (2 * (1 / 2) + 1 : ℝ) = 2 by norm_num, cU]
        have c2 := central_two p0 p3 (n := n) (d := a) (by omega) ha
        have w0 : 0 ≤ MarginLower.rowWeight p n a * width p n := mul_nonneg (mul_nonneg (pow_nonneg p0.le _) (pow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc _ ≤ ((n.choose a : ℝ) ^ (h * b + m) * Real.exp (-24) ^ m) * (MarginLower.rowWeight p n a * width p n) ^ (h * b + m) := by gcongr
          _ = (n.choose a * MarginLower.rowWeight p n a * width p n) ^ (h * b + m) * Real.exp (-24) ^ m := by rw [mul_assoc (n.choose a : ℝ), mul_pow (n.choose a : ℝ)]; ring
          _ ≤ _ := by
              have : 0 ≤ (n.choose a : ℝ) * MarginLower.rowWeight p n a * width p n := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) w0
              gcongr)
  refine le_trans (le_trans (le_of_eq ?_) this) ?_
  · congr!
  · have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc _ = Rg * ((n : ℝ) ^ (h * b) * 2 ^ n * (2 ^ (h * b + m) * Real.exp (-24) ^ m * Real.exp (2 * n))) := by ring
      _ ≤ Rg * (Real.exp l ^ (h * b) * Real.exp 1 ^ n * (Real.exp 1 ^ (h * b + m) * Real.exp (-24) ^ m * Real.exp (2 * n))) := by rw [← nl]; gcongr
      _ = Rg * Real.exp ((((h * b : ℕ) : ℝ) * l + n * 1) + ((((h * b + m : ℕ) : ℝ) * 1 + m * (-24)) + 2 * n)) := by simp only [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) Rg0
          push_cast
          linarith

end SquaresFar
