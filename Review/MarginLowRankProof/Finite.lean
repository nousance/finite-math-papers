module

public import Review.MarginLowRankProof.Tables

@[expose] public section

/-! # The finite lower bound for the probability of a rank loss -/

noncomputable section
namespace MarginLowRank
open Finset Matrix
open scoped Classical

lemma sum_ind {ι : Type*} [Fintype ι] (x : ι → Bool) : #{j | x j = true} = ∑ j, (x j).toNat := by
  rw [card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun j _ => by cases x j <;> simp

/-- The rows of weight a. -/
lemma card_rows (n a : ℕ) : #{x : Fin n → Bool | ∑ j, (x j).toNat = a} = n.choose a := by
  rw [← Finset.card_fin n, ← card_powersetCard, Finset.card_fin]
  refine card_bij (fun x _ => ({j | x j = true} : Finset (Fin n))) ?_ ?_ ?_
  · intro x hx
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [sum_ind]; simpa using hx
  · intro x _ y _ h
    funext j
    have := congrArg (j ∈ ·) h
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this
  · intro s hs
    refine ⟨fun j => decide (j ∈ s), ?_, by ext j; simp⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← sum_ind]
    simpa using (mem_powersetCard.1 hs).2

/-- The recursion counts tables. -/
lemma num_eq {n : ℕ} (a u : ℕ) (t : Fin n → ℤ) :
    num a u t = #{P : Table u n | (∀ i, ∑ j, (P i j).toNat = a) ∧
      ∀ j, ((∑ i, (P i j).toNat : ℕ) : ℤ) = t j} := by
  induction u generalizing t with
  | zero =>
    simp only [num]
    split_ifs with h
    · subst h; simp
    · symm
      rw [card_eq_zero, filter_eq_empty_iff]
      intro P _ hP
      apply h; funext j; simpa using (hP.2 j).symm
  | succ u ih =>
    simp only [num, ih, card_eq_sum_ones, sum_filter]
    rw [← (Fin.insertNthEquiv (fun _ => Fin n → Bool) 0).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    split_ifs with h
    · apply sum_congr rfl
      intro Y _
      apply if_congr _ rfl rfl
      have toInt : ∀ j, ((x j).toNat : ℤ) = ind x j := by
        intro j; cases hj : x j <;> simp [ind, hj]
      simp only [Fin.sum_univ_succ, Fin.forall_fin_succ, Fin.insertNthEquiv_apply, Fin.insertNth_zero,
        Fin.cons_zero, Fin.cons_succ, h, true_and, Pi.sub_apply, Nat.cast_add, toInt, cast_eq]
      constructor
      · rintro ⟨p, q⟩; exact ⟨p, fun j => by rw [q j]; ring⟩
      · rintro ⟨p, q⟩; exact ⟨p, fun j => by rw [← q j]; ring⟩
    · symm
      apply sum_eq_zero
      intro Y _
      apply ite_eq_right
      rintro ⟨p, -⟩
      apply h
      simpa using p 0

/-- All regular tables, counted from the last M rows. -/
lemma count_from_end {u M n a c T : ℕ}
    (hT : ∀ Q : Table M n, (∀ i, ∑ j, (Q i j).toNat = a) →
      num a u (fun j => (c : ℤ) - (∑ i, (Q i j).toNat : ℕ)) ≤ T) :
    #{Y : Table (u + M) n | Reg a c Y} ≤ (n.choose a) ^ M * T := by
  have : #{Y : Table (u + M) n | Reg a c Y} ≤
      ∑ Q ∈ ({Q : Table M n | ∀ i, ∑ j, (Q i j).toNat = a} : Finset _),
        num a u (fun j => (c : ℤ) - (∑ i, (Q i j).toNat : ℕ)) := by
    simp only [num_eq]
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun Y => ⟨fun i => Y (Fin.natAdd u i), fun i => Y (Fin.castAdd M i)⟩)
    · intro Y hY
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hY
      simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨fun i => hY.1 _, fun i => hY.1 _, fun j => ?_⟩
      have := hY.2 j
      rw [Fin.sum_univ_add] at this
      omega
    · intro Y _ Z _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact congrFun h.2 i
      · exact congrFun h.1 i
  refine this.trans ((sum_le_card_nsmul _ _ T fun Q hQ => hT Q (by simpa using hQ)).trans ?_)
  rw [smul_eq_mul]
  gcongr
  have := Fintype.card_piFinset (fun _ : Fin M => ({x : Fin n → Bool | ∑ j, (x j).toNat = a} : Finset _))
  simp only [card_rows, prod_const, card_univ, Fintype.card_fin] at this
  rw [← this]
  apply card_le_card
  intro Q hQ
  simpa [Fintype.mem_piFinset] using hQ

/-- Low rank tables, counted from a fixed end block with few distinct rows. -/
lemma count_from_start {u M n a c B k : ℕ} (s : Fin n → ℤ) (Q : Table M n)
    (hQ : ∀ i, ∑ j, (Q i j).toNat = a)
    (hQ' : ∀ j, s j + ((∑ i, (Q i j).toNat : ℕ) : ℤ) = c) (few : #(univ.image Q) ≤ B)
    (hk : u + B + k ≤ u + M) :
    num a u s ≤ #{Y : Table (u + M) n | Reg a c Y ∧ k ≤ u + M - (real Y).rank} := by
  rw [num_eq]
  apply card_le_card_of_injOn (fun P => Fin.append P Q)
  · intro P hP
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hP ⊢
    refine ⟨⟨fun i => ?_, fun j => ?_⟩, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using hP.1 i
      · simpa using hQ i
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have := hP.2 j; have := hQ' j
      omega
    · have h1 := rank_le_rows (Fin.append P Q : Table (u + M) n)
      have h2 : univ.image (Fin.append P Q) ⊆ univ.image P ∪ univ.image Q := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
        · rw [Fin.append_right]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      have h4 : #(univ.image P) ≤ u := card_image_le.trans (by simp)
      omega
  · intro P _ P' _ h
    funext i
    have := congrFun h (Fin.castAdd M i)
    simpa using this

/-- The buffer lemma for indexed tables. -/
lemma buffer_table {n a C M : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hC : 2 ≤ C * η)
    (ha : 0 < a) (han : a < n) (t : Fin n → ℕ) (ht : ∀ j, t j ≤ M)
    (hs : ∑ j, t j = a * M)
    (room : (η * M - 2) * n ≤ ((∑ j, min (t j) (M - t j) : ℕ) : ℝ)) :
    ∃ Q : Table M n, (∀ i, ∑ j, (Q i j).toNat = a) ∧ (∀ j, ∑ i, (Q i j).toNat = t j) ∧
      #(univ.image Q) ≤ 3 * C + (C + 1) * Nat.log 2 M := by
  obtain ⟨L, rfl, h2, h3⟩ := buffer hη hη1 hC ha han M t ht hs room
  refine ⟨fun i => L.get i, fun i => h2.1 _ (List.get_mem _ _), fun j => ?_, ?_⟩
  · rw [← h2.2 j, ← List.sum_ofFn]
    congr 1
    conv_rhs => rw [← List.ofFn_get L]
    rw [List.map_ofFn]
    rfl
  · refine le_trans (card_le_card ?_) h3
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact List.mem_toFinset.2 (List.get_mem _ _)

/-- Demands within one of their mean leave enough room. -/
lemma room_near {n M : ℕ} {η p : ℝ} (h1 : η ≤ p) (h2 : p ≤ 1 - η) (t : Fin n → ℕ)
    (ht : ∀ j, t j ≤ M) (near : ∀ j, |(t j : ℝ) - p * M| ≤ 1) :
    (η * M - 2) * n ≤ ((∑ j, min (t j) (M - t j) : ℕ) : ℝ) := by
  have : ∀ j, η * M - 2 ≤ ((min (t j) (M - t j) : ℕ) : ℝ) := by
    intro j
    have a := abs_le.1 (near j)
    have m0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have b1 : η * M ≤ p * M := by gcongr
    have b2 : p * M ≤ (1 - η) * M := by gcongr
    rcases min_choice (t j) (M - t j) with g | g
    · rw [g]; linarith [a.1]
    · rw [g, Nat.cast_sub (ht j)]; linarith [a.2]
  rw [Nat.cast_sum]
  calc _ = ∑ _j : Fin n, (η * M - 2) := by simp; ring
    _ ≤ _ := sum_le_sum fun j _ => this j

/-- The first bound of the proposition, cleared of denominators. -/
theorem tail_count {m n a c k M C : ℕ} {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p)
    (h2 : p ≤ 1 - η) (hC : 2 ≤ C * η) (hn : 0 < n) (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m)
    (hkM : k < M) (hB : 3 * C + (C + 1) * Nat.log 2 M ≤ M - k)
    (hk : ∃ Y : Table m n, Reg a c Y ∧ k ≤ m - (real Y).rank) :
    #{Y : Table m n | Reg a c Y} ≤
      (n.choose a) ^ min m M * #{Y : Table m n | Reg a c Y ∧ k ≤ m - (real Y).rank} := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have a0 : 0 < a := by
    have : (0 : ℝ) < a := by rw [ha]; have : 0 < p := by linarith
                             positivity
    exact_mod_cast this
  have an : a < n := by
    have : (a : ℝ) < n := by rw [ha]; nlinarith
    exact_mod_cast this
  rcases le_total m M with hm | hm
  · -- one table suffices
    rw [min_eq_left hm]
    obtain ⟨Y, hY⟩ := hk
    have one : 1 ≤ #{Y : Table m n | Reg a c Y ∧ k ≤ m - (real Y).rank} :=
      card_pos.2 ⟨Y, by simpa using hY⟩
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ one)
    have := Fintype.card_piFinset (fun _ : Fin m => ({x : Fin n → Bool | ∑ j, (x j).toNat = a} : Finset _))
    simp only [card_rows, prod_const, card_univ, Fintype.card_fin] at this
    rw [← this]
    apply card_le_card
    intro Q hQ
    have : Reg a c Q := by simpa using hQ
    simpa [Fintype.mem_piFinset] using this.1
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [min_eq_right hm]
    -- the end block with the most completions
    let good : Finset (Table M n) := {Q | ∀ i, ∑ j, (Q i j).toNat = a}
    let f : Table M n → ℕ := fun Q => num a u (fun j => (c : ℤ) - (∑ i, (Q i j).toNat : ℕ))
    obtain ⟨Y, hY, -⟩ := hk
    have yg : (fun i => Y (Fin.natAdd u i)) ∈ good := by
      simp only [good, mem_filter, mem_univ, true_and]; exact fun i => hY.1 _
    obtain ⟨Q, hQ, hmax⟩ := exists_max_image good f ⟨_, yg⟩
    have pos : 0 < f Q := by
      refine lt_of_lt_of_le ?_ (hmax _ yg)
      simp only [f, num_eq]
      refine card_pos.2 ⟨fun i => Y (Fin.castAdd M i), ?_⟩
      rw [mem_filter]
      refine ⟨mem_univ _, fun i => hY.1 _, fun j => ?_⟩
      have := hY.2 j
      rw [Fin.sum_univ_add] at this
      dsimp only
      omega
    have up := count_from_end (u := u) (M := M) (n := n) (a := a) (c := c) (T := f Q)
      (fun Q' h => hmax Q' (by simpa [good] using h))
    refine up.trans (Nat.mul_le_mul_left _ ?_)
    obtain ⟨s, s1, s2, s3⟩ := exists_balanced a u (fun j => (c : ℤ) - (∑ i, (Q i j).toNat : ℕ))
    refine s3.trans ?_
    -- the total and the size of the balanced sums
    have spos : 0 < num a u s := pos.trans_le s3
    rw [num_eq] at spos
    obtain ⟨P, hP⟩ := card_pos.1 spos
    rw [mem_filter] at hP
    have tot : ∑ j, s j = (u : ℤ) * a := by
      calc _ = ∑ j, ((∑ i, (P i j).toNat : ℕ) : ℤ) := sum_congr rfl fun j _ => (hP.2.2 j).symm
        _ = ((∑ i, ∑ j, (P i j).toNat : ℕ) : ℤ) := by rw [← Nat.cast_sum, Finset.sum_comm]
        _ = _ := by simp [hP.2.1]
    have totr : ∑ j, (s j : ℝ) = p * u * n := by
      have : ((∑ j, s j : ℤ) : ℝ) = ((u : ℤ) * a : ℤ) := by rw [tot]
      push_cast at this
      rw [this, ha]; ring
    have dev : ∀ j, |(s j : ℝ) - p * u| ≤ 1 := by
      intro j
      have b1 : (n : ℝ) * (s j - 1) ≤ p * u * n := by
        rw [← totr]
        calc _ = ∑ _i : Fin n, ((s j : ℝ) - 1) := by simp; ring
          _ ≤ _ := sum_le_sum fun i _ => by
            have : (s j : ℝ) ≤ s i + 1 := by exact_mod_cast s2 j i
            linarith
      have b2 : p * u * n ≤ (n : ℝ) * (s j + 1) := by
        rw [← totr]
        calc _ ≤ ∑ _i : Fin n, ((s j : ℝ) + 1) := sum_le_sum fun i _ => by
              exact_mod_cast s2 i j
          _ = _ := by simp; ring
      rw [abs_le]
      constructor
      · have : (n : ℝ) * (p * u) ≤ n * (s j + 1) := by linarith
        have := le_of_mul_le_mul_left this n0
        linarith
      · have : (n : ℝ) * (s j - 1) ≤ n * (p * u) := by linarith
        have := le_of_mul_le_mul_left this n0
        linarith
    have crude : 3 * C ≤ M := by
      have := Nat.zero_le ((C + 1) * Nat.log 2 M); omega
    have big : 6 ≤ η * M := by
      have : (3 * C : ℝ) ≤ M := by exact_mod_cast crude
      nlinarith
    have m0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hc' : (c : ℝ) = p * u + p * M := by rw [hc]; push_cast; ring
    have bM1 : η * M ≤ p * M := by gcongr
    have bM2 : p * M ≤ (1 - η) * M := by gcongr
    have low : ∀ j, s j ≤ c := by
      intro j
      have := (abs_le.1 (dev j)).2
      have : (s j : ℝ) ≤ c := by linarith
      exact_mod_cast this
    choose t ht using fun j => Int.eq_ofNat_of_zero_le (sub_nonneg.2 (low j))
    have htr : ∀ j, (t j : ℝ) = c - s j := by
      intro j; have := ht j
      have : (((c : ℤ) - s j : ℤ) : ℝ) = ((t j : ℕ) : ℤ) := by rw [this]
      push_cast at this; linarith
    have near : ∀ j, |(t j : ℝ) - p * M| ≤ 1 := by
      intro j
      rw [htr, hc', show p * u + p * M - (s j : ℝ) - p * M = -((s j : ℝ) - p * u) by ring, abs_neg]
      exact dev j
    have tM : ∀ j, t j ≤ M := by
      intro j
      have := (abs_le.1 (near j)).2
      have : (t j : ℝ) ≤ M := by linarith
      exact_mod_cast this
    have ts : ∑ j, t j = a * M := by
      have : ((∑ j, t j : ℕ) : ℝ) = (a * M : ℕ) := by
        push_cast
        simp only [htr, sum_sub_distrib, totr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hc', ha]; ring
      exact_mod_cast this
    obtain ⟨Q₀, q1, q2, q3⟩ := buffer_table hη hη1 hC a0 an t tM ts (room_near h1 h2 t tM near)
    exact count_from_start s Q₀ q1 (fun j => by rw [q2 j]; have := ht j; omega) q3 (by omega)

end MarginLowRank
