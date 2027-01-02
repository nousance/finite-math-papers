module

public import Review.BallsShapeProof.Structure

@[expose] public section

/-! Every difference of small rank is recorded by small index sets, two spaces and a corner. -/

noncomputable section
namespace BallsShape
open Finset Module
open scoped Classical
open BallsFill BallsEnt

variable {n r K : ℕ}

abbrev Pal (r : ℕ) := Fin r → Fin 3

def corner (q : (Fin n → Pal r) × (Pal r → Fin n → Fin 3)) : Fin n → Fin n → ℝ := fun i j => sgn (q.2 (q.1 j) i)

def corners (r : ℕ) (I J : Finset (Fin n)) : Finset ((Fin n → Pal r) × (Pal r → Fin n → Fin 3)) :=
  (Fintype.piFinset fun j => if j ∈ J then univ else {0}) ×ˢ
    (Fintype.piFinset fun _ => Fintype.piFinset fun i => if i ∈ I then univ else {0})

lemma card_corners (I J : Finset (Fin n)) : #(corners r I J) = (3 ^ r) ^ #J * (3 ^ #I) ^ 3 ^ r := by
  unfold corners
  rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  have h1 : ∀ (S : Finset (Fin n)) (T : Type) [Fintype T] [Zero T], ∏ j, #(if j ∈ S then (univ : Finset T) else {0}) = Fintype.card T ^ #S := by
    intro S T _ _
    have : ∀ j, #(if j ∈ S then (univ : Finset T) else {0}) = if j ∈ S then Fintype.card T else 1 := fun j => by split_ifs <;> simp
    rw [Finset.prod_congr rfl fun j _ => this j, Finset.prod_ite]; simp
  rw [h1]
  have h2 : ∀ _t : Pal r, #(Fintype.piFinset fun i => if i ∈ I then (univ : Finset (Fin 3)) else {0}) = 3 ^ #I := by
    intro _; rw [Fintype.card_piFinset, h1]; simp
  rw [Finset.prod_congr rfl fun t _ => h2 t]; simp

def ZeroSum (U : Submodule ℝ (Fin n → ℝ)) : Prop := ∀ u ∈ U, ∑ i, u i = 0

lemma zero_span {κ : Type} (v : κ → Fin n → ℝ) (h : ∀ k, ∑ i, v k i = 0) : ZeroSum (Submodule.span ℝ (Set.range v)) := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact h k
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_zero]

theorem structured {k d : ℕ} {γ η p : ℝ} (hn : 1 ≤ n) (hη : 0 ≤ η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) (hKk : K ≤ k) {X Y : Table n}
    (hXr : Pat k γ p X) (hXc : Pat k γ p (transpose X)) (hX : Regular X d) (hY : Regular Y d) (hr : (difference Y X).rank ≤ r) :
    ∃ (I J : Finset (Fin n)) (π ρ : Par r K n) (q : (Fin n → Pal r) × (Pal r → Fin n → Fin 3)),
      (#J : ℝ) ≤ 3 ^ r * (n * ((1 - η) ^ K + γ)) ∧ (#I : ℝ) ≤ 3 ^ r * (n * ((1 - η) ^ K + γ)) + r * K ∧
      ZeroSum (space π) ∧ ZeroSum (space ρ) ∧ finrank ℝ (space π) + finrank ℝ (space ρ) ≤ r ∧
      q ∈ corners r I J ∧ Y ∈ strip X I J (space π) (space ρ) (corner q) ∧
      (finrank ℝ (space π) = r → ∀ j, dif (cw Y j) (cw X j) ∈ space π) ∧
      (finrank ℝ (space ρ) = r → ∀ i, dif (Y i) (X i) ∈ space ρ) := by
  set D := difference Y X with hD
  have hrT : (difference (transpose Y) (transpose X)).rank ≤ r := by
    have : difference (transpose Y) (transpose X) = D.transpose := rfl
    rw [this, Matrix.rank_transpose]; exact hr
  set J := long K X Y with hJ
  set I0 := long K (transpose X) (transpose Y) with hI0
  have hJc := long_card hη h0 h1 hKk hXr hr
  have hIc := long_card hη h0 h1 hKk hXc hrT
  have colmem : ∀ j, D.col j ∈ Submodule.span ℝ (Set.range D.col) := fun j => Submodule.subset_span ⟨j, rfl⟩
  have rowmem : ∀ i, D.row i ∈ Submodule.span ℝ (Set.range D.row) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hCr : finrank ℝ (Submodule.span ℝ (Set.range D.col)) ≤ r := by rw [D.finrank_span_range_col]; exact hr
  have hRr : finrank ℝ (Submodule.span ℝ (Set.range D.row)) ≤ r := by rw [D.finrank_span_range_row]; exact hr
  have hsubC : Submodule.span ℝ (Set.range fun j : {j // j ∉ J} => D.col j.1) ≤ Submodule.span ℝ (Set.range D.col) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact colmem j.1
  obtain ⟨π, hπ⟩ := exists_par (r := r) (K := K) hn (fun j : {j // j ∉ J} => D.col j.1) (fun j i => diff_tern X Y i j.1)
    (fun j => by
      by_contra h
      exact j.2 (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)) ((Submodule.finrank_mono hsubC).trans hCr)
  set I := I0 ∪ psupp π with hI
  have hsubR : Submodule.span ℝ (Set.range fun i : {i // i ∉ I} => D.row i.1) ≤ Submodule.span ℝ (Set.range D.row) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact rowmem i.1
  obtain ⟨ρ, hρ⟩ := exists_par (r := r) (K := K) hn (fun i : {i // i ∉ I} => D.row i.1) (fun i j => diff_tern X Y i.1 j)
    (fun i => by
      by_contra h
      exact i.2 (mem_union_left _ (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩))) ((Submodule.finrank_mono hsubR).trans hRr)
  have hcolπ : ∀ j, j ∉ J → dif (cw Y j) (cw X j) ∈ space π := fun j hj => by
    rw [hπ]; exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hrowρ : ∀ i, i ∉ I → dif (Y i) (X i) ∈ space ρ := fun i hi => by
    rw [hρ]; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hvan : ∀ i, i ∉ I → ∀ j, j ∉ J → D i j = 0 := fun i hi j hj =>
    space_off π _ (hcolπ j hj) i fun h => hi (mem_union_right _ h)
  have hdims := dims_add I J hvan
  rw [← hπ, ← hρ] at hdims
  obtain ⟨f, hf⟩ := exists_palette D hr (diff_tern X Y)
  choose s hs using diff_tern X Y
  let g : Pal r → Fin n → Fin 3 := fun t i => if i ∈ I then (if h : ∃ j ∈ J, f j = t then s i h.choose else 0) else 0
  refine ⟨I, J, π, ρ, (fun j => if j ∈ J then f j else 0, g), hJc, ?_, ?_, ?_, hdims.trans hr, ?_, ?_, ?_, ?_⟩
  · have h2 : #I ≤ #I0 + r * K := (card_union_le _ _).trans (Nat.add_le_add_left (psupp_card π) _)
    have h3 : (#I : ℝ) ≤ #I0 + r * K := by exact_mod_cast h2
    linarith
  · rw [hπ]; exact zero_span _ fun j => diff_colsum hX hY j.1
  · rw [hρ]; exact zero_span _ fun i => diff_colsum (regular_transpose hX) (regular_transpose hY) i.1
  · unfold corners
    refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, Fintype.mem_piFinset.2 fun t => Fintype.mem_piFinset.2 fun i => ?_⟩
    · by_cases hj : j ∈ J <;> simp [hj]
    · by_cases hi : i ∈ I <;> simp [hi, g]
  · refine mem_filter.2 ⟨mem_univ _, hcolπ, hrowρ, fun i hi j hj => ?_⟩
    have hex : ∃ j' ∈ J, f j' = f j := ⟨j, hj, rfl⟩
    have e1 : corner (fun j => if j ∈ J then f j else 0, g) i j = sgn (s i hex.choose) := by
      simp only [corner, hj, ite_true, g, hi]
      rw [dite_eq_left hex]
    rw [e1, ← hs]
    exact (hf _ _ hex.choose_spec.2 i).symm
  · intro ha j
    have : space π = Submodule.span ℝ (Set.range D.col) := by
      refine Submodule.eq_of_le_of_finrank_le (hπ ▸ hsubC) ?_
      rw [ha]; exact hCr
    rw [this]; exact colmem j
  · intro hb i
    have : space ρ = Submodule.span ℝ (Set.range D.row) := by
      refine Submodule.eq_of_le_of_finrank_le (hρ ▸ hsubR) ?_
      rw [hb]; exact hRr
    rw [this]; exact rowmem i

lemma card_biUnion_real {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β) {c : ℝ} (h : ∀ a ∈ s, (#(f a) : ℝ) ≤ c) :
    (#(s.biUnion f) : ℝ) ≤ #s * c := by
  have h1 : (#(s.biUnion f) : ℝ) ≤ ∑ a ∈ s, (#(f a) : ℝ) := by exact_mod_cast card_biUnion_le
  refine h1.trans ((Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq (nsmul_eq_mul _ _)))

lemma small_sets (l m : ℝ) (hl : 0 ≤ l) : (#(univ.filter fun I : Finset (Fin n) => (#I : ℝ) ≤ m) : ℝ) ≤ Real.exp (l * m + n * Real.exp (-l)) := by
  have h1 : ∑ I : Finset (Fin n), Real.exp (-l) ^ #I = (Real.exp (-l) + 1) ^ n := by
    have := Finset.sum_pow_mul_eq_add_pow (Real.exp (-l)) 1 (univ : Finset (Fin n))
    simpa using this
  have h2 : (#(univ.filter fun I : Finset (Fin n) => (#I : ℝ) ≤ m) : ℝ) * Real.exp (-(l * m)) ≤ ∑ I : Finset (Fin n), Real.exp (-l) ^ #I := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset (fun I : Finset (Fin n) => (#I : ℝ) ≤ m) univ) fun I _ _ => by positivity)
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun I hI => ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have := (mem_filter.1 hI).2
    nlinarith
  have h3 : (Real.exp (-l) + 1) ^ n ≤ Real.exp (n * Real.exp (-l)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
  rw [h1] at h2
  have h4 := h2.trans h3
  rw [Real.exp_add]
  rw [Real.exp_neg (l * m)] at h4
  have h5 := Real.exp_pos (l * m)
  rw [← div_eq_mul_inv, div_le_iff₀ h5] at h4
  linarith

lemma num_bot' (x : Fin n → Bool) : num (⊥ : Submodule ℝ (Fin n → ℝ)) x = 1 := num_bot x

set_option maxHeartbeats 800000 in
/-- The tables near X that lie in no fiber are few. -/
theorem outside_count {k : ℕ} {d : ℕ} {γ η p l m : ℝ} (hr1 : 1 ≤ r) (hn : 1 ≤ n) (hη : 0 < η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) (hγ : 0 ≤ γ) (hK : 1 ≤ K)
    (hKk : r * K ≤ k) (hl : 0 ≤ l) {X : Table n}
    (hXr : Pat k γ p X) (hXc : Pat k γ p (transpose X)) (hX : Regular X d) (hm : 3 ^ r * (n * ((1 - η) ^ K + γ)) + r * K ≤ m)
    (O : Finset (Table n)) (hO : ∀ Y ∈ O, Regular Y d ∧ (difference Y X).rank ≤ r ∧
      (∀ A : Finset (Fin n), #A = r + 1 → ¬ ∀ i, i ∉ A → ∀ j, Y i j = X i j) ∧
      (∀ A : Finset (Fin n), #A = r + 1 → ¬ ∀ j, j ∉ A → ∀ i, Y i j = X i j)) :
    (#O : ℝ) ≤ 3 * ((3 * n : ℝ) ^ (r * K)) ^ 2 * Real.exp (l * m + n * Real.exp (-l)) ^ 2 * Real.exp (m * (r + 3 ^ r) * Real.log 3) *
      Real.exp (n * (mean (r + 1) p - η ^ (r + 1) * Real.log 2 + 2 * (2 ^ k * γ * (k * Real.log 2)))) := by
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hKk' : K ≤ k := (Nat.le_mul_of_pos_left K hr1).trans hKk
  set err := 2 ^ k * γ * (k * Real.log 2) with herr
  have herr0 : 0 ≤ err := by positivity
  set Δ := η ^ (r + 1) * Real.log 2 with hΔ
  set P := (3 * n : ℝ) ^ (r * K) with hP
  have hm0 : 0 ≤ m := by
    have : 0 ≤ (1 - η) ^ K := pow_nonneg (by linarith) K
    refine le_trans ?_ hm; positivity
  have hPar : (Fintype.card (Par r K n) : ℝ) = P := by
    simp only [Par, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, hP]
    push_cast; rw [← pow_mul, mul_comm K r]; ring_nf
  set T := Real.exp (n * (mean (r + 1) p - Δ + 2 * err)) with hT
  -- the product over the columns, for one space
  have prodC : ∀ (Z : Table n), Pat k γ p Z → ∀ π : Par r K n, (∏ j, (num (space π) (cw Z j) : ℝ)) ≤ Real.exp (n * (meanLog (space π) p + err)) :=
    fun Z hZ π => product_bound hγ hZ ((psupp_card π).trans hKk) (space_off π)
  have one_side : ∀ Z : Table n, Pat k γ p Z → ∀ π : Par r K n, ZeroSum (space π) → finrank ℝ (space π) = r →
      (¬ ∃ A : Finset (Fin n), #A = r + 1 ∧ Full (space π) A) → (∏ j, (num (space π) (cw Z j) : ℝ)) ≤ T := by
    intro Z hZ π hz hf hne
    refine (prodC Z hZ π).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)))
    have := ((entropy hη h0 h1 r (space π) hz hf).2 hr1).resolve_left hne
    linarith
  let S1 : Finset (Table n) := (univ : Finset (Par r K n)).biUnion fun π =>
    if ZeroSum (space π) ∧ finrank ℝ (space π) = r ∧ ¬ ∃ A : Finset (Fin n), #A = r + 1 ∧ Full (space π) A then strip X univ ∅ (space π) ⊥ 0 else ∅
  let S2 : Finset (Table n) := (univ : Finset (Par r K n)).biUnion fun ρ =>
    if ZeroSum (space ρ) ∧ finrank ℝ (space ρ) = r ∧ ¬ ∃ A : Finset (Fin n), #A = r + 1 ∧ Full (space ρ) A then strip X ∅ univ ⊥ (space ρ) 0 else ∅
  let Sm : Finset (Finset (Fin n)) := univ.filter fun I => (#I : ℝ) ≤ m
  let S3 : Finset (Table n) := (Sm ×ˢ Sm).biUnion fun IJ => (univ : Finset (Par r K n × Par r K n)).biUnion fun πρ =>
    (corners r IJ.1 IJ.2).biUnion fun q =>
      if ZeroSum (space πρ.1) ∧ ZeroSum (space πρ.2) ∧ finrank ℝ (space πρ.1) + finrank ℝ (space πρ.2) ≤ r ∧
          finrank ℝ (space πρ.1) < r ∧ finrank ℝ (space πρ.2) < r
        then strip X IJ.1 IJ.2 (space πρ.1) (space πρ.2) (corner q) else ∅
  have hTpos : 0 < T := Real.exp_pos _
  have c1 : (#S1 : ℝ) ≤ P * T := by
    rw [← hPar, ← card_univ]
    refine card_biUnion_real _ _ fun π _ => ?_
    split_ifs with h
    · have h2 := strip_card X univ ∅ (space π) ⊥ 0
      simp only [num_bot', prod_const_one, mul_one] at h2
      refine le_trans (by exact_mod_cast h2) (one_side X hXr π h.1 h.2.1 h.2.2)
    · simp [hTpos.le]
  have c2 : (#S2 : ℝ) ≤ P * T := by
    rw [← hPar, ← card_univ]
    refine card_biUnion_real _ _ fun π _ => ?_
    split_ifs with h
    · have h2 := strip_card X ∅ univ ⊥ (space π) 0
      simp only [num_bot', prod_const_one, one_mul] at h2
      refine le_trans (by exact_mod_cast h2) (one_side (transpose X) hXc π h.1 h.2.1 h.2.2)
    · simp [hTpos.le]
  have two : ∀ a b : ℕ, a + b ≤ r → a < r → b < r → mean (a + 1) p + mean (b + 1) p ≤ mean (r + 1) p - Δ := by
    intro a b hab ha hb
    have h2 : Δ ≤ mean 2 p := by
      rw [mean_two]
      have : η ^ (r + 1) ≤ η ^ 2 := pow_le_pow_of_le_one hη.le (by linarith) (by omega)
      have h3 : η ^ 2 ≤ 2 * (p * (1 - p)) := by nlinarith
      exact mul_le_mul_of_nonneg_right (this.trans h3) hl2.le
    have low : ∀ b, b < r → mean (b + 1) p ≤ mean (r + 1) p - Δ := by
      intro b hb
      have h3 := mean_mono p0 p1 (show b + 1 ≤ r by omega)
      have h4 := incr_mono p0 p1 hr1
      rw [mean_one] at h4
      norm_num at h4
      linarith
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [zero_add, mean_one, zero_add]; exact low b hb
    · have h3 := mean_mono p0 p1 (show b + 1 ≤ r - a + 1 by omega)
      have h4 := split_cost p0 p1 (j := a + 1) (b := r - a - 1) (by omega)
      rw [show a + 1 + (r - a - 1) + 1 = r + 1 by omega, show r - a - 1 + 2 = r - a + 1 by omega] at h4
      have h5 := cost_lower hη h0 h1 (show 2 ≤ r by omega)
      linarith
  have c3 : (#S3 : ℝ) ≤ Real.exp (l * m + n * Real.exp (-l)) ^ 2 * (P ^ 2 * (Real.exp (m * (r + 3 ^ r) * Real.log 3) * T)) := by
    have hSm := small_sets (n := n) l m hl
    have e1 : (#(Sm ×ˢ Sm) : ℝ) ≤ Real.exp (l * m + n * Real.exp (-l)) ^ 2 := by
      rw [card_product, sq]; push_cast
      exact mul_le_mul hSm hSm (Nat.cast_nonneg _) (Real.exp_pos _).le
    refine (card_biUnion_real _ _ (c := P ^ 2 * (Real.exp (m * (r + 3 ^ r) * Real.log 3) * T)) fun IJ hIJ => ?_).trans
      (mul_le_mul_of_nonneg_right e1 (by positivity))
    obtain ⟨hI, hJ⟩ := mem_product.1 hIJ
    have hI := (mem_filter.1 hI).2
    have hJ := (mem_filter.1 hJ).2
    have e2 : (#(univ : Finset (Par r K n × Par r K n)) : ℝ) = P ^ 2 := by
      rw [card_univ, Fintype.card_prod]; push_cast; rw [hPar, sq]
    rw [← e2]
    refine card_biUnion_real _ _ fun πρ _ => ?_
    have e3 : (#(corners r IJ.1 IJ.2) : ℝ) ≤ Real.exp (m * (r + 3 ^ r) * Real.log 3) := by
      rw [card_corners]; push_cast
      have h3 : (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      have : ((3 : ℝ) ^ r) ^ #IJ.2 * (3 ^ #IJ.1) ^ 3 ^ r = Real.exp ((r * #IJ.2 + #IJ.1 * 3 ^ r) * Real.log 3) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        nth_rewrite 1 [h3]
        rw [← Real.exp_nat_mul]; push_cast; rfl
      rw [this, Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_right ?_ hl3.le
      have a := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg (α := ℝ) r)
      have b := mul_le_mul_of_nonneg_right hI (show (0 : ℝ) ≤ 3 ^ r by positivity)
      linarith
    refine (card_biUnion_real _ _ (c := T) fun q _ => ?_).trans (mul_le_mul_of_nonneg_right e3 hTpos.le)
    split_ifs with h
    · obtain ⟨z1, z2, hab, ha, hb⟩ := h
      have h2 := strip_card X IJ.1 IJ.2 (space πρ.1) (space πρ.2) (corner q)
      have h3 : (#(strip X IJ.1 IJ.2 (space πρ.1) (space πρ.2) (corner q)) : ℝ) ≤
          (∏ j, (num (space πρ.1) (cw X j) : ℝ)) * ∏ i, (num (space πρ.2) (X i) : ℝ) := by exact_mod_cast h2
      have h4 := prodC X hXr πρ.1
      have h5 := prodC (transpose X) hXc πρ.2
      refine h3.trans ((mul_le_mul h4 h5 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_)
      rw [← Real.exp_add, hT, Real.exp_le_exp, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      have h6 := (entropy hη h0 h1 _ (space πρ.1) z1 rfl).1
      have h7 := (entropy hη h0 h1 _ (space πρ.2) z2 rfl).1
      have h8 := two _ _ hab ha hb
      linarith
    · simp [hTpos.le]
  have hcover : O ⊆ S1 ∪ S2 ∪ S3 := by
    intro Y hY
    obtain ⟨hYr, hrk, hnr, hnc⟩ := hO Y hY
    obtain ⟨I, J, π, ρ, q, hJ, hI, z1, z2, hab, hq, hst, ha, hb⟩ := structured (r := r) (K := K) hn hη.le h0 h1 hKk' hXr hXc hX hYr hrk
    by_cases har : finrank ℝ (space π) = r
    · refine mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨π, mem_univ _, ?_⟩))
      have hne : ¬ ∃ A : Finset (Fin n), #A = r + 1 ∧ Full (space π) A := by
        rintro ⟨A, hA, hf⟩
        exact hnr A hA fun i hi j => dif_eq_zero.1 (((hf _).1 (ha har j)).2 i hi)
      rw [ite_eq_left ⟨z1, har, hne⟩]
      exact mem_filter.2 ⟨mem_univ _, fun j _ => ha har j, fun i hi => absurd (mem_univ i) hi, fun i _ j hj => absurd hj (notMem_empty j)⟩
    by_cases hbr : finrank ℝ (space ρ) = r
    · refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨ρ, mem_univ _, ?_⟩))
      have hne : ¬ ∃ A : Finset (Fin n), #A = r + 1 ∧ Full (space ρ) A := by
        rintro ⟨A, hA, hf⟩
        exact hnc A hA fun j hj i => dif_eq_zero.1 (((hf _).1 (hb hbr i)).2 j hj)
      rw [ite_eq_left ⟨z2, hbr, hne⟩]
      exact mem_filter.2 ⟨mem_univ _, fun j hj => absurd (mem_univ j) hj, fun i _ => hb hbr i, fun i hi => absurd hi (notMem_empty i)⟩
    · refine mem_union_right _ (mem_biUnion.2 ⟨(I, J), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hI.trans hm⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩,
        mem_biUnion.2 ⟨(π, ρ), mem_univ _, mem_biUnion.2 ⟨q, hq, ?_⟩⟩⟩)
      · refine hJ.trans (le_trans ?_ hm)
        have : (0 : ℝ) ≤ r * K := by positivity
        linarith
      · rw [ite_eq_left ⟨z1, z2, hab, lt_of_le_of_ne ((Nat.le_add_right _ _).trans hab) har, lt_of_le_of_ne ((Nat.le_add_left _ _).trans hab) hbr⟩]; exact hst
  have hfin : (#O : ℝ) ≤ #S1 + #S2 + #S3 := by
    have a := (Finset.card_le_card hcover).trans (card_union_le _ _)
    have b := card_union_le S1 S2
    exact_mod_cast a.trans (Nat.add_le_add_right b _)
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ 3 * n := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
    exact one_le_pow₀ this
  have hE1 : 1 ≤ Real.exp (l * m + n * Real.exp (-l)) ^ 2 := one_le_pow₀ (Real.one_le_exp (by positivity))
  have hE2 : 1 ≤ Real.exp (m * (r + 3 ^ r) * Real.log 3) := Real.one_le_exp (by positivity)
  have hbig : P * T ≤ P ^ 2 * Real.exp (l * m + n * Real.exp (-l)) ^ 2 * Real.exp (m * (r + 3 ^ r) * Real.log 3) * T := by
    refine mul_le_mul_of_nonneg_right ?_ hTpos.le
    have h2 : P ≤ P ^ 2 := by nlinarith
    calc P ≤ P ^ 2 := h2
      _ ≤ P ^ 2 * Real.exp (l * m + n * Real.exp (-l)) ^ 2 := le_mul_of_one_le_right (by positivity) hE1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hE2
  calc (#O : ℝ) ≤ _ := hfin
    _ ≤ _ := by
      have : Real.exp (l * m + n * Real.exp (-l)) ^ 2 * (P ^ 2 * (Real.exp (m * (r + 3 ^ r) * Real.log 3) * T)) =
        P ^ 2 * Real.exp (l * m + n * Real.exp (-l)) ^ 2 * Real.exp (m * (r + 3 ^ r) * Real.log 3) * T := by ring
      linarith

end BallsShape
