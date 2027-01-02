module

public import Review.SymmLawsGroupProof.Parts

@[expose] public section

/-! # A zero of maximum probability, and the free diagonal -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {κ : Type} [Fintype κ]

/-- Common finish of the two branches. -/
theorem finish {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) (k : Kind) (c : κ) {n t h D : ℕ} {X : ℝ} (htn : t ≤ n) (hh : h ≤ 3) (hD : D ≤ 9)
    (hX : X ≤ (n:ℝ)*(n-1)/2 - lead n t + n*(h+1))
    (key : 0 < (pr p fun ω : Fin n × Fin n → κ => (matrixOf val k ω).rank = t) ∧
      -lg (pr p fun ω : Fin n × Fin n → κ => (matrixOf val k ω).rank = t) ≤ X * lg (1/p c) + (D + (n:ℕ) + (t:ℕ)) * lg (1/δ)) :
    0 < rankPr p val k n t true ∧ -lg (rankPr p val k n t true) ≤
      ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + ((n:ℝ)*6 + 9) * lg (1/δ) := by
  have p1 : p c ≤ 1 := by rw [← h1]; exact single_le_sum (fun b _ => δ0.le.trans (hδ b)) (mem_univ c)
  have pc : 0 < p c := δ0.trans_le (hδ c)
  have q0 : 0 ≤ lg (1/p c) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ pc]; linarith)
  have qδ : lg (1/p c) ≤ lg (1/δ) := lg_mono (by positivity) (one_div_le_one_div_of_le δ0 (hδ c))
  refine ⟨by simpa [rankPr] using key.1, ?_⟩
  have := close (n := n) (t := t) (h := h) (D := D) hX q0 qδ (by positivity) (by exact_mod_cast htn) key.2
  have h3 : (n:ℝ)*(h+3) + D ≤ n*6 + 9 := by
    have : (h:ℝ) ≤ 3 := by exact_mod_cast hh
    have : (D:ℝ) ≤ 9 := by exact_mod_cast hD
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h4 := mul_le_mul_of_nonneg_right h3 (q0.trans qδ)
  have e : rankPr p val k n t true = pr p fun ω : Fin n × Fin n → κ => (matrixOf val k ω).rank = t := by simp [rankPr]
  rw [e]
  linarith

theorem const_zero (val : κ → ℂ) (k : Kind) (c : κ) (hc : val c = 0) {m : ℕ} (i j : Fin m) :
    matrixOf val k (fun _ : Fin m × Fin m => c) i j = 0 := by
  cases k <;> simp [matrixOf, hc]

theorem none_dev {m : ℕ} (c : κ) : (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ c ≠ c).card ≤ 0 := by simp

theorem zero_exact {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (δ1 : δ ≤ 1) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) {k : Kind} (hk : k ≠ .free) (c d : κ) (hc : val c = 0) (hd : val d ≠ 0)
    {n t : ℕ} (h2 : 2 ≤ t) (htn : t ≤ n) (ha : k = .alternating → Even t) :
    0 < rankPr p val k n t true ∧ -lg (rankPr p val k n t true) ≤
      ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + ((n:ℝ)*6 + 9) * lg (1/δ) := by
  have hcd : val d ≠ val c := by rw [hc]; exact hd
  rcases le_total ((n:ℝ)*t/2 - (t:ℝ)^2/8) ((t:ℝ)^2/2) with hr | hr
  · obtain ⟨m, rfl⟩ : ∃ m, n = t + m := ⟨n-t, by omega⟩
    have key := free_branch δ0 hδ δ1 h1 val k (D := 0) (h := 0) c (fun _ _ : Fin t => d) (fun _ : Fin m × Fin m => c)
      1 (fun _ => none) (fun i j => by rw [const_zero val k c hc]; rfl) (fun _ _ => hc) (none_dev c) (by
        have := rank_of_sub (J := Fin t) (matrixOf val k (place (fun _ _ : Fin t => d) (fun _ _ => c) (fun _ : Fin m × Fin m => c)))
          (Fin.castAdd m) ?_
        · simpa using this
        have e : (matrixOf val k (place (fun _ _ : Fin t => d) (fun _ _ => c) (fun _ : Fin m × Fin m => c))).submatrix
            (Fin.castAdd m) (Fin.castAdd m) = matrixOf val k (fun _ : Fin t × Fin t => d) := by
          ext i j; exact place_block (h := 0) val k _ _ d i j
        rw [e]; exact const_det val hk d hd h2 ha)
    exact finish δ0 hδ h1 val k c htn (Nat.zero_le _) (Nat.zero_le _) (block_lead (h := 0) rfl rfl htn hr) key
  · rcases Nat.even_or_odd' t with ⟨a, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n-a, by omega⟩
      have key := hub_branch δ0 hδ δ1 h1 val k (a := a) (D := 0) (h := 0) c d hcd (fun _ : Fin m × Fin m => c)
        1 (by simp) (fun _ => none) (fun i j => by rw [const_zero val k c hc]; rfl) (fun _ _ => hc) (fun q => q.elim0)
        (fun q => q.elim0) (by omega) (none_dev c)
      exact finish δ0 hδ h1 val k c htn (Nat.zero_le _) (Nat.zero_le _) (hub_lead (h := 0) rfl rfl (by omega) hr) key
    · obtain ⟨a, rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n-a, by omega⟩
      have hkh : k = .hollow := by
        cases k with
        | free => exact absurd rfl hk
        | hollow => rfl
        | alternating => have := ha rfl; rw [Nat.even_iff] at this; omega
      subst hkh
      have key := hub_branch δ0 hδ δ1 h1 val .hollow (a := a) (D := 9) (h := 3) c d hcd
        (fun e : Fin m × Fin m => if e.1.1 < 3 ∧ e.2.1 < 3 then d else c)
        (matrixOf val .hollow (fun _ : Fin 3 × Fin 3 => d)) (const_hollow val d hd (by norm_num))
        (fun j => if h : j.1 < 3 then some ⟨j.1, h⟩ else none) (fun i j => by
          by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
          · simp only [hi, hj, dite_true, back, matrixOf, of_apply, and_self, ite_true]; rfl
          all_goals simp [hi, hj, back, matrixOf, hc]) (fun _ _ => hc)
        (fun q => ⟨q.1, by omega⟩) (fun q => by simp) (by omega) (by
          refine le_trans (card_le_card_of_injOn (t := (range 3) ×ˢ (range 3)) (fun e => (e.1.1, e.2.1)) (fun e he => ?_) fun e _ e' _ h => ?_) (by simp)
          · have := (mem_filter.1 (mem_coe.1 he)).2.2
            simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio]
            by_contra hh; exact this (by rw [ite_eq_right hh])
          · simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      have e : 2*(a+1)+1 = 2*a+3 := by ring
      rw [e] at hr htn ⊢
      exact finish δ0 hδ h1 val .hollow c htn le_rfl le_rfl (hub_lead (h := 3) rfl rfl (by omega) hr) key

theorem diag_place (val : κ → ℂ) {a m : ℕ} (c d : κ) (Y : Fin a → Fin m → κ) (β : Fin m × Fin m → κ) (i j : Fin a) :
    matrixOf val .free (place (fun i j => if i = j then d else c) Y β) (Fin.castAdd m i) (Fin.castAdd m j) =
      if i = j then val d else val c := by
  have pl : ∀ i j : Fin a, place (fun i j => if i = j then d else c) Y β (Fin.castAdd m i, Fin.castAdd m j) = if i = j then d else c := by
    intro i j; simp only [place, Fin.addCases_left]
  rcases lt_trichotomy i j with h1 | h1 | h1
  · rw [matrixOf_upper val _ _ (show Fin.castAdd m i < Fin.castAdd m j from h1), pl, ite_eq_right h1.ne, ite_eq_right h1.ne]
  · subst h1
    simp only [matrixOf, of_apply, lt_irrefl, ite_false, pl, ite_true]
  · rw [matrixOf_lower val _ _ (show Fin.castAdd m j < Fin.castAdd m i from h1),
      matrixOf_upper val _ _ (show Fin.castAdd m j < Fin.castAdd m i from h1), pl, ite_eq_right h1.ne, ite_eq_right h1.ne']
    simp [Kind.sign]

theorem free_const (val : κ → ℂ) (c : κ) {m : ℕ} (i j : Fin m) :
    matrixOf val .free (fun _ : Fin m × Fin m => c) i j = val c := by
  rcases lt_trichotomy i j with h | h | h <;> simp [matrixOf, h, h.not_gt]

/-- One changed diagonal letter. -/
theorem free_corner (val : κ → ℂ) (c d : κ) {m : ℕ} (i j : Fin m) :
    matrixOf val .free (fun e : Fin m × Fin m => if e.1.1 = 0 ∧ e.2.1 = 0 then d else c) i j =
      if i.1 = 0 ∧ j.1 = 0 then val d else val c := by
  rcases lt_trichotomy i j with h | h | h
  · have : ¬ (i.1 = 0 ∧ j.1 = 0) := fun h' => by have : i.1 < j.1 := h; omega
    simp [matrixOf, h, this]
  · subst h; simp only [matrixOf, of_apply, lt_irrefl, ite_false, and_self]; split <;> rfl
  · have h3 : ¬ (i.1 = 0 ∧ j.1 = 0) := fun h' => by have : j.1 < i.1 := h; omega
    have h4 : ¬ (j.1 = 0 ∧ i.1 = 0) := fun h' => h3 ⟨h'.2, h'.1⟩
    simp only [matrixOf, of_apply, h, h.not_gt, ite_true, ite_false, h3, h4]

theorem corner_dev {m : ℕ} (c d : κ) : (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧
    (if e.1.1 = 0 ∧ e.2.1 = 0 then d else c) ≠ c).card ≤ 0 := by
  rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
  rintro e - ⟨h, h'⟩
  exact h' (ite_eq_right fun h'' => by have : e.1.1 < e.2.1 := h; omega)

theorem free_exact {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (δ1 : δ ≤ 1) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) (c d : κ) (hcd : val d ≠ val c) {n t : ℕ} (h2 : 2 ≤ t) (htn : t ≤ n) :
    0 < rankPr p val .free n t true ∧ -lg (rankPr p val .free n t true) ≤
      ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + ((n:ℝ)*6 + 9) * lg (1/δ) := by
  have diagdet : ∀ s : ℕ, val c = 0 → (Matrix.of fun i j : Fin s => if i = j then val d else val c).det ≠ 0 := by
    intro s hc
    have : (Matrix.of fun i j : Fin s => if i = j then val d else val c) = diagonal fun _ => val d := by
      ext i j; simp [diagonal_apply, hc]
    rw [this, det_diagonal]; simp; intro h; exact absurd (h.trans hc.symm) hcd
  by_cases hc : val c = 0
  · have hd : val d ≠ 0 := by rwa [hc] at hcd
    rcases le_total ((n:ℝ)*t/2 - (t:ℝ)^2/8) ((t:ℝ)^2/2) with hr | hr
    · obtain ⟨m, rfl⟩ : ∃ m, n = t + m := ⟨n-t, by omega⟩
      have key := free_branch δ0 hδ δ1 h1 val .free (D := 0) (h := 0) c (fun i j : Fin t => if i = j then d else c) (fun _ : Fin m × Fin m => c)
        1 (fun _ => none) (fun i j => by rw [const_zero val _ c hc]; rfl) (fun _ _ => hc) (none_dev c) (by
          have := rank_of_sub (J := Fin t) (matrixOf val .free (place (fun i j : Fin t => if i = j then d else c) (fun _ _ => c) (fun _ : Fin m × Fin m => c)))
            (Fin.castAdd m) ?_
          · simpa using this
          have e : (matrixOf val .free (place (fun i j : Fin t => if i = j then d else c) (fun _ _ => c) (fun _ : Fin m × Fin m => c))).submatrix
              (Fin.castAdd m) (Fin.castAdd m) = Matrix.of fun i j : Fin t => if i = j then val d else val c := by
            ext i j; exact diag_place val c d _ _ i j
          rw [e]; exact diagdet t hc)
      exact finish δ0 hδ h1 val .free c htn (Nat.zero_le _) (Nat.zero_le _) (block_lead (h := 0) rfl rfl htn hr) key
    · rcases Nat.even_or_odd' t with ⟨a, rfl | rfl⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n-a, by omega⟩
        have key := hub_branch δ0 hδ δ1 h1 val .free (a := a) (D := 0) (h := 0) c d hcd (fun _ : Fin m × Fin m => c)
          1 (by simp) (fun _ => none) (fun i j => by rw [const_zero val _ c hc]; rfl) (fun _ _ => hc) (fun q => q.elim0)
          (fun q => q.elim0) (by omega) (none_dev c)
        exact finish δ0 hδ h1 val .free c htn (Nat.zero_le _) (Nat.zero_le _) (hub_lead (h := 0) rfl rfl (by omega) hr) key
      · obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n-a, by omega⟩
        have key := hub_branch δ0 hδ δ1 h1 val .free (a := a) (D := 0) (h := 1) c d hcd
          (fun e : Fin m × Fin m => if e.1.1 = 0 ∧ e.2.1 = 0 then d else c)
          (Matrix.of fun _ _ => val d) (by rw [det_unique (n := Fin 1)]; exact hd)
          (fun j => if j.1 = 0 then some 0 else none) (fun i j => by
            rw [free_corner]
            by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj, back, hc]) (fun _ _ => hc)
          (fun _ => ⟨0, by omega⟩) (fun q => by simp [Subsingleton.elim q 0]) (by omega) (corner_dev c d)
        exact finish δ0 hδ h1 val .free c htn (by norm_num) (Nat.zero_le _) (hub_lead (h := 1) rfl rfl (by omega) hr) key
  · rcases le_total ((n:ℝ)*t/2 - (t:ℝ)^2/8) ((t:ℝ)^2/2) with hr | hr
    · obtain ⟨a, rfl⟩ : ∃ a, t = a + 1 := ⟨t-1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n-a, by omega⟩
      have m1 : 0 < m := by omega
      have key := free_branch δ0 hδ δ1 h1 val .free (D := 0) (h := 1) c (fun i j : Fin a => if i = j then d else c) (fun _ : Fin m × Fin m => c)
        (Matrix.of fun _ _ => val c) (fun _ => some 0) (fun i j => by rw [free_const]; rfl) (fun _ h => by simp at h) (none_dev c) (by
          set M := matrixOf val .free (place (fun i j : Fin a => if i = j then d else c) (fun _ _ => c) (fun _ : Fin m × Fin m => c)) with hM
          have := card_le_rank' (J := Fin a ⊕ Fin 1) M (Sum.elim (Fin.castAdd m) fun _ => Fin.natAdd a ⟨0, m1⟩) ?_
          · simpa using this
          intro v hv
          have x1 : ∀ i j, M (Fin.castAdd m i) (Fin.castAdd m j) = if i = j then val d else val c := diag_place val c d _ _
          have x2 : ∀ i, M (Fin.castAdd m i) (Fin.natAdd a ⟨0, m1⟩) = val c := fun i => by
            rw [hM, matrixOf_upper val _ _ (by simp [Fin.lt_def]), place_cross]
          have x3 : ∀ i, M (Fin.natAdd a ⟨0, m1⟩) (Fin.castAdd m i) = val c := fun i => by
            rw [hM, matrixOf_lower val _ _ (by simp [Fin.lt_def]), ← hM, x2]; simp [Kind.sign]
          have x4 : M (Fin.natAdd a ⟨0, m1⟩) (Fin.natAdd a ⟨0, m1⟩) = val c := by
            rw [hM, back_block val _ _ (fun _ => c) fun i j _ => by rw [place_inr], free_const]
          have y := hv (.inr 0)
          rw [Fintype.sum_sum_type] at y
          simp only [Sum.elim_inl, Sum.elim_inr, x3, x4, univ_unique, sum_singleton] at y
          rw [← mul_sum] at y
          have S : ∑ i, v (.inl i) + v (.inr default) = 0 := (mul_eq_zero.1 (by rw [mul_add]; exact y)).resolve_left hc
          have z : ∀ i, v (.inl i) = 0 := by
            intro i
            have w := hv (.inl i)
            rw [Fintype.sum_sum_type] at w
            simp only [Sum.elim_inl, Sum.elim_inr, x1, x2, univ_unique, sum_singleton] at w
            have e : ∀ j, (if i = j then val d else val c) * v (.inl j) = val c * v (.inl j) + if i = j then (val d - val c) * v (.inl j) else 0 := by
              intro j; by_cases h : i = j
              · simp only [h, ite_true]; ring
              · simp only [h, ite_false]; ring
            rw [sum_congr rfl fun j _ => e j, sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left (mem_univ i)] at w
            have : (val d - val c) * v (.inl i) = 0 := by linear_combination w - val c * S
            exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hcd)
          have l : v (.inr default) = 0 := by rw [sum_eq_zero fun i _ => z i, zero_add] at S; exact S
          funext x
          rcases x with i | i
          · exact z i
          · rw [Subsingleton.elim i default]; exact l)
      exact finish δ0 hδ h1 val .free c htn (by norm_num) (Nat.zero_le _) (block_lead (h := 1) rfl rfl htn hr) key
    · rcases Nat.even_or_odd' t with ⟨a, rfl | rfl⟩
      · obtain ⟨a, rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n-a, by omega⟩
        have key := hub_branch δ0 hδ δ1 h1 val .free (a := a) (D := 0) (h := 2) c d hcd
          (fun e : Fin m × Fin m => if e.1.1 = 0 ∧ e.2.1 = 0 then d else c)
          !![val d, val c; val c, val c] (by
            rw [det_fin_two_of, ← sub_mul]; exact mul_ne_zero (sub_ne_zero.2 hcd) hc)
          (fun j => if j.1 = 0 then some 0 else some 1) (fun i j => by
            rw [free_corner]
            by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj, back]) (fun j h => by split at h <;> simp at h)
          (fun q => ⟨q.1, by omega⟩) (fun q => by fin_cases q <;> simp) (by omega) (corner_dev c d)
        have e : 2*(a+1) = 2*a+2 := by ring
        rw [e] at hr htn ⊢
        exact finish δ0 hδ h1 val .free c htn (by norm_num) (Nat.zero_le _) (hub_lead (h := 2) rfl rfl (by omega) hr) key
      · obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n-a, by omega⟩
        have key := hub_branch δ0 hδ δ1 h1 val .free (a := a) (D := 0) (h := 1) c d hcd (fun _ : Fin m × Fin m => c)
          (Matrix.of fun _ _ => val c) (by rw [det_unique (n := Fin 1)]; exact hc)
          (fun _ => some 0) (fun i j => by rw [free_const]; rfl) (fun _ h => by simp at h)
          (fun _ => ⟨0, by omega⟩) (fun q => by simp [Subsingleton.elim q 0]) (by omega) (none_dev c)
        exact finish δ0 hδ h1 val .free c htn (by norm_num) (Nat.zero_le _) (hub_lead (h := 1) rfl rfl (by omega) hr) key

end FiniteMath.SymmLaws
