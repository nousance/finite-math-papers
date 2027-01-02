module

public import Review.SquaresFarProof.Tilt
public import Review.SquaresRouteProof.Ratio

@[expose] public section

/-! # From independent bits to rows of a fixed weight -/

noncomputable section
namespace SquaresFar
open Finset SquaresAt
open scoped Classical

variable {n : ℕ}

def ones (x : Fin n → Bool) : ℕ := #{j | x j = true}

lemma zeros (x : Fin n → Bool) : #{j | x j = false} = n - ones x := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = true)
  rw [card_univ, Fintype.card_fin] at this
  simp only [Bool.not_eq_true] at this
  unfold ones; omega

/-- Changing one entry. -/
lemma flip_count (b : Bool) (S S' : Finset (Fin n → Bool)) {c c' : ℕ} (hS : ∀ x ∈ S, #{j | x j = b} = c) (hS' : ∀ x ∈ S', #{j | x j = !b} = c')
    (h : ∀ x ∈ S, ∀ j, x j = b → Function.update x j (!b) ∈ S') : #S * c ≤ #S' * c' := by
  have e1 : #(S.sigma fun x => univ.filter fun j => x j = b) = #S * c := by rw [card_sigma, sum_congr rfl hS, sum_const, smul_eq_mul]
  have e2 : #(S'.sigma fun x => univ.filter fun j => x j = !b) = #S' * c' := by rw [card_sigma, sum_congr rfl hS', sum_const, smul_eq_mul]
  rw [← e1, ← e2]
  refine card_le_card_of_injOn (fun q : (_ : Fin n → Bool) × Fin n => ⟨Function.update q.1 q.2 (!b), q.2⟩) ?_ ?_
  · rintro ⟨x, j⟩ hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hq)
    have h2 := (mem_filter.1 h2).2
    exact mem_coe.2 (mem_sigma.2 ⟨h x h1 j h2, mem_filter.2 ⟨mem_univ _, by simp⟩⟩)
  · rintro ⟨x, j⟩ hq ⟨x', j'⟩ hq' e
    have h2 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 hq)).2).2
    have h2' := (mem_filter.1 (mem_sigma.1 (mem_coe.1 hq')).2).2
    simp only [Sigma.mk.injEq, heq_eq_eq] at e h2 h2'
    obtain ⟨e1, rfl⟩ := e
    have : x = x' := by
      funext i
      by_cases hi : i = j
      · rw [hi, h2, h2']
      · have := congrFun e1 i
        rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
    rw [this]

/-- The share of a property among the rows of weight k. -/
def frac (k : ℕ) (B : (Fin n → Bool) → Prop) : ℝ := (#{x | ones x = k ∧ B x} : ℝ) / n.choose k

lemma ones_update_true (x : Fin n → Bool) (j : Fin n) (h : x j = false) : ones (Function.update x j true) = ones x + 1 := by
  unfold ones
  have : (univ.filter fun i => Function.update x j true i = true) = insert j (univ.filter fun i => x i = true) := by
    ext i; by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [this, card_insert_of_notMem (by simp [h])]

lemma ones_update_false (x : Fin n → Bool) (j : Fin n) (h : x j = true) : ones (Function.update x j false) + 1 = ones x := by
  have := ones_update_true (Function.update x j false) j (by simp)
  rw [← this, Function.update_idem, ← h, Function.update_eq_self]

lemma up {k : ℕ} (hk : k < n) (B B' : (Fin n → Bool) → Prop) (h : ∀ x j, B x → B' (Function.update x j true)) : frac k B ≤ frac (k + 1) B' := by
  have := flip_count false (univ.filter fun x => ones x = k ∧ B x) (univ.filter fun x => ones x = k + 1 ∧ B' x) (c := n - k) (c' := k + 1)
    (fun x hx => by rw [zeros, (mem_filter.1 hx).2.1]) (fun x hx => (mem_filter.1 hx).2.1)
    (fun x hx j hj => mem_filter.2 ⟨mem_univ _, by rw [Bool.not_false, ones_update_true x j hj, (mem_filter.1 hx).2.1], h x j (mem_filter.1 hx).2.2⟩)
  have c := Nat.choose_succ_right_eq n k
  have c0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have c1 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  unfold frac
  rw [div_le_div_iff₀ c0 c1]
  have k1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  refine le_of_mul_le_mul_right ?_ k1
  have t : (#{x : Fin n → Bool | ones x = k ∧ B x} : ℝ) * ((n - k : ℕ) : ℝ) ≤ (#{x : Fin n → Bool | ones x = k + 1 ∧ B' x} : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
  have c' : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = n.choose k * ((n - k : ℕ) : ℝ) := by exact_mod_cast c
  calc _ = (#{x : Fin n → Bool | ones x = k ∧ B x} : ℝ) * ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
    _ = (#{x : Fin n → Bool | ones x = k ∧ B x} : ℝ) * ((n - k : ℕ) : ℝ) * n.choose k := by rw [c']; ring
    _ ≤ (#{x : Fin n → Bool | ones x = k + 1 ∧ B' x} : ℝ) * ((k + 1 : ℕ) : ℝ) * n.choose k := by gcongr
    _ = _ := by ring

lemma down {k : ℕ} (hk : k < n) (B B' : (Fin n → Bool) → Prop) (h : ∀ x j, B x → B' (Function.update x j false)) : frac (k + 1) B ≤ frac k B' := by
  have := flip_count true (univ.filter fun x => ones x = k + 1 ∧ B x) (univ.filter fun x => ones x = k ∧ B' x) (c := k + 1) (c' := n - k)
    (fun x hx => (mem_filter.1 hx).2.1) (fun x hx => by rw [Bool.not_true, zeros, (mem_filter.1 hx).2.1])
    (fun x hx j hj => mem_filter.2 ⟨mem_univ _, by have := ones_update_false x j hj; rw [(mem_filter.1 hx).2.1] at this; rw [Bool.not_true]; omega, h x j (mem_filter.1 hx).2.2⟩)
  have c := Nat.choose_succ_right_eq n k
  have c0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have c1 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  unfold frac
  rw [div_le_div_iff₀ c1 c0]
  have k1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  refine le_of_mul_le_mul_right ?_ k1
  have t : (#{x : Fin n → Bool | ones x = k + 1 ∧ B x} : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (#{x : Fin n → Bool | ones x = k ∧ B' x} : ℝ) * ((n - k : ℕ) : ℝ) := by exact_mod_cast this
  have c' : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = n.choose k * ((n - k : ℕ) : ℝ) := by exact_mod_cast c
  calc _ = (#{x : Fin n → Bool | ones x = k + 1 ∧ B x} : ℝ) * ((k + 1 : ℕ) : ℝ) * n.choose k := by ring
    _ ≤ (#{x : Fin n → Bool | ones x = k ∧ B' x} : ℝ) * ((n - k : ℕ) : ℝ) * n.choose k := by gcongr
    _ = (#{x : Fin n → Bool | ones x = k ∧ B' x} : ℝ) * (n.choose k * ((n - k : ℕ) : ℝ)) := by ring
    _ = _ := by rw [← c']; ring

lemma walk (B : ℕ → (Fin n → Bool) → Prop) (h : ∀ t x j b, B t x → B (t + 1) (Function.update x j b)) {d : ℕ} (hd : d ≤ n) :
    ∀ t, (d + t ≤ n → frac d (B 0) ≤ frac (d + t) (B t)) ∧ (t ≤ d → frac d (B 0) ≤ frac (d - t) (B t)) := by
  intro t
  induction t with
  | zero => exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  | succ t ih =>
    refine ⟨fun ht => (ih.1 (by omega)).trans (up (by omega) _ _ fun x j hx => h t x j true hx), fun ht => (ih.2 (by omega)).trans ?_⟩
    have := down (n := n) (k := d - (t + 1)) (by omega) (B t) (B (t + 1)) fun x j hx => h t x j false hx
    rwa [show d - (t + 1) + 1 = d - t by omega] at this

/-- A property that spreads slowly is as rare among rows of weight d as among independent bits. -/
theorem slice {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {d T : ℕ} (hd : (d : ℝ) = p * n) (hT : 4 * (n : ℝ) ≤ (T : ℝ) ^ 2) (T0 : 0 < T) (B : ℕ → (Fin n → Bool) → Prop)
    (h : ∀ t x j b, B t x → B (t + 1) (Function.update x j b)) (mono : ∀ t x, B t x → B (t + 1) x) :
    frac d (B 0) ≤ 2 * ∑ x : Fin n → Bool, if B T x then wt p x else 0 := by
  have dn : d ≤ n := by
    have : (d : ℝ) ≤ n := by rw [hd]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) p1.le
    exact_mod_cast this
  have mon : ∀ s t, s ≤ t → ∀ x, B s x → B t x := by
    intro s t hst
    induction hst with
    | refl => exact fun x hx => hx
    | step _ ih => exact fun x hx => mono _ _ (ih x hx)
  have w0 : ∀ x : Fin n → Bool, 0 ≤ wt p x := wt_nonneg p0.le p1.le
  have ω0 : ∀ k, 0 ≤ MarginLower.rowWeight p n k := fun k => mul_nonneg (pow_nonneg p0.le _) (pow_nonneg (by linarith) _)
  have f0 : 0 ≤ frac d (B 0) := by unfold frac; positivity
  -- the central weights carry most of the mass
  have mass : (1 / 2 : ℝ) ≤ ∑ x : Fin n → Bool, if ones x ≤ d + T ∧ d ≤ ones x + T then wt p x else 0 := by
    have c := cheb (n := n) (fun _ b => if b then p else 1 - p) (fun _ b => if b then 1 else 0) (fun _ => p) (fun _ => by simp) (fun _ b => by split_ifs <;> linarith)
      (fun _ => by simp) (fun _ => by simp) (T := T) (by exact_mod_cast T0) (fun x => ¬ (ones x ≤ d + T ∧ d ≤ ones x + T)) (dP := fun _ => Classical.propDecidable _) (fun x hx => by
        have e : ∑ j, (if x j = true then (1 : ℝ) else 0) = ones x := by unfold ones; rw [card_filter]; push_cast; rfl
        rw [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℝ), ← hd]
        rw [le_abs]
        by_cases h1 : ones x ≤ d + T
        · right
          have : ones x + T ≤ d := by
            by_contra h2; exact hx ⟨h1, by omega⟩
          have : (ones x : ℝ) + T ≤ d := by exact_mod_cast this
          linarith
        · left
          have : (d : ℝ) + T ≤ ones x := by exact_mod_cast (by omega : d + T ≤ ones x)
          linarith)
    have tot : ∑ x : Fin n → Bool, wt p x = 1 := by
      have := Lr_one (n := n) p (fun _ => 0)
      simpa [Lr] using this
    have sp : ∑ x : Fin n → Bool, (if ones x ≤ d + T ∧ d ≤ ones x + T then wt p x else 0) + ∑ x : Fin n → Bool, (if ¬ (ones x ≤ d + T ∧ d ≤ ones x + T) then wt p x else 0) = 1 := by
      rw [← tot, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : ones x ≤ d + T ∧ d ≤ ones x + T <;> simp [h]
    have q : (n : ℝ) / (T : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have c := c.trans q
    simp only [← wt_eq] at c
    have c2 : ∑ x : Fin n → Bool, (if ¬ (ones x ≤ d + T ∧ d ≤ ones x + T) then wt p x else 0) ≤ 1 / 4 := by
      refine le_trans (le_of_eq ?_) c
      exact sum_congr rfl fun x _ => by split_ifs <;> rfl
    linarith
  have each : ∀ k ∈ range (n + 1), (∑ x ∈ univ.filter (fun x : Fin n → Bool => ones x = k), if ones x ≤ d + T ∧ d ≤ ones x + T then wt p x else 0) * frac d (B 0) ≤
      ∑ x ∈ univ.filter (fun x : Fin n → Bool => ones x = k), if B T x then wt p x else 0 := by
    intro k hk
    have kn : k ≤ n := by have := mem_range.1 hk; omega
    by_cases hc : k ≤ d + T ∧ d ≤ k + T
    · have fk : frac d (B 0) ≤ frac k (B T) := by
        rcases le_total d k with h1 | h1
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
          refine ((walk B h dn t).1 kn).trans ?_
          unfold frac; gcongr with x _
          exact fun hx => mon t T (by omega) x hx
        · have := (walk B h dn (d - k)).2 (by omega)
          rw [show d - (d - k) = k by omega] at this
          refine this.trans ?_
          unfold frac; gcongr with x _
          exact fun hx => mon _ T (by omega) x hx
      have ck : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos kn
      have cc : #{x : Fin n → Bool | ones x = k} = n.choose k := by
        have : #(powersetCard k (univ : Finset (Fin n))) = n.choose k := by rw [card_powersetCard, card_univ, Fintype.card_fin]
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
      calc _ = (∑ _x ∈ univ.filter (fun x : Fin n → Bool => ones x = k), MarginLower.rowWeight p n k) * frac d (B 0) := by
            congr 1
            refine sum_congr rfl fun x hx => ?_
            have hx := (mem_filter.1 hx).2
            rw [hx, ite_eq_left hc, SquaresRt.wt_weight p hx]
        _ = MarginLower.rowWeight p n k * (n.choose k * frac d (B 0)) := by rw [sum_const, nsmul_eq_mul, cc]; ring
        _ ≤ MarginLower.rowWeight p n k * (n.choose k * frac k (B T)) := by have := ω0 k; gcongr
        _ = MarginLower.rowWeight p n k * #{x : Fin n → Bool | ones x = k ∧ B T x} := by unfold frac; rw [mul_div_cancel₀ _ ck.ne']
        _ = _ := by
            rw [← sum_filter, filter_filter, sum_congr rfl (g := fun _ => MarginLower.rowWeight p n k) (fun x hx => SquaresRt.wt_weight p (mem_filter.1 hx).2.1), sum_const, nsmul_eq_mul, mul_comm]
    · rw [sum_eq_zero (fun x hx => by rw [(mem_filter.1 hx).2, ite_eq_right hc]), zero_mul]
      exact sum_nonneg fun x _ => by split_ifs; exacts [w0 x, le_rfl]
  have fib : ∀ f : (Fin n → Bool) → ℝ, ∑ k ∈ range (n + 1), ∑ x ∈ univ.filter (fun x : Fin n → Bool => ones x = k), f x = ∑ x, f x := fun f =>
    sum_fiberwise_of_maps_to (fun x _ => mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans (by simp)))) f
  have s := sum_le_sum each
  rw [← sum_mul, fib, fib] at s
  nlinarith

end SquaresFar
