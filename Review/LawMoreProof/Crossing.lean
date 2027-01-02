module

public import Review.LawMoreProof.Smoothing

@[expose] public section

/-! The union bound over the graphs that are quiet and cross the threshold. -/

noncomputable section
namespace FiniteMath.LawSteps
open Finset Filter Matrix
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι]

/-- Independent rows: a union bound over `V`, and a product over the rows outside `S`. -/
theorem rows_union {Ω : Type} [Fintype Ω] {w : ι → ℝ} (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) {m n : ℕ}
    (S : Finset (Fin m)) (P : Ω → Prop) (Q : Ω → Fin m → (Fin n → ι) → Prop) {p : ℝ}
    (h : ∀ v, P v → ∀ l, (∑ s : Fin n → ι, if Q v l s then ∏ i, w (s i) else 0) ≤ p) :
    (∑ X : Matrix (Fin m) (Fin n) ι, if ∃ v, P v ∧ ∀ l ∉ S, Q v l (X l) then ∏ l, ∏ i, w (X l i) else 0) ≤
      (#{v | P v} : ℝ) * p ^ (m - #S) := by
  have hone : (∑ s : Fin n → ι, ∏ i, w (s i)) = 1 := by
    rw [← Fintype.prod_sum fun (_ : Fin n) s => w s]
    simp [hs]
  have hpos (X : Matrix (Fin m) (Fin n) ι) : 0 ≤ ∏ l, ∏ i, w (X l i) :=
    prod_nonneg fun l _ => prod_nonneg fun i _ => (hw _).le
  have hrow (v : Ω) (hv : P v) :
      (∑ X : Fin m → Fin n → ι, if ∀ l ∉ S, Q v l (X l) then ∏ l, ∏ i, w (X l i) else 0) ≤ p ^ (m - #S) := by
    have h1 : (∑ X : Fin m → Fin n → ι, if ∀ l ∉ S, Q v l (X l) then ∏ l, ∏ i, w (X l i) else 0) =
        ∏ l, ∑ s : Fin n → ι, if l ∉ S → Q v l s then ∏ i, w (s i) else 0 := by
      rw [Fintype.prod_sum fun l s => if l ∉ S → Q v l s then ∏ i, w (s i) else 0]
      refine sum_congr rfl fun X _ => ?_
      by_cases h0 : ∀ l ∉ S, Q v l (X l)
      · rw [ite_eq_left h0]
        exact prod_congr rfl fun l _ => (ite_eq_left (h0 l)).symm
      · rw [ite_eq_right h0]
        push Not at h0
        obtain ⟨l, hl, hl'⟩ := h0
        exact (prod_eq_zero (mem_univ l) (ite_eq_right fun h => hl' (h hl))).symm
    rw [h1, ← prod_sdiff (subset_univ S)]
    have h2 : ∏ l ∈ S, (∑ s : Fin n → ι, if l ∉ S → Q v l s then ∏ i, w (s i) else 0) = 1 :=
      prod_eq_one fun l hl => by
        rw [← hone]
        exact sum_congr rfl fun s _ => ite_eq_left fun h => absurd hl h
    rw [h2, mul_one]
    have h3 : #(univ \ S) = m - #S := by rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    rw [← h3, ← prod_const]
    refine Finset.prod_le_prod₀ (fun l _ => sum_nonneg fun s _ => ?_) fun l hl => ?_
    · split
      · exact prod_nonneg fun i _ => (hw _).le
      · exact le_rfl
    · have hl' : l ∉ S := (mem_sdiff.1 hl).2
      refine le_trans (le_of_eq ?_) (h v hv l)
      refine sum_congr rfl fun s _ => ?_
      by_cases h0 : Q v l s
      · rw [ite_eq_left h0, ite_eq_left fun _ => h0]
      · rw [ite_eq_right h0, ite_eq_right fun h1 => h0 (h1 hl')]
  calc _ ≤ ∑ X : Fin m → Fin n → ι, ∑ v ∈ ({v | P v} : Finset Ω),
          (if ∀ l ∉ S, Q v l (X l) then ∏ l, ∏ i, w (X l i) else 0) := by
        refine sum_le_sum fun X _ => ?_
        have h0 (v : Ω) : 0 ≤ if ∀ l ∉ S, Q v l (X l) then ∏ l, ∏ i, w (X l i) else 0 := by
          split
          · exact hpos X
          · exact le_rfl
        by_cases hX : ∃ v, P v ∧ ∀ l ∉ S, Q v l (X l)
        · rw [ite_eq_left hX]
          obtain ⟨v, hv, hq⟩ := hX
          refine le_trans (le_of_eq (ite_eq_left hq).symm) (single_le_sum (f := fun v =>
            if ∀ l ∉ S, Q v l (X l) then ∏ l, ∏ i, w (X l i) else 0) (fun v _ => h0 v) ?_)
          exact mem_filter.2 ⟨mem_univ _, hv⟩
        · rw [ite_eq_right hX]
          exact sum_nonneg fun v _ => h0 v
    _ ≤ ∑ v ∈ ({v | P v} : Finset Ω), p ^ (m - #S) := by
        rw [sum_comm]
        exact sum_le_sum fun v hv => hrow v (mem_filter.1 hv).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem exponent_bound {q : ℝ} (hq : 2 ≤ q) {t r n m l R : ℕ} (B : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hrn : r ≤ n) (ht : t * r ≤ n) (hm : n ≤ m) (hm' : m ≤ 2 * n) (hl : l < R) (hlm : l ≤ m) :
    q ^ (t * r * (n - r)) * q ^ (-(B * n)) * (q ^ r * (1 + θ) / q ^ (t * r)) ^ (m - l) ≤
      q ^ ((-B + R + 2 * r + 2) * n) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have h1 : q ^ r * (1 + θ) / q ^ (t * r) ≤ q ^ ((r : ℝ) + 1 - (t * r : ℕ)) := by
    rw [Real.rpow_sub hq0, Real.rpow_natCast, Real.rpow_add hq0, Real.rpow_natCast, Real.rpow_one]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    linarith
  calc _ ≤ q ^ (((t * r * (n - r) : ℕ) : ℝ)) * q ^ (-(B * n)) * (q ^ ((r : ℝ) + 1 - (t * r : ℕ))) ^ (m - l) := by
        rw [Real.rpow_natCast]
        gcongr
    _ = q ^ (((t * r * (n - r) : ℕ) : ℝ) + -(B * n) + ((r : ℝ) + 1 - (t * r : ℕ)) * (m - l : ℕ)) := by
        rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        obtain ⟨k, hk⟩ : ∃ k, k = m - l := ⟨_, rfl⟩
        obtain ⟨g, hg⟩ : ∃ g, g = t * r := ⟨_, rfl⟩
        rw [← hk, ← hg, Nat.cast_mul, Nat.cast_sub hrn]
        have hk1 : (n : ℝ) - R ≤ k := by
          have : n ≤ k + R := by omega
          have : (n : ℝ) ≤ k + R := by exact_mod_cast this
          linarith
        have hk2 : (k : ℝ) ≤ 2 * n := by
          have : k ≤ 2 * n := by omega
          exact_mod_cast this
        have hg1 : (g : ℝ) ≤ n := by exact_mod_cast hg ▸ ht
        have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        have e1 : (g : ℝ) * (n - k) ≤ g * R := mul_le_mul_of_nonneg_left (by linarith) hg0
        have e2 : (g : ℝ) * R ≤ n * R := mul_le_mul_of_nonneg_right hg1 hR0
        have e3 : ((r : ℝ) + 1) * k ≤ (r + 1) * (2 * n) := mul_le_mul_of_nonneg_left hk2 (by linarith)
        have e4 : 0 ≤ (g : ℝ) * r := mul_nonneg hg0 hr0
        nlinarith

theorem crossing [Nontrivial ι] (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (x : ι → ℤ_[q])
    (hx : Function.Injective fun s => PadicInt.toZMod (x s)) (r : ℕ) (hr : 1 ≤ r)
    (δ θ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 8) (hθ : 0 < θ) (hθ' : θ < 1) (B : ℝ) (hB : 0 < B) (R : ℕ) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A ≥ A₀, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ top q w δ r n →
      ∀ (E : Layout n r (long δ r n) (short δ n)) (m : ℕ) (U : Matrix (Fin m) (Fin n) ℤ_[q]) (S : Finset (Fin m)),
        n ≤ m → m ≤ 2 * n → #S < R →
        (∑ X : Matrix (Fin m) (Fin n) ι,
          if ∃ v : Vectors q t r (long δ r n) (short δ n), Quiet w x A v ∧
              1 + θ < (q : ℝ) ^ (t * r) * (⨆ l, hit w x δ E v (U l)) ∧
              (q : ℝ) ^ (t * r) * (⨆ l, hit w x δ E v (U l)) ≤ (q : ℝ) ^ r * (1 + θ) ∧
              ∀ l ∉ S, Hits w x δ E v (U l) (X l)
          then ∏ l, ∏ i, w (X l i) else 0) ≤
          (q : ℝ) ^ (t * r * (n - r)) * (q : ℝ) ^ (-(B * n)) *
            ((q : ℝ) ^ r * (1 + θ) / (q : ℝ) ^ (t * r)) ^ (m - #S) ∧
        (q : ℝ) ^ (t * r * (n - r)) * (q : ℝ) ^ (-(B * n)) *
            ((q : ℝ) ^ r * (1 + θ) / (q : ℝ) ^ (t * r)) ^ (m - #S) ≤ (q : ℝ) ^ ((-B + R + 2 * r + 2) * n) := by
  have hq2 : 2 ≤ (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hq0 : 0 < (q : ℝ) := by linarith
  obtain ⟨hh, hh'⟩ := entropy_bounds hw hs hx
  obtain ⟨A₀, hA₀, hsm⟩ := smoothing w hw hs x hx r hr δ θ hδ hδ' hθ hθ' B hB
  refine ⟨A₀, hA₀, fun A hA => ?_⟩
  filter_upwards [hsm A hA] with n hn t ht ht' E m U S hm hm' hS
  have hn := hn t ht ht' E m U
  have hcard : n = r + (long δ r n + (short δ n + short δ n)) := by
    have := Fintype.card_congr E
    simpa using this
  refine ⟨?_, exponent_bound hq2 B hθ hθ' (by omega)
    (JSS.level_mul_le_width hδ hδ' hh hh' hr ht') hm hm' hS ?_⟩
  swap
  · have := card_le_univ S
    rwa [Fintype.card_fin] at this
  set g : ℝ := (q : ℝ) ^ (t * r) with hg
  have hg0 : 0 < g := by positivity
  let P := fun v : Vectors q t r (long δ r n) (short δ n) => Quiet w x A v ∧
    1 + θ < g * (⨆ l, hit w x δ E v (U l)) ∧ g * (⨆ l, hit w x δ E v (U l)) ≤ (q : ℝ) ^ r * (1 + θ)
  have hU := rows_union hw hs S P (fun v l s => Hits w x δ E v (U l) s) (p := (q : ℝ) ^ r * (1 + θ) / g)
    (fun v hv l => by
      have h1 : hit w x δ E v (U l) ≤ ⨆ l, hit w x δ E v (U l) :=
        le_ciSup (f := fun l => hit w x δ E v (U l)) (Set.finite_range _).bddAbove l
      refine h1.trans ((le_div_iff₀ hg0).2 ?_)
      rw [mul_comm]
      exact hv.2.2)
  refine le_trans (le_of_eq ?_) (hU.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · refine sum_congr rfl fun X _ => ?_
    congr 1
    simp only [P, and_assoc]
  · have hV : (Fintype.card (Vectors q t r (long δ r n) (short δ n)) : ℝ) = (q : ℝ) ^ (t * r * (n - r)) := by
      rw [Fintype.card_fun, JSS.card_G, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        ← pow_mul, Nat.cast_pow]
      congr 2
      omega
    have hsub : (#{v | P v} : ℝ) ≤ #{v : Vectors q t r (long δ r n) (short δ n) |
        Quiet w x A v ∧ 1 + θ < g * ⨆ l, hit w x δ E v (U l)} := by
      exact_mod_cast card_le_card fun v hv => by
        rw [mem_filter] at hv ⊢
        exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
    rw [prob, div_le_iff₀ (by rw [hV]; positivity), hV, mul_comm] at hn
    refine le_trans (le_of_eq ?_) (hsub.trans (le_trans (le_of_eq ?_) hn)) <;> congr!

end FiniteMath.LawSteps
