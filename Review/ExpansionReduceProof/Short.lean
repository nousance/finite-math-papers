module

public import Review.ExpansionReduceProof.Rect
public import Review.ExpansionTermsProof.ReductionShapes

@[expose] public section

/-! # Square exclusion: a relation on few indices -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSquare

open Finset Filter Module Topology Matrix ExpansionTermsReduction ExpansionReduceSteps
open scoped Classical

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ}

theorem skip_card (i : Fin n) : ({i}ᶜ : Finset (Fin n)).card = n - 1 := by
  rw [card_compl, card_singleton, Fintype.card_fin]

/-- The rows other than `i`, in their order. -/
def skip (i : Fin n) : Fin (n - 1) ↪o Fin n := ({i}ᶜ : Finset (Fin n)).orderEmbOfFin (skip_card i)

theorem skip_ne (i : Fin n) (r : Fin (n - 1)) : skip i r ≠ i := by
  have h := ({i}ᶜ : Finset (Fin n)).orderEmbOfFin_mem (skip_card i) r
  rw [mem_compl, mem_singleton] at h
  exact h

theorem skip_unique {i : Fin n} (e : Fin (n - 1) ↪o Fin n) (he : ∀ r, e r ≠ i) :
    (e : Fin (n - 1) → Fin n) = skip i :=
  orderEmbOfFin_unique (skip_card i) (fun r => by simpa using he r) e.strictMono

theorem skip_surj {i t : Fin n} (ht : t ≠ i) : ∃ r, skip i r = t := by
  have h1 : t ∈ Set.range (skip i) := by
    rw [skip, Finset.range_orderEmbOfFin]
    simpa using ht
  exact h1

/-- A random row lies in the span of the rows of `M` in `T` with probability at most `p^(n - |T|)`. -/
theorem span_mass {ρ δ : ℝ} (h : IsLaw ρ δ) (M : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin m)) :
    wm ρ δ (fun y : Fin n → Fin 3 => ∀ u : Fin n → ℝ, (∀ t ∈ T, ∑ k, u k * M t k = 0) →
      ∑ k, u k * letter (y k) = 0) ≤ atom ρ δ ^ (n - T.card) := by
  let A : Matrix (Fin n) (Fin T.card) ℝ := Matrix.of fun k a => M (T.orderEmbOfFin rfl a) k
  have h1 := finrank_leftKer A
  rw [Fintype.card_fin] at h1
  have h2 : A.rank ≤ T.card := Matrix.rank_le_width A
  have h3 : wm ρ δ (fun y : Fin n → Fin 3 => ∀ u : Fin n → ℝ, (∀ t ∈ T, ∑ k, u k * M t k = 0) →
      ∑ k, u k * letter (y k) = 0) ≤ mass ρ δ (leftKer A) := by
    refine wm_mono h fun y hy u hu => hy u fun t ht => ?_
    have h4 : t ∈ Set.range (T.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact ht
    obtain ⟨a, rfl⟩ := h4
    exact mem_leftKer.mp hu a
  refine h3.trans ((mass_le h (leftKer A) rfl).trans ?_)
  exact pow_le_pow_of_le_one (atom_nonneg h) (atom_le_one h) (by omega)

/-- Row `i` is fresh. It occurs in a relation between the rows in `T`, so it lies in the span of the
other rows in `T`. The other rows form `W`, which has no listed left witness for `d - 1`. -/
theorem short_cell {ρ δ : ℝ} (h : IsLaw ρ δ) (i : Fin n) (T : Finset (Fin n))
    (AW : Set (Draw (n - 1) n)) :
    pr ρ δ {x : Draw n n | (fun r => x (skip i r)) ∈ AW ∧
        ∃ c : Fin n → ℝ, c i ≠ 0 ∧ Relation T (real x) c} ≤
      atom ρ δ ^ (n - (T.erase i).card) * pr ρ δ AW := by
  let B : Fin n → Fin n → Prop := fun r _ => r = i
  have hold (x y : Draw n n) (t : Fin n) (ht : t ≠ i) (k : Fin n) : graft B x y t k = x t k :=
    graft_old (show ¬ B t k from ht) x y
  have hnew (x y : Draw n n) (k : Fin n) : graft B x y i k = y i k :=
    graft_new (show B i k from rfl) x y
  have hW (x y : Draw n n) : (fun r => graft B x y (skip i r)) = fun r => x (skip i r) :=
    funext fun r => funext fun k => hold x y _ (skip_ne i r) k
  have hA : pr ρ δ {x : Draw n n | (fun r => x (skip i r)) ∈ AW} = pr ρ δ AW :=
    pr_rows ρ δ (skip i).toEmbedding AW
  rw [← hA]
  refine pr_fresh h B (fun x hx => hx.1) (fun x y hxy => ?_) fun x _ => ?_
  · change (fun r => graft B x y (skip i r)) ∈ AW at hxy
    rwa [hW] at hxy
  let P : (Fin n → Fin 3) → Prop := fun w => ∀ u : Fin n → ℝ,
    (∀ t ∈ T.erase i, ∑ k, u k * real x t k = 0) → ∑ k, u k * letter (w k) = 0
  have hsub : {y : Draw n n | graft B x y ∈ {x : Draw n n | (fun r => x (skip i r)) ∈ AW ∧
      ∃ c : Fin n → ℝ, c i ≠ 0 ∧ Relation T (real x) c}} ⊆
        {y | ∀ r ∈ ({i} : Finset (Fin n)), P (y r)} := by
    rintro y ⟨-, c, hci, hc1, hc2⟩ r hr u hu
    rw [mem_singleton.mp hr]
    have hrel (k : Fin n) : ∑ t, c t * real (graft B x y) t k = 0 := congrFun hc1 k
    have h0 : ∑ t, c t * ∑ k, u k * real (graft B x y) t k = 0 := by
      calc ∑ t, c t * ∑ k, u k * real (graft B x y) t k
          = ∑ k, u k * ∑ t, c t * real (graft B x y) t k := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun k _ => sum_congr rfl fun t _ => by ring
        _ = 0 := by simp only [hrel, mul_zero, sum_const_zero]
    rw [sum_eq_single i (fun t _ ht => ?_) (fun hn => absurd (mem_univ i) hn)] at h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 hci
      · refine Eq.trans ?_ h1
        exact sum_congr rfl fun k _ => congrArg (fun a => u k * letter a) (hnew x y k).symm
    · by_cases htT : t ∈ T
      · have h1 := hu t (mem_erase.mpr ⟨ht, htT⟩)
        have h2 : ∑ k, u k * real (graft B x y) t k = ∑ k, u k * real x t k :=
          sum_congr rfl fun k _ => congrArg (fun a => u k * letter a) (hold x y t ht k)
        rw [h2, h1, mul_zero]
      · rw [hc2 t htT, zero_mul]
  refine (pr_mono h hsub).trans ?_
  rw [pr_all_rows ρ δ ({i} : Finset (Fin n)) fun _ => P, prod_singleton]
  exact span_mass h (real x) (T.erase i)

/-- The case in which the other rows have no listed left witness. -/
theorem short_unlisted_rate (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    Rate (θ * (1/2) ^ d) fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧
      ∃ (i : Fin n) (e : Fin (n - 1) ↪o Fin n) (T : Finset (Fin n)) (c : Fin n → ℝ),
        (∀ r, e r ≠ i) ∧ T.card ≤ 8 * (d - 1) ∧ c i ≠ 0 ∧ Relation T (real x) c ∧
          ¬ HasListed θ (d - 1) ((real x).submatrix e id)} := by
  intro c hc
  have hpos : (0 : ℝ) < (1/2) ^ (d - 1) := by positivity
  have hc' : θ * (1/2) ^ (d - 1) * (1/2) < c := by
    rwa [mul_assoc, ← pow_succ, show d - 1 + 1 = d by omega]
  obtain ⟨b, p₀, hb, hp₀, hbp⟩ := exists_mul_lt (mul_nonneg (by linarith) hpos.le) (by norm_num) hc'
  have hb0 : 0 < b := lt_of_le_of_lt (mul_nonneg (by linarith) hpos.le) hb
  let p : ℝ := min p₀ 1
  have hp : 1/2 < p := lt_min hp₀ (by norm_num)
  have hp0 : 0 < p := by linarith
  have hp1 : p ≤ 1 := min_le_right _ _
  have hbp' : b * p < c := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) hb0.le) hbp
  let k₀ := 8 * (d - 1)
  filter_upwards [rect_rate h (j := 1) le_rfl (d - 1) hθ b hb, atom_rate h hp,
    poly_absorb (mul_nonneg hb0.le hp0.le) hbp' ((max 1 p⁻¹) ^ k₀) (k₀ + 1),
    eventually_ge_atTop k₀] with n h1 h2 h3 hn
  have hl := h.law n
  let AW : Set (Draw (n - 1) n) := {w | (real w).rank + (d - 1) ≤ n - 1 ∧
    ¬ HasListed θ (d - 1) (real w)}
  let G : Fin n × Finset (Fin n) → Set (Draw n n) := fun q =>
    {x | (fun r => x (skip q.1 r)) ∈ AW ∧ ∃ c : Fin n → ℝ, c q.1 ≠ 0 ∧ Relation q.2 (real x) c}
  let I : Finset (Fin n × Finset (Fin n)) := univ ×ˢ univ.filter fun T => T.card ≤ k₀
  have hcover : {x : Draw n n | (real x).rank + d ≤ n ∧
      ∃ (i : Fin n) (e : Fin (n - 1) ↪o Fin n) (T : Finset (Fin n)) (c : Fin n → ℝ),
        (∀ r, e r ≠ i) ∧ T.card ≤ 8 * (d - 1) ∧ c i ≠ 0 ∧ Relation T (real x) c ∧
          ¬ HasListed θ (d - 1) ((real x).submatrix e id)} ⊆ {x | ∃ q ∈ I, x ∈ G q} := by
    rintro x ⟨hx, i, e, T, c, he, hT, hci, hcT, hW⟩
    refine ⟨(i, T), mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hT⟩⟩, ⟨?_, ?_⟩,
      c, hci, hcT⟩
    · have h4 := Matrix.rank_submatrix_le (real x) (skip i) (id : Fin n → Fin n)
      change ((real x).submatrix (skip i) id).rank + (d - 1) ≤ n - 1
      omega
    · rw [skip_unique e he] at hW
      exact hW
  refine (pr_mono hl hcover).trans ((pr_exists hl I G (b := (max 1 p⁻¹) ^ k₀ * (b * p) ^ n)
    fun q hq => ?_).trans ?_)
  · have hT := (mem_filter.mp (mem_product.mp hq).2).2
    refine (short_cell hl q.1 q.2 AW).trans ?_
    have h4 : (q.2.erase q.1).card ≤ k₀ := (card_le_card (erase_subset _ _)).trans hT
    have h5 : atom (ρ n) (δ n) ^ (n - (q.2.erase q.1).card) ≤ p ^ (n - k₀) :=
      (pow_le_pow_left₀ (atom_nonneg hl) h2 _).trans
        (pow_le_pow_of_le_one hp0.le hp1 (by omega))
    have h6 : p ^ (n - k₀) ≤ (max 1 p⁻¹) ^ k₀ * p ^ n := pow_shift hp0 (by omega) (by omega)
    calc _ ≤ ((max 1 p⁻¹) ^ k₀ * p ^ n) * b ^ n :=
          mul_le_mul (h5.trans h6) h1 (pr_nonneg hl _) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · refine le_trans ?_ h3
    have h4 : (I.card : ℝ) ≤ ((n : ℝ) + 1) ^ (k₀ + 1) := by
      have h5 : I.card ≤ n * (n + 1) ^ k₀ := by
        rw [card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (card_small n k₀)
      calc (I.card : ℝ) ≤ ((n * (n + 1) ^ k₀ : ℕ) : ℝ) := by exact_mod_cast h5
        _ ≤ _ := by
          push_cast
          rw [pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((n : ℝ) + 1) ^ (k₀ + 1) * ((max 1 p⁻¹) ^ k₀ * (b * p) ^ n) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring

/-- If the other rows have a listed left witness, its relations and the short relation live on a bounded
head, and they are `d` independent relations there. -/
theorem short_listed_gen (hd : 1 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m}
    {e : Fin k ↪ Fin m} {T : Finset (Fin m)} {c : Fin m → ℝ} (he : ∀ r, e r ≠ i)
    (hT : T.card ≤ 8 * (d - 1)) (hi : c i ≠ 0) (hc : Relation T A c)
    (hW : HasListed θ (d - 1) (A.submatrix e id)) :
    ∃ S : Finset (Fin m), S.card ≤ 16 * (d - 1) ∧ headRank S A + d ≤ S.card := by
  obtain ⟨H', hH', hW'⟩ := hW
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Function.ExtendByZero.linearMap ℝ ℝ e
  have hL (v : Fin k → ℝ) (a : Fin k) : L v (e a) = v a := e.injective.extend_apply v 0 a
  have hL' (v : Fin k → ℝ) (t : Fin m) (ht : t ∉ Set.range e) : L v t = 0 :=
    Function.extend_apply' _ _ _ (by simpa using ht)
  let H₁ : Relations m := H'.map L
  have h1 : finrank ℝ H₁ = d - 1 := (finrank_map e H').trans hH'.1
  have hi₁ : ∀ u ∈ H₁, u i = 0 := by
    rintro _ ⟨v, -, rfl⟩
    exact hL' v i (by rintro ⟨r, hr⟩; exact he r hr)
  let S₁ : Finset (Fin m) := (active H').map e
  have hS₁ : ∀ u ∈ H₁, ∀ t ∉ S₁, u t = 0 := by
    rintro _ ⟨v, hv, rfl⟩ t ht
    by_cases hr : t ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hr
      rw [hL]
      by_contra hn
      exact ht (mem_map_of_mem e (mem_filter.mpr ⟨mem_univ _, v, hv, hn⟩))
    · exact hL' v t hr
  have hw₁ : Witness H₁ A := fun j => (satisfies_map e H' fun r => A r j).mpr (hW' j)
  let H : Relations m := H₁ ⊔ Submodule.span ℝ {c}
  have hcH : c ∈ H := Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)
  have hlt : H₁ < H := lt_of_le_of_ne le_sup_left fun hn => hi (hi₁ c (hn ▸ hcH))
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  have hdec (u : Fin m → ℝ) (hu : u ∈ H) : ∃ u₁ ∈ H₁, ∃ a : ℝ, u = u₁ + a • c := by
    obtain ⟨u₁, hu₁, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨u₁, hu₁, a, rfl⟩
  refine ⟨T ∪ S₁, ?_, ?_⟩
  · refine (card_union_le _ _).trans ?_
    have := active_le hθ hH'
    rw [card_map]
    omega
  · have hOn : On (T ∪ S₁) H := by
      intro u hu t ht
      obtain ⟨u₁, hu₁, a, rfl⟩ := hdec u hu
      rw [mem_union, not_or] at ht
      simp [hS₁ u₁ hu₁ t ht.2, hc.2 t ht.1]
    have hw : Witness H A := by
      intro j u hu
      obtain ⟨u₁, hu₁, a, rfl⟩ := hdec u hu
      have h3 := hw₁ j u₁ hu₁
      have h4 : ∑ t, c t * A t j = 0 := congrFun hc.1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, h3, zero_add,
        mul_assoc, ← mul_sum, h4, mul_zero]
    have := head_le hOn hw
    omega

/-- A union bound with one term for each event. -/
theorem pr_exists_sum {ρ δ : ℝ} (h : IsLaw ρ δ) {ι : Type*} (S : Finset ι) (E : ι → Set (Draw m n)) :
    pr ρ δ {x | ∃ i ∈ S, x ∈ E i} ≤ ∑ i ∈ S, pr ρ δ (E i) := by
  simp only [pr_eq_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have h0 (i : ι) : 0 ≤ if x ∈ E i then wt ρ δ x else 0 := by
    split
    · exact wt_nonneg h x
    · exact le_rfl
  by_cases hx : ∃ i ∈ S, x ∈ E i
  · obtain ⟨i, hi, hxi⟩ := hx
    rw [ite_eq_left (show x ∈ {x | ∃ i ∈ S, x ∈ E i} from ⟨i, hi, hxi⟩)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ => h0 i) hi)
    rw [ite_eq_left hxi]
  · rw [ite_eq_right (show x ∉ {x | ∃ i ∈ S, x ∈ E i} from hx)]
    exact sum_nonneg fun i _ => h0 i

/-- The residual event with a short relation between rows. -/
theorem short_rate (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    Rate (θ * (1/2) ^ d) fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧
      ¬ HasListed θ d (real x) ∧ Short d (real x)} := by
  have h1 := short_unlisted_rate h hd hθ
  have h2 : Rate (θ * (1/2) ^ d) fun n => ∑ S : Finset (Fin n), if S.card ≤ 16 * (d - 1) then
      pr (ρ n) (δ n) {x : Draw n n | headRank S (real x) + d ≤ S.card ∧
        ¬ HasListed θ d (real x)} else 0 := low_head_rate h 0 d (16 * (d - 1)) (by linarith)
  refine (Rate.add (by positivity) h1 h2).mono (Eventually.of_forall fun n => ?_)
  have hl := h.law n
  have hcover : {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ HasListed θ d (real x) ∧
      Short d (real x)} ⊆ {x : Draw n n | (real x).rank + d ≤ n ∧
      ∃ (i : Fin n) (e : Fin (n - 1) ↪o Fin n) (T : Finset (Fin n)) (c : Fin n → ℝ),
        (∀ r, e r ≠ i) ∧ T.card ≤ 8 * (d - 1) ∧ c i ≠ 0 ∧ Relation T (real x) c ∧
          ¬ HasListed θ (d - 1) ((real x).submatrix e id)} ∪
      {x | ∃ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ 16 * (d - 1)),
        x ∈ {x : Draw n n | headRank S (real x) + d ≤ S.card ∧ ¬ HasListed θ d (real x)}} := by
    rintro x ⟨hx1, hx2, T, hT, c, hc0, hcT⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
    by_cases hW : HasListed θ (d - 1) ((real x).submatrix (skip i) id)
    · obtain ⟨S, hS1, hS2⟩ := short_listed_gen (by omega) hθ (e := (skip i).toEmbedding) (skip_ne i)
        hT hi hcT hW
      exact Or.inr ⟨S, mem_filter.mpr ⟨mem_univ _, hS1⟩, hS2, hx2⟩
    · exact Or.inl ⟨hx1, i, skip i, T, c, skip_ne i, hT, hi, hcT, hW⟩
  refine (pr_mono hl hcover).trans ((pr_union hl _ _).trans (add_le_add le_rfl ?_))
  refine (pr_exists_sum hl _ _).trans (le_of_eq ?_)
  rw [sum_filter]

theorem real_transpose (x : Draw m n) : real xᵀ = (real x)ᵀ := rfl

/-- The same for a short relation between columns. -/
theorem short_rate_transpose (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    Rate (θ * (1/2) ^ d) fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧
      ¬ HasListed θ d (real x)ᵀ ∧ Short d (real x)ᵀ} := by
  refine (short_rate h hd hθ).mono (Eventually.of_forall fun n => le_of_eq ?_)
  rw [← pr_transpose (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧
    ¬ HasListed θ d (real x) ∧ Short d (real x)}]
  congr 1
  ext x
  change _ ↔ (real xᵀ).rank + d ≤ n ∧ ¬ HasListed θ d (real xᵀ) ∧ Short d (real xᵀ)
  rw [real_transpose, Matrix.rank_transpose]
  rfl

end FiniteMath.Verification.ExpansionReduceSquare
end
