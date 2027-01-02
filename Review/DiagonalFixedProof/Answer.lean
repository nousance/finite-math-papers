module

public import Review.DiagonalFixedProof.Sides

@[expose] public section

/-! # Theorem 1.3 of the diagonal companion, from the estimate for prescribed rows -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFixed
open Finset
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open DiagonalLog
open MarginLowRank.Answer (deficiency)
open MarginMatch (av Minor Either)
open MarginGain.Answer (Sparse)
open MarginPairs (ind DenseEnumeration)
open scoped Classical

/-- Invariance under column permutations. -/
def Inv {m n : ℕ} (F : (Fin m → Fin n → Bool) → Prop) : Prop :=
  ∀ (τ : Equiv.Perm (Fin n)) (H : Fin m → Fin n → Bool), F H → F fun i j => H i (τ j)

/-- The ratio M(F). -/
def ratio {m n : ℕ} (d e : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F

theorem good_ratio {m n d e k : ℕ} {ε p : ℝ} {F : (Fin m → Fin n → Bool) → Prop} (hn : 1 ≤ n) (hd : 1 ≤ d) (g : Good ε m n d e k p F)
    (hF : Inv F) (hp : density n d = p) (π : Fin m ↪ Fin n) :
    |ratio d e π F - (1 + k * ((1 - density n d) / density n d) ^ 2 / (2 * n ^ 2))| ≤ ε / n ^ 2 := by
  obtain ⟨g1, g2⟩ := g
  have f0 : (0 : ℝ) < #(fam m n d e F) := (fam_pos (L := -Real.log (pr m n d e F)) (by rw [neg_neg, Real.exp_log g1])).1
  have md : mean m n d e F (fun X => dev e X d) = mean m n d e F (R d) / mu m n d e - 1 := by
    have := mean_lin f0 (R d) (fun _ => 0) (1 / mu m n d e) 0 (-1)
    simp only [mul_zero, add_zero] at this
    rw [zero_mul, add_zero] at this
    calc _ = mean m n d e F (fun H => 1 / mu m n d e * R d H + -1) := by
          congr 1; funext H; rw [dev]; ring
      _ = _ := by rw [this]; ring
  have pm : ratio d e π F = mean m n d e F (R d) / mu m n d e := permute hn hd π F hF
  rw [av_mean f0 (fun X => dev e X d), md] at g2
  rw [pm, hp]
  have e1 : pr m n d e F * (mean m n d e F (R d) / mu m n d e - 1) - kap k p / n ^ 2 * pr m n d e F =
      pr m n d e F * (mean m n d e F (R d) / mu m n d e - (1 + k * ((1 - p) / p) ^ 2 / (2 * n ^ 2))) := by
    have : k * ((1 - p) / p) ^ 2 / (2 * (n : ℝ) ^ 2) = kap k p / n ^ 2 := by unfold kap; field_simp
    rw [this]; ring
  rw [e1, abs_mul, abs_of_pos g1, mul_comm (ε / _)] at g2
  exact le_of_mul_le_mul_left g2 g1

theorem deficiency_perm {m n : ℕ} (H : Fin m → Fin n → Bool) (τ : Equiv.Perm (Fin n)) : deficiency (fun i j => H i (τ j)) = deficiency H := by
  unfold deficiency
  exact congrArg (m - ·) (Matrix.rank_submatrix (Matrix.of fun i j => if H i j then (1 : ℝ) else 0) (Equiv.refl _) τ)

theorem minor_inv {n : ℕ} (p : ℝ) : Inv (Minor (n := n) p) := by
  rintro τ H ⟨r, c, h⟩
  refine ⟨r, c.trans τ.symm.toEmbedding, ?_⟩
  have : (Matrix.of fun i j => (if (fun i j => H i (τ j)) (r i) ((c.trans τ.symm.toEmbedding) j) then (1 : ℝ) else 0) - p) =
      Matrix.of fun i j => (if H (r i) (c j) then (1 : ℝ) else 0) - p := by
    ext i j; simp
  rw [this]; exact h

theorem sparse_inv {n : ℕ} (τ' p : ℝ) : Inv (Sparse (n := n) τ' p) := by
  rintro τ H ⟨w, w0, w1, w2, h | h⟩
  · refine ⟨w ∘ τ, ?_, fun i => w1 _, ?_, Or.inl ?_⟩
    · intro e; apply w0; funext i
      have := congrFun e (τ.symm i); simpa using this
    · refine le_trans (le_of_eq ?_) w2
      congr 1
      refine card_equiv τ fun i => ?_
      simp
    · have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℝ ℝ τ) h
      rw [Submodule.map_span, ← Set.range_comp] at this
      exact this
  · refine ⟨w, w0, w1, w2, Or.inr ?_⟩
    have : (Set.range fun j i => (if (fun i j => H i (τ j)) i j then (1 : ℝ) else 0) - p) =
        Set.range fun j i => (if H i j then (1 : ℝ) else 0) - p := by
      ext v; constructor
      · rintro ⟨j, rfl⟩; exact ⟨τ j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨τ.symm j, by simp⟩
    rw [this]; exact h

theorem rank_inv {m n k : ℕ} {E F : (Fin m → Fin n → Bool) → Prop} (hE : Inv E) (h : RankEvent k E F) : Inv F := by
  rcases h with rfl | rfl
  · intro τ H hH; exact ⟨by rw [deficiency_perm]; exact hH.1, hE τ H hH.2⟩
  · intro τ H hH; exact ⟨by rw [deficiency_perm]; exact hH.1, hE τ H hH.2⟩

theorem sums {m n d e : ℕ} (hn : 1 ≤ n) (hc : m * d = n * e) :
    (d : ℝ) = density n d * n ∧ (e : ℝ) = density n d * m := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by rw [density]; field_simp, ?_⟩
  have : (m : ℝ) * d = n * e := by exact_mod_cast hc
  rw [density]; field_simp; linarith

/-- The conclusion of Theorem 1.3 for one event. -/
def Correct (ε : ℝ) (m n d e k : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : Prop :=
  0 < pr m n d e F ∧ |ratio d e π F - (1 + k * ((1 - density n d) / density n d) ^ 2 / (2 * n ^ 2))| ≤ ε / n ^ 2

theorem rectangle_ratio (hw : HansonWrightStatement) (cgm : DenseEnumeration) (gr : GivenRows) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η)
    (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m < n → ∀ d e : ℕ, m * d = n * e → η ≤ density n d → density n d ≤ 1 - η →
      ∀ (π : Fin m ↪ Fin n) F, RankEvent k (fun _ => True) F → Correct ε m n d e k π F := by
  obtain ⟨n₀, h⟩ := rectangle hw cgm gr hl hη hε hk
  refine ⟨max n₀ 1, fun m n hn hm hmn d e hc h1 h2 π F hF => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨s1, s2⟩ := sums hn1 hc
  have g := h m n ((le_max_left _ _).trans hn) hm hmn _ h1 h2 d e s1 s2 F hF
  exact ⟨g.1, good_ratio hn1 (pos_d hη h1) g (rank_inv (fun _ _ _ => trivial) hF) rfl π⟩

theorem square_ratio (hw : HansonWrightStatement) (cgm : DenseEnumeration) (gr : GivenRows) {η τ ε : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hτ1 : τ < η * (1 - η)) (hτ2 : Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η) (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (E : ∀ n : ℕ, ℝ → (Fin n → Fin n → Bool) → Prop) (hI : ∀ n p, Inv (E n p)) (n₀₀ : ℕ)
    (hE : ∀ n : ℕ, n₀₀ ≤ n → ∀ (p : ℝ) (a : ℕ), (a : ℝ) = p * n → ∀ X : Fin n → Fin n → Bool, Regular a a X →
      deficiency X = k → (Either p k X → E n p X) ∧ (k = 1 → E n p X → Sparse τ p X)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ, η ≤ density n d → density n d ≤ 1 - η →
      ∀ (π : Fin n ↪ Fin n) F, RankEvent k (E n (density n d)) F → Correct ε n n d d k π F := by
  obtain ⟨n₀, h⟩ := square hw cgm gr hη hτ hτ1 hτ2 hε hk E n₀₀ hE
  refine ⟨max n₀ 1, fun n hn d h1 h2 π F hF => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨s1, s2⟩ := sums (m := n) (d := d) (e := d) hn1 (by ring)
  have g := h n ((le_max_left _ _).trans hn) _ h1 h2 d s1 F hF
  exact ⟨g.1, good_ratio hn1 (pos_d hη h1) g (rank_inv (hI _ _) hF) rfl π⟩

theorem many_ratio (hw : HansonWrightStatement) (cgm : DenseEnumeration) (gr : GivenRows) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ, η ≤ density n d → density n d ≤ 1 - η →
      ∀ (π : Fin n ↪ Fin n) F, RankEvent k (fun _ => True) F → Correct ε n n d d k π F := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨τ, t0, t1, t2⟩ := MarginGain.Answer.small_tau hη hη1
  exact square_ratio hw cgm gr hη t0 t1 t2 hε (by omega) (fun _ _ _ => True) (fun _ _ _ _ _ => trivial) 0
    fun n _ p a _ X _ _ => ⟨fun _ => trivial, fun h => by omega⟩

theorem minor_ratio (hw : HansonWrightStatement) (cgm : DenseEnumeration) (gr : GivenRows) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ, η ≤ density n d → density n d ≤ 1 - η →
      ∀ (π : Fin n ↪ Fin n) F, RankEvent 1 (Minor (density n d)) F → Correct ε n n d d 1 π F := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨τ, t0, t1, t2⟩ := MarginGain.Answer.small_tau hη hη1
  obtain ⟨n₁, h1⟩ := MarginMatch.large t0 2
  refine square_ratio hw cgm gr hη t0 t1 t2 hε le_rfl (fun _ p X => Minor p X) (fun n p => minor_inv p) (max n₁ 4) ?_
  intro n hn p a ha X hX d
  constructor
  · rintro (h | h)
    · obtain ⟨i, i', ne, l⟩ := MarginMatch.link_of_matching h
      exact MarginMatch.link_minor (by omega) ne l
    · obtain ⟨i, i', ne, l⟩ := MarginMatch.link_of_matching h
      exact MarginMatch.minor_tr (MarginMatch.link_minor (by omega) ne l)
  · intro _ h
    exact MarginMatch.minor_sparse (by omega) (h1 n (by omega)) ha hX d.le h

theorem sparse_ratio (hw : HansonWrightStatement) (cgm : DenseEnumeration) (gr : GivenRows) {η τ ε : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hτ1 : τ < η * (1 - η)) (hτ2 : Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ, η ≤ density n d → density n d ≤ 1 - η →
      ∀ (π : Fin n ↪ Fin n) F, RankEvent 1 (Sparse τ (density n d)) F → Correct ε n n d d 1 π F := by
  obtain ⟨n₁, h1⟩ := MarginMatch.large hτ 2
  refine square_ratio hw cgm gr hη hτ hτ1 hτ2 hε le_rfl (fun _ p X => Sparse τ p X) (fun n p => sparse_inv τ p) (max n₁ 4) ?_
  intro n hn p a ha X hX d
  have dt : deficiency (MarginMatch.tr X) = deficiency X := MarginMatch.tr_deficiency X
  constructor
  · rintro (h | h)
    · obtain ⟨i, i', ne, l⟩ := MarginMatch.link_of_matching h
      exact MarginMatch.link_sparse (by omega) (h1 n (by omega)) ha hX d.le ne l
    · obtain ⟨i, i', ne, l⟩ := MarginMatch.link_of_matching h
      exact MarginMatch.sparse_tr (MarginMatch.link_sparse (by omega) (h1 n (by omega)) ha (MarginMatch.tr_reg hX) (by rw [← d, ← dt]) ne l)
  · exact fun _ h => h

end DiagonalFixed
