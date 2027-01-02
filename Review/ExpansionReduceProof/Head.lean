module

public import Review.ExpansionReduceProof.Kernel
public import Review.ExpansionReduceProof.Linear

@[expose] public section

/-! # A bounded set of rows -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix ExpansionTermsReduction
open scoped Classical

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ}

theorem fair_law : IsLaw 0 0 := ⟨le_rfl, zero_le_one, by norm_num⟩

/-- Convergence of the laws on the finite grids of at most `s` letters. -/
theorem grid_limit (h : Regime ρ δ) (s : ℕ) {b c : ℝ} (hbc : b < c) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ range (s + 1), ∀ Y : Finset (Fin k → Fin 3),
      wm 0 0 (fun y : Fin k → Fin 3 => y ∈ Y) ≤ b → wm (ρ n) (δ n) (fun y => y ∈ Y) ≤ c := by
  refine (Finset.eventually_all _).mpr fun k _ => eventually_all.mpr fun Y => ?_
  have h1 : Continuous fun q : ℝ × ℝ => wm q.1 q.2 fun y : Fin k → Fin 3 => y ∈ Y := by
    unfold wm
    refine continuous_finsetSum _ fun y _ => ?_
    by_cases hy : y ∈ Y
    · simp only [hy, ite_true]
      refine continuous_finsetProd _ fun i _ => ?_
      generalize y i = a
      fin_cases a
      · exact continuous_fst
      · change Continuous fun q : ℝ × ℝ => (1 - q.1) * (1/2 + q.2)
        fun_prop
      · change Continuous fun q : ℝ × ℝ => (1 - q.1) * (1/2 - q.2)
        fun_prop
    · simp only [hy, ite_false]
      exact continuous_const
  have h2 : Tendsto (fun n => (ρ n, δ n)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    h.zero.prodMk_nhds (delta_zero h)
  by_cases hb : wm 0 0 (fun y : Fin k → Fin 3 => y ∈ Y) ≤ b
  · have h3 := (h1.tendsto ((0 : ℝ), (0 : ℝ))).comp h2
    filter_upwards [h3.eventually (gt_mem_nhds (hb.trans_lt hbc))] with n hn _
    exact hn.le
  · exact Eventually.of_forall fun n hn => absurd hn hb

/-- For one head. The letters seen in the columns of the head form one of finitely many sets `Y`. -/
theorem low_cell {ρ δ θ b : ℝ} (h : IsLaw ρ δ) (hb0 : 0 ≤ b) (S : Finset (Fin m))
    (hb : ∀ Y : Finset (Fin S.card → Fin 3),
      wm 0 0 (fun y : Fin S.card → Fin 3 => y ∈ Y) ≤ θ * (1/2) ^ d → wm ρ δ (fun y => y ∈ Y) ≤ b) :
    pr ρ δ {x : Draw m n | headRank S (real x) + d ≤ S.card ∧ ¬ HasListed θ d (real x)} ≤
      2 ^ 3 ^ S.card * b ^ n := by
  let e : Fin S.card ↪ Fin m := (S.orderEmbOfFin rfl).toEmbedding
  have he (i : Fin m) : i ∈ S ↔ ∃ a, e a = i := by
    rw [← mem_coe, ← S.range_orderEmbOfFin rfl]
    rfl
  let T : Finset (Finset (Fin S.card → Fin 3)) :=
    univ.filter fun Y => wm 0 0 (fun y : Fin S.card → Fin 3 => y ∈ Y) ≤ θ * (1/2) ^ d
  have hcover : {x : Draw m n | headRank S (real x) + d ≤ S.card ∧ ¬ HasListed θ d (real x)} ⊆
      {x | ∃ Y ∈ T, x ∈ {x : Draw m n | ∀ j ∈ univ, (fun a => x (e a) j) ∈ Y}} := by
    rintro x ⟨h1, h2⟩
    obtain ⟨H, hd, hS, hH⟩ := exists_witness h1
    let Y : Finset (Fin S.card → Fin 3) := univ.image fun j a => x (e a) j
    refine ⟨Y, mem_filter.mpr ⟨mem_univ _, ?_⟩, fun j _ => mem_image_of_mem _ (mem_univ j)⟩
    have h3 : mass 0 0 H ≤ θ * (1/2) ^ d := by
      by_contra hn
      exact h2 ⟨H, ⟨hd, not_le.mp hn⟩, hH⟩
    refine le_trans ?_ h3
    rw [← wm_restrict 0 0 e fun y => y ∈ Y]
    refine wm_mono fair_law fun y hy u hu => ?_
    obtain ⟨j, -, hj⟩ := mem_image.mp hy
    refine Eq.trans ?_ (hH j u hu)
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · obtain ⟨a, rfl⟩ := (he i).mp hi
      exact congrArg (fun b => u (e a) * letter b) (congrFun hj a).symm
    · rw [hS u hu i hi, zero_mul, zero_mul]
  refine (pr_mono h hcover).trans ((pr_exists h T _ (b := b ^ n) fun Y hY => ?_).trans ?_)
  · rw [pr_all_cols ρ δ univ fun _ y => (fun a => y (e a)) ∈ Y, prod_const, card_univ, Fintype.card_fin,
      wm_restrict ρ δ e fun y => y ∈ Y]
    exact pow_le_pow_left₀ (wm_nonneg h _) (hb Y (mem_filter.mp hY).2) n
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : T.card ≤ 2 ^ 3 ^ S.card := by
      refine (card_filter_le _ _).trans ?_
      simp
    exact_mod_cast h1

/-- The same bound for all heads of at most `s` rows. -/
theorem low_uniform (h : Regime ρ δ) (j d s : ℕ) {θ b : ℝ} (hb : θ * (1/2) ^ d < b) (hb0 : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Fin (n - j)), S.card ≤ s →
      pr (ρ n) (δ n) {x : Draw (n - j) n | headRank S (real x) + d ≤ S.card ∧
        ¬ HasListed θ d (real x)} ≤ 2 ^ 3 ^ s * b ^ n := by
  filter_upwards [grid_limit h s hb] with n hn S hS
  refine (low_cell (h.law n) hb0 S fun Y hY => hn S.card (mem_range.mpr (by omega)) Y hY).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hS)

theorem card_small' (n j s : ℕ) :
    ((univ.filter fun S : Finset (Fin (n - j)) => S.card ≤ s).card : ℝ) ≤ ((n : ℝ) + 1) ^ s := by
  have h1 : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
  calc ((univ.filter fun S : Finset (Fin (n - j)) => S.card ≤ s).card : ℝ)
      ≤ (((n - j + 1) ^ s : ℕ) : ℝ) := by exact_mod_cast card_small (n - j) s
    _ ≤ _ := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) s

/-- A head with at least `d` relations but without a listed left witness, summed over the heads. -/
theorem low_head_rate (h : Regime ρ δ) (j d s : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    Rate (θ * (1/2) ^ d) fun n => ∑ S : Finset (Fin (n - j)), if S.card ≤ s then
      pr (ρ n) (δ n) {x : Draw (n - j) n | headRank S (real x) + d ≤ S.card ∧
        ¬ HasListed θ d (real x)} else 0 := by
  intro c hc
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  have hb0 : 0 ≤ b := le_trans (by positivity) hb1.le
  filter_upwards [low_uniform h j d s hb1 hb0, poly_absorb hb0 hb2 (2 ^ 3 ^ s) s] with n h1 h2
  refine le_trans ?_ h2
  rw [← sum_filter]
  refine (sum_le_sum fun S hS => h1 S (mem_filter.mp hS).2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc _ ≤ ((n : ℝ) + 1) ^ s * (2 ^ 3 ^ s * b ^ n) :=
        mul_le_mul_of_nonneg_right (card_small' n j s) (by positivity)
    _ = _ := by ring

/-- Independent vectors in the row space bound the rank from below. -/
theorem card_le_rank {ι : Type} [Fintype ι] (A : Matrix (Fin m) (Fin n) ℝ) (v : ι → Fin n → ℝ)
    (hv : LinearIndependent ℝ v) (hmem : ∀ a, v a ∈ Submodule.span ℝ (Set.range A.row)) :
    Fintype.card ι ≤ A.rank := by
  rw [← Matrix.finrank_span_range_row, ← finrank_span_eq_card hv]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hmem a))

/-- A head with fewer than `d` relations. The rows outside the head are fresh, and with independent
vectors of the head they are dependent on the rank event. Lemma 5 bounds this for every head. -/
theorem high_head_rate (h : Regime ρ δ) (j s : ℕ) {c : ℝ} (hc : 1/2 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Fin (n - j)), S.card ≤ s →
      ∀ E : Set (Draw (n - j) n), Visible S E →
        pr (ρ n) (δ n) {x | x ∈ E ∧ (real x).rank + d ≤ n - j ∧ S.card < headRank S (real x) + d} ≤
          c ^ n * pr (ρ n) (δ n) E := by
  filter_upwards [prescribed_seq h hc (j + s)] with n hn S hS E hE
  have hl := h.law n
  have hc0 : 0 ≤ c ^ n := pow_nonneg (by linarith) n
  let B : Fin (n - j) → Fin n → Prop := fun i _ => i ∉ S
  have hold (x y : Draw (n - j) n) (i : Fin (n - j)) (hi : i ∈ S) : graft B x y i = x i :=
    funext fun k => graft_old (not_not.mpr hi) x y
  have hnew (x y : Draw (n - j) n) (i : Fin (n - j)) (hi : i ∉ S) : graft B x y i = y i :=
    funext fun k => graft_new (show B i k from hi) x y
  have hhead (x y : Draw (n - j) n) : headRank S (real (graft B x y)) = headRank S (real x) := by
    unfold headRank
    congr 1
    ext i k
    exact congrArg letter (congrFun (hold x y i i.2) k)
  refine pr_fresh hl B (fun x hx => hx.1) (fun x y hxy => (hE _ _ fun i hi => hold x y i hi).mp hxy)
    fun x _ => ?_
  by_cases hx : S.card < headRank S (real x) + d
  swap
  · have : {y : Draw (n - j) n | graft B x y ∈ {x | x ∈ E ∧ (real x).rank + d ≤ n - j ∧
        S.card < headRank S (real x) + d}} = (∅ : Set (Draw (n - j) n)) :=
      Set.eq_empty_of_forall_notMem fun y hy => hx (by simpa only [hhead] using hy.2.2)
    rw [this]
    simpa [pr] using hc0
  -- independent vectors in the row space of the head
  let A₀ := (real x).submatrix (fun i : S => (i : Fin (n - j))) id
  have hrk : headRank S (real x) ≤ S.card := by
    have := Matrix.rank_le_card_height A₀
    rwa [Fintype.card_coe] at this
  let r := S.card + 1 - d
  have hr : r ≤ finrank ℝ (Submodule.span ℝ (Set.range A₀.row)) := by
    rw [Matrix.finrank_span_range_row]
    change r ≤ headRank S (real x)
    omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hr
  let g : Fin r → Fin n → ℝ := fun a => (f a : Fin n → ℝ)
  have hg : LinearIndependent ℝ g := hf.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  -- the rows outside the head
  have hcard : Sᶜ.card = n - j - S.card := by rw [card_compl, Fintype.card_fin]
  let e : Fin (n - j - S.card) ↪ Fin (n - j) := (Sᶜ.orderEmbOfFin hcard).toEmbedding
  have he (a : Fin (n - j - S.card)) : e a ∉ S := mem_compl.mp (Sᶜ.orderEmbOfFin_mem hcard a)
  have hSle : S.card ≤ n - j := by
    have := card_le_univ S
    rwa [Fintype.card_fin] at this
  have hsub : {y : Draw (n - j) n | graft B x y ∈ {x | x ∈ E ∧ (real x).rank + d ≤ n - j ∧
      S.card < headRank S (real x) + d}} ⊆ {y | (fun a => y (e a)) ∈
        {w : Draw (n - j - S.card) n | ¬ LinearIndependent ℝ (Sum.elim (real w).row g)}} := by
    rintro y ⟨-, hy, -⟩ hli
    have h1 := card_le_rank (real (graft B x y)) _ hli fun a => by
      rcases a with a | a
      · refine Submodule.subset_span ⟨e a, ?_⟩
        funext k
        exact congrArg letter (congrFun (hnew x y (e a) (he a)) k)
      · have h2 : Submodule.span ℝ (Set.range A₀.row) ≤
            Submodule.span ℝ (Set.range (real (graft B x y)).row) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨i, rfl⟩
          refine ⟨i, ?_⟩
          funext k
          exact congrArg letter (congrFun (hold x y i i.2) k)
        exact h2 (f a).2
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  refine (pr_mono hl hsub).trans ?_
  rw [pr_rows (ρ n) (δ n) e]
  exact hn _ _ (by omega) (by omega) g hg

end FiniteMath.Verification.ExpansionReduceSteps
end
