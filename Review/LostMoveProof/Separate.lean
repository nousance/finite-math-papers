module

public import Review.LostMoveProof.Batches
public import Review.LostStableProof.PartOne

@[expose] public section

/-!
# Mass across a separation on the scale of the group size
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostMove
open LostSample LostTypes LostRisk LostStable

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

theorem response_continuous (K : ℕ) (F : ℕ → ℝ) : Continuous (response K F) := by
  unfold response draws
  refine continuous_finsetSum _ fun z _ => (continuous_finsetProd _ fun i _ => ?_).mul continuous_const
  unfold coin
  cases z i
  · exact ((continuous_const (y := (1:ℝ))).sub continuous_id').congr fun x => by simp
  · exact continuous_id'.congr fun x => by simp

theorem response_one (K : ℕ) (x : ℝ) : response K (fun _ => 1) x = 1 := by
  have : ∑ b, coin x b = 1 := by simp [coin]
  simp only [response, mul_one]
  exact draws_total this K

theorem response_mem (K : ℕ) {F : ℕ → ℝ} (box : ∀ B, 0 ≤ F B ∧ F B ≤ 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) : response K F x ∈ Set.Icc (0:ℝ) 1 := by
  have c0 : ∀ b, 0 ≤ coin x b := fun b => by
    cases b <;> simp [coin, hx.1, hx.2]
  have c1 : ∑ b, coin x b = 1 := by simp [coin]
  refine ⟨Finset.sum_nonneg fun z _ => mul_nonneg (draws_nonneg c0 z) (box _).1, ?_⟩
  rw [← draws_total c1 K]
  exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (draws_nonneg c0 z) (box _).2

theorem response_le (K : ℕ) {F : ℕ → ℝ} {M : ℝ} (hF : ∀ B, F B ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) : response K F x ≤ M := by
  have c0 : ∀ b, 0 ≤ coin x b := fun b => by
    cases b <;> simp [coin, hx.1, hx.2]
  have c1 : ∑ b, coin x b = 1 := by simp [coin]
  calc _ ≤ ∑ z : Fin K → Bool, draws (coin x) z * M :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hF _) (draws_nonneg c0 z)
    _ = M := by rw [← Finset.sum_mul, draws_total c1 K, one_mul]

theorem response_div (K : ℕ) (F : ℕ → ℝ) (m x : ℝ) :
    response K (fun B => F B / m) x = response K F x / m := by
  simp only [response, ← mul_div_assoc, Finset.sum_div]

/-- An invariant polynomial in transformed slot probabilities. -/
def twist (f : ℝ → ℝ) (hf : Continuous f) (P : MvPolynomial ι ℝ)
    (inv : ∀ σ ∈ G, MvPolynomial.rename σ P = P) : C(Types G, ℝ) :=
  onTypes G (fun p => MvPolynomial.eval (fun i => f (p i)) P)
    ((eval_continuous P).comp (by fun_prop)) fun σ hσ p => by
      conv_rhs => rw [← inv σ hσ, MvPolynomial.eval_rename]
      rfl

theorem twist_apply {f : ℝ → ℝ} (hf : Continuous f) {P : MvPolynomial ι ℝ}
    (inv : ∀ σ ∈ G, MvPolynomial.rename σ P = P) (p : Simplex ι) :
    twist f hf P inv (typeOf G p) = MvPolynomial.eval (fun i => f (p.1 i)) P := rfl

/-- Averages of products of responses are means over single results. -/
theorem average_responses {n L : ℕ} (hL : 0 < L) (hn : L ≤ n) (y : Fin L → ι) (H : Fin L → ℕ → ℝ)
    (p : Simplex ι) : (∑ σ : G, ∏ i, response (n/L) (H i) (p.1 (σ.1 (y i)))) / Fintype.card G =
      ∑ x : Fin n → ι, averageT G x (typeOf G p) / Fintype.card G * ∏ i, H i (table L x i (y i)) := by
  have e (σ : G) := batches hL hn (q := fun i => p.1 (σ.1 i))
    (by rw [Equiv.sum_comp σ.1 p.1]; exact p.2.2) y H
  simp only [← e]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul]
  simp only [averageT, onTypes_apply, LostTypes.average]
  ring

theorem twist_close (P : MvPolynomial ι ℝ) (inv : ∀ σ ∈ G, MvPolynomial.rename σ P = P) {n L : ℕ}
    (hL : 0 < L) (hn : L ≤ n) (deg : P.totalDegree ≤ L) {F : ℕ → ℝ} (mono : Monotone F)
    (box : ∀ B, 0 ≤ F B ∧ F B ≤ 1) (μ ν : Measure (Types G)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    |difference μ ν (twist (response (n/L) F) (response_continuous _ _) P inv)| ≤
      (∑ m ∈ P.support, |P.coeff m|) * (2^L * discrepancy G n (law μ n) (law ν n)) := by
  have cg : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let f := response (n/L) F
  rcases isEmpty_or_nonempty ι with em | ⟨⟨i₀⟩⟩
  · exfalso
    have : IsEmpty (Types G) := ⟨fun t => by
      obtain ⟨p, _⟩ := typeOf_surjective G t
      have := p.2.2
      simp at this⟩
    have h := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.mpr this, measure_empty] at h
    exact zero_ne_one h
  let deg' (m : ι →₀ ℕ) : ℕ := ∑ i, m i
  let y (m : ι →₀ ℕ) (i : Fin L) : ι := if h : i.val < deg' m then
    Classical.choose (monomial_trials (m : ι → ℕ)) ⟨i, h⟩ else i₀
  let H (m : ι →₀ ℕ) (i : Fin L) : ℕ → ℝ := if i.val < deg' m then F else fun _ => 1
  have Hm (m i) : Monotone (H m i) := by
    dsimp only [H]; split_ifs
    · exact mono
    · exact monotone_const
  have Hb (m i B) : 0 ≤ H m i B ∧ H m i B ≤ 1 := by
    dsimp only [H]; split_ifs
    · exact box B
    · exact ⟨zero_le_one, le_rfl⟩
  have mon (m) (hm : m ∈ P.support) (q : ι → ℝ) :
      ∏ i, response (n/L) (H m i) (q (y m i)) = ∏ i, f (q i) ^ m i := by
    have dm : deg' m ≤ L := by
      have := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
      exact this.trans deg
    rw [← Classical.choose_spec (monomial_trials (m : ι → ℕ)) fun i => f (q i)]
    let g (k : ℕ) : ℝ := if h : k < deg' m then
      f (q (Classical.choose (monomial_trials (m : ι → ℕ)) ⟨k, h⟩)) else 1
    have e1 : ∏ i, response (n/L) (H m i) (q (y m i)) = ∏ i : Fin L, g i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : i.val < deg' m
      · simp [H, y, g, h, f]
      · simp [H, y, g, h, response_one]
    have e2 : ∏ j : Fin (deg' m), f (q (Classical.choose (monomial_trials (m : ι → ℕ)) j)) =
        ∏ j : Fin (deg' m), g j := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [g, j.2]
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [Fin.prod_univ_eq_prod_range g L, Fin.prod_univ_eq_prod_range g (deg' m)]
    symm
    refine Finset.prod_subset (Finset.range_mono dm) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    simp [g, hk]
  have val (t : Types G) : twist (response (n/L) F) (response_continuous _ _) P inv t =
      ∑ m ∈ P.support, P.coeff m * ∑ x : Fin n → ι, averageT G x t / Fintype.card G *
        ∏ i, H m i (table L x i (y m i)) := by
    obtain ⟨p, rfl⟩ := typeOf_surjective G t
    have h1 (σ : G) : MvPolynomial.eval (fun i => f (p.1 (σ.1 i))) P =
        MvPolynomial.eval (fun i => f (p.1 i)) P := by
      conv_rhs => rw [← inv σ.1 σ.2, MvPolynomial.eval_rename]
      rfl
    have h2 : MvPolynomial.eval (fun i => f (p.1 i)) P =
        (∑ σ : G, MvPolynomial.eval (fun i => f (p.1 (σ.1 i))) P) / Fintype.card G := by
      simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ cg]
    rw [twist_apply]
    refine h2.trans ?_
    simp only [MvPolynomial.eval_eq']
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← average_responses hL hn, ← Finset.mul_sum, mul_div_assoc]
    congr 2
    exact Finset.sum_congr rfl fun σ _ => (mon m hm fun i => p.1 (σ.1 i)).symm
  have int (μ : Measure (Types G)) [IsProbabilityMeasure μ] :
      ∫ t, twist (response (n/L) F) (response_continuous _ _) P inv t ∂μ =
      ∑ m ∈ P.support, P.coeff m * ∑ x : Fin n → ι, blurred μ x *
        ∏ i, H m i (table L x i (y m i)) := by
    simp only [val]
    have i1 (x : Fin n → ι) := LostPrinciple.integrable (averageT G x) μ
    rw [integral_finsetSum _ fun m _ => (integrable_finsetSum _ fun x _ =>
      ((i1 x).div_const _).mul_const _).const_mul _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun x _ => ((i1 x).div_const _).mul_const _]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_mul_const, integral_div, blurred]
  change |∫ t, twist (response (n/L) F) (response_continuous _ _) P inv t ∂μ -
    ∫ t, twist (response (n/L) F) (response_continuous _ _) P inv t ∂ν| ≤ _
  rw [int, int, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (products_close μ ν hL hn (y m) (H m) (Hm m) (Hb m)) (abs_nonneg _)

variable {κ : Type*} {c : ι → κ}

/-- Vectors with close invariants are close after a renaming. -/
theorem renaming_close (hb : 0 < LostLabels.largest c) {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ i j, 1 ≤ j → j ≤ (LostLabels.block c i).card →
      |esymm (LostLabels.block c i) j p - esymm (LostLabels.block c i) j q| ≤ η) :
    ∃ σ ∈ LostLabels.renamings c, ∀ i, |p i - q (σ i)| ≤
      4 * LostLabels.largest c * η^(1/(LostLabels.largest c:ℝ)) := by
  have key (k : κ) : ∃ τ : Equiv.Perm {x // c x = k}, ∀ x : {x // c x = k}, |p x.1 - q (τ x).1| ≤
      4 * LostLabels.largest c * η^(1/(LostLabels.largest c:ℝ)) := by
    let B : Finset ι := univ.filter fun x => c x = k
    have hB : B = ∅ ∨ ∃ i, B = LostLabels.block c i := by
      rcases B.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · exact .inl h
      · refine .inr ⟨i, ?_⟩
        rw [LostLabels.block, (Finset.mem_filter.mp hi).2]
    obtain ⟨σ, hσ⟩ := block_close B hb (by
        rcases hB with h | ⟨i, h⟩
        · simp [h]
        · rw [h]; exact LostLabels.block_le c i)
      (fun i _ => hp i) (fun i _ => hq i) hη fun j h1 h2 => by
        rcases hB with h' | ⟨i, h'⟩
        · rw [h', Finset.card_empty] at h2
          omega
        · rw [h'] at h2 ⊢
          exact h i j h1 h2
    let e : B ≃ {x // c x = k} := Equiv.subtypeEquivRight fun x => by simp [B]
    exact ⟨(e.symm.trans σ).trans e, fun x => hσ (e.symm x)⟩
  choose τ hτ using key
  let σ : Equiv.Perm ι := ((Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaCongrRight τ)).trans
    (Equiv.sigmaFiberEquiv c)
  have hσ (x : ι) : σ x = (τ (c x) ⟨x, rfl⟩).1 := rfl
  refine ⟨σ, fun x => by rw [hσ]; exact (τ (c x) ⟨x, rfl⟩).2, fun x => ?_⟩
  rw [hσ]
  exact hτ (c x) ⟨x, rfl⟩

/-- The invariant coordinates of the transformed vector. -/
def twisted (c : ι → κ) (f : ℝ → ℝ) (hf : Continuous f) (x : ι × Fin (LostLabels.largest c)) :
    C(Types (LostLabels.renamings c), ℝ) :=
  twist f hf (blockPoly c x.1 (x.2+1)) (blockPoly_inv _ _)

/-- Constant for products of at most k transformed coordinates. -/
theorem twisted_words (c : ι → κ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n L : ℕ), 0 < L → L ≤ n →
    LostLabels.largest c * k ≤ L → ∀ F : ℕ → ℝ, Monotone F → (∀ B, 0 ≤ F B ∧ F B ≤ 1) →
    ∀ (μ ν : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure μ)
      (_ : IsProbabilityMeasure ν), ∀ w : List (ι × Fin (LostLabels.largest c)), w.length ≤ k →
        |difference μ ν (w.map (twisted c (response (n/L) F) (response_continuous _ _))).prod| ≤
          C * (2^L * discrepancy _ n (law μ n) (law ν n)) := by
  let P (w : List (ι × Fin (LostLabels.largest c))) : MvPolynomial ι ℝ :=
    (w.map fun x => blockPoly c x.1 (x.2+1)).prod
  have inv (w) : ∀ σ ∈ LostLabels.renamings c, MvPolynomial.rename σ (P w) = P w := by
    intro σ hσ
    induction w with
    | nil => simp [P]
    | cons a w ih =>
      simp only [P, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      rw [ih, blockPoly_inv _ _ σ hσ]
  have dg (w) : (P w).totalDegree ≤ LostLabels.largest c * w.length := by
    induction w with
    | nil => simp [P]
    | cons a w ih =>
      simp only [P, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have := (blockPoly_degree (c := c) a.1 (a.2+1)).trans a.2.2
      rw [mul_add, mul_one]
      omega
  have eq (f : ℝ → ℝ) (hf : Continuous f) (w) :
      (w.map (twisted c f hf)).prod = twist f hf (P w) (inv w) := by
    ext t
    obtain ⟨p, rfl⟩ := typeOf_surjective _ t
    rw [twist_apply]
    induction w with
    | nil => simp [P]
    | cons a w ih =>
      simp only [P, List.map_cons, List.prod_cons, map_mul, mul_apply] at ih ⊢
      rw [ih]
      rfl
  have fin : {w : List (ι × Fin (LostLabels.largest c)) | w.length ≤ k}.Finite :=
    List.finite_length_le _ k
  let S (w) : ℝ := ∑ m ∈ (P w).support, |(P w).coeff m|
  have S0 (w) : 0 ≤ S w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ w ∈ fin.toFinset, S w, Finset.sum_nonneg fun w _ => S0 w,
    fun n L hL hn hk F mono box μ ν pμ pν w hw => ?_⟩
  rw [eq]
  refine (twist_close (P w) (inv w) hL hn ((dg w).trans ((Nat.mul_le_mul_left _ hw).trans hk))
    mono box μ ν).trans (mul_le_mul_of_nonneg_right ?_
      ((abs_nonneg _).trans (discrepancy_ge hL hn _ _ fun _ _ => 0)))
  exact Finset.single_le_sum (f := S) (fun w _ => S0 w) (by simpa using hw)

/-- On a finite set of types some transformation makes distances of the order n^(-1/2) visible. -/
theorem visible (hb : 0 < LostLabels.largest c) {K r : ℕ} (hK : 1 ≤ K)
    (S : Finset (Types (LostLabels.renamings c))) (hr : S.card * Fintype.card ι ≤ r) :
    ∃ F : ℕ → ℝ, Monotone F ∧ (∀ B, 0 ≤ F B ∧ F B ≤ 1/Fintype.card ι) ∧ ∀ s ∈ S, ∀ t ∈ S,
      min 1 (√K * typeDist _ s t) ≤ 64 * (r * Fintype.card ι) * LostLabels.largest c *
        (LostStable.far (twisted c (response K F) (response_continuous _ _)) s t)^
          (1/(LostLabels.largest c:ℝ)) := by
  rcases Nat.eq_zero_or_pos (S.card * Fintype.card ι) with z | pos
  · refine ⟨fun _ => 0, monotone_const, fun _ => ⟨le_rfl, by positivity⟩, fun s hs t _ => ?_⟩
    exfalso
    obtain ⟨p, _⟩ := typeOf_surjective _ s
    rcases Nat.mul_eq_zero.mp z with h | h
    · exact (Finset.card_ne_zero_of_mem hs) h
    · rw [Fintype.card_eq_zero_iff] at h
      have := p.2.2
      simp at this
  have rp : (0:ℝ) < (S.card * Fintype.card ι : ℕ) := by exact_mod_cast pos
  choose v hv using typeOf_surjective (LostLabels.renamings c)
  let e : Fin (S.card * Fintype.card ι) ≃ S × ι := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨F₀, mono₀, box₀, gap₀⟩ := list_response hK (fun k => (v (e k).1).1 (e k).2)
    (fun k => simplex_le_one _ _) pos
  have m1 : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Nat.pos_of_mul_pos_left pos
  have m0 : (0:ℝ) < Fintype.card ι := by linarith
  let F (B : ℕ) : ℝ := F₀ B / Fintype.card ι
  have mono : Monotone F := fun a b h => div_le_div_of_nonneg_right (mono₀ h) m0.le
  have box' (B) : 0 ≤ F B ∧ F B ≤ 1/Fintype.card ι :=
    ⟨div_nonneg (box₀ B).1 m0.le, div_le_div_of_nonneg_right (box₀ B).2 m0.le⟩
  have box (B) : 0 ≤ F B ∧ F B ≤ 1 := ⟨(box' B).1, (box' B).2.trans (by
    rw [div_le_one m0]; exact m1)⟩
  have gap (i j) : min 1 (√K * |(v (e i).1).1 (e i).2 - (v (e j).1).1 (e j).2|) /
      (16*(S.card * Fintype.card ι : ℕ)) / Fintype.card ι ≤
      |response K F ((v (e i).1).1 (e i).2) - response K F ((v (e j).1).1 (e j).2)| := by
    have g := div_le_div_of_nonneg_right (gap₀ i j) m0.le
    have e' (x) : response K F x = response K F₀ x / Fintype.card ι := response_div _ _ _ _
    rw [e', e', ← sub_div, abs_div, abs_of_pos m0]
    exact g
  refine ⟨F, mono, box', fun s hs t ht => ?_⟩
  set η := LostStable.far (twisted c (response K F) (response_continuous _ _)) s t with hη
  obtain ⟨σ, hσ, close⟩ := renaming_close hb (p := fun i => response K F ((v s).1 i))
    (q := fun i => response K F ((v t).1 i)) (fun i => response_mem K box (simplex_le_one _ _))
    (fun i => response_mem K box (simplex_le_one _ _)) (LostStable.far_nonneg _ _ : 0 ≤ η)
    fun i j h1 h2 => by
      have := LostStable.far_le (e := twisted c (response K F) (response_continuous _ _)) s t
        (i, ⟨j-1, by have := LostLabels.block_le c i; omega⟩)
      nth_rewrite 1 [← hv s, ← hv t] at this
      rw [twisted, twist_apply, twist_apply, blockPoly_eval, blockPoly_eval] at this
      simpa only [Nat.sub_add_cancel h1] using this
  set E := η^(1/(LostLabels.largest c:ℝ)) with hE
  have E0 : 0 ≤ E := Real.rpow_nonneg (LostStable.far_nonneg _ _) _
  have rr : ((S.card * Fintype.card ι : ℕ):ℝ) ≤ r := by exact_mod_cast hr
  have ent (i : ι) : min 1 (√K * |(v s).1 i - (v t).1 (σ i)|) ≤ 64 * (r * Fintype.card ι) * LostLabels.largest c * E := by
    have g := gap (e.symm (⟨s, hs⟩, i)) (e.symm (⟨t, ht⟩, σ i))
    simp only [Equiv.apply_symm_apply] at g
    have g2 := g.trans (close i)
    rw [div_div, div_le_iff₀ (by positivity)] at g2
    refine g2.trans ?_
    have := mul_le_mul_of_nonneg_left rr (by positivity : 0 ≤ 64 * Fintype.card ι * LostLabels.largest c * E)
    linarith
  have K0 : (0:ℝ) < √K := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  by_cases big : 1 ≤ 64 * (r * Fintype.card ι) * LostLabels.largest c * E
  · exact (min_le_left _ _).trans big
  · push Not at big
    refine (min_le_right _ _).trans ?_
    have d : typeDist _ s t ≤ 64 * (r * Fintype.card ι) * LostLabels.largest c * E / √K := by
      have := typeDist_le (G := LostLabels.renamings c) (v s) ((v t).rename σ)
      rw [typeOf_rename hσ, hv, hv] at this
      refine this.trans ((dist_pi_le_iff (by positivity)).mpr fun i => ?_)
      rw [Real.dist_eq, le_div_iff₀ K0, mul_comm]
      rcases min_le_iff.mp (ent i) with h | h
      · linarith
      · exact h
    rwa [le_div_iff₀ K0, mul_comm] at d

end LostMove
