module

public import Review.ExpansionSuppProof.Sign
public import Review.ExpansionSampling.Solution

@[expose] public section

/-! # The optimal conditional sampling rule for the listed witnesses -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.S

open Module Finset Filter Topology Correction Window
open scoped Classical

variable {m n d j : ℕ} {ρ δ : ℝ}

variable (L : Finset (Witness m n))

def accepts (w : L) (x : Draw m n) : Bool := decide (Holds w.val x)

def hits (F : Set (Draw m n)) (x : Draw m n) : Bool := decide (x ∈ F)

theorem mass_hits (F : Set (Draw m n)) :
    FiniteMath.Review.ExpansionSampling.mass (law ρ δ) (hits F) = pr ρ δ F := by
  unfold FiniteMath.Review.ExpansionSampling.mass pr hits
  refine sum_congr rfl fun x _ => ?_
  simp only [decide_eq_true_eq]

theorem mass_accepts (w : L) :
    FiniteMath.Review.ExpansionSampling.mass (law ρ δ) (accepts L w) = weight ρ δ w.val := by
  rw [← pr_holds, ← mass_hits]
  rfl

theorem conditional_hits (F : Set (Draw m n)) :
    FiniteMath.Review.ExpansionSampling.conditional (law ρ δ) (hits F) = given ρ δ F := by
  funext x
  unfold FiniteMath.Review.ExpansionSampling.conditional given
  rw [mass_hits]
  by_cases h : x ∈ F <;> simp [hits, h]

theorem total_accepts :
    FiniteMath.Review.ExpansionSampling.totalMass (law ρ δ) (accepts L) = ∑ w ∈ L, weight ρ δ w := by
  unfold FiniteMath.Review.ExpansionSampling.totalMass
  simp only [mass_accepts]
  exact sum_coe_sort L (weight ρ δ)

theorem mixture_accepts :
    FiniteMath.Review.ExpansionSampling.mixture (law ρ δ) (accepts L) =
      mixture ρ δ (L : Set (Witness m n)) := by
  funext x
  unfold FiniteMath.Review.ExpansionSampling.mixture mixture
  rw [total_accepts, finsum_mem_coe_finset, finsum_mem_coe_finset]
  refine Eq.trans ?_ (sum_coe_sort L fun w =>
    weight ρ δ w / (∑ v ∈ L, weight ρ δ v) * given ρ δ {x | Holds w x} x)
  refine sum_congr rfl fun w _ => ?_
  rw [mass_accepts]
  exact congrArg _ (congrFun (conditional_hits {x | Holds w.val x}) x)

theorem count_accepts (x : Draw m n) :
    FiniteMath.Review.ExpansionSampling.count (accepts L) x = 0 ↔
      x ∉ union (L : Set (Witness m n)) := by
  unfold FiniteMath.Review.ExpansionSampling.count accepts union
  rw [sum_eq_zero_iff]
  simp

theorem missed_accepts (F : Set (Draw m n)) :
    FiniteMath.Review.ExpansionSampling.missed (law ρ δ) (hits F) (accepts L) =
      pr ρ δ (F ∩ (union (L : Set (Witness m n)))ᶜ) / pr ρ δ F := by
  unfold FiniteMath.Review.ExpansionSampling.missed
  rw [conditional_hits, pr, sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [count_accepts]
  unfold given
  by_cases h : x ∈ union (L : Set (Witness m n)) <;> by_cases h' : x ∈ F <;> simp [h, h']

/-- The least distance from the conditional law to a law supported on the union. -/
def Best (ρ δ : ℝ) (F U : Set (Draw m n)) (r : ℝ) : Prop :=
  IsLeast {r | ∃ Q : Draw m n → ℝ, IsLaw Q ∧ (∀ x ∉ U, Q x = 0) ∧ r = tv (given ρ δ F) Q} r

theorem optimal_finite (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) {F : Set (Draw m n)}
    (hw : ∀ w ∈ L, 0 < weight ρ δ w) (hL : L.Nonempty) (hF : ∑ w ∈ L, weight ρ δ w ≤ pr ρ δ F) :
    IsLaw (mixture ρ δ (L : Set (Witness m n))) ∧
    (∀ x ∉ union (L : Set (Witness m n)), mixture ρ δ (L : Set (Witness m n)) x = 0) ∧
    tv (given ρ δ F) (mixture ρ δ (L : Set (Witness m n))) =
      pr ρ δ (F ∩ (union (L : Set (Witness m n)))ᶜ) / pr ρ δ F ∧
    Best ρ δ F (union (L : Set (Witness m n)))
      (pr ρ δ (F ∩ (union (L : Set (Witness m n)))ᶜ) / pr ρ δ F) := by
  have h := FiniteMath.Review.ExpansionSampling.tv_optimal (law ρ δ) (hits F) (accepts L)
    ⟨law_nonneg h0 h1 hδ, law_sum ρ δ m n⟩ (fun w => by rw [mass_accepts]; exact hw _ w.property)
    (by rw [total_accepts]; exact sum_pos hw hL) (by rw [total_accepts, mass_hits]; exact hF)
  rw [mixture_accepts, conditional_hits, missed_accepts] at h
  obtain ⟨-, hl, hs, ht, hb⟩ := h
  have hs' : ∀ x ∉ union (L : Set (Witness m n)), mixture ρ δ (L : Set (Witness m n)) x = 0 :=
    fun x hx => hs x ((count_accepts L x).mpr hx)
  refine ⟨hl, hs', ht, ⟨_, hl, hs', ht.symm⟩, ?_⟩
  rintro r ⟨q, hq, hq', rfl⟩
  have := hb q hq fun x hx => hq' x ((count_accepts L x).mp hx)
  exact ht.symm.trans_le this

theorem mass_pos (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hδ : |δ| < 1/2) {H : Plane m} (hH : H ∈ listed m d) :
    0 < mass ρ δ H := by
  have hs := mem_strict.mp (mem_listed.mp hH)
  have hf : 0 < fair (perp H) := (by unfold cutoff; positivity : 0 < cutoff d).trans hs.2.2
  have hn : (Core.accepted (perp H)).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro he
    rw [fair, he] at hf
    simp at hf
  obtain ⟨y, hy⟩ := hn
  obtain ⟨a, b⟩ := abs_lt.mp hδ
  have he : ∀ i, 0 ≤ entry ρ δ i := by
    intro i
    fin_cases i
    · exact h0
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  have ha : Satisfies H fun i => letter (if y i then 1 else 2) := by
    have := mem_perp.mp (Core.mem_accepted.mp hy)
    refine fun u hu => ?_
    rw [← this u hu]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    change letter (if y i = true then 1 else 2) = Core.sign (y i)
    generalize y i = t
    cases t <;> norm_num [letter, Core.sign, FiniteMath.Review.ExpansionGeometry.sign]
  unfold mass
  refine sum_pos' (fun x _ => ?_) ⟨fun i => if y i then 1 else 2, mem_univ _, ?_⟩
  · split
    · exact prod_nonneg fun i _ => he _
    · exact le_rfl
  · rw [ite_eq_left ha]
    refine prod_pos fun i _ => ?_
    change 0 < entry ρ δ (if y i = true then 1 else 2)
    split
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)

theorem weight_pos (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hδ : |δ| < 1/2) {w : Witness m n}
    (hw : w ∈ full d m n) : 0 < weight ρ δ w := by
  cases w with
  | inl H => exact pow_pos (mass_pos h0 h1 hδ hw) n
  | inr H => exact pow_pos (mass_pos h0 h1 hδ (show m = n ∧ H ∈ listed n d from hw).2) m

theorem Regime.small {ρ δ : ℕ → ℝ} (R : Regime ρ δ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ρ n < η ∧ |δ n| < η := by
  obtain ⟨T, hT⟩ := R.bias
  filter_upwards [R.zero.eventually (gt_mem_nhds hη), eventually_bias_le T (half_pos hη)] with n h h'
  exact ⟨h, (h' _ (hT n)).trans_lt (half_lt_self hη)⟩

/-- Theorem E, the sampling rule for all sublists at once. -/
theorem optimal (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) (point : Bool) :
    ∀ᶠ n : ℕ in atTop, 0 < pr (ρ n) (δ n) (target point d (n-j) n) ∧
      ∀ L : Set (Witness (n-j) n), L ⊆ full d (n-j) n → L.Nonempty →
        IsLaw (mixture (ρ n) (δ n) L) ∧ (∀ x ∉ union L, mixture (ρ n) (δ n) L x = 0) ∧
        tv (given (ρ n) (δ n) (target point d (n-j) n)) (mixture (ρ n) (δ n) L) =
          pr (ρ n) (δ n) (target point d (n-j) n ∩ (union L)ᶜ) /
            pr (ρ n) (δ n) (target point d (n-j) n) ∧
        Best (ρ n) (δ n) (target point d (n-j) n) (union L)
          (pr (ρ n) (δ n) (target point d (n-j) n ∩ (union L)ᶜ) /
            pr (ρ n) (δ n) (target point d (n-j) n)) := by
  obtain ⟨hm, hr, -, -⟩ := ratios hd hj R point
  filter_upwards [eventually_pos hm hr, R.small (by norm_num : (0:ℝ) < 1/2), eventually_ge_atTop 1]
    with n hn hs hn1
  obtain ⟨p0, p1, p2⟩ := R.prob n
  have hw : ∀ w ∈ full d (n-j) n, 0 < weight (ρ n) (δ n) w :=
    fun w hw => weight_pos p0 (by linarith) hs.2 hw
  have hterms : terms d j n (ρ n) (δ n) = ∑ w ∈ list d (n-j) n, weight (ρ n) (δ n) w := by
    rw [← mean_eq hn1, ← coe_list]
    exact sum_law _ _ fun _ => rfl
  have hlist : ∀ w ∈ list d (n-j) n, w ∈ full d (n-j) n := fun w hw => by
    rwa [← coe_list, mem_coe]
  have h0 : 0 ≤ terms d j n (ρ n) (δ n) := by
    rw [hterms]
    exact sum_nonneg fun w h => (hw w (hlist w h)).le
  have hF : terms d j n (ρ n) (δ n) < pr (ρ n) (δ n) (target point d (n-j) n) := by
    unfold remainder at hn
    linarith
  refine ⟨h0.trans_lt hF, fun L hL hne => ?_⟩
  have hfin : L.Finite := (finite_toSet (list d (n-j) n)).subset (by rwa [coe_list])
  obtain ⟨Lf, rfl⟩ : ∃ Lf : Finset (Witness (n-j) n), (Lf : Set _) = L :=
    ⟨hfin.toFinset, hfin.coe_toFinset⟩
  have hsub : Lf ⊆ list d (n-j) n := by
    rw [← coe_subset, coe_list]
    exact hL
  refine optimal_finite Lf p0 p1 p2 (fun w h => hw w (hL h)) (coe_nonempty.mp hne) ?_
  rw [hterms] at hF
  exact (sum_le_sum_of_subset_of_nonneg hsub fun w h _ => (hw w (hlist w h)).le).trans hF.le

end FiniteMath.Boundary.Expansion.Supp.S
end
