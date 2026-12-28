module

public import FiniteMath.FiniteLaw.JSSConditionalMixture
public import FiniteMath.FiniteLaw.JSSMultiplicityLawStability

@[expose] public section

/-!
# The law of a matrix conditioned on its corank

The mixture over the canonical labels of the leading asymptotics is compared
with the product law conditioned on corank at least `k`, and on corank
exactly `k`. The three inputs are the existing bounds for the pair
intersections of labels, for the tail outside the labelled union and for the
next tail. Each is exponentially smaller than the first moment.
-/

noncomputable section
namespace JSS.Conditional
open Finset Filter Matrix JSS.Multiplicity
open scoped Classical

theorem mass_eq_eventMass {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (E : Ω → Prop) :
    mass μ E = eventMass μ E := rfl

/-- The pair charge is at most the number of ordered pairs times a uniform
bound on the intersections. -/
theorem pairCharge_le {Ω L : Type*} [Fintype Ω] [Fintype L] (μ : Ω → ℝ) (A : L → Ω → Prop)
    {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ l m, l ≠ m → mass μ (fun x => A l x ∧ A m x) ≤ b) :
    pairCharge μ A ≤ (Fintype.card L : ℝ) ^ 2 * b := by
  unfold pairCharge
  have h : (∑ l : L, ∑ m : L, if l = m then 0 else mass μ (fun x => A l x ∧ A m x)) ≤
      ∑ _l : L, ∑ _m : L, b :=
    sum_le_sum fun l _ => sum_le_sum fun m _ => by
      split
      · exact hb
      · exact hp l m ‹_›
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  have h0 : 0 ≤ (Fintype.card L : ℝ) * ((Fintype.card L : ℝ) * b) := by positivity
  nlinarith

/-- The main term dominates the power of the main base. -/
theorem base_pow_le_mainTerm {n k h : ℕ} {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c)
    (hh : 1 ≤ h) (hkn : k + 1 ≤ n) :
    (max (z ^ k) c) ^ n ≤ mainTerm n k h z c := by
  have h1 : (1 : ℝ) ≤ (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have h2 : (1 : ℝ) ≤ (n.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have h3 : (1 : ℝ) ≤ (h : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hh)
  have hzk : 0 ≤ z ^ (k * n) := pow_nonneg hz _
  have hcn : 0 ≤ c ^ n := pow_nonneg hc _
  have ha : z ^ (k * n) ≤ 2 * (n.choose k : ℝ) * z ^ (k * n) := by nlinarith
  have hb : c ^ n ≤ 2 * (h : ℝ) ^ k * (n.choose (k + 1) : ℝ) * c ^ n := by
    have : (1 : ℝ) ≤ 2 * (h : ℝ) ^ k * (n.choose (k + 1) : ℝ) := by nlinarith
    exact le_mul_of_one_le_left hcn this
  unfold mainTerm
  rcases le_total (z ^ k) c with hle | hle
  · rw [max_eq_right hle]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n.choose k : ℝ)) hzk]
  · rw [max_eq_left hle, ← pow_mul]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (h : ℝ) ^ k * (n.choose (k + 1) : ℝ)) hcn]

/-- A fixed multiple of a geometric sequence with ratio below one is
eventually below an exponential. -/
theorem const_mul_pow_le_exp {r K : ℝ} (hr : 0 < r) (hr1 : r < 1) (hK : 0 ≤ K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, K * r ^ n ≤ Real.exp (-γ * n) := by
  obtain ⟨T, hT, hT1, hb⟩ := absorb_error (f := fun n => K * r ^ n) (L := fun _ => 0)
    hr hr1 hK 0 (by
      filter_upwards [] with n
      rw [sub_zero, abs_of_nonneg (mul_nonneg hK (pow_nonneg hr.le n))]
      simp)
  obtain ⟨γ, hγ, he⟩ := geometric_error_eq hT hT1
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hb] with n hn
  rw [sub_zero, abs_of_nonneg (mul_nonneg hK (pow_nonneg hr.le n))] at hn
  simpa [he n] using hn

variable {ι : Type} [Fintype ι] [Nontrivial ι]
variable {F : Type*} [Field F] [Algebra ℚ F]

/-- For a fixed nonuniform law and corank `k`, the mixture over canonical
labels is exponentially close in total variation to the product law
conditioned on corank at least `k`, and to the law conditioned on corank
exactly `k`. No probability estimate is assumed. -/
theorem conditional_corank_model (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j)
    (G : Finset F) (hG : ∀ t, t ∈ G ↔ Multipliers.IsLawMultiplier w a t)
    (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      tv (mixture (JSS.Sparse.weight w)
            (fun (l : Label G n k) (X : Matrix (Fin n) (Fin n) ι) => labelEvent l (X.map a)))
          (cond (JSS.Sparse.weight w)
            (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k ≤ n)) ≤
        Real.exp (-γ * n) ∧
      tv (mixture (JSS.Sparse.weight w)
            (fun (l : Label G n k) (X : Matrix (Fin n) (Fin n) ι) => labelEvent l (X.map a)))
          (cond (JSS.Sparse.weight w)
            (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k = n)) ≤
        Real.exp (-γ * n) := by
  let hnz := injective_alphabet_has_nonzero a ha
  have hGeq : G = Shannon.Counting.lawScalars w a hnz := by
    ext t
    exact (hG t).trans (Shannon.Counting.mem_lawScalars hnz t).symm
  subst G
  set G := Shannon.Counting.lawScalars w a hnz with hGdef
  have hGl : ∀ t ∈ G, Multipliers.IsLawMultiplier w a t :=
    fun t ht => (Shannon.Counting.mem_lawScalars hnz t).mp ht
  have hcard : 1 ≤ G.card := Finset.card_pos.mpr ⟨1, Shannon.Counting.one_mem_lawScalars hnz⟩
  obtain ⟨C, θ, hC, hθ, hθM, hpairs⟩ :=
    label_pair_original_uniform_base (G := G) hpos hsum ha hnu hGl hk
  obtain ⟨T, hT, hTM, hoff⟩ := Shannon.off_dominant_exponential a ha w hpos hsum hnu k hk
  obtain ⟨U, hU, hUM, hnext⟩ := Exact.smaller_tail a ha w hpos hsum k
  obtain ⟨B, hB, hBM, hbudget⟩ := absorb_label_error_budget
    (L := fun n => Label G n k) hθ.le hθM hT hTM hU hUM hC
    (k+1) (fun n => label_card_polynomial G n k)
  set M := Exact.base a w k with hMdef
  have hM : 0 < M := hB.trans hBM
  have hr0 : 0 < B / M := div_pos hB hM
  have hr1 : B / M < 1 := (div_lt_one hM).mpr hBM
  obtain ⟨γ, hγ, hexp⟩ := const_mul_pow_le_exp hr0 hr1 (by norm_num : (0 : ℝ) ≤ 4)
  refine ⟨γ, hγ, ?_⟩
  have hhalf : ∀ᶠ n : ℕ in atTop, 2 * (B / M) ^ n ≤ 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h] with n hn
    linarith
  filter_upwards [hpairs, hoff, hnext, hbudget, hexp, hhalf, eventually_ge_atTop (k+1)]
    with n hp hr hn hb he hh hkn
  set μ := JSS.Sparse.weight w (I := Fin n) (J := Fin n) with hμdef
  set A : Label G n k → Matrix (Fin n) (Fin n) ι → Prop :=
    fun l X => labelEvent l (X.map a) with hAdef
  set tailE : Matrix (Fin n) (Fin n) ι → Prop := fun X => (X.map a).rank + k ≤ n with htdef
  set exactE : Matrix (Fin n) (Fin n) ι → Prop := fun X => (X.map a).rank + k = n with hedef
  have hμ : ∀ X, 0 ≤ μ X := fun X => (JSS.Sparse.weight_pos hpos X).le
  have hAE : ∀ l X, A l X → tailE X := fun l X h =>
    dominant_rank ((Shannon.Counting.dominant_iff_labels hnz (X.map a)).mpr ⟨l, h⟩)
  -- the first moment
  have hF : firstMoment μ A = mainTerm n k G.card
      (∑ i, if a i = 0 then w i else 0) (∑ i, w i^(k+1)) :=
    Shannon.Counting.label_first_moment hpos hsum ha hGl
  have hz0 : 0 ≤ ∑ i, if a i = 0 then w i else 0 :=
    sum_nonneg fun i _ => by split <;> simp [(hpos i).le]
  have hc0 : 0 ≤ ∑ i, w i^(k+1) := sum_nonneg fun i _ => pow_nonneg (hpos i).le _
  have hFM : M ^ n ≤ firstMoment μ A := by
    rw [hF]
    exact base_pow_le_mainTerm hz0 hc0 hcard hkn
  have hMn : 0 < M ^ n := pow_pos hM n
  have hBn : 0 ≤ B ^ n := pow_nonneg hB.le n
  have hθn : 0 ≤ C * θ ^ n := mul_nonneg hC (pow_nonneg hθ.le n)
  have hTn : 0 ≤ T ^ n := pow_nonneg hT.le n
  have hUn : 0 ≤ U ^ n := pow_nonneg hU.le n
  -- the three error inputs
  have hpc : pairCharge μ A ≤ (Fintype.card (Label G n k) : ℝ) ^ 2 * (C * θ ^ n) :=
    pairCharge_le μ A hθn (fun l m hlm => hp l m hlm)
  have hpcB : pairCharge μ A ≤ B ^ n := by
    have : (0 : ℝ) ≤ (Fintype.card (Label G n k) : ℝ) ^ 2 * (C * θ ^ n) := by positivity
    linarith
  have hrem : remainder μ A tailE ≤ B ^ n := by
    have he' (X : Matrix (Fin n) (Fin n) ι) :
        (∃ l : Label G n k, A l X) ↔
          dominant {t | Multipliers.IsLawMultiplier w a t} k (X.map a) :=
      (Shannon.Counting.dominant_iff_labels hnz (X.map a)).symm
    have : remainder μ A tailE ≤ T ^ n := by
      simpa only [remainder, mass, he', tailE, μ, JSS.Sparse.weight] using hr
    have : (0 : ℝ) ≤ (Fintype.card (Label G n k) : ℝ) ^ 2 * (C * θ ^ n) := by positivity
    linarith
  have hnextB : mass μ (fun X => tailE X ∧ ¬exactE X) ≤ B ^ n := by
    have heq : mass μ (fun X => tailE X ∧ ¬exactE X) = Exact.tail a w (k+1) n := by
      unfold mass Exact.tail
      refine sum_congr rfl fun X _ => ?_
      have : (tailE X ∧ ¬exactE X) ↔ (X.map a).rank + (k+1) ≤ n := by
        simp only [tailE, exactE]
        omega
      simp only [this]
      rfl
    rw [heq]
    have : (0 : ℝ) ≤ (Fintype.card (Label G n k) : ℝ) ^ 2 * (C * θ ^ n) := by positivity
    linarith
  have hBM2 : B ^ n ≤ M ^ n / 2 := by
    rw [div_pow] at hh
    have h3 : B ^ n / M ^ n ≤ 1 / 2 := by linarith
    have h4 := (div_le_iff₀ hMn).mp h3
    linarith
  have hgap : pairCharge μ A < firstMoment μ A := by linarith
  have hratio : B ^ n / M ^ n = (B / M) ^ n := (div_pow B M n).symm
  -- the tail
  have hpc0 : 0 ≤ pairCharge μ A := pairCharge_nonneg hμ A
  have hFpos : 0 < firstMoment μ A := hMn.trans_le hFM
  have hden : M ^ n / 2 ≤ firstMoment μ A - pairCharge μ A := by linarith
  have hden0 : 0 < firstMoment μ A - pairCharge μ A := by linarith
  have hrem0 : 0 ≤ remainder μ A tailE := mass_nonneg hμ _
  have htail : tv (mixture μ A) (cond μ tailE) ≤ 2 * (B / M) ^ n := by
    refine (mixture_tv μ hμ A tailE hAE hgap).trans (max_le ?_ ?_)
    · calc
        pairCharge μ A / firstMoment μ A ≤ B ^ n / M ^ n :=
          div_le_div₀ hBn hpcB hMn hFM
        _ = (B / M) ^ n := hratio
        _ ≤ 2 * (B / M) ^ n := by nlinarith [pow_nonneg hr0.le n]
    · calc
        remainder μ A tailE / (firstMoment μ A - pairCharge μ A) ≤ B ^ n / (M ^ n / 2) :=
          div_le_div₀ hBn hrem (by positivity) hden
        _ = 2 * (B / M) ^ n := by rw [← hratio]; field_simp
  -- the exact corank
  have hunion : firstMoment μ A - pairCharge μ A ≤ mass μ tailE := by
    have h1 := firstMoment_sub_union_le hμ A
    have h2 : mass μ (fun X => ∃ l, A l X) ≤ mass μ tailE :=
      mass_mono hμ (fun X ⟨l, hl⟩ => hAE l X hl)
    linarith
  have htailpos : 0 < mass μ tailE := by linarith
  have hexact : tv (cond μ tailE) (cond μ exactE) ≤ 2 * (B / M) ^ n := by
    have hsub : ∀ X, exactE X → tailE X := fun X h => by
      simp only [tailE, exactE] at h ⊢
      omega
    refine (tv_cond_subevent hμ hsub htailpos).trans ?_
    calc
      mass μ (fun X => tailE X ∧ ¬exactE X) / mass μ tailE ≤ B ^ n / (M ^ n / 2) :=
        div_le_div₀ hBn hnextB (by positivity) (by linarith)
      _ = 2 * (B / M) ^ n := by rw [← hratio]; field_simp
  have hpow0 : 0 ≤ (B / M) ^ n := pow_nonneg hr0.le n
  constructor
  · exact htail.trans (by linarith)
  · exact (tv_triangle _ (cond μ tailE) _).trans (by linarith)

end JSS.Conditional
