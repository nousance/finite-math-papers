module

public import Review.BallsTiltProof.Rows
public import Review.BallsTiltProof.Penalty
public import Review.BallsNormalProof.Score
public import Review.BallsGumbelProof.Tail

@[expose] public section

/-! Tilting the rows by the penalty for high scores of the columns. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology
open scoped Classical

variable {n : ℕ} {G : Type} [Fintype G]

/-- The score of the columns I. -/
def colScore (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Finset (Fin n)) : ℝ := ∑ i, BallsNormal.res h p f #{j ∈ I | X i j = true}

/-- A new draw of the column j in the groups F moves a score by a bounded amount per row. -/
lemma score_near {ρ : Fin n → Option G} {κ l h : ℕ} (hρ : ∀ g, size ρ g ≤ κ) {F : Finset G} (hF : #F ≤ l) {p : ℝ} {f : ℕ → ℝ} {B : ℝ}
    (hB : ∀ t ≤ h, |BallsNormal.res h p f t| ≤ B) {X Y : Table n} (o : Off ρ F X Y) {I : Finset (Fin n)} (hI : #I = h) :
    |colScore h p f X I - colScore h p f Y I| ≤ 2 * B * (l * κ) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  unfold colScore
  rw [← sum_sub_distrib]
  let R : Finset (Fin n) := univ.filter fun i => ∃ g ∈ F, ρ i = some g
  have cR : #R ≤ l * κ := by
    have : R ⊆ F.biUnion fun g => univ.filter fun i => ρ i = some g := by
      intro i hi
      obtain ⟨g, h1, h2⟩ := (mem_filter.1 hi).2
      exact mem_biUnion.2 ⟨g, h1, mem_filter.2 ⟨mem_univ _, h2⟩⟩
    calc #R ≤ _ := card_le_card this
      _ ≤ ∑ g ∈ F, size ρ g := card_biUnion_le
      _ ≤ ∑ g ∈ F, κ := sum_le_sum fun g _ => hρ g
      _ = #F * κ := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hF
  have z : ∑ i, (BallsNormal.res h p f #{j ∈ I | X i j = true} - BallsNormal.res h p f #{j ∈ I | Y i j = true}) =
      ∑ i ∈ R, (BallsNormal.res h p f #{j ∈ I | X i j = true} - BallsNormal.res h p f #{j ∈ I | Y i j = true}) := by
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    rw [o i fun g hg e => hi (mem_filter.2 ⟨mem_univ _, g, hg, e⟩), sub_self]
  rw [z]
  have c : ∀ Z : Table n, ∀ i, #{j ∈ I | Z i j = true} ≤ h := fun Z i => (card_filter_le _ _).trans hI.le
  calc _ ≤ ∑ i ∈ R, |BallsNormal.res h p f #{j ∈ I | X i j = true} - BallsNormal.res h p f #{j ∈ I | Y i j = true}| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ R, 2 * B := by
      refine sum_le_sum fun i _ => (abs_sub _ _).trans ?_
      linarith [hB _ (c X i), hB _ (c Y i)]
    _ = 2 * B * #R := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr; exact_mod_cast cR

/-- The level u = u₀ + x / u₀ with u₀ = sqrt((2 h - 1) log n). -/
def level (h n : ℕ) (x : ℝ) : ℝ := √((2 * h - 1) * Real.log n) + x / √((2 * h - 1) * Real.log n)

/-- The expected number Λ of high scores. -/
def rate (h n : ℕ) (x : ℝ) : ℝ := n.choose h * BallsGumbel.Q (level h n x)

lemma rate_nonneg (h n : ℕ) (x : ℝ) : 0 ≤ rate h n x := by unfold rate BallsGumbel.Q; positivity

lemma rate_le {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ x, -x₁ ≤ x → rate h n x ≤ Real.exp x₁ * √n := by
  have L := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [L.eventually_ge_atTop (4 * (1 + |x₁|) ^ 2), eventually_ge_atTop 1] with n hn n1 x hx
  simp only [Function.comp] at hn
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have l0 : 0 ≤ Real.log n := by nlinarith [sq_nonneg (1 + |x₁|)]
  obtain ⟨v, hv⟩ : ∃ v, v = √((2 * h - 1) * Real.log n) := ⟨_, rfl⟩
  have v2 : v ^ 2 = (2 * h - 1) * Real.log n := by rw [hv]; exact Real.sq_sqrt (by nlinarith)
  have a0 := abs_nonneg x₁
  have v1 : 2 * (1 + |x₁|) ≤ v := by
    rw [hv]; refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have v0 : 0 < v := by linarith
  have u1 : 1 ≤ level h n x := by
    unfold level; rw [← hv]
    have : -1 ≤ x / v := by rw [le_div_iff₀ v0]; linarith [le_abs_self x₁]
    linarith
  have u2 : (2 * h - 1) * Real.log n / 2 + x ≤ level h n x ^ 2 / 2 := by
    unfold level; rw [← hv, ← v2]
    have : (v + x / v) ^ 2 = v ^ 2 + 2 * x + (x / v) ^ 2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg (x / v)]
  have q : BallsGumbel.Q (level h n x) ≤ Real.exp x₁ * ((n : ℝ) ^ h)⁻¹ * √n := by
    refine (BallsGumbel.mills (by linarith)).1.trans ((div_le_self (BallsGumbel.phi_pos _).le u1).trans ?_)
    unfold BallsGumbel.phi
    have s1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [Real.one_le_sqrt]; nlinarith [Real.two_le_pi])
    calc _ ≤ 1 * Real.exp (-(level h n x ^ 2 / 2)) := by gcongr
      _ ≤ Real.exp (x₁ + -(h * Real.log n) + Real.log n / 2) := by rw [one_mul]; gcongr; linarith
      _ = _ := by
        rw [Real.exp_add, Real.exp_add, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_half, Real.exp_log n0]
  unfold rate
  calc _ ≤ (n : ℝ) ^ h * (Real.exp x₁ * ((n : ℝ) ^ h)⁻¹ * √n) := by
        have : (n.choose h : ℝ) ≤ (n : ℝ) ^ h := by exact_mod_cast Nat.choose_le_pow n h
        have : 0 ≤ BallsGumbel.Q (level h n x) := by unfold BallsGumbel.Q; positivity
        gcongr
    _ = _ := by field_simp

/-- The widths R = n^(3/8) and w = (log n)^2 of the penalty. -/
def ramp (n : ℕ) : ℝ := (n : ℝ) ^ (3 / 8 : ℝ)
def weight (n : ℕ) : ℝ := Real.log n ^ 2

lemma changes_small (h l : ℕ) (C E : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ Λ : ℝ, 0 ≤ Λ → Λ ≤ E * √n →
    4 * h * weight n * (2 * C * (l * (BallsTilt.size n + 1 : ℕ)) / ramp n) ^ 2 * (10 * Λ + 2 * weight n * (2 * C * (l * (BallsTilt.size n + 1 : ℕ)) / ramp n)) ≤
      (n : ℝ) ^ (-(1 / 4) + δ : ℝ) := by
  filter_upwards [BallsTilt.size_le, BallsTilt.ev_log (4 * h * (4 * C * l) ^ 2 * (10 * E + 2 * (4 * C * l))) 7 hδ, eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)] with n h1 h2 n1 h3 Λ h4 h5
  simp only [Function.comp] at h3
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log n := ⟨_, rfl⟩
  rw [← hy] at h1 h2 h3
  have w : weight n = y ^ 2 := by rw [hy]; rfl
  have q : 2 * C * (l * (BallsTilt.size n + 1 : ℕ)) / ramp n ≤ (4 * C * l) * y * (n : ℝ) ^ (-(3 / 8) : ℝ) := by
    unfold ramp
    rw [Real.rpow_neg n0.le, div_eq_mul_inv]
    have : 2 * C * (l * ((BallsTilt.size n + 1 : ℕ) : ℝ)) ≤ 4 * C * l * y := by
      push_cast
      calc 2 * C * (l * ((BallsTilt.size n : ℝ) + 1)) ≤ 2 * C * (l * (2 * y)) := by gcongr
        _ = _ := by ring
    gcongr
  have q0 : 0 ≤ 2 * C * (l * (BallsTilt.size n + 1 : ℕ)) / ramp n := by unfold ramp; positivity
  have r1 : (n : ℝ) ^ (-(3 / 8) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n1' (by norm_num)
  have s1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 n1'
  have e : ((n : ℝ) ^ (-(3 / 8) : ℝ)) ^ 2 * √n = (n : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, Real.sqrt_eq_rpow, ← Real.rpow_add n0]; norm_num
  rw [w]
  have y3 : 1 ≤ y ^ 3 := one_le_pow₀ h3
  have b2 : 10 * Λ + 2 * y ^ 2 * (2 * C * (l * (BallsTilt.size n + 1 : ℕ)) / ramp n) ≤ (10 * E + 2 * (4 * C * l)) * y ^ 3 * √n := by
    have a1 : 2 * y ^ 2 * (2 * C * (l * (BallsTilt.size n + 1 : ℕ)) / ramp n) ≤ 2 * (4 * C * l) * y ^ 3 * √n := by
      calc _ ≤ 2 * y ^ 2 * ((4 * C * l) * y * 1) := by gcongr; exact q.trans (by gcongr)
        _ = 2 * (4 * C * l) * y ^ 3 * 1 := by ring
        _ ≤ _ := by gcongr
    have a2 : 10 * Λ ≤ 10 * E * y ^ 3 * √n := by
      calc 10 * Λ ≤ 10 * (E * √n) := by gcongr
        _ = 10 * E * 1 * √n := by ring
        _ ≤ _ := by gcongr
    linarith
  calc _ ≤ 4 * h * y ^ 2 * ((4 * C * l) * y * (n : ℝ) ^ (-(3 / 8) : ℝ)) ^ 2 * ((10 * E + 2 * (4 * C * l)) * y ^ 3 * √n) := by gcongr
    _ = (4 * h * (4 * C * l) ^ 2 * (10 * E + 2 * (4 * C * l)) * y ^ 7) * (((n : ℝ) ^ (-(3 / 8) : ℝ)) ^ 2 * √n) := by ring
    _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (-(1 / 4) : ℝ) := by rw [e]; gcongr
    _ = _ := by rw [← Real.rpow_add n0, add_comm]

/-- The penalty may be combined with a further positive factor that varies little. -/
theorem disjoint_tilt {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ : ℝ) (l A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n →
    ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), (∀ g, 1 ≤ size ρ g ∧ size ρ g ≤ BallsTilt.size n + 1) → ∀ X₀ ∈ tables n d,
    ∀ x a : ℝ, -x₁ ≤ x → ∀ q : Table n → ℝ, (∀ X ∈ env ρ d X₀, 0 < q X) →
      (∀ F : Finset G, #F ≤ l → ∀ X ∈ env ρ d X₀, ∀ Y ∈ env ρ d X₀, Off ρ F Y X → q X ≤ (1 + δ) * q Y) →
      Admissible ρ d X₀ (fun X => Real.exp (-penalty h (rate h n x) (weight n) (ramp n) a (colScore h (d / n) f X)) * q X /
        ∑ Y ∈ env ρ d X₀, Real.exp (-penalty h (rate h n x) (weight n) (ramp n) a (colScore h (d / n) f Y)) * q Y) l ε (1 / (n : ℝ) ^ A) := by
  obtain ⟨δ, d0, H⟩ := rows_tilt l A hε
  have h2 := BallsNormal.nonaffine_two hf
  refine ⟨δ, d0, ?_⟩
  filter_upwards [H, rate_le (h := h) (by omega) x₁, changes_small h l ((1 / η) ^ h) (Real.exp x₁) (by positivity) (by positivity) d0, eventually_ge_atTop 2] with
    n H hr hc n2 d d1 d2 G _ ρ hρ X₀ h₀ x a hx q q0 hq
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine H G ρ d hρ X₀ h₀ (fun X => penalty h (rate h n x) (weight n) (ramp n) a (colScore h (d / n) f X)) q ?_ q0 hq
  intro F hF Y _ Y' hY'
  have w0 : 0 ≤ weight n := sq_nonneg _
  have R0 : 0 < ramp n := by unfold ramp; positivity
  refine (penalty_changes (rate_nonneg h n x) w0 R0 (B := 2 * (1 / η) ^ h * (l * (BallsTilt.size n + 1 : ℕ))) (by positivity) (S := colScore h (d / n) f Y)
    (S' := fun j => colScore h (d / n) f (Y' j)) (fun j I hI => ?_) (fun j I hj => ?_) fun j => (hY' j).2.2.2).trans (hc _ (rate_nonneg h n x) (hr x hx))
  · exact score_near (fun g => (hρ g).2) hF (fun t ht => BallsNormal.res_bound hη ((le_div_iff₀ n0).2 d1) ((div_le_iff₀ n0).2 d2) hf ht) (hY' j).2.1 hI
  · unfold colScore
    refine sum_congr rfl fun i _ => ?_
    congr 1; congr 1; refine filter_congr fun j' hj' => ?_
    rw [(hY' j).2.2.1 i j' fun e => hj (e ▸ hj')]

end BallsRows
