module

public import Review.BallsNormalProof.Side

@[expose] public section

/-! # The Gaussian comparison for a few scores -/

noncomputable section
namespace BallsNormal
open Finset MeasureTheory
open BallsStrip (Table Regular tables Segments corner segments fillings independent conditional)
open scoped Classical ENNReal

variable {n d : ℕ}

def prob (n d : ℕ) (E : Table n → Prop) : ℝ := (#{X ∈ tables n d | E X} : ℝ) / #(tables n d)

lemma corners {I J : Finset (Fin n)} (E : Table n → Prop) :
    #{X ∈ tables n d | E X} = ∑ z : I → J → Bool, #{X ∈ tables n d | corner I J X = z ∧ E X} := by
  rw [card_eq_sum_card_fiberwise (f := corner I J) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun z _ => ?_
  congr 1; ext X; simp only [mem_filter]; tauto

lemma prob_le {I J : Finset (Fin n)} (ne : (tables n d).Nonempty) {E : Table n → Prop} {A : Segments I J → Prop} {u : ℝ}
    (h : ∀ X ∈ tables n d, E X → A (segments I J X))
    (hu : ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) → conditional d z A ≤ u) : prob n d E ≤ u := by
  have N0 : (0 : ℝ) < #(tables n d) := by exact_mod_cast ne.card_pos
  unfold prob
  rw [div_le_iff₀ N0]
  have tot := corners (n := n) (d := d) (I := I) (J := J) (fun _ => True)
  simp only [filter_true, and_true] at tot
  rw [corners (I := I) (J := J) E, tot]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : ∃ X ∈ tables n d, corner I J X = z
  · have c0 : (0 : ℝ) < #{X ∈ tables n d | corner I J X = z} := by
      obtain ⟨X, h1, h2⟩ := hz
      exact_mod_cast card_pos.2 ⟨X, mem_filter.2 ⟨h1, h2⟩⟩
    have h1 := hu z hz
    unfold conditional at h1
    rw [div_le_iff₀ c0] at h1
    refine le_trans (Nat.cast_le.2 (card_le_card fun X hX => ?_)) h1
    obtain ⟨a, b, c⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨a, b, h X a c⟩
  · have e1 : #{X ∈ tables n d | corner I J X = z ∧ E X} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro X hX h; exact hz ⟨X, hX, h.1⟩
    have e2 : #{X ∈ tables n d | corner I J X = z} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro X hX h; exact hz ⟨X, hX, h⟩
    rw [e1, e2]; simp

lemma le_prob {I J : Finset (Fin n)} (ne : (tables n d).Nonempty) {E : Table n → Prop} {A : Segments I J → Prop} {u : ℝ}
    (h : ∀ X ∈ tables n d, A (segments I J X) → E X)
    (hu : ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) → u ≤ conditional d z A) : u ≤ prob n d E := by
  have N0 : (0 : ℝ) < #(tables n d) := by exact_mod_cast ne.card_pos
  unfold prob
  rw [le_div_iff₀ N0]
  have tot := corners (n := n) (d := d) (I := I) (J := J) (fun _ => True)
  simp only [filter_true, and_true] at tot
  rw [corners (I := I) (J := J) E, tot]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : ∃ X ∈ tables n d, corner I J X = z
  · have c0 : (0 : ℝ) < #{X ∈ tables n d | corner I J X = z} := by
      obtain ⟨X, h1, h2⟩ := hz
      exact_mod_cast card_pos.2 ⟨X, mem_filter.2 ⟨h1, h2⟩⟩
    have h1 := hu z hz
    unfold conditional at h1
    rw [le_div_iff₀ c0] at h1
    refine le_trans h1 (Nat.cast_le.2 (card_le_card fun X hX => ?_))
    obtain ⟨a, b, c⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨a, b, h X a c⟩
  · have e2 : #{X ∈ tables n d | corner I J X = z} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro X hX h; exact hz ⟨X, hX, h⟩
    rw [e2]; simp

/-- The scores and the linear forms in the coordinates of the strips. -/
lemma couple {η p B : ℝ} {h k T m : ℕ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) {f : ℕ → ℝ} (hf : Nonaffine h f)
    {L : Fin k → Bool × Finset (Fin n)} (hL : ∀ i, #(L i).2 = h) (hI : #(rowsOf L) ≤ m) (hJ : #(colsOf L) ≤ m) (hm : m < n)
    {c : Fin T → Fin k → ℝ} (hc : ∀ a i, |c a i| ≤ B) (B0 : 0 ≤ B) (X : Table n) (a : Fin T) :
    |∑ i, c a i * (score h p f X (L i) / Real.sqrt n) -
      (form (alphaR h p f L c (rowsOf L)) (vec p (wordR (segments (rowsOf L) (colsOf L) X))) a +
        form (alphaC h p f L c (colsOf L)) (vec p (wordC (segments (rowsOf L) (colsOf L) X))) a)| ≤
      k * (B * (2 * m * (1 / η) ^ h)) / Real.sqrt n := by
  rw [split_form, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e : (k : ℝ) * (B * (2 * m * (1 / η) ^ h)) / Real.sqrt n = ∑ _i : Fin k, B * (2 * m * (1 / η) ^ h / Real.sqrt n) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [e]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul]
  refine mul_le_mul (hc a i) ?_ (abs_nonneg _) B0
  have ob : ∀ j, ones X (L i) j ≤ h := fun j => (card_filter_le _ _).trans (hL i).le
  unfold score
  by_cases hi : (L i).1 = true
  · have sub : (L i).2 ⊆ rowsOf L := by
      intro x hx; exact mem_biUnion.2 ⟨i, mem_univ _, by rw [if_pos hi]; exact hx⟩
    rw [if_pos hi]
    refine strip_score η0 p0 p1 hf hJ hm (hL i) sub _ ob _ fun j => ?_
    have := ones_row (X := X) (J := colsOf L) sub j
    rw [← this]; congr 1; exact Prod.ext hi rfl
  · have hi' : (L i).1 = false := by simpa using hi
    have sub : (L i).2 ⊆ colsOf L := by
      intro x hx; exact mem_biUnion.2 ⟨i, mem_univ _, by rw [if_neg hi]; exact hx⟩
    rw [if_neg hi]
    refine strip_score η0 p0 p1 hf hI hm (hL i) sub _ ob _ fun j => ?_
    have := ones_col (X := X) (I := rowsOf L) sub j
    rw [← this]; congr 1; exact Prod.ext hi' rfl

lemma weights {I J : Finset (Fin n)} {m : ℕ} (hI : #I ≤ m) (hJ : #J ≤ m) (z : I → J → Bool) :
    (∀ i, d ≤ weightR d z i + m ∧ weightR d z i ≤ d) ∧ ∀ i, d ≤ weightC d z i + m ∧ weightC d z i ≤ d := by
  constructor
  · intro i; have := sub_card J hJ (z i); unfold weightR; omega
  · intro j; have := sub_card I hI fun i => z i j; unfold weightC; omega

lemma fil_mem {I J : Finset (Fin n)} {m : ℕ} (hI : #I ≤ m) (hJ : #J ≤ m) (hd : m ≤ d) {z : I → J → Bool}
    {s : Segments I J} (hs : s ∈ fillings d z) :
    (wordR s, wordC s) ∈ linesF {j // j ∉ J} (weightR d z) ×ˢ linesF {i // i ∉ I} (weightC d z) := by
  rw [mem_product, mem_linesF, mem_linesF]
  have q1 : ∀ i, #{j | i ∈ wordR s j} = #{j | s.1 i j = true} := fun i => by
    congr 1; ext j; simp [mem_wordR]
  have q2 : ∀ j, #{i | j ∈ wordC s i} = #{i | s.2 i j = true} := fun i => by
    congr 1; ext j; simp [mem_wordC]
  have q3 : (∀ i, #{j | z i j = true} + #{j | s.1 i j = true} = d) ∧
      ∀ j, #{i | z i j = true} + #{i | s.2 i j = true} = d := by simpa [fillings] using hs
  simp only [q1, q2, weightR, weightC]
  exact ⟨fun i => by have := q3.1 i; omega, fun j => by have := q3.2 j; omega⟩

lemma up_arith {e ε g i q x y : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 16) (e2 : 16 * e ≤ ε) (g1 : 0 ≤ g) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (h3 : q - i ≤ e * i + x) (h4 : i ≤ (1 + 3 * e) * g + 3 * y) : q ≤ (1 + ε) * g + (6 * y + 4 * x) := by
  have h6 : (1 + e) * i ≤ (1 + e) * ((1 + 3 * e) * g + 3 * y) := by gcongr
  have h7 : (1 + e) * (1 + 3 * e) * g ≤ (1 + ε) * g := by gcongr; nlinarith
  have h8 : e * y ≤ 1 * y := by gcongr; linarith
  nlinarith

lemma down_arith {e ε g i q x y : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 16) (e2 : 16 * e ≤ ε) (i0 : 0 ≤ i) (b0 : 0 ≤ q)
    (x0 : 0 ≤ x) (h3 : -(e * i + x) ≤ q - i) (h4 : g ≤ (1 + 3 * e) * i + 3 * y) (y0 : 0 ≤ y) :
    g - (6 * y + 4 * x) ≤ q * (1 + ε) := by
  have h6 : i ≤ (1 + 2 * e) * (q + x) := by
    have a1 : (1 - e) * i ≤ q + x := by linarith
    have a2 : i ≤ (1 + 2 * e) * ((1 - e) * i) := by
      have : 1 ≤ (1 + 2 * e) * (1 - e) := by nlinarith
      nlinarith
    exact a2.trans (by gcongr)
  have h7 : (1 + 3 * e) * i ≤ (1 + 3 * e) * ((1 + 2 * e) * (q + x)) := by gcongr
  have h8 : (1 + 3 * e) * (1 + 2 * e) ≤ 1 + 16 * e := by nlinarith
  have h9 : (1 + 3 * e) * (1 + 2 * e) * (q + x) ≤ (1 + 16 * e) * (q + x) := by gcongr
  have h10 : 16 * e * x ≤ 1 * x := by gcongr; linarith
  have h11 : 16 * e * q ≤ ε * q := by gcongr
  linarith

set_option maxHeartbeats 1000000 in
theorem normal {η B : ℝ} (η0 : 0 < η) (B0 : 0 ≤ B) (h k T : ℕ) {f : ℕ → ℝ} (hf : Nonaffine h f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℕ, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      (tables n d).Nonempty → ∀ L : Fin k → Bool × Finset (Fin n), (∀ i, #(L i).2 = h) →
        ∀ c : Fin T → Fin k → ℝ, (∀ a i, |c a i| ≤ B) → ∀ t : Fin T → ℝ,
          prob n d (fun X => ∀ a, t a < ∑ i, c a i * (score h (d / n) f X (L i) / Real.sqrt n)) ≤
            (1 + ε) * (gauss (Bool × Finset (Fin n))).real
              {ξ | ∀ a, t a - C / Real.sqrt n < ∑ i, c a i * field h (d / n) f ξ (L i)} + K / (n : ℝ) ^ D ∧
          (gauss (Bool × Finset (Fin n))).real
              {ξ | ∀ a, t a + C / Real.sqrt n < ∑ i, c a i * field h (d / n) f ξ (L i)} ≤
            (1 + ε) * prob n d (fun X => ∀ a, t a < ∑ i, c a i * (score h (d / n) f X (L i) / Real.sqrt n)) +
              K / (n : ℝ) ^ D := by
  by_cases η1 : η ≤ 1
  swap
  · refine ⟨0, le_rfl, fun D => ⟨0, fun ε _ => ⟨1, fun n d hn h1 h2 => ?_⟩⟩⟩
    exfalso
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push Not at η1
    nlinarith
  set m := k * h with hm
  set Bα : ℝ := k * (B * ((1 / η) ^ h * (1 / η) ^ h)) with hBα
  have Bα0 : 0 ≤ Bα := by positivity
  set E : ℝ := k * (B * (2 * m * (1 / η) ^ h)) with hE
  set Δ : ℝ := 2 ^ m * (Bα * (4 * step m η)) with hΔ
  have E0 : 0 ≤ E := by positivity
  have Δ0 : 0 ≤ Δ := by have : 0 ≤ step m η := by unfold step; positivity
                        positivity
  refine ⟨E + 2 * Δ, by positivity, fun D => ?_⟩
  obtain ⟨er, her, hrel⟩ := BallsStrip.relative η0 m
  obtain ⟨K1', hK1'⟩ := hrel D
  set K1 := |K1'| with hK1
  have K10 : 0 ≤ K1 := abs_nonneg _
  obtain ⟨M, M0, hside⟩ := side η0 η1 Bα0 m D
  refine ⟨6 * M + 4 * K1, fun ε hε => ?_⟩
  set e : ℝ := min 1 ε / 16 with he
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 / 16 := by have := min_le_left 1 ε; rw [he]; linarith
  have e2 : 16 * e ≤ ε := by have := min_le_right 1 ε; rw [he]; linarith
  obtain ⟨n₁, hn₁⟩ := hside e e0
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 (her.eventually (gt_mem_nhds e0))
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (m / η)
  refine ⟨max (max n₁ n₂) (max n₃ (m + 1)), fun n d hn h1 h2 ne L hL c hc t => ?_⟩
  have q1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have q2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have q3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have q4 : m < n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have n1 : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  set p : ℝ := d / n with hp
  have p0 : η ≤ p := by rw [hp, le_div_iff₀ n0]; exact h1
  have p1 : p ≤ 1 - η := by rw [hp, div_le_iff₀ n0]; exact h2
  have dp : (d : ℝ) = n * p := by rw [hp]; field_simp
  have mη : (m : ℝ) ≤ η * n := by
    have : (n₃ : ℝ) ≤ n := by exact_mod_cast q3
    have := hn₃.trans this
    rwa [div_le_iff₀ η0, mul_comm] at this
  have md : m ≤ d := by exact_mod_cast mη.trans h1
  have dn : d + m ≤ n := by exact_mod_cast (by nlinarith : (d : ℝ) + m ≤ n)
  obtain ⟨cI, cJ⟩ := rows_card hL
  set I := rowsOf L with hI
  set J := colsOf L with hJ
  have cc : ∀ J : Finset (Fin n), Fintype.card {j // j ∉ J} = n - #J := by
    intro J
    have := Fintype.card_subtype_compl (fun i => i ∈ J)
    rw [this, Fintype.card_fin, Fintype.card_coe]
  set α := alphaR h p f L c I with hα
  set β := alphaC h p f L c J with hβ
  set γ := ((gauss (Free I)).prod (gauss (Free J))).real with hγ
  have two : ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) → ∀ t : Fin T → ℝ,
      independent d z (fun s => (vec p (wordR s), vec p (wordC s)) ∈ pairs α β t) ≤
        (1 + 3 * e) * γ (pairs α β fun a => t a - Δ / Real.sqrt n - Δ / Real.sqrt n) + 3 * (M / (n : ℝ) ^ D) ∧
      γ (pairs α β t) ≤ (1 + 3 * e) * independent d z (fun s => (vec p (wordR s), vec p (wordC s)) ∈
        pairs α β fun a => t a - Δ / Real.sqrt n - Δ / Real.sqrt n) + 3 * (M / (n : ℝ) ^ D) := by
    intro z hz t
    obtain ⟨X, hX, hXz⟩ := hz
    have fil : segments I J X ∈ fillings d z := by
      have h3 := BallsStrip.glue_eq (I := I) (J := J) X
      have h4 : Regular (BallsStrip.glue z (segments I J X) (BallsStrip.rest I J X)) d := by
        rw [← hXz, h3]; exact (mem_filter.1 hX).2
      exact ((BallsStrip.regular_glue cI cJ md).1 h4).1
    have mem := fil_mem cI cJ md fil
    obtain ⟨m1, m2⟩ := mem_product.1 mem
    obtain ⟨w1, w2⟩ := weights cI cJ z (d := d)
    have s1 := hn₁ n d q1 n1 p p0 p1 dp md I {j // j ∉ J} (by rw [Fintype.card_coe]; exact cI) (by rw [cc]; omega)
      (by rw [cc]; omega) (by rw [cc]; omega) (weightR d z) w1 ⟨_, m1⟩ T α
      (fun a A => (alpha_bound η0 p0 p1 hf L c hc B0 I a A).1)
    have s2 := hn₁ n d q1 n1 p p0 p1 dp md J {j // j ∉ I} (by rw [Fintype.card_coe]; exact cJ) (by rw [cc]; omega)
      (by rw [cc]; omega) (by rw [cc]; omega) (weightC d z) w2 ⟨_, m2⟩ T β
      (fun a A => (alpha_bound η0 p0 p1 hf L c hc B0 J a A).2)
    have pr := product ⟨_, m1⟩ ⟨_, m2⟩ e0.le (by linarith) (by positivity) s1 s2 t
    have i1 := fun U : Set ((Free I → ℝ) × (Free J → ℝ)) => independent_eq cI cJ md z (fun f => (vec p f.1, vec p f.2) ∈ U)
    rw [i1, i1]
    exact pr
  have cpl := couple η0 p0 p1 hf hL cI cJ q4 hc B0
  have rel : ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) → ∀ A : Segments I J → Prop,
      |conditional d z A - independent d z A| ≤ e * independent d z A + K1 / (n : ℝ) ^ D := by
    intro z hz A
    refine (hK1' n d n1 h1 h2 I J cI cJ z hz A).trans ?_
    have i0 := BallsStrip.independent_nonneg (d := d) z A
    gcongr
    · exact (hn₂ n q2).le
    · exact le_abs_self _
  have x0 : 0 ≤ K1 / (n : ℝ) ^ D := by positivity
  have y0 : 0 ≤ M / (n : ℝ) ^ D := by positivity
  have g0 : ∀ U, 0 ≤ γ U := fun U => measureReal_nonneg
  have fin : (6 * M + 4 * K1) / (n : ℝ) ^ D = 6 * (M / (n : ℝ) ^ D) + 4 * (K1 / (n : ℝ) ^ D) := by ring
  rw [field_pairs, field_pairs, fin]
  constructor
  · refine prob_le ne (A := fun s => (vec p (wordR s), vec p (wordC s)) ∈ pairs α β fun a => t a - E / Real.sqrt n) ?_ ?_
    · intro X _ hX a
      have h3 := (abs_le.1 (cpl X a)).2
      have h4 := hX a
      simp only
      linarith
    · intro z hz
      have h3 := (abs_le.1 (rel z hz fun s => (vec p (wordR s), vec p (wordC s)) ∈ pairs α β fun a => t a - E / Real.sqrt n)).2
      have h4 := (two z hz fun a => t a - E / Real.sqrt n).1
      have e5 : (fun a => t a - E / Real.sqrt n - Δ / Real.sqrt n - Δ / Real.sqrt n) = fun a => t a - (E + 2 * Δ) / Real.sqrt n := by
        funext a; ring
      rw [e5] at h4
      exact up_arith e0 e1 e2 (g0 _) x0 y0 h3 h4
  · have key : ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) →
        (γ (pairs α β fun a => t a + (E + 2 * Δ) / Real.sqrt n) - (6 * (M / (n : ℝ) ^ D) + 4 * (K1 / (n : ℝ) ^ D))) / (1 + ε) ≤
          conditional d z fun s => (vec p (wordR s), vec p (wordC s)) ∈ pairs α β fun a => t a + E / Real.sqrt n := by
      intro z hz
      have h3 := (abs_le.1 (rel z hz fun s => (vec p (wordR s), vec p (wordC s)) ∈ pairs α β fun a => t a + E / Real.sqrt n)).1
      have h4 := (two z hz fun a => t a + (E + 2 * Δ) / Real.sqrt n).2
      have e5 : (fun a => t a + (E + 2 * Δ) / Real.sqrt n - Δ / Real.sqrt n - Δ / Real.sqrt n) = fun a => t a + E / Real.sqrt n := by
        funext a; ring
      rw [e5] at h4
      rw [div_le_iff₀ (by linarith)]
      exact down_arith e0 e1 e2 (BallsStrip.independent_nonneg _ _)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) x0 h3 h4 y0
    have fi := le_prob ne (E := fun X => ∀ a, t a < ∑ i, c a i * (score h p f X (L i) / Real.sqrt n)) (fun X _ hX a => by
      have h3 := (abs_le.1 (cpl X a)).1
      have h4 := hX a
      simp only at h4
      linarith) key
    rw [div_le_iff₀ (by linarith)] at fi
    linarith

end BallsNormal
