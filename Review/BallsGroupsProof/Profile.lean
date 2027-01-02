module

public import Review.BallsGroupsProof.Scale

@[expose] public section

/-! # The profile averages are small -/

noncomputable section
namespace BallsGroup
open Finset Filter Topology
open BallsStrip (tables)
open scoped Classical

variable {n d h : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {p : ℝ} {f : ℕ → ℝ}

/-- Disjoint sets with the profile of I. -/
lemma copies {K : ℕ} (hρ : Grouped K ρ) {I : Finset (Fin n)} (hI : ∀ i ∈ I, ρ i ≠ none) (a : ℕ) (ha : a * #I ≤ K) :
    ∃ J : Fin a → Finset (Fin n), (∀ j, Alike ρ I (J j)) ∧ ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  have emb : ∀ o : Option G, Nonempty ({x : Fin a × I // ρ x.2 = o} ↪ {i // ρ i = o}) := by
    intro o
    refine Function.Embedding.nonempty_of_card_le ?_
    rcases o with _ | g
    · have : IsEmpty {x : Fin a × I // ρ x.2 = none} := ⟨fun x => hI _ x.1.2.2 x.2⟩
      rw [Fintype.card_eq_zero]; exact Nat.zero_le _
    · rw [Fintype.card_subtype (fun i => ρ i = some g)]
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      have := hρ g; unfold size at this; omega
  let e := fun o => (emb o).some
  let Φ : Fin a × I → Fin n := fun x => (e (ρ x.2) ⟨x, rfl⟩).1
  have hΦ : ∀ x, ρ (Φ x) = ρ x.2 := fun x => (e (ρ x.2) ⟨x, rfl⟩).2
  have key : ∀ o x (hx : ρ x.2 = o), Φ x = (e o ⟨x, hx⟩).1 := by rintro o x rfl; rfl
  have inj : Function.Injective Φ := fun x y hxy => by
    have h1 : ρ y.2 = ρ x.2 := by rw [← hΦ, ← hΦ, hxy]
    rw [key _ x rfl, key _ y h1] at hxy
    exact congrArg Subtype.val ((e (ρ x.2)).injective (Subtype.ext hxy))
  refine ⟨fun j => univ.image fun i : I => Φ (j, i), fun j o => ?_, fun i j hij => ?_⟩
  · symm
    rw [filter_image, card_image_of_injective _ fun x y hxy => (Prod.mk.inj (inj hxy)).2, ← card_map (Function.Embedding.subtype _)]
    congr 1; ext i
    simp only [hΦ, Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
    constructor <;> (intro h; simp_all)
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨u, -, hu⟩ := mem_image.1 hx
    obtain ⟨v, -, hv⟩ := mem_image.1 hy
    exact hij (Prod.mk.inj (inj (hu.trans hv.symm))).1

/-- The rows in the groups of I. -/
def zone (ρ : Fin n → Option G) (I : Finset (Fin n)) : Finset (Fin n) := {i | ∃ j ∈ I, ρ i = ρ j}

lemma alike_zone {I J : Finset (Fin n)} (e : Alike ρ I J) : J ⊆ zone ρ I := by
  intro i hi
  have : 0 < #{j ∈ I | ρ j = ρ i} := by rw [e]; exact card_pos.2 ⟨i, by simp [hi]⟩
  obtain ⟨j, hj⟩ := card_pos.1 this
  exact mem_filter.2 ⟨mem_univ _, j, (mem_filter.1 hj).1, (mem_filter.1 hj).2.symm⟩

lemma alike_card {I J : Finset (Fin n)} (e : Alike ρ I J) : #J = #I := by
  rw [card_eq_sum_card_fiberwise (f := ρ) (t := univ) fun _ _ => mem_coe.2 (mem_univ _),
    card_eq_sum_card_fiberwise (s := I) (f := ρ) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  exact sum_congr rfl fun o _ => (e o).symm

lemma zone_card {K : ℕ} (hρ : Grouped K ρ) {I : Finset (Fin n)} (hI : ∀ i ∈ I, ρ i ≠ none) : #(zone ρ I) ≤ #I * (K + 1) := by
  have : zone ρ I ⊆ I.biUnion fun j => {i | ρ i = ρ j} := by
    intro i hi
    obtain ⟨g, hg, h⟩ := (mem_filter.1 hi).2
    exact mem_biUnion.2 ⟨g, hg, by simp [h]⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (hI j hj)
  rw [hg]
  have := hρ g; unfold size at this; omega

/-- A large profile average gives disjoint indices with a large mean. -/
lemma spread {K : ℕ} (hρ : Grouped K ρ) {I : Finset (Fin n)} (hI : ∀ i ∈ I, ρ i ≠ none) {a : ℕ} (a0 : 0 < a) (ha : a * #I ≤ K)
    {X : Table n} {v : ℝ} (hv : v < |M h p f ρ X I|) :
    ∃ J : Fin a → Finset (Fin n), (∀ j, #(J j) = #I ∧ J j ⊆ zone ρ I) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      a * v < |∑ j, W h p f X (J j)| := by
  obtain ⟨J, h1, h2⟩ := copies hρ hI a ha
  by_contra hh
  push Not at hh
  have all : ∀ σ ∈ inner ρ, |∑ j, W h p f X ((J j).map σ.toEmbedding)| ≤ a * v := by
    intro σ hs
    have q : ∀ j, Alike ρ I ((J j).map σ.toEmbedding) := fun j => alike_trans (h1 j) (alike_map hs _)
    exact hh _ (fun j => ⟨alike_card (q j), alike_zone (q j)⟩) fun i j hij => (Finset.disjoint_map _).2 (h2 i j hij)
  have m : ∀ j, M h p f ρ X (J j) = M h p f ρ X I := by
    intro j
    unfold M
    have : (univ.filter fun L => Alike ρ (J j) L) = univ.filter fun L => Alike ρ I L :=
      filter_congr fun L _ => ⟨alike_trans (h1 j), alike_trans (alike_symm (h1 j))⟩
    rw [this]
  have e : (a : ℝ) * M h p f ρ X I = (∑ σ ∈ inner ρ, ∑ j, W h p f X ((J j).map σ.toEmbedding)) / #(inner ρ) := by
    rw [sum_comm, sum_div]
    simp only [← M_eq, m]; simp
  have a0' : (0 : ℝ) < a := by exact_mod_cast a0
  have : a * |M h p f ρ X I| ≤ a * v := by
    rw [← abs_of_pos a0', ← abs_mul, abs_of_pos a0', e, abs_div, abs_of_pos (inner_pos ρ), div_le_iff₀ (inner_pos ρ)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum all).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  exact absurd (le_of_mul_le_mul_left this a0') (not_le.2 hv)

lemma W_score (X : Table n) (J : Finset (Fin n)) : BallsNormal.score h p f X (true, J) = W h p f X J := rfl

/-- The tail of a mean of disjoint scores. -/
theorem mean_tail {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hf : BallsNormal.Nonaffine h f) (a : ℕ) {ε : ℝ} (hε : 0 < ε) (D : ℕ) (ha : 2 * (D + 1) ≤ a * ε ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → (tables n d).Nonempty →
      ∀ J : Fin a → Finset (Fin n), (∀ j, #(J j) = h) → (∀ i j, i ≠ j → Disjoint (J i) (J j)) →
        BallsNormal.prob n d (fun X => a * (ε * Real.sqrt (n * Real.log n)) < |∑ j, W h (d / n) f X (J j)|) ≤ K / (n : ℝ) ^ D := by
  obtain ⟨C, C0, H⟩ := BallsNormal.normal (h := h) (k := a) (T := 1) (f := f) hη zero_le_one hf
  obtain ⟨K, hK⟩ := H D
  obtain ⟨n₁, h₁⟩ := hK 1 one_pos
  have lt := log_top.eventually_ge_atTop (max 1 ((C * ε) ^ 2))
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 lt
  refine ⟨4 + 2 * |K|, by positivity, max n₁ (max n₂ 1), fun n d hn d1 d2 ne J hJ dis => ?_⟩
  have n1 : 1 ≤ n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n1
  have nr1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have l0 := h₂ n (by omega)
  set L := Real.log n
  have L1 : 1 ≤ L := (le_max_left _ _).trans l0
  have L2 : (C * ε) ^ 2 ≤ L := (le_max_right _ _).trans l0
  have sL : C * ε ≤ Real.sqrt L := Real.le_sqrt_of_sq_le L2
  have ss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 nr
  have sn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 nr1
  have d0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) d1
  have p0 : (0 : ℝ) < d / n := by positivity
  have p1 : (d / n : ℝ) < 1 := by rw [div_lt_one nr]; nlinarith
  have one : ∀ s : ℝ, |s| = 1 → BallsNormal.prob n d (fun X => a * (ε * Real.sqrt (n * L)) < s * ∑ j, W h (d / n) f X (J j)) ≤ (2 + |K|) / (n : ℝ) ^ D := by
    intro s hs
    have q := (h₁ n d (by omega) d1 d2 ne (fun j => (true, J j)) hJ (fun _ _ => s) (fun _ _ => hs.le) fun _ => a * (ε * Real.sqrt L)).1
    have e1 : ∀ X : Table n, (∀ _ : Fin 1, a * (ε * Real.sqrt L) < ∑ i, s * (BallsNormal.score h (d / n) f X (true, J i) / Real.sqrt n)) ↔
        a * (ε * Real.sqrt (n * L)) < s * ∑ j, W h (d / n) f X (J j) := by
      intro X
      simp only [forall_const, W_score]
      rw [← mul_sum, ← sum_div, ← mul_div_assoc, lt_div_iff₀ sn, Real.sqrt_mul nr.le]
      rw [show a * (ε * Real.sqrt L) * Real.sqrt n = a * (ε * (Real.sqrt n * Real.sqrt L)) by ring]
    simp only [e1] at q
    refine q.trans ?_
    have w : ∀ ξ : Bool × Finset (Fin n) → ℝ, ∑ i, s * BallsNormal.field h (d / n) f ξ (true, J i) =
        ∑ A, (∑ i, s * BallsGumbel.full h (d / n) f (true, J i) A) * ξ A := by
      intro ξ
      simp only [BallsGumbel.field_full, sum_mul, mul_sum]
      rw [sum_comm]; simp only [mul_assoc]
    have var : ∑ A : Bool × Finset (Fin n), (∑ i, s * BallsGumbel.full h (d / n) f (true, J i) A) ^ 2 = a := by
      calc _ = ∑ i, ∑ j, s ^ 2 * ∑ A, BallsGumbel.full h (d / n) f (true, J i) A * BallsGumbel.full h (d / n) f (true, J j) A := by
            have q : ∀ A : Bool × Finset (Fin n), (∑ i, s * BallsGumbel.full h (d / n) f (true, J i) A) ^ 2 =
                ∑ i, ∑ j, s ^ 2 * (BallsGumbel.full h (d / n) f (true, J i) A * BallsGumbel.full h (d / n) f (true, J j) A) := fun A => by
              rw [sq, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
            rw [sum_congr rfl fun A _ => q A, sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]
        _ = ∑ i : Fin a, ∑ j : Fin a, if i = j then 1 else 0 := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            rw [BallsGumbel.full_cov, ← sq_abs s, hs, one_pow, one_mul]
            split_ifs with hij
            · rw [hij, BallsGumbel.shared_self (hJ j), BallsGumbel.rho_full p0 p1 hf]
            · have : BallsGumbel.shared ((true, J i) : Bool × Finset (Fin n)) (true, J j) = 0 := by
                unfold BallsGumbel.shared; simp [disjoint_iff_inter_eq_empty.1 (dis i j hij)]
              rw [this, BallsGumbel.rho_zero]
        _ = a := by simp
    have g : (BallsNormal.gauss (Bool × Finset (Fin n))).real
        {ξ | ∀ _ : Fin 1, a * (ε * Real.sqrt L) - C / Real.sqrt n < ∑ i, s * BallsNormal.field h (d / n) f ξ (true, J i)} ≤ 1 / (n : ℝ) ^ D := by
      simp only [forall_const, w]
      refine (BallsGumbel.form_chernoff _ _ (ε * Real.sqrt L) (by positivity)).trans ?_
      rw [var]
      have : 1 / (n : ℝ) ^ D = Real.exp (-(D * L)) := by rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log nr, one_div]
      rw [this]
      refine Real.exp_le_exp.2 ?_
      have c1 : C / Real.sqrt n ≤ C := div_le_self C0 sn1
      have c2 : ε * Real.sqrt L * (C / Real.sqrt n) ≤ L := by
        calc _ ≤ ε * Real.sqrt L * C := by gcongr
          _ = (C * ε) * Real.sqrt L := by ring
          _ ≤ Real.sqrt L * Real.sqrt L := by gcongr
          _ = L := ss
      have c3 : (D + 1) * L ≤ a * ε ^ 2 / 2 * L := by gcongr; linarith
      have c4 : (ε * Real.sqrt L) ^ 2 = ε ^ 2 * L := by rw [mul_pow, sq (Real.sqrt L), ss]
      have c5 : ε * Real.sqrt L * (a * (ε * Real.sqrt L)) = a * ε ^ 2 * L := by
        rw [show ε * Real.sqrt L * (a * (ε * Real.sqrt L)) = a * ε ^ 2 * (Real.sqrt L * Real.sqrt L) by ring, ss]
      rw [mul_sub, c4, c5]
      nlinarith
    rw [add_div]
    have k1 : K / (n : ℝ) ^ D ≤ |K| / (n : ℝ) ^ D := by gcongr; exact le_abs_self K
    have : (2 : ℝ) / (n : ℝ) ^ D = (1 + 1) * (1 / (n : ℝ) ^ D) := by ring
    rw [this]
    exact add_le_add (mul_le_mul_of_nonneg_left g (by norm_num)) k1
  have both := prob_union (n := n) (d := d) ({1, -1} : Finset ℝ) (fun s X => a * (ε * Real.sqrt (n * L)) < s * ∑ j, W h (d / n) f X (J j))
    (u := (2 + |K|) / (n : ℝ) ^ D) (fun s hs => one s (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl <;> simp))
    (F := fun X => a * (ε * Real.sqrt (n * L)) < |∑ j, W h (d / n) f X (J j)|) fun X hX => by
      rcases lt_abs.1 hX with q | q
      · exact ⟨1, by simp, by simpa using q⟩
      · exact ⟨-1, by simp, by simpa using q⟩
  refine both.trans (le_of_eq ?_)
  rw [Finset.card_pair (by norm_num)]; push_cast; ring

/-- All profile averages are small with probability tending to one. -/
theorem profile_small {η : ℝ} (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), Grouped (width n) ρ →
      BallsNormal.prob n d (fun X => ∃ I ∈ places ρ h, ε * Real.sqrt (n * Real.log n) < |M h (d / n) f ρ X I|) ≤ δ := by
  by_cases hη1 : η ≤ 1
  swap
  · refine ⟨1, fun n d hn d1 d2 => ?_⟩
    have nr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    push Not at hη1
    nlinarith
  obtain ⟨a, ha⟩ := exists_nat_ge (2 * (((h + 1 : ℕ) : ℝ) + 1) / ε ^ 2)
  rw [div_le_iff₀ (by positivity)] at ha
  have a0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | q
    · push_cast at ha; have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith
    · exact q
  obtain ⟨K, K0, n₁, H⟩ := mean_tail (h := h) (f := f) hη hη1 hf a hε (h + 1) ha
  have t1 : Tendsto (fun n : ℕ => (3 * h : ℝ) ^ (h * a) * K * (Real.log n ^ (h * a) / (n : ℝ) ^ (1 : ℝ))) atTop (𝓝 0) := by
    simpa using (log_pow_small (h * a) (s := 1) one_pos).const_mul ((3 * h : ℝ) ^ (h * a) * K)
  have t2 : Tendsto (fun n : ℕ => Real.log n ^ (2 / 3 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp log_top
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 ((width_facts.and (t1.eventually_lt_const hδ)).and (t2.eventually_ge_atTop ((a * h : ℕ) : ℝ)))
  refine ⟨max (max n₁ n₂) 1, fun n d hn d1 d2 G _ ρ hρ => ?_⟩
  obtain ⟨⟨⟨l1, w0, w1⟩, b1⟩, b2⟩ := h₂ n (by omega)
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases ne : (tables n d).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at ne
    unfold BallsNormal.prob; rw [ne]; simp [hδ.le]
  have wa : a * h ≤ width n := by
    have : ((a * h : ℕ) : ℝ) ≤ width n := b2.trans (Nat.le_ceil _)
    exact_mod_cast this
  let S : Finset (Σ _ : Finset (Fin n), Fin a → Finset (Fin n)) := (places ρ h).sigma fun I => Fintype.piFinset fun _ => powersetCard h (zone ρ I)
  have cS : #S ≤ n ^ h * (h * (width n + 1)) ^ (h * a) := by
    simp only [S]
    rw [card_sigma]
    calc _ ≤ ∑ I ∈ places ρ h, (h * (width n + 1)) ^ (h * a) := by
          refine sum_le_sum fun I hI => ?_
          obtain ⟨i1, i2⟩ := (mem_filter.1 hI).2
          rw [Fintype.card_piFinset, prod_const, card_powersetCard, card_univ, Fintype.card_fin, pow_mul]
          refine Nat.pow_le_pow_left ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)) _
          rw [← i1]; exact zone_card hρ i2
      _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ?_
          calc #(places ρ h) ≤ #(powersetCard h (univ : Finset (Fin n))) := card_le_card fun I hI => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hI).2.1⟩
            _ ≤ n ^ h := by rw [card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_le_pow _ _
  let S' := S.filter fun s => ∀ i j, i ≠ j → Disjoint (s.2 i) (s.2 j)
  refine (prob_union S' (fun s X => a * (ε * Real.sqrt (n * Real.log n)) < |∑ j, W h (d / n) f X (s.2 j)|) (u := K / (n : ℝ) ^ (h + 1))
    (fun s hs => ?_) fun X hX => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hs
    have := Fintype.mem_piFinset.1 (mem_sigma.1 h1).2
    exact H n d (by omega) d1 d2 ne s.2 (fun j => (mem_powersetCard.1 (this j)).2) h2
  · obtain ⟨I, hI, hM⟩ := hX
    obtain ⟨i1, i2⟩ := (mem_filter.1 hI).2
    obtain ⟨J, j1, j2, j3⟩ := spread hρ i2 a0 (by rw [i1]; exact wa) hM
    exact ⟨⟨I, J⟩, mem_filter.2 ⟨mem_sigma.2 ⟨hI, Fintype.mem_piFinset.2 fun j => mem_powersetCard.2 ⟨(j1 j).2, (j1 j).1.trans i1⟩⟩, j2⟩, j3⟩
  · have c1 : (#S' : ℝ) ≤ (n : ℝ) ^ h * (h * ((width n : ℝ) + 1)) ^ (h * a) := by
      exact_mod_cast (card_le_card (filter_subset _ _)).trans cS
    refine le_trans ?_ b1.le
    calc _ ≤ ((n : ℝ) ^ h * (h * (3 * Real.log n)) ^ (h * a)) * (K / (n : ℝ) ^ (h + 1)) := by
          refine mul_le_mul_of_nonneg_right (c1.trans ?_) (by positivity)
          gcongr; linarith
      _ = _ := by
          rw [Real.rpow_one, show (h : ℝ) * (3 * Real.log n) = (3 * h) * Real.log n by ring, mul_pow (3 * h : ℝ), pow_succ (n : ℝ) h]
          field_simp

end BallsGroup
