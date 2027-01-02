module

public import Review.BallsSpectrumProof.Lower
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # Releasing marks -/

noncomputable section
namespace BallsSpec
open Finset BallsRect BallsConc Filter Topology
open scoped Classical

variable {r a b : ℕ}

/-- As `Rep`, with h known exactly. -/
def RepE (r h : ℕ) (x : ℝ) : Prop := ∃ (a b : ℕ) (G : Finset (Fin a × Fin b)) (σ : Fin a → ℝ) (τ : Fin b → ℝ)
  (R : Finset (Fin a)) (C : Finset (Fin b)), Signs σ ∧ Signs τ ∧ Zero G σ τ ∧ Both σ R ∧ Both τ C ∧
    (#R - 1) + (#C - 1) = h ∧ x = PP r G R C

lemma rep_iff {j : ℕ} {x : ℝ} : Rep r j x ↔ ∃ h, j ≤ h ∧ RepE r h x := by
  constructor
  · rintro ⟨a, b, G, σ, τ, R, C, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨_, h6, a, b, G, σ, τ, R, C, h1, h2, h3, h4, h5, rfl, h7⟩
  · rintro ⟨h, h6, a, b, G, σ, τ, R, C, h1, h2, h3, h4, h5, rfl, h7⟩
    exact ⟨a, b, G, σ, τ, R, C, h1, h2, h3, h4, h5, h6, h7⟩

/-- 2t more columns, adjacent to the rows i₀, i₁ only. -/
def more (G : Finset (Fin a × Fin b)) (i₀ i₁ : Fin a) (t : ℕ) : Finset (Fin a × Fin (b + (t + t))) :=
  {e | Fin.addCases (motive := fun _ => Prop) (fun j => (e.1, j) ∈ G) (fun _ => e.1 = i₀ ∨ e.1 = i₁) e.2}

lemma more_old {G : Finset (Fin a × Fin b)} {i₀ i₁ : Fin a} {t : ℕ} {i : Fin a} {j : Fin b} :
    (i, Fin.castAdd (t + t) j) ∈ more G i₀ i₁ t ↔ (i, j) ∈ G := by
  unfold more; rw [mem_filter, Fin.addCases_left]; simp

lemma more_new {G : Finset (Fin a × Fin b)} {i₀ i₁ : Fin a} {t : ℕ} {i : Fin a} {l : Fin (t + t)} :
    (i, Fin.natAdd b l) ∈ more G i₀ i₁ t ↔ i = i₀ ∨ i = i₁ := by
  unfold more; rw [mem_filter, Fin.addCases_right]; simp

def plus (τ : Fin b → ℝ) (t : ℕ) : Fin (b + (t + t)) → ℝ :=
  Fin.append τ (Fin.append (fun _ : Fin t => 1) fun _ : Fin t => -1)

lemma plus_signs {τ : Fin b → ℝ} (h : Signs τ) (t : ℕ) : Signs (plus τ t) := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · unfold plus; rw [Fin.append_left]; exact h j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · unfold plus; rw [Fin.append_right, Fin.append_left]; exact .inl rfl
    · unfold plus; rw [Fin.append_right, Fin.append_right]; exact .inr rfl

lemma more_zero {G : Finset (Fin a × Fin b)} {σ : Fin a → ℝ} {τ : Fin b → ℝ} (z : Zero G σ τ) {i₀ i₁ : Fin a}
    (ne : i₀ ≠ i₁) (op : σ i₀ + σ i₁ = 0) (t : ℕ) : Zero (more G i₀ i₁ t) σ (plus τ t) := by
  constructor
  · intro i
    rw [sum_filter, Fin.sum_univ_add]
    simp_rw [more_old, more_new]
    rw [Fin.sum_univ_add]
    simp only [plus, Fin.append_left, Fin.append_right]
    have := z.1 i; rw [sum_filter] at this
    rw [this]; split_ifs <;> simp
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp_rw [more_old]; exact z.2 j
    · simp_rw [more_new]
      have : (univ.filter fun i => i = i₀ ∨ i = i₁) = {i₀, i₁} := by ext; simp
      rw [this, sum_pair ne, op]

lemma mem_cast {C : Finset (Fin b)} {t : ℕ} {j : Fin b} : Fin.castAdd t j ∈ C.map (Fin.castAddEmb t) ↔ j ∈ C :=
  Finset.mem_map' (Fin.castAddEmb t)

lemma more_value (hr : 1 ≤ r) (G : Finset (Fin a × Fin b)) {i₀ i₁ : Fin a} {R : Finset (Fin a)} (h0 : i₀ ∈ R) (h1 : i₁ ∈ R)
    (C : Finset (Fin b)) (t : ℕ) :
    PP r (more G i₀ i₁ t) R (C.map (Fin.castAddEmb (t + t))) = PP r G R C := by
  have e : rest (more G i₀ i₁ t) R (C.map (Fin.castAddEmb (t + t))) = place (rest G R C) id (Fin.castAdd (t + t)) := by
    ext ⟨i, j⟩
    rw [mem_rest]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [more_old, mem_cast]
      simp only [place, mem_image, Prod.exists, mem_rest, id, Prod.mk.injEq, Fin.castAdd_inj]
      constructor
      · rintro ⟨x, y, z⟩; exact ⟨i, j, ⟨x, y, z⟩, rfl, rfl⟩
      · rintro ⟨i, j, h, rfl, rfl⟩; exact h
    · rw [more_new]
      constructor
      · rintro ⟨rfl | rfl, y, -⟩ <;> contradiction
      · intro h
        obtain ⟨p, -, hp⟩ := mem_image.mp h
        have := congrArg (fun e => (e.2 : ℕ)) hp
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := p.2.2; omega
  rw [PP_price hr, PP_price hr, e, card_map, compat_place (alph_A hr) _ Function.injective_id (Fin.castAdd_injective _ _),
    compat_place (alph_Q hr) _ Function.injective_id (Fin.castAdd_injective _ _)]

/-- One released mark can carry a nonzero letter. -/
lemma fewer (hr : 1 ≤ r) (G : Finset (Fin a × Fin b)) {R R' : Finset (Fin a)} (h : R' ⊂ R) (C : Finset (Fin b)) :
    PP r G R C < PP r G R' C := by
  obtain ⟨i, hi, hi'⟩ := exists_of_ssubset h
  have key {S T : Finset (Fin r → ℕ)} (h' : Alph S T) : mc S T G R C < mc S T G R' C := by
    have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h'.s0⟩
    have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr ⟨0, h'.t0⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := h'.pair
    have x0 : x ≠ 0 := by rintro rfl; simp at hxy
    unfold mc
    refine div_lt_div_of_pos_right (Nat.cast_lt.mpr (card_lt_card ?_)) (by positivity)
    refine ssubset_iff_of_subset (fun p hp => ?_) |>.mpr ⟨(Pi.single i x, 0), mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨h1, h2, fun i hi => h3 i (h.1 hi), h4⟩
    · rw [Fintype.mem_piFinset]; intro k
      by_cases c : k = i
      · subst c; simpa using hx
      · simpa [Pi.single_eq_of_ne c] using h'.s0
    · rw [Fintype.mem_piFinset]; intro k; exact h'.t0
    · intro e _; simp
    · intro k hk
      have : k ≠ i := by rintro rfl; exact hi' hk
      simp [Pi.single_eq_of_ne this]
    · intro k _; rfl
    · intro hh
      have := (mem_filter.mp hh).2.2.1 i hi
      simp only [Pi.single_eq_same] at this
      exact x0 this
  unfold PP; linarith [key (alph_A hr), key (alph_Q hr)]

/-- Which marks to release, and the partner. -/
lemma choose {σ : Fin a → ℝ} (s : Signs σ) {R : Finset (Fin a)} (h : Both σ R) (h2 : 2 ≤ #R) :
    ∃ (i₀ i₁ : Fin a) (R' : Finset (Fin a)), i₀ ∈ R ∧ i₁ ∈ R ∧ i₀ ≠ i₁ ∧ σ i₀ + σ i₁ = 0 ∧ R' ⊂ R ∧
      (∀ i ∈ R \ R', i = i₀ ∨ i = i₁) ∧ Both σ R' ∧ #R' - 1 + 1 = #R - 1 := by
  have ne : R ≠ ∅ := by rintro rfl; simp at h2
  obtain ⟨⟨p, hp, sp⟩, q, hq, sq⟩ := h.resolve_left ne
  have pq : p ≠ q := by rintro rfl; rw [sp] at sq; norm_num at sq
  by_cases c : #R = 2
  · have e : {p, q} = R := eq_of_subset_of_card_le (by intro i; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption)
      (by rw [card_pair pq, c])
    refine ⟨p, q, ∅, hp, hq, pq, by rw [sp, sq]; norm_num, empty_ssubset.mpr ⟨p, hp⟩, fun i hi => ?_, .inl rfl, by simp [c]⟩
    rw [sdiff_empty, ← e] at hi; simpa using hi
  · obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (s := {p, q}) (t := R) (by rw [card_pair pq]; omega)
    simp only [mem_insert, mem_singleton, not_or] at hi'
    have rest : R.erase i ⊂ R ∧ (∀ k ∈ R \ R.erase i, k = i) ∧ Both σ (R.erase i) ∧ #(R.erase i) - 1 + 1 = #R - 1 := by
      refine ⟨erase_ssubset hi, fun k hk => ?_, .inr ⟨⟨p, mem_erase.mpr ⟨Ne.symm hi'.1, hp⟩, sp⟩, q, mem_erase.mpr ⟨Ne.symm hi'.2, hq⟩, sq⟩, ?_⟩
      · obtain ⟨h1, h2⟩ := mem_sdiff.mp hk
        by_contra c; exact h2 (mem_erase.mpr ⟨c, h1⟩)
      · rw [card_erase_of_mem hi]; omega
    rcases s i with h3 | h3
    · exact ⟨i, q, R.erase i, hi, hq, hi'.2, by rw [h3, sq]; norm_num, rest.1, fun k hk => .inl (rest.2.1 k hk), rest.2.2⟩
    · exact ⟨i, p, R.erase i, hi, hp, hi'.1, by rw [h3, sp]; norm_num, rest.1, fun k hk => .inl (rest.2.1 k hk), rest.2.2⟩

lemma release_rows (hr : 1 ≤ r) {G : Finset (Fin a × Fin b)} {σ : Fin a → ℝ} {τ : Fin b → ℝ} {R : Finset (Fin a)}
    {C : Finset (Fin b)} (h1 : Signs σ) (h2 : Signs τ) (z : Zero G σ τ) (b1 : Both σ R) (b2 : Both τ C) (two : 2 ≤ #R)
    {h : ℕ} (hh : (#R - 1) + (#C - 1) = h + 1) :
    ∃ v : ℕ → ℝ, (∀ t, RepE r h (v t)) ∧ (∀ t, PP r G R C < v t) ∧ Tendsto v atTop (𝓝 (PP r G R C)) := by
  obtain ⟨i₀, i₁, R', m0, m1, ne, op, sub, only, b1', card'⟩ := choose h1 b1 two
  let K t := C.map (Fin.castAddEmb (n := b) (t + t))
  have val t := more_value hr G m0 m1 C t
  have lt t : PP r G R C < PP r (more G i₀ i₁ t) R' (K t) := by rw [← val t]; exact fewer hr _ sub _
  refine ⟨fun t => PP r (more G i₀ i₁ t) R' (K t), fun t => ?_, lt, ?_⟩
  · refine ⟨a, b + (t + t), more G i₀ i₁ t, σ, plus τ t, R', K t, h1, plus_signs h2 t, more_zero z ne op t, b1', ?_, ?_, rfl⟩
    · rcases b2 with rfl | ⟨⟨j, hj, hj'⟩, k, hk, hk'⟩
      · exact .inl (map_empty _)
      · refine .inr ⟨⟨_, Finset.mem_map_of_mem _ hj, ?_⟩, _, Finset.mem_map_of_mem _ hk, ?_⟩ <;> simpa [plus]
    · rw [card_map]; omega
  · obtain ⟨θ, θ0, θ1, t1, t2, -⟩ := theta hr
    have pw : Tendsto (fun t : ℕ => PP r G R C + #(R \ R') * θ ^ t) atTop (𝓝 (PP r G R C)) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one θ0.le θ1).const_mul (#(R \ R') : ℝ)).const_add (PP r G R C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds pw (fun t => (lt t).le) fun t => ?_
    have s := (step hr θ1 t1 t2 (more G i₀ i₁ t) (R := R') (R' := R \ R') (C := K t) (C' := ∅) disjoint_sdiff
      (disjoint_empty_right _) (D := t) (fun i hi => ?_) (fun j hj => by simp at hj)).2
    · rw [union_sdiff_of_subset sub.1, union_empty, val t] at s
      simpa using s
    · calc t = #((univ : Finset (Fin t)).map ((Fin.castAddEmb t).trans (Fin.natAddEmb b))) := by simp
        _ ≤ _ := card_le_card fun j hj => by
          obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hj
          refine mem_filter.mpr ⟨mem_univ _, mem_rest.mpr ⟨?_, (mem_sdiff.mp hi).2, ?_⟩⟩
          · exact more_new.mpr (only i hi)
          · intro hc
            obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hc
            have := congrArg Fin.val hj
            simp at this
            have := j.2; omega

lemma repE_swap {h : ℕ} {G : Finset (Fin a × Fin b)} {σ : Fin a → ℝ} {τ : Fin b → ℝ} {R : Finset (Fin a)} {C : Finset (Fin b)}
    (h1 : Signs σ) (h2 : Signs τ) (z : Zero G σ τ) (b1 : Both σ R) (b2 : Both τ C) (two : 2 ≤ #C) (hr : 1 ≤ r)
    (hh : (#R - 1) + (#C - 1) = h + 1) :
    ∃ v : ℕ → ℝ, (∀ t, RepE r h (v t)) ∧ (∀ t, PP r G R C < v t) ∧ Tendsto v atTop (𝓝 (PP r G R C)) := by
  rw [← PP_swap]; exact release_rows hr h2 h1 (zero_swp z) b2 b1 two (by omega)

theorem release (hr : 1 ≤ r) {h : ℕ} {x : ℝ} (H : RepE r (h + 1) x) :
    ∃ v : ℕ → ℝ, (∀ t, RepE r h (v t)) ∧ (∀ t, x < v t) ∧ Tendsto v atTop (𝓝 x) := by
  obtain ⟨a, b, G, σ, τ, R, C, h1, h2, z, b1, b2, hh, rfl⟩ := H
  by_cases c : 2 ≤ #R
  · exact release_rows hr h1 h2 z b1 b2 c hh
  · exact repE_swap h1 h2 z b1 b2 (by omega) hr hh

theorem rep_lim (hr : 1 ≤ r) : ∀ (h : ℕ) (x : ℝ), RepE r h x → Lim r x := by
  intro h
  induction h with
  | zero =>
    rintro x ⟨a, b, G, σ, τ, R, C, h1, h2, z, b1, b2, hh, rfl⟩
    have eR : R = ∅ := by by_contra c; have := both_two b1 (nonempty_iff_ne_empty.mpr c); omega
    have eC : C = ∅ := by by_contra c; have := both_two b2 (nonempty_iff_ne_empty.mpr c); omega
    rw [eR, eC, PP_empty hr]; exact realize hr h1 h2 z
  | succ h ih =>
    intro x H
    obtain ⟨v, v1, -, v3⟩ := release hr H
    exact lim_closed (fun t => ih _ (v1 t)) v3

end BallsSpec
