module

public import Review.ExpansionSecondProof.ExtraBase

@[expose] public section

/-! # Extra vertices that are not signed triples -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n r : ℕ}

/-- The word y lies in the real span of the rows. -/
def InSpan (A : Fin r → Fin n → Fin 3) (y : Fin n → Fin 3) : Prop :=
  ∃ c : Fin r → ℝ, ∀ j, ∑ i, c i * (letter3 (A i j) : ℝ) = (letter3 (y j) : ℝ)

/-- A sign vector of the span that differs from every row and its negative. -/
def Extra (A : Fin r → Fin n → Fin 3) (y : Fin n → Fin 3) : Prop :=
  (∀ j, y j ≠ 0) ∧ InSpan A y ∧
    ∀ i, ∀ s : ℤ, |s| = 1 → ¬ ∀ j, letter3 (y j) = s * letter3 (A i j)

/-- The word y is a signed triple of rows. -/
def TriOf (A : Fin r → Fin n → Fin 3) (y : Fin n → Fin 3) : Prop :=
  ∃ q ∈ Q r 3, ∃ s : ℤ, |s| = 1 ∧ ∀ j, letter3 (y j) = s * dot3 (lv q) (flip3 A j)

/-- An extra vertex that is not a signed triple. -/
def Other (A : Fin r → Fin n → Fin 3) : Prop := ∃ y, Extra A y ∧ ¬ TriOf A y

/-- One such vertex, chosen from the sample. -/
def pick (A : Fin r → Fin n → Fin 3) : Fin n → Fin 3 :=
  if h : Other A then h.choose else fun _ => 1

theorem pick_spec {A : Fin r → Fin n → Fin 3} (h : Other A) :
    Extra A (pick A) ∧ ¬ TriOf A (pick A) := by
  unfold pick
  rw [dite_eq_left h]
  exact h.choose_spec

theorem pick_ne (A : Fin r → Fin n → Fin 3) (j : Fin n) : pick A j ≠ 0 := by
  by_cases h : Other A
  · exact (pick_spec h).1.1 j
  · unfold pick
    rw [dite_eq_right h]
    exact one_ne_zero

/-- The first r rows. -/
def smp (hr : r ≤ m) (M : Fin (m+1) → Fin (m+1) → Fin 3) : Fin r → Fin (m+1) → Fin 3 :=
  fun i => M (Fin.castLE (Nat.le_succ_of_le hr) i)

theorem castLE_ne_last (hr : r ≤ m) (i : Fin r) :
    Fin.castLE (Nat.le_succ_of_le hr) i ≠ Fin.last m := by
  intro h
  have := congrArg Fin.val h
  simp at this
  have := i.2
  omega

theorem smp_update (hr : r ≤ m) (M : Fin (m+1) → Fin (m+1) → Fin 3) {k : Fin (m+1)}
    (hk : r ≤ (k:ℕ)) (y : Fin (m+1) → Fin 3) : smp hr (update M k y) = smp hr M := by
  funext i
  refine update_of_ne (fun h => ?_) _ _
  have := congrArg Fin.val h
  simp at this
  have := i.2
  omega

/-- The square whose last row is the chosen vertex. -/
def app (hr : r ≤ m) (M : Fin (m+1) → Fin (m+1) → Fin 3) : Fin (m+1) → Fin (m+1) → Fin 3 :=
  update M (Fin.last m) (pick (smp hr M))

theorem app_last (hr : r ≤ m) (M : Fin (m+1) → Fin (m+1) → Fin 3) :
    app hr M (Fin.last m) = pick (smp hr M) := update_self _ _ _

theorem app_of_ne (hr : r ≤ m) (M : Fin (m+1) → Fin (m+1) → Fin 3) {k : Fin (m+1)}
    (hk : k ≠ Fin.last m) : app hr M k = M k := update_of_ne hk _ _

theorem app_singular (hr : r ≤ m) {M : Fin (m+1) → Fin (m+1) → Fin 3} (h : Other (smp hr M)) :
    rk (app hr M) < m+1 := by
  obtain ⟨c, hc⟩ := (pick_spec h).1.2.1
  let x (k : Fin (m+1)) : ℝ := if h : (k:ℕ) < r then c ⟨k, h⟩ else if k = Fin.last m then -1 else 0
  have hxl : x (Fin.last m) = -1 := by
    simp only [x]
    rw [dite_eq_right (by simp; omega)]
    simp
  have hx : x ≠ 0 := fun h0 => by
    have := congrFun h0 (Fin.last m)
    rw [hxl] at this
    norm_num at this
  have hrel : (rowMat (flip3 (app hr M))).map (Int.castRingHom ℝ) *ᵥ x = 0 := by
    funext j
    simp only [mulVec, dotProduct, map_apply, rowMat, of_apply, flip3, eq_intCast, Pi.zero_apply]
    rw [Fin.sum_univ_castSucc, app_last, hxl]
    have h₁ : ∑ k : Fin m, (letter3 (app hr M k.castSucc j) : ℝ) * x k.castSucc =
        ∑ i : Fin r, c i * (letter3 (smp hr M i j) : ℝ) := by
      symm
      refine sum_of_injOn (fun i => Fin.castLE hr i) (fun a _ b _ h => Fin.castLE_injective hr h)
        (fun _ _ => mem_univ _) (fun k _ hk => ?_) fun i _ => ?_
      · have : ¬ (k:ℕ) < r := fun h => hk ⟨⟨k, h⟩, by simp, rfl⟩
        have hkl : k.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last k).ne
        simp only [x]
        rw [dite_eq_right (by simpa using this), ite_eq_right hkl, mul_zero]
      · have h₂ : (Fin.castLE hr i).castSucc = Fin.castLE (Nat.le_succ_of_le hr) i := rfl
        rw [h₂, app_of_ne hr M (castLE_ne_last hr i)]
        have h₃ : x (Fin.castLE (Nat.le_succ_of_le hr) i) = c i := by
          simp only [x]
          rw [dite_eq_left (show ((Fin.castLE (Nat.le_succ_of_le hr) i : Fin (m+1)) : ℕ) < r from i.2)]
          rfl
        rw [h₃, mul_comm]; rfl
    rw [h₁, hc j]; ring
  obtain ⟨z, hz, _, hzr⟩ := int_relation (flip3 (app hr M)) univ hx
    (fun j hj => absurd (mem_univ j) hj) hrel
  rw [← rk_flip]
  exact rk_lt_iff.mpr ⟨z, hz, hzr⟩

theorem lv_values {q : Lab n} {i : Fin n} (hi : i ∈ q.1) : lv q i = 1 ∨ lv q i = -1 := by
  simp only [lv, sv]; rw [ite_eq_left hi]; split <;> simp

theorem lv_zero {q : Lab n} {i : Fin n} (hi : i ∉ q.1) : lv q i = 0 := by
  by_contra h; exact hi (lv_ne.mp h)

/-- A prescription through the chosen vertex uses a padding row. -/
theorem uses_padding (hr : r ≤ m) {M : Fin (m+1) → Fin (m+1) → Fin 3} (h : Other (smp hr M))
    {q : Lab (m+1)} (hq : q ∈ Q (m+1) 2 ∪ Q (m+1) 4) (hlast : Fin.last m ∈ q.1)
    (hrel : Rel (flip3 (app hr M)) (lv q)) : ∃ k ∈ q.1, r ≤ (k:ℕ) ∧ k ≠ Fin.last m := by
  by_contra! hcon
  obtain ⟨⟨_, _, hrow⟩, htri⟩ := pick_spec h
  set y := pick (smp hr M) with hy
  let e : Fin r ↪ Fin (m+1) := Fin.castLEEmb (Nat.le_succ_of_le hr)
  let z (i : Fin r) : ℤ := lv q (e i)
  have hsum (j) : lv q (Fin.last m) * letter3 (y j) + dot3 z (flip3 (smp hr M) j) = 0 := by
    have h₁ := hrel j
    unfold dot3 at h₁ ⊢
    rw [← add_sum_erase _ _ (mem_univ (Fin.last m))] at h₁
    have h₂ : flip3 (app hr M) j (Fin.last m) = y j := congrFun (app_last hr M) j
    rw [h₂] at h₁
    refine Eq.trans ?_ h₁
    congr 1
    refine sum_of_injOn e (e.injective.injOn) (fun i _ => ?_) (fun k hk hk' => ?_) fun i _ => ?_
    · exact mem_coe.mpr (mem_erase.mpr ⟨castLE_ne_last hr i, mem_univ _⟩)
    · have hkl := ne_of_mem_erase hk
      have hkr : r ≤ (k:ℕ) := by
        by_contra hlt
        exact hk' ⟨⟨k, not_le.mp hlt⟩, by simp, rfl⟩
      rw [lv_zero fun hkq => hkl (hcon k hkq hkr), zero_mul]
    · have : flip3 (app hr M) j (e i) = flip3 (smp hr M) j i :=
        congrFun (app_of_ne hr M (castLE_ne_last hr i)) j
      rw [this]
  have hsz : sz z + 1 = q.1.card := by
    unfold sz
    rw [← card_map e]
    have : (univ.filter fun i => z i ≠ 0).map e = q.1.erase (Fin.last m) := by
      ext k
      simp only [Finset.mem_map, mem_filter, mem_univ, true_and, mem_erase, z, lv_ne]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨castLE_ne_last hr i, hi⟩
      · rintro ⟨hk, hkq⟩
        have hkr : (k:ℕ) < r := by
          by_contra hlt
          exact hk (hcon k hkq (not_lt.mp hlt))
        exact ⟨⟨k, hkr⟩, hkq, rfl⟩
    rw [this, card_erase_of_mem hlast]
    have := card_pos.mpr ⟨_, hlast⟩
    omega
  have hl := lv_values hlast
  have hll : lv q (Fin.last m) * lv q (Fin.last m) = 1 := by
    rcases hl with h | h <;> rw [h] <;> norm_num
  have hzabs (i) (hi : z i ≠ 0) : |z i| = 1 := by
    rcases lv_values (lv_ne.mp hi) with h | h
    · change |lv q (e i)| = 1; rw [h]; norm_num
    · change |lv q (e i)| = 1; rw [h]; norm_num
  rcases mem_union.mp hq with hq | hq
  · -- a pair
    have h2 := (mem_Q.mp hq).1
    obtain ⟨i, hi⟩ := card_eq_one.mp (show (univ.filter fun i => z i ≠ 0).card = 1 by
      change sz z = 1; omega)
    have hzi : z i ≠ 0 := by
      have : i ∈ univ.filter fun j => z j ≠ 0 := by rw [hi]; exact mem_singleton_self i
      exact (mem_filter.mp this).2
    have hdot (j) : dot3 z (flip3 (smp hr M) j) = z i * letter3 (smp hr M i j) := by
      unfold dot3
      refine sum_eq_single i (fun k _ hk => ?_) fun h => absurd (mem_univ _) h
      have : z k = 0 := by
        by_contra h
        have : k ∈ univ.filter fun j => z j ≠ 0 := mem_filter.mpr ⟨mem_univ _, h⟩
        rw [hi, mem_singleton] at this
        exact hk this
      rw [this, zero_mul]
    refine hrow i (-lv q (Fin.last m) * z i) ?_ fun j => ?_
    · rw [abs_mul, hzabs i hzi, abs_neg]
      rcases hl with h | h <;> rw [h] <;> norm_num
    · have h₁ := hsum j
      rw [hdot] at h₁
      linear_combination (lv q (Fin.last m)) * h₁ - letter3 (y j) * hll
  · -- a four
    have h4 := (mem_Q.mp hq).1
    obtain ⟨q', hq', a, ha, hqa⟩ := exists_lab (k := 3) (by norm_num) (show sz z = 3 by omega)
      one_pos hzabs
    have ha1 : |a| = 1 := by
      obtain ⟨j, hj, hj1, _⟩ := first_mem (by norm_num) hq'
      have h₁ := hqa j
      rw [hj1, mul_one] at h₁
      rw [← h₁]
      exact hzabs j (by rw [h₁]; exact ha)
    refine htri ⟨q', hq', -lv q (Fin.last m) * a, ?_, fun j => ?_⟩
    · rw [abs_mul, ha1, abs_neg]
      rcases hl with h | h <;> rw [h] <;> norm_num
    · have h₁ := hsum j
      have h₂ : dot3 z (flip3 (smp hr M) j) = a * dot3 (lv q') (flip3 (smp hr M) j) := by
        unfold dot3
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [hqa]; ring
      rw [h₂] at h₁
      linear_combination (lv q (Fin.last m)) * h₁ - letter3 (y j) * hll

/-! ## The prescribed cases -/

theorem mass_hits_app {ρ δ c : ℝ} (hl : Law (entry3 ρ δ)) (hc : ∀ a, entry3 ρ δ a ≤ c) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hr : r ≤ m) :
    mass (weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ)
      (fun M => Other (smp hr M) ∧ Hits (Q (m+1) 2 ∪ Q (m+1) 4) (app hr M)) ≤
        (10 * ((m+1:ℕ):ℝ)^0 * (((m+1:ℕ):ℝ)+1)^4) * (((m+1:ℕ):ℝ) + 2) * c^m := by
  have hrow := Law.weight (ι := Fin (m+1)) fun _ => hl
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hrow
  set W := weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ with hWdef
  have hcm : c^(m+1) ≤ c^m := pow_le_pow_of_le_one hc₀ hc₁ (Nat.le_succ m)
  have hne (q : Lab (m+1)) (hq : q ∈ Q (m+1) 2 ∪ Q (m+1) 4) : lv q ≠ 0 := by
    rcases mem_union.mp hq with h | h
    · exact lv_ne_zero (by norm_num) h
    · exact lv_ne_zero (by norm_num) h
  -- prescriptions among the original rows
  have p₁ (q : Lab (m+1)) (hq : q ∈ Q (m+1) 2 ∪ Q (m+1) 4) :
      mass W (fun M => Rel (flip3 M) (lv q)) ≤ c^m := by
    refine (le_of_eq (mass_columns fun y => dot3 (lv q) y = 0)).trans
      ((pow_le_pow_left₀ (mass_nonneg hrow.nonneg _) (mass_dot3_le hl hc hc₀ _ (hne q hq) 0) _).trans hcm)
  -- column prescriptions
  have p₂ (q : Lab (m+1)) (hq : q ∈ Q (m+1) 2 ∪ Q (m+1) 4) :
      mass W (fun M => ∀ a : Fin m, dot3 (lv q) (M ((Fin.last m).succAbove a)) = 0) ≤ c^m := by
    refine (le_of_eq (mass_drop hrow (Fin.last m) fun X => ∀ a, dot3 (lv q) (X a) = 0)).trans ?_
    refine (le_of_eq (mass_forall (fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ)
      fun _ y => dot3 (lv q) y = 0)).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (mass_nonneg hrow.nonneg _) (mass_dot3_le hl hc hc₀ _ (hne q hq) 0) _
  -- a padding row
  have p₃ (q : Lab (m+1)) (k : Fin (m+1)) :
      mass W (fun M => (k ∈ q.1 ∧ r ≤ (k:ℕ) ∧ k ≠ Fin.last m) ∧ Rel (flip3 (app hr M)) (lv q)) ≤ c^m := by
    by_cases hk : k ∈ q.1 ∧ r ≤ (k:ℕ) ∧ k ≠ Fin.last m
    · obtain ⟨hkq, hkr, hkl⟩ := hk
      have happ (M : Fin (m+1) → Fin (m+1) → Fin 3) (y : Fin (m+1) → Fin 3) :
          app hr (update M k y) = update (app hr M) k y := by
        unfold app
        rw [smp_update hr M hkr, update_comm hkl]
      have h := mass_fresh (fun _ : Fin (m+1) => hrow) k (fun _ => True)
        (fun M y => Rel (flip3 (app hr (update M k y))) (lv q)) (fun _ _ => Iff.rfl)
        (fun M y => by funext y'; rw [update_idem]) (c := c^(m+1)) fun M _ =>
          mass_unique (weight_word_le hl hc) (by positivity) _ fun y y' hy hy' => by
            funext j
            have h₁ := hy j
            have h₂ := hy' j
            rw [happ] at h₁ h₂
            have e (y : Fin (m+1) → Fin 3) : flip3 (update (app hr M) k y) j =
                update (flip3 (app hr M) j) k (y j) := by
              funext i
              unfold flip3
              by_cases hi : i = k
              · rw [hi, update_self, update_self]
              · rw [update_of_ne hi, update_of_ne hi]
            rw [e, dot3_update] at h₁ h₂
            have : lv q k * (letter3 (y j) - letter3 (y' j)) = 0 := by linear_combination h₁ - h₂
            exact letter3_injective (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (lv_ne.mpr hkq)))
      simp only [update_eq_self, true_and] at h
      refine (mass_mono hlaw.nonneg fun M hM => hM.2).trans (h.trans ?_)
      exact (mul_le_of_le_one_right (by positivity) (mass_le_one hlaw _)).trans hcm
    · refine le_trans (le_of_eq ?_) (show 0 ≤ c^m by positivity)
      exact sum_eq_zero fun M _ => ite_eq_right fun h => hk h.1
  refine (mass_mono hlaw.nonneg (F := fun M => ∃ q ∈ Q (m+1) 2 ∪ Q (m+1) 4,
    (Rel (flip3 M) (lv q) ∨ (∀ a : Fin m, dot3 (lv q) (M ((Fin.last m).succAbove a)) = 0)) ∨
      ∃ k ∈ (univ : Finset (Fin (m+1))), (k ∈ q.1 ∧ r ≤ (k:ℕ) ∧ k ≠ Fin.last m) ∧
        Rel (flip3 (app hr M)) (lv q)) fun M hM => ?_).trans ?_
  · obtain ⟨hO, q, hq, h | h⟩ := hM
    · refine ⟨q, hq, Or.inl (Or.inr fun a => ?_)⟩
      have := h ((Fin.last m).succAbove a)
      rwa [app_of_ne hr M (Fin.succAbove_ne _ _)] at this
    · by_cases hlast : Fin.last m ∈ q.1
      · obtain ⟨k, hk, hk', hk''⟩ := uses_padding hr hO hq hlast h
        exact ⟨q, hq, Or.inr ⟨k, mem_univ _, ⟨hk, hk', hk''⟩, h⟩⟩
      · refine ⟨q, hq, Or.inl (Or.inl fun j => ?_)⟩
        have h₁ := h j
        unfold dot3 at h₁ ⊢
        rw [← h₁]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i = Fin.last m
        · rw [hi, lv_zero hlast, zero_mul, zero_mul]
        · have : flip3 (app hr M) j i = flip3 M j i := congrFun (app_of_ne hr M hi) j
          rw [this]
  · refine (mass_exists_mem_le_card hlaw.nonneg _ _ (c := (((m+1:ℕ):ℝ) + 2) * c^m) fun q hq => ?_).trans ?_
    · have h₁ := mass_or_le hlaw.nonneg (fun M => Rel (flip3 M) (lv q) ∨
        (∀ a : Fin m, dot3 (lv q) (M ((Fin.last m).succAbove a)) = 0))
        (fun M => ∃ k ∈ (univ : Finset (Fin (m+1))), (k ∈ q.1 ∧ r ≤ (k:ℕ) ∧ k ≠ Fin.last m) ∧
          Rel (flip3 (app hr M)) (lv q))
      have h₂ := mass_or_le hlaw.nonneg (fun M => Rel (flip3 M) (lv q))
        (fun M => ∀ a : Fin m, dot3 (lv q) (M ((Fin.last m).succAbove a)) = 0)
      have h₃ := mass_exists_mem_le_card hlaw.nonneg (univ : Finset (Fin (m+1)))
        (fun k M => (k ∈ q.1 ∧ r ≤ (k:ℕ) ∧ k ≠ Fin.last m) ∧ Rel (flip3 (app hr M)) (lv q))
        (c := c^m) fun k _ => p₃ q k
      rw [card_univ, Fintype.card_fin] at h₃
      linarith [p₁ q hq, p₂ q hq]
    · rw [pow_zero, mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_right (card_Q_le (m+1)) (by positivity)

/-- The chosen vertex as a fresh row. -/
theorem mass_fresh_vertex {ρ δ w : ℝ} (hW : Win w ρ δ) (hw : w ≤ 1/1000) (hr : r ≤ m) :
    (1/2 - 2*w)^(m+1) * mass (weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ)
      (fun M => Other (smp hr M) ∧ ¬ Hits (Q (m+1) 2 ∪ Q (m+1) 4) (app hr M)) ≤
    mass (weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ)
      (fun M => rk M < m+1 ∧ ¬ Hits (Q (m+1) 2 ∪ Q (m+1) 4) M) := by
  have hl := hW.law (by linarith)
  have hrow := Law.weight (ι := Fin (m+1)) fun _ => hl
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hrow
  have hw₀ : 0 ≤ w := hW.1.trans hW.2.1
  have hsmp (M : Fin (m+1) → Fin (m+1) → Fin 3) (y : Fin (m+1) → Fin 3) :
      smp hr (update M (Fin.last m) y) = smp hr M := smp_update hr M (by simpa using hr) y
  have happ (M : Fin (m+1) → Fin (m+1) → Fin 3) (y : Fin (m+1) → Fin 3) :
      app hr (update M (Fin.last m) y) = app hr M := by
    unfold app; rw [hsmp, update_idem]
  have hlow (a : Fin 3) (ha : a ≠ 0) : 1/2 - 2*w ≤ entry3 ρ δ a := by
    obtain ⟨h₁, h₂, h₃⟩ := hW
    have h₄ := abs_le.mp h₃
    fin_cases a
    · exact absurd rfl ha
    · change _ ≤ (1-ρ)*(1/2+δ); nlinarith
    · change _ ≤ (1-ρ)*(1/2-δ); nlinarith
  have h := mass_fresh_ge (fun _ : Fin (m+1) => hrow) (Fin.last m)
    (fun M => Other (smp hr M) ∧ ¬ Hits (Q (m+1) 2 ∪ Q (m+1) 4) (app hr M))
    (fun M y => y = pick (smp hr M)) (fun M y => by rw [hsmp, happ]) (fun M y => by rw [hsmp])
    (c := (1/2 - 2*w)^(m+1)) fun M _ => by
      have h₁ : mass (weight fun _ : Fin (m+1) => entry3 ρ δ) (fun y => y = pick (smp hr M)) =
          weight (fun _ : Fin (m+1) => entry3 ρ δ) (pick (smp hr M)) := by
        unfold mass
        exact (sum_eq_single _ (fun a _ ha => ite_eq_right ha) fun h => absurd (mem_univ _) h).trans
          (ite_eq_left rfl)
      rw [h₁]
      unfold weight
      calc (1/2 - 2*w)^(m+1) = ∏ _j : Fin (m+1), (1/2 - 2*w) := by simp
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by linarith) fun j _ => hlow _ (pick_ne _ j)
  refine h.trans (mass_mono hlaw.nonneg fun M hM => ?_)
  obtain ⟨⟨hO, hH⟩, hM⟩ := hM
  have : app hr M = M := by unfold app; rw [← hM, update_eq_self]
  have hs := app_singular hr hO
  rw [this] at hs hH
  exact ⟨hs, hH⟩

end FiniteMath.SecondTerm
end
