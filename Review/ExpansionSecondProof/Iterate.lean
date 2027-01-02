module

public import Review.ExpansionSecondProof.Short

@[expose] public section

/-! # The marked replacement and the charge to the last original column -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight marked hasMark many_steps)

variable {m : ℕ}

/-- The columns of one array. -/
abbrev Arr (m : ℕ) := Fin (m+1) → Fin m → Fin 5
/-- Possible orders: every eligible order is at most the bound on a minor. -/
abbrev Ord (m : ℕ) := Fin ((2*m)^m + 1)

/-- The matrices on which marks are counted. -/
def Ok (L : ℕ) (x : Arr m) : Prop := FullRow (tr x) ∧ NoShort L (tr x)

/-- The row v annihilates one column modulo q. -/
def hit (q : ℕ) (v : Fin m → ℤ) (y : Fin m → Fin 5) : Prop := (q : ℤ) ∣ dot v y

/-- The mark q at the array x. -/
def Mark (L : ℕ) (fits : ℕ → (Fin m → ℤ) → Prop) (q : ℕ) (x : Arr m) : Prop :=
  hasMark (Ok L) fits hit q x

def Bad (D L : ℕ) (ε : ℝ) (fits : ℕ → (Fin m → ℤ) → Prop) (q : ℕ) (x : Arr m) : Prop :=
  Mark L fits q x ∧ Stuck D L ε (tr x)

/-- Expected number of marks. -/
def marks (w : Fin (m+1) → (Fin m → Fin 5) → ℝ) (E : ℕ → Arr m → Prop) : ℝ :=
  marked (Q := Ord m) w fun q => E q

theorem marks_le_count {w : Fin (m+1) → (Fin m → Fin 5) → ℝ} (hw : ∀ i, Law (w i))
    (E : ℕ → Arr m → Prop) (G : Arr m → Prop) (hG : ∀ q x, E q x → G x) {K : ℝ}
    (hK : ∀ x, G x → ∀ T : Finset ℕ, (∀ q ∈ T, E q x) → (T.card : ℝ) ≤ K) :
    marks w E ≤ K * mass (weight w) G := by
  have hW := Law.weight hw
  unfold marks marked mass
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : G x
  · rw [← sum_filter, sum_const, nsmul_eq_mul, ite_eq_left hx]
    apply mul_le_mul_of_nonneg_right _ (hW.nonneg x)
    have h := hK x hx ((univ.filter fun q : Ord m => E q x).image Fin.val) (by
      intro q hq
      obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hq').2)
    rwa [card_image_of_injective _ Fin.val_injective] at h
  · rw [ite_eq_right hx, mul_zero]
    apply le_of_eq
    exact sum_eq_zero fun q _ => ite_eq_right fun h => hx (hG q x h)

theorem col_tr (x : Arr m) (j : Fin (m+1)) : col (tr x) j = x j := rfl

theorem minorZ_update (x : Arr m) (i : Fin (m+1)) (y : Fin m → Fin 5) :
    minorZ (tr (update x i y)) i = minorZ (tr x) i :=
  minorZ_congr fun j hj => by rw [col_tr, col_tr, update_of_ne hj]

theorem Can.minor {q : ℕ} {x : Arr m} {i : Fin (m+1)} (hx : FullRow (tr x))
    (h : Can q (tr x) i) : minorZ (tr x) i ≠ 0 := by
  obtain ⟨⟨k, hk, hki⟩, _⟩ := h
  exact minor_ne_zero hx hk hki

/-- Witnesses are primitive and the orders are in the list. -/
structure Fair (D : ℕ) (fits : ℕ → (Fin m → ℤ) → Prop) : Prop where
  prim : ∀ q v, fits q v → PrimZ q v
  large : ∀ q v, fits q v → Large D m q

/-- The bound used for the number of orders at one minor. -/
def FewOrders (D m : ℕ) (K : ℝ) : Prop :=
  ∀ (B : Fin m → Fin (m+1) → Fin 5) (i : Fin (m+1)), minorZ B i ≠ 0 → ∀ T : Finset ℕ,
    (∀ q ∈ T, Large D m q ∧ (q : ℤ) ∣ minorZ B i) → (T.card : ℝ) ≤ K

theorem marks_bad_le {D L : ℕ} {ε K : ℝ} {fits : ℕ → (Fin m → ℤ) → Prop} (hf : Fair D fits)
    (hK : FewOrders D m K) {w : Fin (m+1) → (Fin m → Fin 5) → ℝ} (hw : ∀ i, Law (w i)) :
    marks w (Bad D L ε fits) ≤ K * mass (weight w) (fun x => Stuck D L ε (tr x)) := by
  refine marks_le_count hw _ _ (fun q x h => h.2) fun x hx T hT => ?_
  obtain ⟨i, hi⟩ := exists_minor hx.1
  refine hK _ i hi T fun q hq => ?_
  obtain ⟨⟨_, v, hv, hh⟩, _⟩ := hT q hq
  exact ⟨hf.large q v hv, dvd_minor (hf.prim q v hv) fun j _ => hh j⟩

/-- The mass of marks is bounded by one test on a removable original column. -/
theorem marks_last {D L : ℕ} {ε K b : ℝ} {fits : ℕ → (Fin m → ℤ) → Prop} (hf : Fair D fits)
    (hK : FewOrders D m K) (hK₀ : 0 ≤ K) (hb : 0 ≤ b) {w : Fin (m+1) → (Fin m → Fin 5) → ℝ}
    (hw : ∀ i, Law (w i)) (I : Finset (Fin (m+1))) (hI : ε * m < I.card)
    (hhi : ∀ i ∈ I, ∀ q v, fits q v → mass (w i) (hit q v) ≤ b) :
    marks w (Mark L fits) ≤ marks w (Bad D L ε fits) + I.card * (K * b) := by
  have hW := Law.weight hw
  -- the necessary conditions on the other columns
  let G (i : Fin (m+1)) (q : ℕ) (x : Arr m) : Prop :=
    minorZ (tr x) i ≠ 0 ∧ ∃ v, fits q v ∧ ∀ j, j ≠ i → hit q v (x j)
  let T (i : Fin (m+1)) (q : ℕ) (x : Arr m) (y : Fin m → Fin 5) : Prop :=
    ∃ h : ∃ v, fits q v ∧ ∀ j, j ≠ i → hit q v (x j), hit q h.choose y
  have hupd (i : Fin (m+1)) (q : ℕ) (x : Arr m) (y : Fin m → Fin 5) :
      (fun v => fits q v ∧ ∀ j, j ≠ i → hit q v (update x i y j)) =
        fun v => fits q v ∧ ∀ j, j ≠ i → hit q v (x j) := by
    funext v
    have : (∀ j, j ≠ i → hit q v (update x i y j)) ↔ ∀ j, j ≠ i → hit q v (x j) :=
      forall₂_congr fun j hj => by rw [update_of_ne hj]
    rw [this]
  have h₁ (i : Fin (m+1)) (hi : i ∈ I) (q : ℕ) :
      mass (weight w) (fun x => G i q x ∧ T i q x (x i)) ≤ b * mass (weight w) (G i q) := by
    apply mass_fresh hw
    · intro x y
      simp only [G]
      rw [minorZ_update, hupd i q x y]
    · intro x y
      simp only [T]
      rw [hupd i q x y]
    · intro x hx
      refine (mass_mono (hw i).nonneg fun y hy => ?_).trans
        (hhi i hi q hx.2.choose hx.2.choose_spec.1)
      exact hy.choose_spec
  have h₂ (i : Fin (m+1)) : marks w (G i) ≤ K := by
    refine (marks_le_count hw _ (fun x => minorZ (tr x) i ≠ 0) (fun q x h => h.1)
      fun x hx T hT => ?_).trans (mul_le_of_le_one_right hK₀ (mass_le_one hW _))
    refine hK _ i hx T fun q hq => ?_
    obtain ⟨_, v, hv, hh⟩ := hT q hq
    exact ⟨hf.large q v hv, dvd_minor (hf.prim q v hv) hh⟩
  have h₃ (q : ℕ) : mass (weight w) (Mark L fits q) ≤ mass (weight w) (Bad D L ε fits q) +
      ∑ i ∈ I, b * mass (weight w) (G i q) := by
    refine (mass_mono hW.nonneg (F := fun x => Bad D L ε fits q x ∨
      ∃ i ∈ I, G i q x ∧ T i q x (x i)) fun x hx => ?_).trans ?_
    · by_cases hs : Stuck D L ε (tr x)
      · exact Or.inl ⟨hx, hs⟩
      right
      obtain ⟨hok, v, hv, hh⟩ := hx
      have hcount : ((univ.filter fun j => ¬ Can q (tr x) j).card : ℝ) ≤ ε * m := by
        by_contra! hc
        exact hs ⟨hok.1, hok.2, q, hf.large q v hv, ⟨v, hf.prim q v hv, hh⟩, hc⟩
      obtain ⟨i, hi, hcan⟩ : ∃ i ∈ I, Can q (tr x) i := by
        by_contra! hc
        have : I ⊆ univ.filter fun j => ¬ Can q (tr x) j := fun i hi =>
          mem_filter.mpr ⟨mem_univ _, hc i hi⟩
        have : (I.card : ℝ) ≤ ((univ.filter fun j => ¬ Can q (tr x) j).card : ℝ) := by
          exact_mod_cast card_le_card this
        linarith
      have hex : ∃ v, fits q v ∧ ∀ j, j ≠ i → hit q v (x j) := ⟨v, hv, fun j _ => hh j⟩
      exact ⟨i, hi, ⟨hcan.minor hok.1, hex⟩, hex, hcan.2 _ hex.choose_spec.2⟩
    · refine (mass_or_le hW.nonneg _ _).trans (add_le_add le_rfl ?_)
      exact (mass_exists_mem_le hW.nonneg I _).trans (sum_le_sum fun i hi => h₁ i hi q)
  calc marks w (Mark L fits)
      ≤ ∑ q : Ord m, (mass (weight w) (Bad D L ε fits q) + ∑ i ∈ I, b * mass (weight w) (G i q)) :=
        sum_le_sum (s := univ) fun (q : Ord m) _ => h₃ q
    _ = marks w (Bad D L ε fits) + ∑ i ∈ I, b * marks w (G i) := by
        rw [sum_add_distrib, sum_comm]
        simp only [← mul_sum]
        rfl
    _ ≤ marks w (Bad D L ε fits) + ∑ _i ∈ I, b * K :=
        add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₂ i) hb)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- The array law with the columns in S replaced. -/
def mixed (o ν : (Fin m → Fin 5) → ℝ) (S : Finset (Fin (m+1))) :
    Fin (m+1) → (Fin m → Fin 5) → ℝ := fun j => if j ∈ S then ν else o

theorem mixed_insert (o ν : (Fin m → Fin 5) → ℝ) (S : Finset (Fin (m+1))) (i : Fin (m+1)) :
    update (mixed o ν S) i ν = mixed o ν (insert i S) := by
  funext j
  unfold mixed
  by_cases h : j = i
  · rw [h, update_self, ite_eq_left (mem_insert_self _ _)]
  · rw [update_of_ne h]; simp [h]

theorem law_mixed {o ν : (Fin m → Fin 5) → ℝ} (ho : Law o) (hν : Law ν)
    (S : Finset (Fin (m+1))) (j : Fin (m+1)) : Law (mixed o ν S j) := by
  unfold mixed; split <;> assumption

/-- One step of the recursion. -/
theorem marks_step {D L : ℕ} {ε a b c e r τ : ℝ} {fits : ℕ → (Fin m → ℤ) → Prop}
    (hf : Fair D fits) {o ν : (Fin m → Fin 5) → ℝ} (ho : Law o) (hν : Law ν)
    (S : Finset (Fin (m+1))) (hb : 0 ≤ b)
    (hlo : ∀ q v, fits q v → a ≤ mass ν (hit q v)) (hhi : ∀ q v, fits q v → mass o (hit q v) ≤ b)
    (hc : ∀ y, ν y ≤ c) (hca : (m+1)^L * (5^L * c) < a)
    (hS : ε * m < (Sᶜ).card)
    (hr : b * (Sᶜ).card ≤ r * ((a - (m+1)^L * (5^L * c)) * ((Sᶜ).card - ε * m)))
    (he : marks (mixed o ν S) (Bad D L ε fits) ≤ e)
    (hτ : ∀ i ∉ S, marks (mixed o ν (insert i S)) (Mark L fits) ≤ τ) (hτ₀ : 0 ≤ τ) :
    marks (mixed o ν S) (Mark L fits) ≤ r * τ + e := by
  set d := (m+1 : ℝ)^L * (5^L * c)
  have hw := law_mixed ho hν S
  have h := many_steps (Q := Ord m) (V := Fin m → ℤ) (mixed o ν S) ν Sᶜ (Ok L) (fun q => fits q)
    (fun q => hit q) (fun q x i => Can q (tr x) i) (fun q => Bad D L ε fits q) a b d
    ((Sᶜ).card - ε * m) (fun j => (hw j).nonneg) hν.nonneg hca.le (by linarith)
    ?_ (fun q v => hlo q v) ?_ ?_ ?_
  · simp only [mixed_insert] at h
    have h₁ : b * ∑ i ∈ Sᶜ, marked (Q := Ord m) (mixed o ν (insert i S))
        (hasMark (Ok L) (fun q => fits q) fun q => hit q) ≤ b * ((Sᶜ).card * τ) := by
      apply mul_le_mul_of_nonneg_left _ hb
      refine (sum_le_card_nsmul _ _ τ fun i hi => hτ i (mem_compl.mp hi)).trans_eq ?_
      rw [nsmul_eq_mul]
    have h₂ := h.trans h₁
    change (a - d) * ((Sᶜ).card - ε * m) * (marks (mixed o ν S) (Mark L fits) -
      marks (mixed o ν S) (Bad D L ε fits)) ≤ _ at h₂
    set A := (a - d) * ((Sᶜ).card - ε * m)
    have hA : 0 < A := mul_pos (by linarith) (by linarith)
    have h₃ : A * (marks (mixed o ν S) (Mark L fits) - marks (mixed o ν S) (Bad D L ε fits)) ≤
        A * (r * τ) := by
      refine h₂.trans ?_
      have := mul_le_mul_of_nonneg_right hr hτ₀
      linarith
    have := le_of_mul_le_mul_left h₃ hA
    linarith
  · intro q x hx hbad
    have hcount : ((univ.filter fun j => ¬ Can q (tr x) j).card : ℝ) ≤ ε * m := by
      by_contra! hc
      obtain ⟨hok, v, hv, hh⟩ := id hx
      exact hbad ⟨hx, hok.1, hok.2, q, hf.large q v hv, ⟨v, hf.prim q v hv, hh⟩, hc⟩
    have h₁ : (Sᶜ).card ≤ ((Sᶜ).filter fun j => Can q (tr x) j).card +
        (univ.filter fun j => ¬ Can (q : ℕ) (tr x) j).card := by
      rw [← card_filter_add_card_filter_not (s := Sᶜ) (fun j => Can (q : ℕ) (tr x) j)]
      exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ (subset_univ _))) _
    have h₂ : ((Sᶜ).card : ℝ) ≤ (((Sᶜ).filter fun j => Can q (tr x) j).card : ℝ) +
        ((univ.filter fun j => ¬ Can (q : ℕ) (tr x) j).card : ℝ) := by exact_mod_cast h₁
    linarith
  · intro i hi q v hv
    have : mixed o ν S i = o := ite_eq_right (mem_compl.mp hi)
    rw [this]
    exact hhi q v hv
  · intro i _ q x hx hcan
    refine (mass_mono hν.nonneg fun y hy hns => ?_).trans
      ((mass_new_short hν.nonneg hc x hx.1.2 i).trans_eq (by push_cast; rfl))
    apply hy
    refine ⟨fullRow_of_minor (i := i) ?_, hns⟩
    rw [minorZ_update]
    exact hcan.minor hx.1.1
  · intro i _ q x _ hcan v _ hh
    exact hcan.2 v hh

/-- The recursion down to the original array. -/
theorem marks_iterate {D L J : ℕ} {ε a b c e r τ : ℝ} {fits : ℕ → (Fin m → ℤ) → Prop}
    (hf : Fair D fits) {o ν : (Fin m → Fin 5) → ℝ} (ho : Law o) (hν : Law ν) (hb : 0 ≤ b)
    (hlo : ∀ q v, fits q v → a ≤ mass ν (hit q v)) (hhi : ∀ q v, fits q v → mass o (hit q v) ≤ b)
    (hc : ∀ y, ν y ≤ c) (hca : (m+1)^L * (5^L * c) < a)
    (hS : ∀ S : Finset (Fin (m+1)), S.card < J → ε * m < (Sᶜ).card ∧
      b * (Sᶜ).card ≤ r * ((a - (m+1)^L * (5^L * c)) * ((Sᶜ).card - ε * m)))
    (he₀ : 0 ≤ e) (he : ∀ S : Finset (Fin (m+1)), marks (mixed o ν S) (Bad D L ε fits) ≤ e)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hτ₀ : 0 ≤ τ)
    (hτ : ∀ S : Finset (Fin (m+1)), S.card = J → marks (mixed o ν S) (Mark L fits) ≤ τ) :
    ∀ n, ∀ S : Finset (Fin (m+1)), S.card + n = J →
      marks (mixed o ν S) (Mark L fits) ≤ r ^ n * τ + n * e := by
  intro n
  induction n with
  | zero =>
    intro S h
    simpa using hτ S (by omega)
  | succ n ih =>
    intro S h
    obtain ⟨h₁, h₂⟩ := hS S (by omega)
    have h₃ := marks_step hf ho hν S hb hlo hhi hc hca h₁ h₂ (he S) (τ := r ^ n * τ + n * e)
      (fun i hi => ih _ (by rw [card_insert_of_notMem hi]; omega)) (by positivity)
    refine h₃.trans ?_
    have h₄ : r * (n * e) ≤ n * e := mul_le_of_le_one_left (by positivity) hr₁
    push_cast
    rw [pow_succ]
    linarith

/-- Transposition of a product law with one letter law per column. -/
theorem mass_transpose (l : Fin (m+1) → Fin 5 → ℝ) (E : (Fin m → Fin (m+1) → Fin 5) → Prop) :
    mass (weight fun j : Fin (m+1) => weight fun _ : Fin m => l j) (fun x => E (tr x)) =
      mass (weight fun _ : Fin m => weight l) E := by
  unfold mass
  rw [← Equiv.sum_comp (Equiv.piComm fun (_ : Fin (m+1)) (_ : Fin m) => Fin 5)
    (fun B => if E B then weight (fun _ : Fin m => weight l) B else 0)]
  refine sum_congr rfl fun x _ => ?_
  have : weight (fun j : Fin (m+1) => weight fun _ : Fin m => l j) x =
      weight (fun _ : Fin m => weight l) (tr x) := by
    unfold weight
    exact prod_comm
  rw [this]
  rfl

/-- The exceptional event for mixed arrays. -/
theorem mass_stuck_mixed {D L : ℕ} {ε : ℝ} {l : Fin (m+1) → Fin 5 → ℝ}
    {w : Fin (m+1) → (Fin m → Fin 5) → ℝ} (hw : ∀ i, Law (w i))
    (h : ∀ j y, w j y ≤ Real.exp (1/((m:ℝ)+1)) * weight (fun _ : Fin m => l j) y)
    (hl : mass (weight fun _ : Fin m => weight l) (Stuck D L ε) ≤ Real.exp (-(3*m))) :
    mass (weight w) (fun x => Stuck D L ε (tr x)) ≤ Real.exp 1 * Real.exp (-(3*m)) := by
  have h₁ := weight_dominate (v := fun j => weight fun _ : Fin m => l j)
    (fun i => (hw i).nonneg) h
  refine (mass_dominate h₁ _).trans ?_
  rw [mass_transpose l]
  have : Real.exp (1/((m:ℝ)+1)) ^ Fintype.card (Fin (m+1)) = Real.exp 1 := by
    rw [Fintype.card_fin, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le

end FiniteMath.SecondTerm
end
