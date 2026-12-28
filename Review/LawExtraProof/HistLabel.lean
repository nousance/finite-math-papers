module

public import Review.LawExtraProof.HistBlock
public import FiniteMath.FiniteLaw.JSSConditionalSampler
public import FiniteMath.FiniteLaw.JSSMultiplicityFinal

@[expose] public section

/-! The canonical zero and proportional events under prescribed letter counts. -/

noncomputable section
namespace FiniteMath.LawHistogram
open Finset Filter Matrix JSS.Multiplicity
open scoped Classical Nat Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {n : ℕ}

def count (X : Matrix (Fin n) (Fin n) ι) (x : ι) : ℕ := #{p : Fin n × Fin n | X p.1 p.2 = x}

def prescribed (N : ι → ℕ) (E : Matrix (Fin n) (Fin n) ι → Prop) : ℝ :=
  (#{X : Matrix (Fin n) (Fin n) ι | (∀ x, count X x = N x) ∧ E X} : ℝ) /
    #{X : Matrix (Fin n) (Fin n) ι | ∀ x, count X x = N x}

def toMatrix : (Cells n → ι) ≃ Matrix (Fin n) (Fin n) ι where
  toFun f := Matrix.of fun i j => f (i, j)
  invFun X p := X p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] in
theorem count_toMatrix (f : Cells n → ι) : count (toMatrix f) = hist f := rfl

theorem prescribed_eq_share (N : ι → ℕ) (E : Matrix (Fin n) (Fin n) ι → Prop) :
    prescribed N E = share N fun f => E (toMatrix f) := by
  unfold prescribed share
  congr 2
  · refine (card_equiv toMatrix fun f => ?_).symm
    simp only [mem_filter, mem_univ, true_and, count_toMatrix, funext_iff]
  · refine (card_equiv toMatrix fun f => ?_).symm
    simp only [words, mem_filter, mem_univ, true_and, count_toMatrix, funext_iff]

/-! ## Comparison with independent entries -/

abbrev Mat (n : ℕ) (ι : Type) := Matrix (Fin n) (Fin n) ι

def total (w : ι → ℝ) (E : Mat n ι → Prop) : ℝ := JSS.Conditional.mass (JSS.Sparse.weight w) E

def Counts (N : ι → ℕ) (X : Mat n ι) : Prop := ∀ x, count X x = N x

theorem weight_counts (w : ι → ℝ) {N : ι → ℕ} {X : Mat n ι} (h : Counts N X) :
    JSS.Sparse.weight w X = ∏ x, w x ^ N x := by
  have h1 : JSS.Sparse.weight w X = ∏ q : Cells n, w (X q.1 q.2) := by
    rw [Fintype.prod_prod_type]
    rfl
  rw [h1, ← prod_hist w fun q : Cells n => X q.1 q.2]
  exact prod_congr rfl fun x _ => by rw [← h x]; rfl

theorem mass_eq_sum {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (E : Ω → Prop) (T : Finset Ω)
    (hT : ∀ x, x ∈ T ↔ E x) : JSS.Conditional.mass μ E = ∑ x ∈ T, μ x := by
  unfold JSS.Conditional.mass
  rw [← univ_inter T, ← sum_ite_mem]
  exact sum_congr rfl fun x _ => ite_congr (propext (hT x).symm) (fun _ => rfl) fun _ => rfl

theorem total_counts (w : ι → ℝ) (N : ι → ℕ) (E : Mat n ι → Prop) :
    total w (fun X => Counts N X ∧ E X) =
      #{X : Mat n ι | (∀ x, count X x = N x) ∧ E X} * ∏ x, w x ^ N x := by
  unfold total
  rw [mass_eq_sum _ _ {X : Mat n ι | (∀ x, count X x = N x) ∧ E X} fun X => by
    rw [mem_filter]; exact and_iff_right (mem_univ X), ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun X hX => weight_counts w (mem_filter.1 hX).2.1

theorem total_all (w : ι → ℝ) (N : ι → ℕ) :
    total w (fun X : Mat n ι => Counts N X) = #(words (Cells n) N) * ∏ x, w x ^ N x := by
  have h := total_counts (n := n) w N fun _ => True
  simp only [and_true] at h
  rw [h]
  congr 2
  refine (card_equiv toMatrix fun f => ?_).symm
  simp only [words, mem_filter, mem_univ, true_and, count_toMatrix, funext_iff]

theorem prescribed_mul (w : ι → ℝ) {N : ι → ℕ} (hN : ∑ x, N x = n ^ 2)
    (E : Mat n ι → Prop) :
    prescribed N E * total w (fun X : Mat n ι => Counts N X) = total w (fun X => Counts N X ∧ E X) := by
  have h0 : (0 : ℝ) < #(words (Cells n) N) := by
    exact_mod_cast card_words_pos (by rw [hN, card_cells])
  have h1 : (#{X : Mat n ι | ∀ x, count X x = N x} : ℝ) = #(words (Cells n) N) := by
    congr 1
    refine (card_equiv toMatrix fun f => ?_).symm
    simp only [words, mem_filter, mem_univ, true_and, count_toMatrix, funext_iff]
  rw [total_counts, total_all, prescribed, h1]
  field_simp

theorem total_counts_pos {w : ι → ℝ} (hw : ∀ x, 0 < w x) {N : ι → ℕ} (hN : ∑ x, N x = n ^ 2) :
    0 < total w (fun X : Mat n ι => Counts N X) := by
  rw [total_all]
  refine mul_pos ?_ (prod_pos fun x _ => pow_pos (hw x) _)
  exact_mod_cast card_words_pos (by rw [hN, card_cells])

theorem total_mono {w : ι → ℝ} (hw : ∀ x, 0 < w x) {E E' : Mat n ι → Prop} (h : ∀ X, E X → E' X) :
    total w E ≤ total w E' :=
  JSS.Conditional.mass_mono (fun X => (JSS.Sparse.weight_pos hw X).le) h

theorem prescribed_mono {w : ι → ℝ} (hw : ∀ x, 0 < w x) {N : ι → ℕ} (hN : ∑ x, N x = n ^ 2)
    {E E' : Mat n ι → Prop} (h : ∀ X, E X → E' X) : prescribed N E ≤ prescribed N E' := by
  refine le_of_mul_le_mul_right ?_ (total_counts_pos hw hN)
  rw [prescribed_mul w hN, prescribed_mul w hN]
  exact total_mono hw fun X hX => ⟨hX.1, h X hX.2⟩

theorem prescribed_split {w : ι → ℝ} (hw : ∀ x, 0 < w x) {N : ι → ℕ} (hN : ∑ x, N x = n ^ 2)
    {E E' : Mat n ι → Prop} (h : ∀ X, E' X → E X) :
    prescribed N E = prescribed N E' + prescribed N fun X => E X ∧ ¬E' X := by
  refine mul_right_cancel₀ (total_counts_pos hw hN).ne' ?_
  rw [add_mul, prescribed_mul w hN, prescribed_mul w hN, prescribed_mul w hN]
  have := JSS.Conditional.mass_split (JSS.Sparse.weight w) (E := fun X : Mat n ι => Counts N X ∧ E X)
    (E' := fun X => Counts N X ∧ E' X) fun X hX => ⟨hX.1, h X hX.2⟩
  unfold total
  rw [this]
  congr 2
  funext X
  exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1.1, h1.2, fun h3 => h2 ⟨h1.1, h3⟩⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun h4 => h3 h4.2⟩⟩

/-- Prescribed counts enlarge a probability by at most a small exponential. -/
theorem prescribed_le_total {w : ι → ℝ} (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) {B η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N →
      Real.exp (-η * n) ≤ total w (fun X : Mat n ι => Counts N X) ∧
      ∀ E : Mat n ι → Prop, prescribed N E ≤ total w E * Real.exp (η * n) := by
  filter_upwards [counts_not_rare hw hs (B := B) hη] with n h N hN
  have h1 : Real.exp (-η * n) ≤ total w (fun X : Mat n ι => Counts N X) := by
    rw [total_all]
    exact h N hN (Cells n) (card_cells n)
  refine ⟨h1, fun E => ?_⟩
  have h2 := total_counts_pos (n := n) hw hN.1
  have h3 : prescribed N E ≤ total w E / total w (fun X : Mat n ι => Counts N X) := by
    rw [le_div_iff₀ h2, prescribed_mul w hN.1]
    exact total_mono hw fun X hX => hX.2
  refine h3.trans ?_
  have h4 : 0 ≤ total w E := JSS.Conditional.mass_nonneg (fun X => (JSS.Sparse.weight_pos hw X).le) _
  rw [div_le_iff₀ h2]
  calc total w E = total w E * Real.exp (η * n) * Real.exp (-η * n) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ _ := by gcongr

/-! ## The labels -/

def zeroUnit (a : ι → F) (x : ι) : ℝ := if a x = 0 then 1 else 0

def zeroMass (a : ι → F) (w : ι → ℝ) : ℝ := ∑ x, if a x = 0 then w x else 0

def zeroTerm (a : ι → F) (w : ι → ℝ) (k n : ℕ) (N : ι → ℕ) : ℝ :=
  zeroMass a w ^ (k * n) * Real.exp (expo w k (dev w n N) fun x => k * zeroUnit a x)

def blockTerm (w : ι → ℝ) (k n : ℕ) (N : ι → ℕ) : ℝ :=
  (∑ x, w x ^ (k + 1)) ^ n * Real.exp (expo w (k + 1) (dev w n N) fun x => (k + 1 : ℕ) * tilt w (k + 1) x)

theorem prescribed_false (N : ι → ℕ) {E : Mat n ι → Prop} (h : ∀ X, ¬E X) : prescribed N E = 0 := by
  unfold prescribed
  rw [filter_false_of_mem fun X _ hX => h X hX.2]
  simp

theorem prescribed_transpose (N : ι → ℕ) (E : Mat n ι → Prop) :
    prescribed N (fun X => E Xᵀ) = prescribed N E := by
  have hc (X : Mat n ι) (x : ι) : count Xᵀ x = count X x :=
    card_equiv (Equiv.prodComm _ _) fun p => by
      rw [mem_filter, mem_filter]
      exact and_congr (by simp) Iff.rfl
  unfold prescribed
  congr 2
  refine card_bij' (fun X _ => Xᵀ) (fun X _ => Xᵀ) ?_ ?_ ?_ ?_
  · intro X hX
    have h := (mem_filter.1 hX).2
    exact mem_filter.2 ⟨mem_univ _, fun x => (hc X x).trans (h.1 x), h.2⟩
  · intro X hX
    have h := (mem_filter.1 hX).2
    exact mem_filter.2 ⟨mem_univ _, fun x => (hc X x).trans (h.1 x), h.2⟩
  · exact fun X _ => transpose_transpose X
  · exact fun X _ => transpose_transpose X

theorem zero_label {a : ι → F} (ha : Function.Injective a) {w : ι → ℝ} (hw : ∀ x, 0 < w x) {B : ℝ}
    (hB : 0 ≤ B) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (G : Finset F) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N → ∀ (b : Bool) (Z : ZeroLabel n k),
      |prescribed N (fun X : Mat n ι => labelEvent ((b, .inl Z) : Label G n k) (X.map a)) -
        zeroTerm a w k n N| ≤ ε * zeroTerm a w k n N := by
  have hbool (n : ℕ) (N : ι → ℕ) (b : Bool) (Z : ZeroLabel n k) :
      prescribed N (fun X : Mat n ι => labelEvent ((b, .inl Z) : Label G n k) (X.map a)) =
        prescribed N fun X : Mat n ι => ∀ i ∈ Z.val, ∀ j, a (X i j) = 0 := by
    cases b
    · congr 1
      funext X
      exact propext (JSS.Conditional.rowEvent_inl_iff Z (X.map a))
    · rw [← prescribed_transpose N fun X : Mat n ι => ∀ i ∈ Z.val, ∀ j, a (X i j) = 0]
      congr 1
      funext X
      exact propext (JSS.Conditional.rowEvent_inl_iff Z (X.map a)ᵀ)
  by_cases h0 : ∃ i₀, a i₀ = 0
  · obtain ⟨i₀, h0⟩ := h0
    filter_upwards [constant_block hw hB k i₀ hε] with n h N hN b Z
    have h1 := h N hN Z.val Z.property
    have h2 : zeroTerm a w k n N = w i₀ ^ (k * n) *
        Real.exp (expo w k (dev w n N) fun x => if x = i₀ then (k : ℝ) else 0) := by
      unfold zeroTerm zeroMass
      rw [JSS.Conditional.zeroMass_eq ha w h0]
      congr 3
      funext x
      by_cases hx : x = i₀
      · simp [zeroUnit, hx, h0]
      · have : a x ≠ 0 := fun h => hx (ha (h.trans h0.symm))
        simp [zeroUnit, hx, this]
    rw [hbool, h2, prescribed_eq_share]
    refine le_trans (le_of_eq ?_) h1
    congr 3
    funext f
    refine propext (forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j => ?_)
    exact ⟨fun h => ha (h.trans h0.symm), fun h => (congrArg a h).trans h0⟩
  · push Not at h0
    filter_upwards [eventually_gt_atTop 0] with n hn N hN b Z
    have h1 : zeroTerm a w k n N = 0 := by
      have : zeroMass a w = 0 := sum_eq_zero fun x _ => ite_eq_right (h0 x)
      unfold zeroTerm
      rw [this, zero_pow (by positivity), zero_mul]
    have h2 : prescribed N (fun X : Mat n ι => ∀ i ∈ Z.val, ∀ j, a (X i j) = 0) = 0 := by
      refine prescribed_false N fun X h => ?_
      obtain ⟨i, hi⟩ : Z.val.Nonempty := card_pos.1 (by rw [Z.property]; exact hk)
      exact h0 _ (h i hi ⟨0, hn⟩)
    rw [hbool, h1, h2]
    simp

theorem block_label {a : ι → F} (ha : Function.Injective a) {w : ι → ℝ} (hw : ∀ x, 0 < w x)
    (hne : Nonempty ι) {B : ℝ} (hB : 0 ≤ B) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (G : Finset F)
    (hG : ∀ t ∈ G, JSS.Multipliers.IsLawMultiplier w a t) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N → ∀ (b : Bool) (P : PropLabel G n k),
      |prescribed N (fun X : Mat n ι => labelEvent ((b, .inr P) : Label G n k) (X.map a)) -
        blockTerm w k n N| ≤ ε * blockTerm w k n N := by
  have hbool (n : ℕ) (N : ι → ℕ) (b : Bool) (P : PropLabel G n k) :
      prescribed N (fun X : Mat n ι => labelEvent ((b, .inr P) : Label G n k) (X.map a)) =
        prescribed N fun X : Mat n ι =>
          ∀ i ∈ P.1.val, ∀ j, a (X i j) = propMultiplier P i * a (X (anchor P.1) j) := by
    cases b
    · congr 1
      funext X
      exact propext (JSS.Conditional.rowEvent_inr_iff P (X.map a))
    · rw [← prescribed_transpose N fun X : Mat n ι =>
        ∀ i ∈ P.1.val, ∀ j, a (X i j) = propMultiplier P i * a (X (anchor P.1) j)]
      congr 1
      funext X
      exact propext (JSS.Conditional.rowEvent_inr_iff P (X.map a)ᵀ)
  filter_upwards [proportional_block hw hne hB (k + 1) hε] with n h N hN b P
  choose _ σ hσ using fun i => JSS.Shannon.Counting.propMultiplier_law hG P i
  have hanchor : σ (anchor P.1) = 1 := by
    ext x
    refine ha ?_
    rw [(hσ _).2 x, propMultiplier_anchor, one_mul]
    rfl
  have h1 := h N hN P.1.val P.1.property (anchor P.1) (anchor_mem P.1) σ hanchor fun i _ => (hσ i).1
  rw [hbool, prescribed_eq_share]
  refine le_trans (le_of_eq ?_) h1
  unfold blockTerm
  congr 3
  funext f
  refine propext (forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j => ?_)
  exact ⟨fun h => ha (h.trans ((hσ i).2 _).symm), fun h => (congrArg a h).trans ((hσ i).2 _)⟩

/-- One block of equal rows. -/
theorem equal_block {w : ι → ℝ} (hw : ∀ x, 0 < w x)
    (hne : Nonempty ι) {B : ℝ} (hB : 0 ≤ B) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N → ∀ S : Finset (Fin n), #S = k + 1 → ∀ r ∈ S,
      |prescribed N (fun X : Mat n ι => ∀ i ∈ S, ∀ j, X i j = X r j) -
        blockTerm w k n N| ≤ ε * blockTerm w k n N := by
  filter_upwards [proportional_block hw hne hB (k + 1) hε] with n h N hN S hS r hr
  have h1 := h N hN S hS r hr (fun _ => 1) rfl fun _ _ _ => rfl
  rw [prescribed_eq_share]
  exact h1

end FiniteMath.LawHistogram
