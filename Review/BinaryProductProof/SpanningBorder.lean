module

public import Review.BinaryProductProof.SpanningBases

@[expose] public section

/-! # Border normalization

A sign table is a zero-one matrix with a border of zeros, sent through `x ↦ 1 - 2x`, up to
signs of the rows and of the columns other than the first. -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical Nat

variable {i j : ℕ}

/-- The matrix with a zero row and a zero column in front. -/
def framed (M : Matrix (Fin i) (Fin j) ℝ) : Fin (i+1) → Fin (j+1) → ℝ :=
  Fin.cons 0 fun x => Fin.cons 0 (M x)

def signedFrame (p : (Fin (i+1) → ℝ) × (Fin j → ℝ) × Matrix (Fin i) (Fin j) ℝ) :
    Fin (i+1) → Fin (j+1) → ℝ :=
  fun x y => p.1 x * (Fin.cons 1 p.2.1 : Fin (j+1) → ℝ) y * (1 - 2 * framed p.2.2 x y)

@[simp] theorem framed_top (M : Matrix (Fin i) (Fin j) ℝ) (y : Fin (j+1)) : framed M 0 y = 0 := rfl

@[simp] theorem framed_left (M : Matrix (Fin i) (Fin j) ℝ) (x : Fin (i+1)) : framed M x 0 = 0 := by
  refine Fin.cases rfl (fun x => ?_) x
  rfl

@[simp] theorem framed_succ (M : Matrix (Fin i) (Fin j) ℝ) (x : Fin i) (y : Fin j) :
    framed M x.succ y.succ = M x y := rfl

theorem framed_transpose (M : Matrix (Fin i) (Fin j) ℝ) (x : Fin (i+1)) (y : Fin (j+1)) :
    framed M.transpose y x = framed M x y := by
  refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun y => ?_) y <;> simp

/-- Rows of a signed frame. -/
theorem frame_dis {M : Matrix (Fin i) (Fin j) ℝ} {ρ : Fin (i+1) → ℝ} {γ : Fin (j+1) → ℝ}
    (hρ : ∀ x, IsSign (ρ x)) (hγ : ∀ y, IsSign (γ y)) :
    (Dis fun x y => ρ x * γ y * (1 - 2 * framed M x y)) ↔
      Function.Injective M.row ∧ ∀ x, M.row x ≠ 0 := by
  have key : ∀ x x' : Fin (i+1), ∀ c : ℝ,
      (∀ y, ρ x * γ y * (1 - 2 * framed M x y) = c * (ρ x' * γ y * (1 - 2 * framed M x' y))) ↔
        ρ x = c * ρ x' ∧ framed M x = framed M x' := by
    intro x x' c
    constructor
    · intro h
      have e : ρ x = c * ρ x' := by
        have := h 0
        rw [framed_left, framed_left] at this
        apply mul_right_cancel₀ (sign_ne_zero (hγ 0))
        linarith
      refine ⟨e, funext fun y => ?_⟩
      have := h y
      have nz : ρ x * γ y ≠ 0 := mul_ne_zero (sign_ne_zero (hρ x)) (sign_ne_zero (hγ y))
      have : ρ x * γ y * (1 - 2 * framed M x y) = ρ x * γ y * (1 - 2 * framed M x' y) := by
        rw [this, e]; ring
      linarith [mul_left_cancel₀ nz this]
    · rintro ⟨e, h⟩ y
      rw [h, e]; ring
  constructor
  · intro h
    have inj : ∀ x x' : Fin (i+1), framed M x = framed M x' → x = x' := by
      intro x x' e
      by_contra ne
      rcases hρ x with a | a <;> rcases hρ x' with b | b
      · exact (h x x' ne).1 (funext fun y => by simpa using (key x x' 1).mpr ⟨by rw [a, b]; ring, e⟩ y)
      · exact (h x x' ne).2 (funext fun y => by
          simpa using (key x x' (-1)).mpr ⟨by rw [a, b]; ring, e⟩ y)
      · exact (h x x' ne).2 (funext fun y => by
          simpa using (key x x' (-1)).mpr ⟨by rw [a, b]; ring, e⟩ y)
      · exact (h x x' ne).1 (funext fun y => by simpa using (key x x' 1).mpr ⟨by rw [a, b]; ring, e⟩ y)
    refine ⟨fun x x' e => Fin.succ_injective _ (inj _ _ ?_), fun x e => Fin.succ_ne_zero x (inj _ _ ?_)⟩
    · funext y
      refine Fin.cases (by simp) (fun y => ?_) y
      exact congrFun e y
    · funext y
      refine Fin.cases (by simp) (fun y => ?_) y
      rw [framed_succ, framed_top]
      exact congrFun e y
  · rintro ⟨inj, nz⟩
    have inj' : ∀ x x' : Fin (i+1), framed M x = framed M x' → x = x' := by
      intro x x'
      refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun x' => ?_) x'
      · exact fun _ => rfl
      · exact fun e => (nz x' (funext fun y => (congrFun e y.succ).symm)).elim
      · exact fun e => (nz x (funext fun y => congrFun e y.succ)).elim
      · exact fun e => congrArg _ (inj (funext fun y => congrFun e y.succ))
    intro x x' ne
    refine ⟨fun e => ne (inj' _ _ ((key x x' 1).mp fun y => ?_).2),
      fun e => ne (inj' _ _ ((key x x' (-1)).mp fun y => ?_).2)⟩
    · rw [one_mul]; exact congrFun e y
    · rw [neg_one_mul]; exact congrFun e y

/-- The change of variables from the span of the zero-one columns, with a constant added. -/
def extend (ρ : Fin (i+1) → ℝ) : ℝ × (Fin i → ℝ) →ₗ[ℝ] (Fin (i+1) → ℝ) where
  toFun p x := ρ x * (p.1 - 2 * (Fin.cons 0 p.2 : Fin (i+1) → ℝ) x)
  map_add' p q := by
    funext x
    refine Fin.cases ?_ (fun x => ?_) x <;> simp <;> ring
  map_smul' t p := by
    funext x
    refine Fin.cases ?_ (fun x => ?_) x <;> simp <;> ring

theorem extend_injective {ρ : Fin (i+1) → ℝ} (hρ : ∀ x, IsSign (ρ x)) :
    Function.Injective (extend ρ) := by
  refine (injective_iff_map_eq_zero _).mpr fun p h => ?_
  have zero : ∀ x, p.1 - 2 * (Fin.cons 0 p.2 : Fin (i+1) → ℝ) x = 0 := fun x =>
    (mul_eq_zero.mp (congrFun h x)).resolve_left (sign_ne_zero (hρ x))
  have a : p.1 = 0 := by simpa using zero 0
  refine Prod.ext a (funext fun x => ?_)
  have := zero x.succ
  rw [Fin.cons_succ, a] at this
  change p.2 x = 0
  linarith

theorem columns_frame {ρ : Fin (i+1) → ℝ} {γ : Fin j → ℝ}
    (hγ : ∀ y, IsSign (γ y)) (M : Matrix (Fin i) (Fin j) ℝ) :
    columns (signedFrame (ρ, γ, M)) =
      ((⊤ : Submodule ℝ ℝ).prod (Submodule.span ℝ (Set.range M.col))).map (extend ρ) := by
  have first : (fun x => signedFrame (ρ, γ, M) x 0) = extend ρ (1, 0) := by
    funext x
    refine Fin.cases ?_ (fun x => ?_) x <;> simp [signedFrame, extend]
  have later : ∀ y : Fin j, (fun x => signedFrame (ρ, γ, M) x y.succ) = γ y • extend ρ (1, M.col y) := by
    intro y
    funext x
    refine Fin.cases ?_ (fun x => ?_) x <;> simp [signedFrame, extend, mul_comm, mul_assoc,
      mul_left_comm]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    refine Fin.cases ?_ (fun y => ?_) y
    · change (fun x => signedFrame (ρ, γ, M) x 0) ∈ _
      rw [first]
      exact Submodule.mem_map_of_mem ⟨trivial, Submodule.zero_mem _⟩
    · change (fun x => signedFrame (ρ, γ, M) x y.succ) ∈ _
      rw [later]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem
        ⟨trivial, Submodule.subset_span ⟨y, rfl⟩⟩)
  · rintro _ ⟨⟨c, v⟩, ⟨-, hv⟩, rfl⟩
    have one : extend ρ (1, 0) ∈ columns (signedFrame (ρ, γ, M)) := by
      rw [← first]; exact Submodule.subset_span ⟨0, rfl⟩
    have col : ∀ y, extend ρ (0, M.col y) ∈ columns (signedFrame (ρ, γ, M)) := by
      intro y
      have h : (γ y)⁻¹ • (γ y • extend ρ (1, M.col y)) - extend ρ (1, 0) ∈
          columns (signedFrame (ρ, γ, M)) := by
        refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) one
        rw [← later]; exact Submodule.subset_span ⟨y.succ, rfl⟩
      rwa [inv_smul_smul₀ (sign_ne_zero (hγ y)), ← map_sub, Prod.mk_sub_mk, sub_self, sub_zero] at h
    have span : extend ρ (0, v) ∈ columns (signedFrame (ρ, γ, M)) := by
      change v ∈ Submodule.span ℝ (Set.range M.col) at hv
      induction hv using Submodule.span_induction with
      | mem v hv => obtain ⟨y, rfl⟩ := hv; exact col y
      | zero => rw [show ((0, 0) : ℝ × (Fin i → ℝ)) = 0 from rfl, map_zero]; exact Submodule.zero_mem _
      | add v w _ _ hv hw =>
        rw [show ((0, v+w) : ℝ × (Fin i → ℝ)) = (0, v) + (0, w) by simp, map_add]
        exact Submodule.add_mem _ hv hw
      | smul t v _ hv =>
        rw [show ((0, t • v) : ℝ × (Fin i → ℝ)) = t • (0, v) by simp, map_smul]
        exact Submodule.smul_mem _ _ hv
    rw [show ((c, v) : ℝ × (Fin i → ℝ)) = c • (1, 0) + (0, v) by simp, map_add, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ one) span

theorem rank_frame {ρ : Fin (i+1) → ℝ} {γ : Fin j → ℝ} (hρ : ∀ x, IsSign (ρ x))
    (hγ : ∀ y, IsSign (γ y)) (M : Matrix (Fin i) (Fin j) ℝ) :
    Module.finrank ℝ (columns (signedFrame (ρ, γ, M))) = M.rank + 1 := by
  rw [columns_frame hγ, ← (Submodule.equivMapOfInjective _ (extend_injective hρ) _).finrank_eq,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top, Module.finrank_self,
    Matrix.finrank_span_range_col, Nat.add_comm]

theorem cap_frame {ρ : Fin (i+1) → ℝ} {γ : Fin j → ℝ} (hρ : ∀ x, IsSign (ρ x))
    (hγ : ∀ y, IsSign (γ y)) (M : Matrix (Fin i) (Fin j) ℝ) :
    cap (signedFrame (ρ, γ, M)) = 2 * capacity M := by
  let B := {v : Fin i → ℝ | (∀ x, v x = 0 ∨ v x = 1) ∧ v ∈ Submodule.span ℝ (Set.range M.col)}
  have e : {v : Fin (i+1) → ℝ | (∀ x, IsSign (v x)) ∧ v ∈ columns (signedFrame (ρ, γ, M))} =
      (fun p : ℝ × (Fin i → ℝ) => extend ρ (p.1, p.1 • p.2)) '' (({1, -1} : Set ℝ) ×ˢ B) := by
    ext v
    rw [columns_frame hγ]
    constructor
    · rintro ⟨sg, ⟨c, w⟩, ⟨-, hw⟩, rfl⟩
      change w ∈ Submodule.span ℝ (Set.range M.col) at hw
      have ent : ∀ x, IsSign (c - 2 * (Fin.cons 0 w : Fin (i+1) → ℝ) x) := by
        intro x
        have h := (hρ x).prod (sg x)
        have sq : ρ x * ρ x = 1 := by rcases hρ x with a | a <;> rw [a] <;> norm_num
        change IsSign (ρ x * (ρ x * (c - 2 * (Fin.cons 0 w : Fin (i+1) → ℝ) x))) at h
        rwa [← mul_assoc, sq, one_mul] at h
      have hc : IsSign c := by simpa using ent 0
      refine ⟨(c, c • w), ⟨hc, fun x => ?_, Submodule.smul_mem _ _ hw⟩, ?_⟩
      · have h := ent x.succ
        rw [Fin.cons_succ] at h
        change c * w x = 0 ∨ c * w x = 1
        rcases hc with rfl | rfl <;> rcases h with h | h
        · left; linarith
        · right; linarith
        · right; linarith
        · left; linarith
      · have sq : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
        change extend ρ (c, c • c • w) = _
        rw [smul_smul, sq, one_smul]
    · rintro ⟨⟨c, w⟩, ⟨hc, bin, hw⟩, rfl⟩
      refine ⟨fun x => (hρ x).prod ?_, _, ⟨trivial, Submodule.smul_mem _ c hw⟩, rfl⟩
      refine Fin.cases ?_ (fun x => ?_) x
      · simpa using (show IsSign c from hc)
      · change IsSign (c - 2 * (c * w x))
        rcases hc with h | h <;> rcases bin x with h' | h' <;> simp only at h h' <;>
          rw [h, h'] <;> norm_num [IsSign]
  have inj : Set.InjOn (fun p : ℝ × (Fin i → ℝ) => extend ρ (p.1, p.1 • p.2))
      (({1, -1} : Set ℝ) ×ˢ B) := by
    rintro ⟨c, w⟩ ⟨hc, -⟩ ⟨c', w'⟩ - h
    have h := extend_injective hρ h
    simp only [Prod.mk.injEq] at h hc ⊢
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, smul_right_injective _ (sign_ne_zero hc) h⟩
  rw [cap, e, Set.InjOn.ncard_image inj, Set.ncard_prod, Set.ncard_pair (by norm_num)]
  rfl

theorem signs_card (n : ℕ) : {v : Fin n → ℝ | ∀ x, IsSign (v x)}.ncard = 2^n := by
  have : {v : Fin n → ℝ | ∀ x, IsSign (v x)} = (cube (Fin n) : Set (Fin n → ℝ)) := by
    ext v; exact mem_cube.symm
  rw [this, Set.ncard_coe_finset, card_cube, Fintype.card_fin]

theorem tables_frame (d q : ℕ) : tables (d+1) (i+1) (j+1) q =
    signedFrame '' ({v | ∀ x, IsSign (v x)} ×ˢ {v | ∀ x, IsSign (v x)} ×ˢ
      {M : Matrix (Fin i) (Fin j) ℝ | Basic M ∧ M.rank = d ∧ capacity M = q}) := by
  have side : ∀ {γ : Fin j → ℝ}, (∀ y, IsSign (γ y)) →
      ∀ y, IsSign ((Fin.cons 1 γ : Fin (j+1) → ℝ) y) := by
    intro γ h y
    refine Fin.cases ?_ (fun y => ?_) y
    · exact Or.inl rfl
    · exact h y
  have same : ∀ {ρ : Fin (i+1) → ℝ} {γ : Fin j → ℝ} (M : Matrix (Fin i) (Fin j) ℝ),
      (∀ x, IsSign (ρ x)) → (∀ y, IsSign (γ y)) → (∀ x y, M x y = 0 ∨ M x y = 1) →
      (signedFrame (ρ, γ, M) ∈ tables (d+1) (i+1) (j+1) q ↔
        Basic M ∧ M.rank = d ∧ capacity M = q) := by
    intro ρ γ M hρ hγ bin
    have rows := frame_dis (M := M) hρ (side hγ)
    have cols := frame_dis (M := M.transpose) (side hγ) hρ
    have flip : (Dis fun y x => signedFrame (ρ, γ, M) x y) ↔
        Function.Injective M.col ∧ ∀ y, M.col y ≠ 0 := by
      rw [show (fun (y : Fin (j+1)) (x : Fin (i+1)) => signedFrame (ρ, γ, M) x y) =
        fun y x => (Fin.cons 1 γ : Fin (j+1) → ℝ) y * ρ x * (1 - 2 * framed M.transpose y x) by
          funext y x; rw [framed_transpose, signedFrame, mul_comm (ρ x)]]
      exact cols
    have sg : ∀ x y, IsSign (signedFrame (ρ, γ, M) x y) := by
      intro x y
      refine ((hρ x).prod (side hγ y)).prod ?_
      refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun y => ?_) y
      · simp [IsSign]
      · simp [IsSign]
      · simp [IsSign]
      · rcases bin x y with h | h <;> simp only [framed_succ, h] <;> norm_num [IsSign]
    constructor
    · rintro ⟨-, h1, h2, h3, h4⟩
      rw [rank_frame hρ hγ] at h3
      rw [cap_frame hρ hγ] at h4
      have a := rows.mp h1
      have b := flip.mp h2
      exact ⟨⟨bin, a.1, b.1, a.2, b.2⟩, by omega, by omega⟩
    · rintro ⟨⟨-, a1, b1, a2, b2⟩, h3, h4⟩
      refine ⟨sg, rows.mpr ⟨a1, a2⟩, flip.mpr ⟨b1, b2⟩, ?_, ?_⟩
      · rw [rank_frame hρ hγ, h3]
      · rw [cap_frame hρ hγ, h4]
  ext X
  constructor
  · intro h
    have sg := h.1
    let ρ : Fin (i+1) → ℝ := fun x => X x 0
    let γ : Fin j → ℝ := fun y => X 0 0 * X 0 y.succ
    let M : Matrix (Fin i) (Fin j) ℝ := fun x y =>
      (1 - X x.succ 0 * X 0 0 * X 0 y.succ * X x.succ y.succ) / 2
    have hρ : ∀ x, IsSign (ρ x) := fun x => sg x 0
    have hγ : ∀ y, IsSign (γ y) := fun y => (sg 0 0).prod (sg 0 y.succ)
    have sq : ∀ x y, X x y * X x y = 1 := by
      intro x y
      rcases sg x y with a | a <;> rw [a] <;> norm_num
    have bin : ∀ x y, M x y = 0 ∨ M x y = 1 := by
      intro x y
      have h := (((sg x.succ 0).prod (sg 0 0)).prod (sg 0 y.succ)).prod (sg x.succ y.succ)
      simp only [M]
      rcases h with h | h <;> rw [h] <;> norm_num
    have e : signedFrame (ρ, γ, M) = X := by
      funext x y
      refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun y => ?_) y
      · simp [signedFrame, ρ]
      · simp only [signedFrame, ρ, γ, Fin.cons_succ, framed_top, mul_zero, sub_zero, mul_one]
        rw [← mul_assoc, sq, one_mul]
      · simp [signedFrame, ρ]
      · simp only [signedFrame, framed_succ, Fin.cons_succ]
        simp only [ρ, γ, M]
        linear_combination (X 0 0 * X 0 0 * (X 0 y.succ * X 0 y.succ) * X x.succ y.succ) * sq x.succ 0 +
          (X 0 y.succ * X 0 y.succ * X x.succ y.succ) * sq 0 0 + X x.succ y.succ * sq 0 y.succ
    refine ⟨(ρ, γ, M), ⟨hρ, hγ, ?_⟩, e⟩
    exact (same M hρ hγ bin).mp (e ▸ h)
  · rintro ⟨⟨ρ, γ, M⟩, ⟨hρ, hγ, h⟩, rfl⟩
    exact (same M hρ hγ h.1.1).mpr h

theorem signedFrame_injOn : Set.InjOn (signedFrame (i := i) (j := j))
    ({v | ∀ x, IsSign (v x)} ×ˢ {v | ∀ x, IsSign (v x)} ×ˢ Set.univ) := by
  rintro ⟨ρ, γ, M⟩ ⟨hρ, hγ, -⟩ ⟨ρ', γ', M'⟩ ⟨hρ', hγ', -⟩ e
  have a : ρ = ρ' := funext fun x => by simpa [signedFrame] using congrFun (congrFun e x) 0
  subst a
  have b : γ = γ' := funext fun y => by
    have := congrFun (congrFun e 0) y.succ
    simp only [signedFrame, Fin.cons_succ, framed_top, mul_zero, sub_zero, mul_one] at this
    exact mul_left_cancel₀ (sign_ne_zero (hρ 0)) this
  subst b
  have c : M = M' := by
    funext x y
    have := congrFun (congrFun e x.succ) y.succ
    simp only [signedFrame, Fin.cons_succ, framed_succ] at this
    have := mul_left_cancel₀ (mul_ne_zero (sign_ne_zero (hρ x.succ)) (sign_ne_zero (hγ y))) this
    linarith
  rw [c]

theorem tables_ncard {r a b q : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (tables r a b q).ncard = 2^(a+b-1) * J (r-1) a b q := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d+1 := ⟨r-1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i+1 := ⟨a-1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = j+1 := ⟨b-1, by omega⟩
  have inj : Set.InjOn signedFrame ({v | ∀ x, IsSign (v x)} ×ˢ {v | ∀ x, IsSign (v x)} ×ˢ
      {M : Matrix (Fin i) (Fin j) ℝ | Basic M ∧ M.rank = d ∧ capacity M = q}) :=
    signedFrame_injOn.mono (Set.prod_mono subset_rfl (Set.prod_mono subset_rfl (Set.subset_univ _)))
  rw [tables_frame, Set.InjOn.ncard_image inj, Set.ncard_prod, Set.ncard_prod, signs_card, signs_card, ← mul_assoc,
    ← pow_add]
  rfl

/-- The formula with spanning sets. -/
theorem bases {r a b q : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (J (r-1) a b q : ℚ) = (a ! * b ! : ℚ) / (2^(r-1) * r !) *
      ∑ P ∈ (half r).powersetCard a with Spans P ∧ (tests P).ncard = q,
        (number b (tests P) : ℚ) / number r (tests P) := by
  have h := tables_card (a := a) (b := b) (q := q) hr
  rw [tables_ncard hr ha hb] at h
  obtain ⟨d, rfl⟩ : ∃ d, r = d+1 := ⟨r-1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i+1 := ⟨a-1, by omega⟩
  rw [show i+1+b-1 = i+b by omega] at h
  push_cast at h
  have : ((d+1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show ((2 : ℚ)^(i+b+1)) ≠ 0 by positivity)
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [pow_add, pow_add, pow_one]
  rw [pow_add, pow_add, pow_add, pow_one] at h
  linear_combination h

end SignProjection.Spanning
