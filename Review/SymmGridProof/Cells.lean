module

public import Review.SymmGridProof.Recover
public import Review.SymmWeightProof.Uniform
public import Mathlib.Data.Sym.Card

@[expose] public section

/-! # Product weights on words and on tables over a finite pool -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Module FiniteMath.SymmCount FiniteMath.SymmWeight
open scoped Classical

/-- Weights in `[0,1]` for the symbols at each position, with sum at most `a`. -/
structure IsGrid {ι S : Type} [Fintype S] (a : ℝ) (u : ι → S → ℝ) : Prop where
  nonneg : ∀ i b, 0 ≤ u i b
  le_one : ∀ i b, u i b ≤ 1
  total : ∀ i, ∑ b, u i b ≤ a

/-- The product weight of a word. -/
def wgt {ι S : Type} [Fintype ι] (u : ι → S → ℝ) (x : ι → S) : ℝ := ∏ i, u i (x i)

variable {ι S : Type} [Fintype ι] [Fintype S] {a : ℝ}

theorem IsGrid.wgt_nonneg {u : ι → S → ℝ} (h : IsGrid a u) (x : ι → S) : 0 ≤ wgt u x :=
  Finset.prod_nonneg fun i _ => h.nonneg i _

theorem IsGrid.wgt_le_one {u : ι → S → ℝ} (h : IsGrid a u) (x : ι → S) : wgt u x ≤ 1 :=
  prod_le_one₀ (fun i _ => h.nonneg i _) fun i _ => h.le_one i _

theorem sum_prod_sym {ι S : Type} [Fintype ι] [Fintype S] [DecidableEq ι] (v : ι → S → ℝ) :
    ∑ c : ι → S, ∏ i, v i (c i) = ∏ i, ∑ b, v i b := by
  have := prod_univ_sum (fun _ : ι => (univ : Finset S)) (fun i b => v i b)
  rw [Fintype.piFinset_univ] at this
  exact this.symm

theorem IsGrid.sum_le [DecidableEq ι] {u : ι → S → ℝ} (h : IsGrid a u) :
    ∑ x, wgt u x ≤ a^Fintype.card ι := by
  unfold wgt
  rw [sum_prod_sym, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => h.nonneg _ _) fun i _ => h.total i

theorem IsGrid.mass_le [DecidableEq ι] {u : ι → S → ℝ} (h : IsGrid a u) (T : Finset (ι → S)) :
    mass (wgt u) T ≤ a^Fintype.card ι :=
  (mass_mono h.wgt_nonneg (subset_univ T)).trans h.sum_le

variable {K : Type} [Field K] {s : ℕ} {Γ : Pool K}

/-- The symbol of an entry. -/
def Pool.symOf (Γ : Pool K) (x : K) : Γ.Sym := if h : ∃ y, Γ.val y = x then h.choose else Γ.zero

theorem Pool.symOf_val (Γ : Pool K) (y : Γ.Sym) : Γ.symOf (Γ.val y) = y := by
  have h : ∃ z, Γ.val z = Γ.val y := ⟨y, rfl⟩
  unfold Pool.symOf; rw [dif_pos h]; exact Γ.inj h.choose_spec

theorem Pool.symOf_zero (Γ : Pool K) : Γ.symOf 0 = Γ.zero := by rw [← Γ.val_zero, Γ.symOf_val]

/-- Points of the pool with all differences in `W` weigh at most `a ^ dim W`. -/
theorem affine_mass (a1 : 1 ≤ a) {β : Type} (W : Submodule K (Fin s → K)) (S : Finset β)
    (f : β → Fin s → K) (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    (h01 : ∀ x ∈ S, ∀ i, ∃ γ, f x i = Γ.val γ)
    (hW : ∀ x ∈ S, ∀ y ∈ S, f x - f y ∈ W) {v : Fin s → Γ.Sym → ℝ} (hv : IsGrid a v) (ω : β → ℝ)
    (hω : ∀ x ∈ S, ω x ≤ wgt v fun i => Γ.symOf (f x i)) : mass ω S ≤ a^finrank K W := by
  have r := rankFn W
  obtain ⟨X, -, h1, h2, -, -⟩ := extend (lrank W) r ∅ ∅ (by simp [r.empty]) (by simp [r.empty])
  rw [empty_union] at h2
  have hX : X.card = finrank K W := by rw [← lrank_univ, ← h1]; simp
  let g : β → ↥X → Γ.Sym := fun x i => Γ.symOf (f x i)
  have gi : ∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y := by
    intro x hx y hy hab
    refine hf x hx y hy (sub_eq_zero.1 (eq_zero_of_full W X h2 _ (hW x hx y hy) ?_))
    intro i hi
    have := congrFun hab ⟨i, hi⟩
    simp only [g] at this
    obtain ⟨γ, e⟩ := h01 x hx i
    obtain ⟨γ', e'⟩ := h01 y hy i
    rw [e, e', Γ.symOf_val, Γ.symOf_val] at this
    rw [Pi.sub_apply, sub_eq_zero, e, e', this]
  have step : ∀ x ∈ S, ω x ≤ ∏ i : ↥X, v i (g x i) := by
    intro x hx
    refine (hω x hx).trans ?_
    unfold wgt
    rw [Finset.prod_coe_sort X (fun i => v i (Γ.symOf (f x i)))]
    exact prod_le_prod_of_subset_of_le_one₀ (subset_univ X) (fun i _ => hv.nonneg _ _)
      fun i _ _ => hv.le_one _ _
  calc mass ω S ≤ ∑ x ∈ S, ∏ i : ↥X, v i (g x i) := sum_le_sum step
    _ = ∑ c ∈ S.image g, ∏ i : ↥X, v i (c i) := by
        rw [sum_image fun x hx y hy h => gi x hx y hy h]
    _ ≤ ∑ c : ↥X → Γ.Sym, ∏ i : ↥X, v i (c i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ =>
          Finset.prod_nonneg fun i _ => hv.nonneg _ _
    _ ≤ a^finrank K W := by
        have := IsGrid.sum_le (u := fun i : ↥X => v i) (a := a)
          ⟨fun i => hv.nonneg _, fun i => hv.le_one _, fun i => hv.total _⟩
        rwa [Fintype.card_coe, hX] at this

/-- Weights concentrated on one symbol. -/
def dot {S : Type} (z : S) : S → ℝ := fun b => if b = z then 1 else 0

theorem dot_grid {ι S : Type} [Fintype S] (a1 : 1 ≤ a) (z : S) : IsGrid a (fun _ : ι => dot z) :=
  ⟨fun _ b => by unfold dot; split <;> norm_num, fun _ b => by unfold dot; split <;> norm_num,
    fun _ => by simpa [dot] using a1⟩

/-- Weights on the coordinates in `G`, continued by the constant word. -/
def pad {G : Finset (Fin s)} (u : ↥G → Γ.Sym → ℝ) : Fin s → Γ.Sym → ℝ :=
  fun i => if h : i ∈ G then u ⟨i, h⟩ else dot Γ.zero

theorem pad_grid (a1 : 1 ≤ a) {G : Finset (Fin s)} {u : ↥G → Γ.Sym → ℝ} (hu : IsGrid a u) :
    IsGrid a (pad u) := by
  have hd := dot_grid (ι := Fin s) a1 Γ.zero
  refine ⟨fun i b => ?_, fun i b => ?_, fun i => ?_⟩ <;> unfold pad <;> by_cases h : i ∈ G
  · rw [dif_pos h]; exact hu.nonneg _ _
  · rw [dif_neg h]; exact hd.nonneg i b
  · rw [dif_pos h]; exact hu.le_one _ _
  · rw [dif_neg h]; exact hd.le_one i b
  · rw [dif_pos h]; exact hu.total _
  · rw [dif_neg h]; exact hd.total i

theorem pad_wgt {G : Finset (Fin s)} (u : ↥G → Γ.Sym → ℝ) (x : ↥G → Γ.Sym) :
    wgt u x = wgt (pad u) fun i => Γ.symOf (spread Γ x i) := by
  unfold wgt
  rw [← prod_subset (subset_univ G) (fun i _ hi => by
      simp only [pad, spread, dif_neg hi, Γ.symOf_zero, dot, if_true]),
    ← prod_coe_sort G]
  refine prod_congr rfl fun i _ => ?_
  simp only [pad, spread, dif_pos i.2, Γ.symOf_val]

theorem spread_mem {G : Finset (Fin s)} (x : ↥G → Γ.Sym) (i : Fin s) : ∃ γ, spread Γ x i = Γ.val γ := by
  unfold spread
  split_ifs with h
  · exact ⟨_, rfl⟩
  · exact ⟨_, Γ.val_zero.symm⟩

theorem spread_inj {G : Finset (Fin s)} {x y : ↥G → Γ.Sym} (h : spread Γ x = spread Γ y) : x = y := by
  funext i
  have := congrFun h i.1
  simp only [spread, dif_pos i.2] at this
  exact Γ.inj this

theorem spread_mass (a1 : 1 ≤ a) {G : Finset (Fin s)} {u : ↥G → Γ.Sym → ℝ} (hu : IsGrid a u)
    (W : Submodule K (Fin s → K)) (S : Finset (↥G → Γ.Sym))
    (hW : ∀ x ∈ S, ∀ y ∈ S, spread Γ x - spread Γ y ∈ W) : mass (wgt u) S ≤ a^finrank K W :=
  affine_mass a1 W S (spread Γ) (fun _ _ _ _ h => spread_inj h) (fun x _ i => spread_mem x i) hW
    (pad_grid a1 hu) (wgt u) fun x _ => (pad_wgt u x).le

/-! Tables. -/

/-- Weights in `[0,1]` for the symbols at each ordered pair, transported along the sign on
reversal, with sum at most `a` off the diagonal. -/
structure IsSym {ι : Type} (Γ : Pool K) (a : ℝ) (σ : ι → ι → Γ.Sym → ℝ) : Prop where
  nonneg : ∀ i j b, 0 ≤ σ i j b
  le_one : ∀ i j b, σ i j b ≤ 1
  rev : ∀ i j b, σ i j b = σ j i (Γ.opp b)
  total : ∀ i j, i ≠ j → ∑ b, σ i j b ≤ a

/-- The weight of a table at an unordered pair. -/
def cell {ι : Type} {S : Type} (σ : ι → ι → S → ℝ) (f : Sym2 ι → S) (z : Sym2 ι) : ℝ :=
  σ (Quot.out z).1 (Quot.out z).2 (f z)

/-- The symbol of a table at an unordered pair, in a chosen direction. -/
def symAt {ι S : Type} (U : ι → ι → S) (z : Sym2 ι) : S := U (Quot.out z).1 (Quot.out z).2

theorem out_or {ι : Type} (i j : ι) : ((Quot.out s(i, j)).1 = i ∧ (Quot.out s(i, j)).2 = j) ∨
    ((Quot.out s(i, j)).1 = j ∧ (Quot.out s(i, j)).2 = i) := by
  have h : s((Quot.out s(i, j)).1, (Quot.out s(i, j)).2) = s(i, j) := Quot.out_eq _
  exact Sym2.eq_iff.1 h

theorem cell_mk {ι : Type} {σ : ι → ι → Γ.Sym → ℝ} (h : IsSym Γ a σ) {U : ι → ι → Γ.Sym}
    (hU : ∀ i j, U i j = Γ.opp (U j i)) (i j : ι) : cell σ (symAt U) s(i, j) = σ i j (U i j) := by
  unfold cell symAt
  rcases out_or i j with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2, h.rev i j, ← hU]

theorem symAt_eq {ι : Type} {U V : ι → ι → Γ.Sym} (hU : ∀ i j, U i j = Γ.opp (U j i))
    (hV : ∀ i j, V i j = Γ.opp (V j i)) (h : symAt U = symAt V) (i j : ι) : U i j = V i j := by
  have := congrFun h s(i, j)
  unfold symAt at this
  rcases out_or i j with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rwa [e1, e2] at this
  · rw [e1, e2] at this; rw [hU, hV, this]

/-- The product weight of a table. -/
def bwt {ι S : Type} [Fintype ι] (σ : ι → ι → S → ℝ) (U : ι → ι → S) : ℝ := ∏ z, cell σ (symAt U) z

theorem IsSym.cell_nonneg {ι : Type} {σ : ι → ι → Γ.Sym → ℝ} (h : IsSym Γ a σ) (f : Sym2 ι → Γ.Sym)
    (z) : 0 ≤ cell σ f z := h.nonneg _ _ _

theorem IsSym.cell_le_one {ι : Type} {σ : ι → ι → Γ.Sym → ℝ} (h : IsSym Γ a σ) (f : Sym2 ι → Γ.Sym)
    (z) : cell σ f z ≤ 1 := h.le_one _ _ _

theorem IsSym.bwt_nonneg {ι : Type} [Fintype ι] {σ : ι → ι → Γ.Sym → ℝ} (h : IsSym Γ a σ)
    (U : ι → ι → Γ.Sym) : 0 ≤ bwt σ U := Finset.prod_nonneg fun z _ => h.cell_nonneg _ z

/-- The number of symbols. -/
def Pool.size (Γ : Pool K) : ℕ := Fintype.card Γ.Sym

theorem Pool.size_pos (Γ : Pool K) : 0 < Γ.size := Fintype.card_pos_iff.2 ⟨Γ.zero⟩

theorem IsSym.sum_le {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ι → ι → Γ.Sym → ℝ} (h : IsSym Γ a σ) :
    ∑ f : Sym2 ι → Γ.Sym, ∏ z, cell σ f z ≤ a^(Fintype.card ι).choose 2 * (Γ.size:ℝ)^Fintype.card ι := by
  unfold cell
  rw [sum_prod_sym (fun (z : Sym2 ι) b => σ (Quot.out z).1 (Quot.out z).2 b)]
  have e1 : ∏ z : Sym2 ι, ∑ b, σ (Quot.out z).1 (Quot.out z).2 b ≤
      ∏ z : Sym2 ι, if ¬ z.IsDiag then a else (Γ.size : ℝ) :=
    prod_le_prod₀ (fun z _ => sum_nonneg fun _ _ => h.nonneg _ _ _) fun z _ => by
      split
      · next hz =>
        refine h.total _ _ fun e => hz ?_
        have : s((Quot.out z).1, (Quot.out z).2) = z := Quot.out_eq _
        rw [← this, Sym2.mk_isDiag_iff]; exact e
      · calc _ ≤ ∑ _b : Γ.Sym, (1:ℝ) := sum_le_sum fun b _ => h.le_one _ _ b
          _ = _ := by simp [Pool.size]
  refine e1.trans (le_of_eq ?_)
  rw [prod_ite, prod_const, prod_const]
  have c1 : (univ.filter fun z : Sym2 ι => ¬ z.IsDiag).card = (Fintype.card ι).choose 2 := by
    rw [← Sym2.card_subtype_not_diag, Fintype.card_subtype]
  have c2 : (univ.filter fun z : Sym2 ι => ¬¬ z.IsDiag).card = Fintype.card ι := by
    rw [← Sym2.card_subtype_diag, Fintype.card_subtype]
    congr 1; ext z; simp
  rw [c1, c2]

/-- Restriction along an injection. -/
theorem IsSym.comap {ι ι' : Type} {σ : ι → ι → Γ.Sym → ℝ} (h : IsSym Γ a σ) {f : ι' → ι}
    (hf : Function.Injective f) : IsSym Γ a fun i j => σ (f i) (f j) :=
  ⟨fun _ _ => h.nonneg _ _, fun _ _ => h.le_one _ _, fun _ _ => h.rev _ _,
    fun i j hij => h.total _ _ fun e => hij (hf e)⟩

theorem IsSym.sub_sum {σ : Fin s → Fin s → Γ.Sym → ℝ} (h : IsSym Γ a σ) (X : Finset (Fin s)) :
    ∑ f : Sym2 ↥X → Γ.Sym, ∏ z, cell (fun i j : ↥X => σ i j) f z ≤ a^X.card.choose 2 * (Γ.size:ℝ)^X.card := by
  have := (h.comap (f := fun i : ↥X => i.1) Subtype.val_injective).sum_le
  rw [Fintype.card_coe] at this
  exact this

/-- The weights of the word of an index `c` outside `G`. -/
def rowGrid (σ : Fin s → Fin s → Γ.Sym → ℝ) (G : Finset (Fin s)) (c : Fin s) : ↥G → Γ.Sym → ℝ :=
  fun i => σ c i.1

theorem IsSym.row {σ : Fin s → Fin s → Γ.Sym → ℝ} (h : IsSym Γ a σ) {G : Finset (Fin s)} {c : Fin s}
    (hc : c ∉ G) : IsGrid a (rowGrid σ G c) :=
  ⟨fun _ => h.nonneg _ _, fun _ => h.le_one _ _, fun i => h.total _ _ fun h' => hc (by
    rw [h']; exact i.2)⟩

/-- The block on `G`, one symbol for each unordered pair. -/
def block {S : Type} (U : Fin s → Fin s → S) (G : Finset (Fin s)) : Sym2 ↥G → S :=
  symAt fun i j : ↥G => U i j

theorem block_eq {U V : Fin s → Fin s → Γ.Sym} (hU : ∀ i j, U i j = Γ.opp (U j i))
    (hV : ∀ i j, V i j = Γ.opp (V j i)) (G : Finset (Fin s)) (h : block U G = block V G) :
    ∀ i ∈ G, ∀ j ∈ G, U i j = V i j := fun i hi j hj =>
  symAt_eq (U := fun i j : ↥G => U i j) (V := fun i j : ↥G => V i j) (fun _ _ => hU _ _)
    (fun _ _ => hV _ _) h ⟨i, hi⟩ ⟨j, hj⟩

theorem prod_sub_le {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → ℝ} (h0 : ∀ z, 0 ≤ F z)
    (h1 : ∀ z, F z ≤ 1) (ψ : κ → ι) (hψ : Function.Injective ψ) : ∏ z, F z ≤ ∏ k, F (ψ k) := by
  rw [← prod_image (s := univ) (g := ψ) (f := F) fun x _ y _ h => hψ h]
  exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun z _ => h0 z) fun z _ _ => h1 z

end FiniteMath.SymmGrid
