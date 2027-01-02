module

public import Review.BallsWeightsProof.Names

@[expose] public section

/-! Display (5): the ball against the named tables. -/

noncomputable section
namespace BallsWeights
open Finset Matrix BallsSigns
open scoped Classical
open BallsRect (A Q card_A card_Q sum_A)

variable {r n : ℕ}

def ball (r : ℕ) (X : Table n) : Finset (Table n) :=
  {Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

def Half (X : Table n) : Prop := (∀ i, 2 * #{j | X i j = true} = n) ∧ ∀ j, 2 * #{i | X i j = true} = n

/-- Change the cells where Z is not zero. -/
def flip (X : Table n) (Z : Fin n → Fin n → ℕ) : Table n := fun i j => if Z i j = 0 then X i j else !X i j

def real (σ : Fin n → ℤ) : Fin n → ℝ := fun i => σ i

theorem real_signs {σ : Fin n → ℤ} (h : ∀ i, σ i = 1 ∨ σ i = -1) : Signs (real σ) := fun i => by
  rcases h i with h | h <;> simp [real, h]

theorem count_real (f : Fin n → Bool) : (#{j | f j = true} : ℝ) = ∑ j, if f j then (1 : ℝ) else 0 := by
  simp

theorem flip_diff (X : Table n) {σ τ : Fin n → ℤ} (Z : Fin n → Fin n → ℕ) (bin : ∀ i j, Z i j = 0 ∨ Z i j = 1)
    (zero : ∀ e ∈ errors X (real σ) (real τ), Z e.1 e.2 = 0) (i j : Fin n) :
    difference (flip X Z) X i j = real σ i * real τ j * Z i j := by
  rcases bin i j with h | h
  · simp [difference, flip, h]
  · have ne : (i, j) ∉ errors X (real σ) (real τ) := fun c => by rw [zero _ c] at h; omega
    have : signs X i j = real σ i * real τ j := by
      by_contra c; exact ne (mem_filter.mpr ⟨mem_univ _, c⟩)
    rw [← this, h]; simp only [difference, flip, signs, of_apply, h]
    cases X i j <;> norm_num

theorem line_sum (X : Table n) {σ τ : Fin n → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (Z : Fin n → Fin n → ℕ)
    (Y : Table n) (d : ∀ i j, difference Y X i j = real σ i * real τ j * Z i j) (i : Fin n) :
    #{j | Y i j = true} = #{j | X i j = true} ↔ ∑ j, τ j * (Z i j : ℤ) = 0 := by
  have h : (#{j | Y i j = true} : ℝ) - #{j | X i j = true} = real σ i * ((∑ j, τ j * (Z i j : ℤ) : ℤ) : ℝ) := by
    rw [count_real, count_real, ← sum_sub_distrib]; push_cast; rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := d i j
    simp only [difference, of_apply] at this
    rw [this]; simp only [real]; ring
  have nz : real σ i ≠ 0 := Sgn.ne_zero (real_signs hσ i)
  constructor
  · intro e
    rw [e, sub_self] at h
    have := (mul_eq_zero.mp h.symm).resolve_left nz
    exact_mod_cast this
  · intro e
    rw [e, Int.cast_zero, mul_zero, sub_eq_zero] at h; exact_mod_cast h

theorem col_sum (X : Table n) {σ τ : Fin n → ℤ} (hτ : ∀ i, τ i = 1 ∨ τ i = -1) (Z : Fin n → Fin n → ℕ)
    (Y : Table n) (d : ∀ i j, difference Y X i j = real σ i * real τ j * Z i j) (j : Fin n) :
    #{i | Y i j = true} = #{i | X i j = true} ↔ ∑ i, σ i * (Z i j : ℤ) = 0 :=
  line_sum (fun j i => X i j) hτ (fun j i => Z i j) (fun j i => Y i j) (fun j i => by
    have := d i j; simp only [difference, of_apply] at this ⊢; rw [this]; ring) j

theorem dot_sum (σ : Fin n → ℤ) (x : Fin n → Fin r → ℕ) (y : Fin r → ℕ) :
    ∑ i, σ i * ((x i ⬝ᵥ y : ℕ) : ℤ) = ∑ a, (∑ i, σ i * (x i a : ℤ)) * y a := by
  simp only [dotProduct]; push_cast; simp_rw [mul_sum, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring

theorem vals_rank (p : Lists n r) : (Matrix.of fun i j => (vals p i j : ℝ)).rank ≤ r := by
  have e : (Matrix.of fun i j => (vals p i j : ℝ)) =
      (Matrix.of fun i a => (p.1 i a : ℝ) : Matrix (Fin n) (Fin r) ℝ) *
        (Matrix.of fun a j => (p.2 j a : ℝ) : Matrix (Fin r) (Fin n) ℝ) := by
    ext i j; simp [vals, dotProduct, Matrix.mul_apply]
  rw [e]; exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (Matrix.of fun (i : Fin n) (a : Fin r) => (p.1 i a : ℝ)))

theorem scaled_rank {σ τ : Fin n → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hτ : ∀ i, τ i = 1 ∨ τ i = -1)
    (Z D : Matrix (Fin n) (Fin n) ℝ) (d : ∀ i j, D i j = real σ i * real τ j * Z i j) : D.rank = Z.rank := by
  have e : D = diagonal (real σ) * Z * diagonal (real τ) := by
    ext i j; rw [mul_diagonal, diagonal_mul, d]; ring
  have u {ρ : Fin n → ℝ} (h : Signs ρ) : IsUnit (diagonal ρ).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]; exact prod_ne_zero_iff.mpr fun i _ => Sgn.ne_zero (h i)
  rw [e, rank_mul_eq_left_of_isUnit_det _ _ (u (real_signs hτ)), rank_mul_eq_right_of_isUnit_det _ _ (u (real_signs hσ))]

theorem bin_of {S T : Finset (Fin r → ℕ)} (o : (S = A r ∧ T = Q r) ∨ (S = Q r ∧ T = A r)) {x y : Fin r → ℕ}
    (hx : x ∈ S) (hy : y ∈ T) : x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1 := by
  have key : ∀ x ∈ Q r, ∀ y ∈ A r, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1 := by
    intro x hx y hy
    rcases (mem_A _).mp hy with rfl | ⟨a, rfl⟩
    · left; exact dotProduct_zero _
    · rw [dotProduct_single, mul_one]; exact (mem_Q _).mp hx a
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [dotProduct_comm]; exact key y hy x hx
  · exact key x hx y hy

/-- Named tables lie in the ball. -/
theorem named_mem {S T : Finset (Fin r → ℕ)} (o : (S = A r ∧ T = Q r) ∨ (S = Q r ∧ T = A r)) (X : Table n)
    {σ τ : Fin n → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hτ : ∀ i, τ i = 1 ∨ τ i = -1) {p : Lists n r}
    (hp : p ∈ fits S T (errors X (real σ) (real τ)) σ τ) : flip X (vals p) ∈ ball r X := by
  obtain ⟨m, u1, u2, v⟩ := mem_filter.mp hp
  obtain ⟨m1, m2⟩ := mem_product.mp m
  rw [Fintype.mem_piFinset] at m1 m2
  have d := flip_diff X (vals p) (fun i j => bin_of o (m1 i) (m2 j)) v
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_, fun j => ?_, ?_⟩
  · rw [line_sum X hσ (vals p) _ d i]
    unfold vals
    have := dot_sum τ p.2 (p.1 i)
    simp_rw [dotProduct_comm (p.2 _)] at this
    rw [this]; exact sum_eq_zero fun a _ => by rw [u2 a, zero_mul]
  · rw [col_sum X hτ (vals p) _ d j]
    unfold vals
    rw [dot_sum]; exact sum_eq_zero fun a _ => by rw [u1 a, zero_mul]
  · rw [scaled_rank hσ hτ (Matrix.of fun i j => (vals p i j : ℝ)) _ d]; exact vals_rank p

theorem flip_inj (X : Table n) {Z Z' : Fin n → Fin n → ℕ} (b : ∀ i j, Z i j = 0 ∨ Z i j = 1)
    (b' : ∀ i j, Z' i j = 0 ∨ Z' i j = 1) (h : flip X Z = flip X Z') : Z = Z' := by
  funext i j
  have := congrFun (congrFun h i) j
  simp only [flip] at this
  rcases b i j with e | e <;> rcases b' i j with e' | e' <;> rw [e, e'] at this ⊢ <;> cases X i j <;> simp at this

/-- A regular member of the ball has few types or names. -/
theorem fixed_split (hr : 1 ≤ r) (X : Table n) {σ τ : Fin n → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hτ : ∀ i, τ i = 1 ∨ τ i = -1) {Y : Table n} (hY : Y ∈ ball r X) (fx : Fixed X (real σ) (real τ) (difference Y X)) :
    (∃ Z : Fin n → Fin n → Bool, #(univ.image Z) * #(univ.image fun j i => Z i j) < (r + 1) * 2 ^ r ∧
      Y = flip X fun i j => if Z i j then 1 else 0) ∨
    ∃ p ∈ onto (A r) (Q r) (errors X (real σ) (real τ)) σ τ ∪ onto (Q r) (A r) (errors X (real σ) (real τ)) σ τ,
      Y = flip X (vals p) := by
  obtain ⟨Z, d, bin, zero⟩ := fx
  obtain ⟨-, l1, l2, rk⟩ := mem_filter.mp hY
  have rZ : Matrix.rank (Z : Matrix (Fin n) (Fin n) ℝ) ≤ r := by rw [← scaled_rank hσ hτ Z _ d]; exact rk
  have back : ∀ W : Fin n → Fin n → ℕ, (∀ i j, Z i j = W i j) → Y = flip X W := by
    intro W hW
    funext i j
    have h := d i j
    rcases bin i j with z | z
    · have w : W i j = 0 := by have := hW i j; rw [z] at this; exact_mod_cast this.symm
      rw [z, mul_zero] at h
      simp only [flip, w, if_true]
      simp only [difference, of_apply] at h
      revert h; cases Y i j <;> cases X i j <;> norm_num
    · have w : W i j = 1 := by have := hW i j; rw [z] at this; exact_mod_cast this.symm
      have nz : difference Y X i j ≠ 0 := by
        rw [h, z, mul_one]; exact mul_ne_zero (Sgn.ne_zero (real_signs hσ i)) (Sgn.ne_zero (real_signs hτ j))
      simp only [flip, w]
      simp only [difference, of_apply] at nz
      revert nz; cases Y i j <;> cases X i j <;> norm_num
  have finish : ∀ {S T : Finset (Fin r → ℕ)}, (∀ a : Fin r, Pi.single a 1 ∈ S) → (∀ a : Fin r, Pi.single a 1 ∈ T) →
      ∀ x y : Fin n → Fin r → ℕ, (∀ i, x i ∈ S) → (∀ j, y j ∈ T) → (∀ v ∈ S, ∃ i, x i = v) → (∀ v ∈ T, ∃ j, y j = v) →
      (∀ i j, Z i j = (x i ⬝ᵥ y j : ℕ)) → (x, y) ∈ onto S T (errors X (real σ) (real τ)) σ τ := by
    intro S T eS eT x y hx hy sx sy v
    have d' : ∀ i j, difference Y X i j = real σ i * real τ j * ((x i ⬝ᵥ y j : ℕ) : ℝ) := fun i j => by rw [d, v]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr hx, Fintype.mem_piFinset.mpr hy⟩,
      fun a => ?_, fun a => ?_, fun e he => ?_⟩, sx, sy⟩
    · obtain ⟨j, hj⟩ := sy _ (eT a)
      have := (col_sum X hτ (fun i j => x i ⬝ᵥ y j) Y d' j).mp (l2 j)
      simpa only [hj, dotProduct_single, mul_one] using this
    · obtain ⟨i, hi⟩ := sx _ (eS a)
      have := (line_sum X hσ (fun i j => x i ⬝ᵥ y j) Y d' i).mp (l1 i)
      simpa only [hi, single_dotProduct, one_mul] using this
    · have := zero e he; rw [v] at this; exact_mod_cast this
  rcases split (r := r) Z bin rZ with s | ⟨x, y, hx, hy, sx, sy, v⟩ | ⟨x, y, hx, hy, sx, sy, v⟩
  · left
    have inj : Function.Injective fun b : Bool => if b then (1 : ℝ) else 0 := by
      intro b b'; cases b <;> cases b' <;> norm_num
    set W : Fin n → Fin n → Bool := fun i j => decide (Z i j = 1)
    have hW : ∀ i j, Z i j = if W i j then (1 : ℝ) else 0 := fun i j => by
      rcases bin i j with h | h <;> simp [W, h]
    refine ⟨W, lt_of_le_of_lt (Nat.mul_le_mul ?_ ?_) s, back _ fun i j => by rw [hW]; split_ifs <;> simp⟩
    · have : univ.image Z = (univ.image W).image fun w j => if w j then (1 : ℝ) else 0 := by
        rw [image_image]; exact image_congr fun i _ => funext fun j => hW i j
      rw [this]; refine (card_image_of_injective _ ?_).ge
      intro w w' h; funext j; exact inj (congrFun h j)
    · have : univ.image Zᵀ = (univ.image fun j i => W i j).image fun w i => if w i then (1 : ℝ) else 0 := by
        rw [image_image]; exact image_congr fun j _ => funext fun i => hW i j
      rw [this]; refine (card_image_of_injective _ ?_).ge
      intro w w' h; funext j; exact inj (congrFun h j)
  · right
    exact ⟨(x, y), mem_union_right _ (finish single_Q single_A x y hx hy sx sy v), back _ v⟩
  · right
    exact ⟨(x, y), mem_union_left _ (finish single_A single_Q x y hx hy sx sy v), back _ v⟩

/-- The number κ. -/
def lead (r : ℕ) : ℝ := (2 - if r = 1 then 1 else 0) / r.factorial

theorem lead_pos (r : ℕ) : 0 < lead r := by unfold lead; split_ifs <;> positivity <;> norm_num

def KK (r : ℕ) : ℝ := ((r : ℝ) + 1) * 2 ^ r

/-- Display (5), for the lists with all letters. -/
theorem labels (hr : 1 ≤ r) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (X : Table n) (σ τ : Fin n → ℤ),
    (∀ i, σ i = 1 ∨ σ i = -1) → (∀ i, τ i = 1 ∨ τ i = -1) → Minimizing X (real σ) (real τ) →
    let N : ℝ := (#(onto (A r) (Q r) (errors X (real σ) (real τ)) σ τ) : ℝ) + #(onto (Q r) (A r) (errors X (real σ) (real τ)) σ τ)
    lead r * (N / 2) ≤ #(ball r X) ∧
      (#(ball r X) : ℝ) ≤ lead r * (N / 2) + C * (KK r ^ n * Real.exp (-(c * n))) := by
  choose! Ct ct ct0 ht using fun t (h : 1 ≤ t) => table_count h
  set K : ℕ := (r + 1) * 2 ^ r with hK
  have KR : KK r = K := by rw [hK, KK]; push_cast; ring
  have K2 : 2 ≤ K := by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    calc 2 ≤ (r + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have K2' : (2 : ℝ) ≤ K := by exact_mod_cast K2
  have ne : (Icc 1 r).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  set q : ℝ := 1 - 1 / K with hq
  have q0 : 0 < q := by rw [hq, sub_pos, div_lt_one (by linarith)]; linarith
  have q1 : q < 1 := by linarith [show 0 < 1 / (K : ℝ) by positivity]
  set l := -Real.log q
  have l0 : 0 < l := by have := Real.log_neg q0 q1; linarith
  set c := min l ((Icc 1 r).inf' ne ct) with hc
  have c0 : 0 < c := lt_min l0 ((lt_inf'_iff ne).mpr fun t ht => ct0 t (mem_Icc.mp ht).1)
  refine ⟨1 + ∑ t ∈ Icc 1 r, |Ct t| + (K : ℝ) ^ 2 * 2 ^ (K ^ 2), c, by positivity, c0, ?_⟩
  intro n X σ τ hσ hτ mn N
  set H := errors X (real σ) (real τ)
  set G := (onto (A r) (Q r) H σ τ).image vals ∪ (onto (Q r) (A r) H σ τ).image vals with hG
  have cG : (#G : ℝ) = lead r * (N / 2) := named hr H σ τ
  have memG : ∀ Z ∈ G, (∀ i j, Z i j = 0 ∨ Z i j = 1) ∧ flip X Z ∈ ball r X := by
    intro Z hZ
    rcases mem_union.mp hZ with h | h <;> obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    · have m := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
      rw [Fintype.mem_piFinset, Fintype.mem_piFinset] at m
      exact ⟨fun i j => bin_of (.inl ⟨rfl, rfl⟩) (m.1 i) (m.2 j), named_mem (.inl ⟨rfl, rfl⟩) X hσ hτ (mem_filter.mp hp).1⟩
    · have m := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
      rw [Fintype.mem_piFinset, Fintype.mem_piFinset] at m
      exact ⟨fun i j => bin_of (.inr ⟨rfl, rfl⟩) (m.1 i) (m.2 j), named_mem (.inr ⟨rfl, rfl⟩) X hσ hτ (mem_filter.mp hp).1⟩
  have cF : #(G.image (flip X)) = #G := card_image_of_injOn fun Z hZ Z' hZ' h =>
    flip_inj X (memG Z hZ).1 (memG Z' hZ').1 h
  constructor
  · rw [← cG, ← cF]
    exact_mod_cast card_le_card (image_subset_iff.mpr fun Z hZ => (memG Z hZ).2)
  let Sm : Finset (Fin n → Fin n → Bool) := {Z | #(univ.image Z) * #(univ.image fun j i => Z i j) < K}
  let Ex : ℕ → Finset (Table n) := fun t =>
    {Y : Table n | (difference Y X).rank = t ∧ ¬ Fixed X (real σ) (real τ) (difference Y X)}
  have cover : ball r X ⊆ G.image (flip X) ∪ ((Icc 1 r).biUnion Ex ∪
      Sm.image fun Z => flip X fun i j => if Z i j then 1 else 0) := by
    intro Y hY
    by_cases fx : Fixed X (real σ) (real τ) (difference Y X)
    · rcases fixed_split hr X hσ hτ hY fx with ⟨Z, h, e⟩ | ⟨p, hp, e⟩
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨Z, mem_filter.mpr ⟨mem_univ _, h⟩, e.symm⟩))
      · refine mem_union_left _ (mem_image.mpr ⟨vals p, ?_, e.symm⟩)
        rcases mem_union.mp hp with hp | hp
        · exact mem_union_left _ (mem_image_of_mem _ hp)
        · exact mem_union_right _ (mem_image_of_mem _ hp)
    · refine mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨(difference Y X).rank, ?_, mem_filter.mpr ⟨mem_univ _, rfl, fx⟩⟩))
      refine mem_Icc.mpr ⟨?_, (mem_filter.mp hY).2.2.2⟩
      by_contra z
      apply fx
      have z' : difference Y X = 0 := by
        have h0 : (difference Y X).rank = 0 := by omega
        rw [← finrank_span_range_row, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at h0
        ext i j; exact congrFun (h0 _ ⟨i, rfl⟩) j
      exact ⟨0, fun i j => by rw [z']; simp, fun i j => .inl rfl, fun _ _ => rfl⟩
  have h1 := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_image_le)) _))
  have h2 : (#(ball r X) : ℝ) ≤ #G + (∑ t ∈ Icc 1 r, (#(Ex t) : ℝ) + #Sm) := by rw [← cF]; exact_mod_cast h1
  have e1 : ∀ t ∈ Icc 1 r, (#(Ex t) : ℝ) ≤ |Ct t| * ((K : ℝ) ^ n * Real.exp (-(c * n))) := by
    intro t htr
    obtain ⟨t1, t2⟩ := mem_Icc.mp htr
    have h := ht t t1 n X _ _ mn
    have a1 : ((t : ℝ) + 1) * 2 ^ t ≤ K := by
      rw [hK]; push_cast
      have : (t : ℝ) ≤ r := by exact_mod_cast t2
      have : (2 : ℝ) ^ t ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) t2
      gcongr
    have a2 : c ≤ ct t := (min_le_right _ _).trans (inf'_le _ htr)
    calc _ ≤ Ct t * (((t : ℝ) + 1) * 2 ^ t) ^ n * Real.exp (-(ct t * n)) := h
      _ ≤ |Ct t| * (((t : ℝ) + 1) * 2 ^ t) ^ n * Real.exp (-(ct t * n)) := by gcongr; exact le_abs_self _
      _ ≤ |Ct t| * (K : ℝ) ^ n * Real.exp (-(c * n)) := by gcongr
      _ = _ := by ring
  have e2 : (#Sm : ℝ) ≤ (K : ℝ) ^ 2 * 2 ^ (K ^ 2) * ((K : ℝ) ^ n * Real.exp (-(c * n))) := by
    have h : (#Sm : ℝ) ≤ (K : ℝ) ^ 2 * 2 ^ (K ^ 2) * ((K : ℝ) - 1) ^ n := by
      have := few n K (by omega)
      have h' : (#Sm : ℝ) ≤ ((K ^ 2 * 2 ^ (K ^ 2) * (K - 1) ^ n : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega)] at h'
      simpa using h'
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have e : (K : ℝ) - 1 = K * q := by rw [hq, mul_sub, mul_one_div_cancel (by linarith), mul_one]
    rw [e, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e' : q = Real.exp (-l) := by rw [neg_neg, Real.exp_log q0]
    calc q ^ n = Real.exp (-(l * n)) := by
          conv_lhs => rw [e', ← Real.exp_nat_mul]
          congr 1; ring
      _ ≤ _ := by rw [Real.exp_le_exp]; have := mul_le_mul_of_nonneg_right (min_le_left l ((Icc 1 r).inf' ne ct)) (Nat.cast_nonneg (α := ℝ) n); linarith
  have e3 := (sum_le_sum e1)
  rw [← sum_mul] at e3
  rw [KR, ← cG]
  have p : 0 ≤ (K : ℝ) ^ n * Real.exp (-(c * n)) := by positivity
  nlinarith

end BallsWeights
