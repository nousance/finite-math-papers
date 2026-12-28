module

public import Review.SymmTextFailProof.Low

@[expose] public section

/-! # Complementary duplication -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmBlockRank
open scoped Classical

variable {n : ℕ}

/-- The graph on the first `t` vertices: rows `0` and `1` are complementary. -/
def seed (ω : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  if i = j then false else if i = 1 then !(if j = 0 then false else ω 0 j) else
    if j = 1 then !(if i = 0 then false else ω 0 i) else ω i j

def base (t u : ℕ) : ℕ := if u < t then u else u - t + 2

def highX (t : ℕ) (ω : ℕ → ℕ → Bool) : Board n := fun u v =>
  (seed ω (base t u) (base t v) ^^ (decide (t ≤ u.1) ^^ decide (t ≤ v.1)))

theorem seed_symm {ω : ℕ → ℕ → Bool} (h : ∀ i j, ω i j = ω j i) (i j : ℕ) : seed ω i j = seed ω j i := by
  unfold seed
  by_cases e : i = j
  · subst e; rfl
  · simp only [e, Ne.symm e, if_false]
    by_cases i1 : i = 1
    · subst i1
      by_cases j1 : j = 1
      · exact absurd j1.symm e
      · simp [j1]
    · by_cases j1 : j = 1
      · simp [i1, j1]
      · simp [i1, j1, h i j]

/-- The first two rows sum to the all-ones row. -/
theorem seed_ones (ω : ℕ → ℕ → Bool) (j : ℕ) : seed ω 1 j = !seed ω 0 j := by
  unfold seed
  by_cases j0 : j = 0
  · subst j0; simp
  · by_cases j1 : j = 1
    · subst j1; simp
    · simp [j0, j1, Ne.symm j0, Ne.symm j1]

theorem highX_symm {t : ℕ} {ω : ℕ → ℕ → Bool} (h : ∀ i j, ω i j = ω j i) (u v : Fin n) :
    highX t ω u v = highX t ω v u := by
  simp only [highX]; rw [seed_symm h, Bool.xor_comm (decide (t ≤ u.1))]

theorem highX_good {t : ℕ} {ω : ℕ → ℕ → Bool} (h : ∀ i j, ω i j = ω j i) (hollow : Bool) :
    Good (highX t ω : Board n) hollow :=
  ⟨highX_symm h, fun _ u => by simp [highX, seed]⟩

theorem base_lt {t u : ℕ} (hu : u < n) (hn : n ≤ 2*t-2) (ht : 2 ≤ t) : base t u < t := by
  unfold base; split <;> omega

/-- The new rows are combinations of old ones. -/
theorem highX_rank {t : ℕ} (ω : ℕ → ℕ → Bool) (ht : 2 ≤ t) (htn : t ≤ n) (hn : n ≤ 2*t-2) :
    (rational (highX t ω : Board n)).rank ≤ t := by
  let o : Fin t → Fin n := Fin.castLE htn
  let M : Matrix (Fin n) (Fin t) ℚ := Matrix.of fun u i =>
    if u.1 < t then (if i.1 = u.1 then 1 else 0) else
      (if i.1 = 0 then 1 else 0) + (if i.1 = 1 then 1 else 0) - (if i.1 = base t u then 1 else 0)
  have pick : ∀ (a : ℕ) (ha : a < t) (f : Fin t → ℚ), ∑ i, (if i.1 = a then (1:ℚ) else 0) * f i = f ⟨a, ha⟩ := by
    intro a ha f
    rw [sum_eq_single ⟨a, ha⟩]
    · simp
    · intro b _ hb; rw [if_neg (fun e => hb (Fin.ext e)), zero_mul]
    · simp
  have e : rational (highX t ω : Board n) = M * (rational (highX t ω : Board n)).submatrix o id := by
    ext u v
    rw [Matrix.mul_apply]
    simp only [M, of_apply, submatrix_apply, id]
    by_cases hu : u.1 < t
    · simp only [hu, if_true]
      rw [pick u.1 hu]; rfl
    · simp only [hu, if_false, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
      have bl := base_lt u.2 hn ht
      rw [pick 0 (by omega), pick 1 (by omega), pick _ bl]
      have b0 : base t 0 = 0 := if_pos (by omega)
      have b1 : base t 1 = 1 := if_pos (by omega)
      have bb : base t (base t u) = base t u := if_pos bl
      have n0 : ¬ t ≤ 0 := by omega
      have n1 : ¬ t ≤ 1 := by omega
      simp only [rational, of_apply, highX, o, Fin.castLE_mk, b0, b1, bb, n0, n1, bl.not_ge, not_lt.1 hu,
        seed_ones, decide_true, decide_false]
      cases seed ω 0 (base t v) <;> cases seed ω (base t u) (base t v) <;> cases decide (t ≤ v.1) <;> simp
  rw [e]
  exact (rank_mul_le_left _ _).trans ((rank_le_width _).trans le_rfl)

/-- The bits read from unordered pairs. -/
def bits (ω : Sym2 (Fin n) → Bool) (i j : ℕ) : Bool :=
  if h : i < n ∧ j < n then ω s(⟨i, h.1⟩, ⟨j, h.2⟩) else false

theorem bits_symm (ω : Sym2 (Fin n) → Bool) (i j : ℕ) : bits ω i j = bits ω j i := by
  unfold bits
  by_cases h : i < n ∧ j < n
  · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩, Sym2.eq_swap]
  · rw [dif_neg h, dif_neg fun h' => h ⟨h'.2, h'.1⟩]

/-- The free vertices: the first `t` without the second one. -/
def freeV (n t : ℕ) : Finset (Fin n) := univ.filter fun i => i.1 < t ∧ i.1 ≠ 1

theorem freeV_card {t : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) : (freeV n t).card = t - 1 := by
  have e : insert ⟨1, by omega⟩ (freeV n t) = univ.image (Fin.castLE htn) := by
    ext i
    simp only [freeV, mem_insert, mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff]
    constructor
    · rintro (h | h)
      · exact ⟨⟨i, by omega⟩, rfl⟩
      · exact ⟨⟨i, h.1⟩, rfl⟩
    · rintro ⟨a, ha⟩
      have := a.2
      simp only [Fin.val_castLE] at ha
      omega
  have h1 := congrArg card e
  rw [card_insert_of_notMem (by simp [freeV]), card_image_of_injective _ (Fin.castLE_injective htn), card_univ,
    Fintype.card_fin] at h1
  omega

def freeE (n t : ℕ) : Finset (Sym2 (Fin n)) := (freeV n t).offDiag.image Sym2.mk.uncurry

theorem highX_fix {t : ℕ} (ω ω' : Sym2 (Fin n) → Bool)
    (e : (highX t (bits ω) : Board n) = highX t (bits ω')) : ∀ a ∈ freeE n t, ω a = ω' a := by
  intro a ha
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 ha
  obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hxy
  obtain ⟨-, x1, x2⟩ := mem_filter.1 h1
  obtain ⟨-, y1, y2⟩ := mem_filter.1 h2
  have := congrFun (congrFun e x) y
  have ne : x.1 ≠ y.1 := fun e => h3 (Fin.ext e)
  simpa [highX, base, x1, y1, seed, ne, x2, y2, x1.not_ge, y1.not_ge, bits] using this

/-- Two rows of the seed agree, or are complementary, at few places. -/
def Alike (t : ℕ) (q : (Fin n × Fin n) × Bool) (ω : Sym2 (Fin n) → Bool) : Prop :=
  8*((univ.filter fun l : Fin n => 2 ≤ l.1 ∧ l.1 < t ∧ l ≠ q.1.1 ∧ l ≠ q.1.2).filter fun l : Fin n =>
    (seed (bits ω) q.1.1 l ^^ seed (bits ω) q.1.2 l) ≠ q.2).card ≤ t - 4

theorem places_card {t : ℕ} (htn : t ≤ n) (i j : Fin n) :
    t - 4 ≤ (univ.filter fun l : Fin n => 2 ≤ l.1 ∧ l.1 < t ∧ l ≠ i ∧ l ≠ j).card := by
  have h1 : ((univ : Finset (Fin (t-2))).image fun k => (⟨k.1+2, by have := k.2; omega⟩ : Fin n)) ⊆
      (univ.filter fun l : Fin n => 2 ≤ l.1 ∧ l.1 < t ∧ l ≠ i ∧ l ≠ j) ∪ {i, j} := by
    intro l hl
    obtain ⟨k, -, rfl⟩ := mem_image.1 hl
    have := k.2
    by_cases a : (⟨k.1+2, by omega⟩ : Fin n) = i
    · simp [a]
    · by_cases b : (⟨k.1+2, by omega⟩ : Fin n) = j
      · simp [b]
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by simp, by simp only; omega, a, b⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [card_image_of_injective _ (fun a b h => by simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)), card_univ,
    Fintype.card_fin] at h2
  have := card_le_two (a := i) (b := j)
  omega

theorem alike_rare {t : ℕ} (htn : t ≤ n) (hn0 : 0 < n) {i j : Fin n} (hi : 2 ≤ i.1) (it : i.1 < t) (jt : j.1 < t) (hij : i ≠ j) (σ : Bool) :
    ((univ.filter (Alike t ((i, j), σ))).card : ℝ) ≤ (2:ℝ)^(Fintype.card (Sym2 (Fin n))) * (3/4)^(t-4) := by
  set L := univ.filter fun l : Fin n => 2 ≤ l.1 ∧ l.1 < t ∧ l ≠ i ∧ l ≠ j with hL
  have cL : t - 4 ≤ L.card := places_card htn i j
  let j' : Fin n := if j.1 = 1 then ⟨0, hn0⟩ else j
  let τ : Bool := decide (j.1 = 1)
  have hj' : j' ≠ i := by
    simp only [j']
    split
    · intro e; have := congrArg Fin.val e; simp only at this; omega
    · exact hij.symm
  have inj : Function.Injective fun l : Fin n => s(i, l) := fun a b h => by
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  let p : Sym2 (Fin n) → Sym2 (Fin n) := Sym2.map fun x => if x = i then j' else x
  have hp : ∀ l ∈ L, p s(i, l) = s(j', l) := fun l hl => by
    have := (mem_filter.1 hl).2.2.2.1
    simp [p, this]
  set A := L.image fun l => s(i, l) with hA
  have cA : A.card = L.card := card_image_of_injective _ inj
  have out : ∀ a ∈ A, p a ∉ A := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := mem_image.1 ha
    rw [hp l hl]
    intro h
    obtain ⟨l', hl', e⟩ := mem_image.1 h
    obtain ⟨-, b1, b2, b3, b4⟩ := mem_filter.1 hl'
    rcases Sym2.eq_iff.1 e with ⟨a1, -⟩ | ⟨a1, a2⟩
    · exact hj' a1.symm
    · exact (mem_filter.1 hl).2.2.2.1 a1.symm
  have row : ∀ ω : Sym2 (Fin n) → Bool, ∀ l ∈ L, (seed (bits ω) i l ^^ seed (bits ω) j l) = (ω s(i,l) ^^ ω s(j', l) ^^ τ) := by
    intro ω l hl
    obtain ⟨-, b1, b2, b3, b4⟩ := mem_filter.1 hl
    have c3 : i.1 ≠ l.1 := fun e => b3 (Fin.ext e.symm)
    have c4 : j.1 ≠ l.1 := fun e => b4 (Fin.ext e.symm)
    have r1 : seed (bits ω) i l = ω s(i, l) := by
      have d1 : i.1 ≠ 1 := by omega
      have d2 : l.1 ≠ 1 := by omega
      simp [seed, c3, d1, d2, bits]
    have r2 : seed (bits ω) j l = (ω s(j', l) ^^ τ) := by
      by_cases j1 : j.1 = 1
      · have : (1:ℕ) ≠ l.1 := by omega
        have d1 : l.1 ≠ 0 := by omega
        simp [seed, j1, this, d1, bits, j', τ, hn0]
      · have d2 : l.1 ≠ 1 := by omega
        simp [seed, c4, j1, d2, bits, j', τ]
    rw [r1, r2, Bool.xor_assoc]
  have key := tail_pair A (fun _ => (σ ^^ τ)) p out
  refine le_trans (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) (key.trans ?_)
  · have h := (mem_filter.1 hω).2
    simp only [Alike] at h
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have : (A.filter fun a => (ω a ^^ ω (p a)) ≠ (σ ^^ τ)).card ≤
        (L.filter fun l : Fin n => (seed (bits ω) i l ^^ seed (bits ω) j l) ≠ σ).card := by
      rw [hA, filter_image]
      refine card_image_le.trans (card_le_card fun l hl => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hl
      refine mem_filter.2 ⟨h1, ?_⟩
      rw [row ω l h1]
      rw [hp l h1] at h2
      revert h2
      cases ω s(i, l) <;> cases ω s(j', l) <;> cases σ <;> cases τ <;> simp
    rw [cA]
    have h' : 8*(L.filter fun l : Fin n => (seed (bits ω) i l ^^ seed (bits ω) j l) ≠ σ).card ≤ t - 4 := h
    omega
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [cA]; exact cL)) (by positivity)

def dist (X : Board n) (u v : Fin n) : ℕ := (univ.filter fun l : Fin n => X u l ≠ X v l).card

theorem dist_comm (X : Board n) (u v : Fin n) : dist X u v = dist X v u :=
  congrArg card (filter_congr fun l _ => ne_comm)

theorem rows_differ {t : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) (hn : n ≤ 2*t-2) (ω : Sym2 (Fin n) → Bool)
    (h : ∀ i j : Fin n, 2 ≤ i.1 → i.1 < t → j.1 < t → i ≠ j → ∀ σ, ¬ Alike t ((i, j), σ) ω) {u v : Fin n} (huv : u ≠ v) :
    t - 4 ≤ 8*dist (highX t (bits ω)) u v := by
  have bu := base_lt u.2 hn ht
  have bv := base_lt v.2 hn ht
  let i : Fin n := ⟨base t u, by omega⟩
  let j : Fin n := ⟨base t v, by omega⟩
  have old : ∀ (w l : Fin n), l.1 < t → highX t (bits ω) w l = (seed (bits ω) (base t w) l ^^ decide (t ≤ w.1)) := by
    intro w l hl
    have : base t l = l := if_pos hl
    simp [highX, this, hl.not_ge]
  have gen : ∀ {u v : Fin n} (_ : 2 ≤ base t u) (bu : base t u < t) (bv : base t v < t) (_ : base t u ≠ base t v),
      t - 4 ≤ 8*dist (highX t (bits ω)) u v := by
    intro u v h2 bu bv hne
    have := h ⟨base t u, by omega⟩ ⟨base t v, by omega⟩ h2 bu bv (fun e => hne (congrArg Fin.val e))
      (decide (t ≤ u.1) ^^ decide (t ≤ v.1))
    simp only [Alike, not_le] at this
    refine this.le.trans (Nat.mul_le_mul_left _ (card_le_card fun l hl => ?_))
    obtain ⟨h3, h4⟩ := mem_filter.1 hl
    have h5 := (mem_filter.1 h3).2.2.1
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [old u l h5, old v l h5]
    revert h4
    cases seed (bits ω) (base t u) l <;> cases seed (bits ω) (base t v) l <;> cases decide (t ≤ u.1) <;>
      cases decide (t ≤ v.1) <;> simp
  have all : (∀ l : Fin n, l.1 < t → highX t (bits ω) u l ≠ highX t (bits ω) v l) → t - 4 ≤ 8*dist (highX t (bits ω)) u v := by
    intro ha
    have : t - 4 ≤ dist (highX t (bits ω)) u v := (places_card htn i j).trans
      (card_le_card fun l hl => mem_filter.2 ⟨mem_univ l, ha l (mem_filter.1 hl).2.2.1⟩)
    omega
  by_cases e : base t u = base t v
  · refine all fun l hl => ?_
    rw [old u l hl, old v l hl, e]
    have : decide (t ≤ u.1) = !decide (t ≤ v.1) := by
      have ne : u.1 ≠ v.1 := fun e => huv (Fin.ext e)
      unfold base at e
      by_cases a : u.1 < t <;> by_cases b : v.1 < t
      · simp only [a, b, if_true] at e; exact absurd e ne
      · simp [a.not_ge, not_lt.1 b]
      · simp [not_lt.1 a, b.not_ge]
      · simp only [a, b, if_false] at e; omega
    rw [this]
    cases seed (bits ω) (base t v) l <;> cases decide (t ≤ v.1) <;> simp
  · by_cases h2 : 2 ≤ base t u
    · exact gen h2 bu bv e
    · by_cases h3 : 2 ≤ base t v
      · rw [dist_comm]; exact gen h3 bv bu (Ne.symm e)
      · refine all fun l hl => ?_
        have ou : u.1 < t := by by_contra a; unfold base at h2; rw [if_neg a] at h2; omega
        have ov : v.1 < t := by by_contra a; unfold base at h3; rw [if_neg a] at h3; omega
        rw [old u l hl, old v l hl]
        have hh : (base t u = 0 ∧ base t v = 1) ∨ (base t u = 1 ∧ base t v = 0) := by omega
        rcases hh with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, seed_ones] <;> simp [ou.not_ge, ov.not_ge]

/-- A partition into at most `t` twin classes: two vertices of one class have the same neighbours
among all other vertices. -/
def FewTwinClasses (Y : Board n) (t : ℕ) : Prop :=
  ∃ κ : Fin n → Fin t, ∀ u v, κ u = κ v → ∀ l, l ≠ u → l ≠ v → Y u l = Y v l

theorem twin_edits {X Y : Board n} (sX : ∀ i j, X i j = X j i) (sY : ∀ i j, Y i j = Y j i) (dX : ∀ i, X i i = Y i i)
    {t δ : ℕ} (hY : FewTwinClasses Y t) (hδ : ∀ u v, u ≠ v → δ + 2 ≤ dist X u v) : (n-t)*δ ≤ 4*edits X Y := by
  let e : Fin n → ℕ := fun u => (univ.filter fun l : Fin n => X u l ≠ Y u l).card
  let B : Finset (Fin n) := univ.filter fun u => 2*e u < δ
  obtain ⟨κ, hκ⟩ := hY
  have cB : B.card ≤ t := by
    refine le_trans (card_le_card_of_injOn κ (fun u _ => mem_coe.2 (mem_univ _)) ?_) (by rw [card_univ, Fintype.card_fin])
    intro u hu v hv huv
    by_contra ne
    have h1 := (mem_filter.1 (mem_coe.1 hu)).2
    have h2 := (mem_filter.1 (mem_coe.1 hv)).2
    have h3 : dist X u v ≤ e u + e v + 2 := by
      refine (card_le_card (t := ((univ.filter fun l : Fin n => X u l ≠ Y u l) ∪
        (univ.filter fun l : Fin n => X v l ≠ Y v l)) ∪ {u, v}) fun l hl => ?_).trans
        ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_le_two))
      have hl := (mem_filter.1 hl).2
      by_cases lu : l = u
      · simp [lu]
      by_cases lv : l = v
      · simp [lv]
      refine mem_union_left _ ?_
      by_cases a : X u l = Y u l
      · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun b => hl ?_⟩)
        rw [a, b]; exact hκ u v huv l lu lv
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, a⟩)
    have := hδ u v ne
    omega
  have h1 : (n-t)*δ ≤ 2*∑ u, e u := by
    calc (n-t)*δ ≤ (Bᶜ).card*δ := Nat.mul_le_mul_right _ (by rw [card_compl, Fintype.card_fin]; omega)
      _ = ∑ _u ∈ Bᶜ, δ := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ Bᶜ, 2*e u := sum_le_sum fun u hu => by
        have := mem_compl.1 hu
        simp only [B, mem_filter, mem_univ, true_and, not_lt] at this
        exact this
      _ ≤ ∑ u, 2*e u := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [mul_sum]
  have h2 : ∑ u, e u ≤ edits X Y + edits X Y := by
    have : ∑ u, e u = (univ.filter fun p : Fin n × Fin n => X p.1 p.2 ≠ Y p.1 p.2).card := by
      simp only [e, card_filter, ← univ_product_univ, sum_product]
    rw [this]
    refine le_trans (card_le_card (t := (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ X p.1 p.2 ≠ Y p.1 p.2) ∪
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ X p.1 p.2 ≠ Y p.1 p.2).image Prod.swap) fun p hp => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    have hp := (mem_filter.1 hp).2
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, hp⟩)
    · exact absurd (by rw [h]; exact dX _) hp
    · exact mem_union_right _ (mem_image.2 ⟨(p.2, p.1), mem_filter.2 ⟨mem_univ _, h, by rw [sX, sY]; exact hp⟩, rfl⟩)
  omega

theorem high_exponent {n t N : ℕ} (hn : 4*n ≤ 5*t) (htn : t ≤ n) (ht : 20 ≤ t) (fin : 2^((t-1).choose 2) ≤ 2*N) :
    (2:ℝ)^(lead n t - 4*n) ≤ N := by
  have fin' : (2:ℝ)^((t-1).choose 2) ≤ 2*(N:ℝ) := by exact_mod_cast fin
  refine le_of_mul_le_mul_left (le_trans ?_ fin') two_pos
  rw [← Real.rpow_natCast]
  have h1 : 4*(n:ℝ) ≤ 5*t := by exact_mod_cast hn
  have h2 : (t:ℝ) ≤ n := by exact_mod_cast htn
  have h3 : (20:ℝ) ≤ t := by exact_mod_cast ht
  calc 2*(2:ℝ)^(lead n t - 4*n) = (2:ℝ)^(1 + (lead n t - 4*n)) := by rw [Real.rpow_add two_pos, Real.rpow_one]
    _ ≤ _ := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have l : lead n t = (t:ℝ)^2/2 := max_eq_left (by nlinarith)
      rw [l, Nat.cast_choose_two, Nat.cast_sub (by omega)]
      push_cast
      nlinarith

set_option maxHeartbeats 400000 in
theorem high_graphs {t : ℕ} (hn : 4*n ≤ 5*t) (htn : t ≤ n) (ht : 21 ≤ t) (hollow : Bool)
    (big : 8*(t:ℝ)^2*(3/4)^(t-4) ≤ 1/2) :
    (2:ℝ)^(lead n t - 4*n) ≤ ((family n t hollow false).filter fun X =>
      ∀ Y : Board n, Good Y true → FewTwinClasses Y t → (n-t)*(t-20) ≤ 32*edits X Y).card := by
  let I : Finset ((Fin n × Fin n) × Bool) := univ.filter fun q => 2 ≤ q.1.1.1 ∧ q.1.1.1 < t ∧ q.1.2.1 < t ∧ q.1.1 ≠ q.1.2
  obtain ⟨𝒢, h𝒢, half⟩ := half_left I (Alike t) (q := (3/4:ℝ)^(t-4)) (fun q hq => by
    obtain ⟨-, a, b, c, d⟩ := mem_filter.1 hq
    exact alike_rare htn (by omega) a b c d q.2) (by
    have c1 : I.card ≤ 8*t^2 := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have : n ≤ 2*t := by omega
      nlinarith
    have c2 : (I.card : ℝ) ≤ 8*(t:ℝ)^2 := by exact_mod_cast c1
    refine le_trans ?_ big
    gcongr)
  have cnt := image_count (fun ω => (highX t (bits ω) : Board n)) (freeE n t) highX_fix _ half
  have sub : 𝒢.image (fun ω => (highX t (bits ω) : Board n)) ⊆ (family n t hollow false).filter fun X =>
      ∀ Y : Board n, Good Y true → FewTwinClasses Y t → (n-t)*(t-20) ≤ 32*edits X Y := by
    intro X hX
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hX
    have hω := h𝒢 ω hω
    have g := highX_good (n := n) (t := t) (bits_symm ω)
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, g hollow, ?_⟩, fun Y gY hY => ?_⟩
    · simp only [Bool.false_eq_true, ite_false]
      exact highX_rank _ (by omega) htn (by omega)
    · have key := twin_edits (X := highX t (bits ω)) (g true).1 gY.1 (fun i => by rw [(g true).2 rfl, gY.2 rfl]) hY
        (δ := (t-20+7)/8) (fun u v huv => by
          have := rows_differ (by omega) htn (by omega) ω (fun i j a b c d σ => hω ((i, j), σ)
            (mem_filter.2 ⟨mem_univ _, a, b, c, d⟩)) huv
          omega)
      calc (n-t)*(t-20) ≤ (n-t)*(8*((t-20+7)/8)) := Nat.mul_le_mul_left _ (by omega)
        _ = 8*((n-t)*((t-20+7)/8)) := by ring
        _ ≤ 8*(4*edits (highX t (bits ω)) Y) := Nat.mul_le_mul_left _ key
        _ = _ := by ring
  have fin := cnt.trans (Nat.mul_le_mul_left 2 (card_le_card sub))
  rw [freeE, Sym2.card_image_offDiag, freeV_card (by omega) htn] at fin
  exact high_exponent hn htn (by omega) fin

end FiniteMath.SymmText
