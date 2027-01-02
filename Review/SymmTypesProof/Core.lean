module

public import Review.SymmTypesProof.Extend

@[expose] public section

/-! # The core: free positions over a background of groups -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset Matrix Module
open scoped Classical

/-- Group of a vertex: consecutive groups of size `b`, separately among the first `a` vertices and the others. -/
def gr (a b i : ℕ) : ℕ := if i < a then i / b else a / b + 1 + (i - a) / b

/-- Position inside a group of inactive vertices. -/
def off (a b i : ℕ) : ℕ := (i - a) % b

theorem gr_active {a b i : ℕ} : gr a b i ≤ a / b ↔ i < a := by
  unfold gr
  split
  · next h => simp [h, Nat.div_le_div_right h.le]
  · next h => simp only [h, iff_false, not_le]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

theorem gr_mono {a b i j : ℕ} (h : i ≤ j) : gr a b i ≤ gr a b j := by
  by_cases hj : j < a
  · have hi : i < a := by omega
    simp only [gr, hi, hj, ite_true]
    exact Nat.div_le_div_right h
  · by_cases hi : i < a
    · have h1 := (gr_active (a := a) (b := b)).2 hi
      have h2 : ¬ gr a b j ≤ a / b := fun h => hj (gr_active.1 h)
      omega
    · simp only [gr, hi, hj, ite_false]
      have := Nat.div_le_div_right (c := b) (show i - a ≤ j - a by omega)
      omega

theorem gr_lt {a b i j : ℕ} (h : gr a b i ≠ gr a b j) : i < j ↔ gr a b i < gr a b j := by
  constructor
  · intro h1; exact lt_of_le_of_ne (gr_mono h1.le) h
  · intro h1
    by_contra h2
    exact absurd (gr_mono (a := a) (b := b) (not_lt.1 h2)) (not_le.2 h1)

theorem gr_bound {a b N i : ℕ} (ha : a ≤ N) (hi : i < N) : gr a b i < N / b + 2 := by
  unfold gr
  split
  · have := Nat.div_le_div_right (c := b) (show i ≤ N by omega); omega
  · have h1 : a / b + (i - a) / b ≤ (a + (i-a)) / b := Nat.add_div_le_add_div _ _ _
    have := Nat.div_le_div_right (c := b) (show a + (i-a) ≤ N by omega)
    omega

theorem off_lt {a b i j : ℕ} (hi : a ≤ i) (hj : a ≤ j) (h : gr a b i = gr a b j) : off a b i < off a b j ↔ i < j := by
  simp only [gr, off, hi.not_gt, hj.not_gt, ite_false] at h ⊢
  have h1 := Nat.div_add_mod (i-a) b
  have h2 := Nat.div_add_mod (j-a) b
  have h3 : (i-a)/b = (j-a)/b := by omega
  rw [h3] at h1
  omega

variable {L : Finset ℂ}

/-- Letters of the background. -/
def bgl (a b : ℕ) (γ : ℕ → ℕ → ↥L) (c : ℕ → ℕ → ↥L) (i j : ℕ) : ↥L :=
  if gr a b i = gr a b j then γ (off a b i) (off a b j) else c (gr a b i) (gr a b j)

/-- Letters of the core: free positions `i < a`, `j < g`. -/
def corel (a g b : ℕ) (γ : ℕ → ℕ → ↥L) (c : ℕ → ℕ → ↥L) (x : ℕ → ℕ → ↥L) (i j : ℕ) : ↥L :=
  if i < a ∧ j < g then x i j else bgl a b γ c i j

/-- Diagonal of the core. -/
def cored (a b : ℕ) (δ₀ : ℂ) (δ : ℕ → ℂ) (i : ℕ) : ℂ := if i < a then δ₀ else δ (off a b i)

/-- The free part alone. -/
def part (k : Kind) (N a g : ℕ) (δ₀ : ℂ) (x : ℕ → ℕ → ↥L) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i < j then (if i.1 < a ∧ j.1 < g then (x i j : ℂ) else 0)
    else if j < i then (if j.1 < a ∧ i.1 < g then k.sign * (x j i : ℂ) else 0) else if i.1 < a then δ₀ else 0

theorem part_rank (k : Kind) {N a g : ℕ} (hag : a ≤ g) (hg : g ≤ N) (δ₀ : ℂ) (x : ℕ → ℕ → ↥L) :
    (part k N a g δ₀ x).rank ≤ min g (2*a) := by
  have c : ∀ m, m ≤ N → ((univ : Finset (Fin N)).filter fun i => i.1 < m).card = m := by
    intro m hm
    rw [Fin.card_filter_val_lt]; omega
  refine le_min ?_ ?_
  · refine (rank_rows (univ.filter fun i => i.1 < g) _ fun i hi j => ?_).trans_eq (c g hg)
    simp only [mem_filter, mem_univ, true_and, not_lt] at hi
    simp only [part, of_apply]
    rcases lt_trichotomy i j with h | h | h
    · have : ¬ j.1 < g := by have : i.1 < j.1 := h; omega
      simp [h, this]
    · subst h; have : ¬ i.1 < a := by omega
      simp [this]
    · simp [h, h.not_gt, hi.not_gt]
  · refine (rank_cross (univ.filter fun i => i.1 < a) _ fun i hi j hj => ?_).trans_eq (by rw [c a (hag.trans hg)])
    simp only [mem_filter, mem_univ, true_and, not_lt] at hi hj
    simp only [part, of_apply, hi.not_gt, hj.not_gt, false_and, ite_false, ite_self]

/-- The background contributes little rank. -/
theorem core_split (k : Kind) {N a g b ρ : ℕ} (hb : 0 < b) (hag : a ≤ g) (hg : g = a ∨ g = N) (haN : a ≤ N) (δ₀ : ℂ)
    (γ : ℕ → ℕ → ↥L) (δ : ℕ → ℂ) (hγ : (tab k b γ δ).rank ≤ ρ) (c : ℕ → ℕ → ↥L) :
    ∃ Y : Matrix (Fin N) (Fin N) ℂ, Y.rank ≤ (N/b+2)*(ρ+1) ∧ ∀ x, tab k N (corel a g b γ c x) (cored a b δ₀ δ) = part k N a g δ₀ x + Y := by
  let Gt := tab k b γ δ
  let Y1 : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => if gr a b i = gr a b j then 0 else
    if i < j then (if i.1 < a ∧ j.1 < g then 0 else (c (gr a b i) (gr a b j) : ℂ)) else
      if j.1 < a ∧ i.1 < g then 0 else k.sign * (c (gr a b j) (gr a b i) : ℂ)
  let Y2 : ℕ → Matrix (Fin N) (Fin N) ℂ := fun u => Matrix.of fun i j => if gr a b i = u ∧ gr a b j = u ∧ a ≤ i.1 then
    Gt ⟨off a b i, Nat.mod_lt _ hb⟩ ⟨off a b j, Nat.mod_lt _ hb⟩ else 0
  refine ⟨Y1 + ∑ u ∈ range (N/b+2), Y2 u, ?_, fun x => ?_⟩
  · have h1 : Y1.rank ≤ N/b+2 := by
      have := rank_classes (range (N/b+2)) Y1 (fun i => gr a b i) (fun i => mem_range.2 (gr_bound haN i.2))
        (fun u j => if u = gr a b j then 0 else if u < gr a b j then (if u ≤ a/b ∧ j.1 < g then 0 else (c u (gr a b j) : ℂ)) else
          if j.1 < a ∧ (g = N ∨ u ≤ a/b) then 0 else k.sign * (c (gr a b j) u : ℂ)) fun i j => by
          simp only [Y1, of_apply]
          by_cases h : gr a b i = gr a b j
          · simp [h]
          · have e1 : (i < j) = (gr a b i < gr a b j) := propext (gr_lt h)
            have e2 : (gr a b i ≤ a/b) = (i.1 < a) := propext gr_active
            have e3 : (i.1 < g) = (g = N ∨ i.1 < a) := by
              rcases hg with h | h <;> subst h
              · by_cases h3 : g = N
                · simp [h3]
                · simp [h3]
              · simp
            simp only [h, ite_false, e1, e2, e3]
      simpa using this
    have h2 : (∑ u ∈ range (N/b+2), Y2 u).rank ≤ (range (N/b+2)).card * ρ := by
      refine rank_sum _ _ _ fun u _ => ?_
      have e : Y2 u = (Matrix.of fun (i : Fin N) (s : Fin b) => if gr a b i = u ∧ a ≤ i.1 ∧ off a b i = s then (1:ℂ) else 0) * Gt *
          (Matrix.of fun (s : Fin b) (j : Fin N) => if gr a b j = u ∧ off a b j = s then (1:ℂ) else 0) := by
        ext i j
        rw [Matrix.mul_apply, Finset.sum_eq_single (⟨off a b j, Nat.mod_lt _ hb⟩ : Fin b)]
        · rw [Matrix.mul_apply, Finset.sum_eq_single (⟨off a b i, Nat.mod_lt _ hb⟩ : Fin b)]
          · by_cases h1 : gr a b i = u <;> by_cases h2 : gr a b j = u <;> by_cases h3 : a ≤ i.1 <;> simp [Y2, h1, h2, h3]
          · intro s _ hs
            have : off a b i ≠ s := fun h => hs (Fin.ext h.symm)
            simp [this]
          · simp
        · intro s _ hs
          have : off a b j ≠ s := fun h => hs (Fin.ext h.symm)
          simp [this]
        · simp
      rw [e]
      exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hγ)
    rw [card_range] at h2
    refine (rank_add _ _).trans ?_
    rw [mul_add, mul_one, add_comm]
    omega
  · ext i j
    have sum : (∑ u ∈ range (N/b+2), Y2 u) i j = if gr a b i = gr a b j ∧ a ≤ i.1 then
        Gt ⟨off a b i, Nat.mod_lt _ hb⟩ ⟨off a b j, Nat.mod_lt _ hb⟩ else 0 := by
      rw [Matrix.sum_apply, Finset.sum_eq_single (gr a b i)]
      · simp only [Y2, of_apply, true_and, eq_comm]
      · intro u _ hu; simp [Y2, hu.symm]
      · intro h; exact absurd (mem_range.2 (gr_bound haN i.2)) h
    rw [Matrix.add_apply, Matrix.add_apply, sum]
    simp only [tab, mat, part, Y1, of_apply, corel, bgl, cored]
    by_cases same : gr a b i = gr a b j
    · have act : i.1 < a ↔ j.1 < a := by rw [← gr_active (b := b), ← gr_active (b := b), same]
      by_cases ha : i.1 < a
      · have hj := act.1 ha
        simp [same, ha, hj, ha.not_ge, show i.1 < g by omega, show j.1 < g by omega]
      · have hj : ¬ j.1 < a := fun h => ha (act.2 h)
        have o1 : off a b i < off a b j ↔ i < j := off_lt (not_lt.1 ha) (not_lt.1 hj) same
        have o2 : off a b j < off a b i ↔ j < i := off_lt (not_lt.1 hj) (not_lt.1 ha) same.symm
        simp only [same, ha, hj, false_and, ite_false, ite_true, not_lt.1 ha, and_self, ite_self, zero_add, Gt, tab, mat, of_apply, Fin.lt_def, o1, o2]
    · have ne : i ≠ j := fun h => same (by rw [h])
      simp only [same, false_and, ite_false, add_zero]
      rcases lt_or_gt_of_ne ne with h | h
      · simp only [h, ite_true]
        split <;> simp
      · have same' : ¬ gr a b j = gr a b i := fun h => same h.symm
        simp only [h, h.not_gt, ite_true, ite_false, same']
        split <;> simp

theorem two_block (k : Kind) {N s : ℕ} (hs : 2*s ≤ N) (X : Matrix (Fin N) (Fin N) ℂ) {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂)
    (h1 : ∀ i j : Fin s, X ⟨i, by omega⟩ ⟨s+j, by omega⟩ = if i = j then c₁ else c₂)
    (h2 : ∀ i j : Fin s, X ⟨s+j, by omega⟩ ⟨i, by omega⟩ = k.sign * if i = j then c₁ else c₂)
    (h3 : ∀ i j : Fin s, X ⟨s+i, by omega⟩ ⟨s+j, by omega⟩ = 0) : 2*s ≤ X.rank + 2 := by
  let e : Fin s ⊕ Fin s → Fin N := Sum.elim (fun i => ⟨i, by omega⟩) fun j => ⟨s+j, by omega⟩
  have r1 : (X.submatrix e e).rank ≤ X.rank := rank_submatrix_le _ _ _
  have k0 : k.sign ≠ 0 := fun h => by have := k.sign_sq; simp [h] at this
  let Z : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ := Matrix.of fun i j => match i, j with
    | .inl i, .inl j => X ⟨i, by omega⟩ ⟨j, by omega⟩
    | .inl i, .inr j => if i = j then c₁ - c₂ else 0
    | .inr i, .inl j => if i = j then k.sign * (c₁ - c₂) else 0
    | .inr _, .inr _ => 0
  have rZ : Z.rank = 2*s := by
    rw [rank_eq_card]
    · simp; ring
    · intro v hv
      have u0 : ∀ i, v (.inl i) = 0 := fun i => by
        have := congrFun hv (.inr i)
        simp only [Z, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, zero_mul, sum_const_zero, add_zero, ite_mul,
          sum_ite_eq, mem_univ, ite_true, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero k0 (sub_ne_zero.2 hc))
      funext x
      rcases x with i | i
      · exact u0 i
      · have := congrFun hv (.inl i)
        simp only [Z, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, u0, mul_zero, sum_const_zero, zero_add, ite_mul,
          zero_mul, sum_ite_eq, mem_univ, ite_true, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc)
  have dec : Z = X.submatrix e e + Matrix.of fun i j => match i, j with
      | .inl _, .inr _ => -c₂
      | .inr _, .inl _ => -(k.sign * c₂)
      | _, _ => 0 := by
    ext (i | i) (j | j)
    · simp [Z, e]
    · simp only [Z, e, of_apply, Matrix.add_apply, submatrix_apply, Sum.elim_inl, Sum.elim_inr, h1]
      split <;> ring
    · simp only [Z, e, of_apply, Matrix.add_apply, submatrix_apply, Sum.elim_inl, Sum.elim_inr, h2, eq_comm (a := j)]
      split <;> ring
    · simp [Z, e, h3]
  have small : (Matrix.of fun (i j : Fin s ⊕ Fin s) => match i, j with
      | .inl _, .inr _ => -c₂
      | .inr _, .inl _ => -(k.sign * c₂)
      | _, _ => 0).rank ≤ 2 := by
    have := rank_classes (univ : Finset Bool) (Matrix.of fun (i j : Fin s ⊕ Fin s) => match i, j with
      | .inl _, .inr _ => -c₂
      | .inr _, .inl _ => -(k.sign * c₂)
      | _, _ => 0) (fun i => i.isLeft) (fun _ => mem_univ _) (fun u j => match u, j with
        | true, .inr _ => -c₂
        | false, .inl _ => -(k.sign * c₂)
        | _, _ => 0) (fun i j => by rcases i with i | i <;> rcases j with j | j <;> rfl)
    simpa using this
  rw [← rZ, dec]
  exact (rank_add _ _).trans (Nat.add_le_add r1 small)

/-- Some filling of the free positions has nearly full rank. -/
theorem part_witness (hL : 2 ≤ L.card) (k : Kind) (h0 : k = .alternating → (0:ℂ) ∈ L) {N a g : ℕ} (hN : g ≤ N)
    (h : (g = a) ∨ (g = N ∧ 2*a ≤ N)) (δ₀ : ℂ) (hδ : k.diag L δ₀) :
    ∃ x : ℕ → ℕ → ↥L, min g (2*a) ≤ (part k N a g δ₀ x).rank + 3 := by
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 (show 1 < L.card by omega)
  have rect : ∀ s, 2*s ≤ g → s ≤ a → (s < a → k = .alternating) → ∃ x : ℕ → ℕ → ↥L, 2*s ≤ (part k N a g δ₀ x).rank + 2 := by
    intro s h1 h2 h3
    obtain ⟨c₁, c₂, c₃, hc12, hc3⟩ : ∃ c₁ c₂ c₃ : ↥L, (c₁:ℂ) ≠ c₂ ∧ (s < a → (c₃:ℂ) = 0 ∧ δ₀ = 0) := by
      by_cases hs : s < a
      · have := h3 hs
        subst this
        exact ⟨⟨c, hc⟩, ⟨d, hd⟩, ⟨0, h0 rfl⟩, hcd, fun _ => ⟨rfl, hδ⟩⟩
      · exact ⟨⟨c, hc⟩, ⟨d, hd⟩, ⟨d, hd⟩, hcd, fun h => absurd h hs⟩
    refine ⟨fun i j => if i < s then if j = s + i then c₁ else c₂ else c₃, two_block k (by omega) _ hc12 (fun i j => ?_) (fun i j => ?_) fun i j => ?_⟩
    · have q1 : i.1 < s + j.1 := by omega
      have q2 : i.1 < a ∧ s + j.1 < g := by omega
      have q3 : (s + j.1 = s + i.1) = (i = j) := by rw [Fin.ext_iff]; exact propext (by omega)
      simp only [part, of_apply, Fin.lt_def, q1, q2, and_self, ite_true, i.2, q3]
      split <;> rfl
    · have q1 : i.1 < s + j.1 := by omega
      have q2 : i.1 < a ∧ s + j.1 < g := by omega
      have q3 : (s + j.1 = s + i.1) = (i = j) := by rw [Fin.ext_iff]; exact propext (by omega)
      simp only [part, of_apply, Fin.lt_def, q1, q1.not_gt, q2, and_self, ite_true, ite_false, i.2, q3]
      split <;> rfl
    · have n1 : ∀ u : ℕ, ¬ s + u < s := by omega
      by_cases hs : s < a
      · obtain ⟨z1, z2⟩ := hc3 hs
        simp [part, n1, z1, z2]
      · have n2 : ∀ u : ℕ, ¬ s + u < a := by omega
        simp [part, n2]
  rcases h with rfl | ⟨rfl, h⟩
  · by_cases hk : k = .alternating
    · obtain ⟨x, hx⟩ := rect (g/2) (by omega) (by omega) fun _ => hk
      exact ⟨x, by omega⟩
    · obtain ⟨e, he⟩ : ∃ e : ↥L, (e:ℂ) ≠ δ₀ := by
        by_cases h : c = δ₀
        · exact ⟨⟨d, hd⟩, fun h' => hcd (h.trans h'.symm)⟩
        · exact ⟨⟨c, hc⟩, h⟩
      have sg : k.sign = 1 := by cases k <;> simp_all [Kind.sign]
      refine ⟨fun _ _ => e, ?_⟩
      let f : Fin g → Fin N := fun i => ⟨i, by omega⟩
      have r1 : ((part k N g g δ₀ fun _ _ => e).submatrix f f).rank ≤ (part k N g g δ₀ fun _ _ => e).rank := rank_submatrix_le _ _ _
      have dec : (diagonal fun _ : Fin g => δ₀ - (e:ℂ)) = (part k N g g δ₀ fun _ _ => e).submatrix f f + Matrix.of fun _ _ => -(e:ℂ) := by
        ext i j
        simp only [diagonal_apply, Matrix.add_apply, submatrix_apply, part, of_apply, f, Fin.lt_def, i.2, j.2, and_self, ite_true, sg, one_mul]
        rcases lt_trichotomy i.1 j.1 with h | h | h
        · simp [h, show i ≠ j from fun h' => by rw [h'] at h; omega]
        · simp [Fin.ext h]; ring
        · simp [h, h.not_gt, show i ≠ j from fun h' => by rw [h'] at h; omega]
      have r2 : (diagonal fun _ : Fin g => δ₀ - (e:ℂ)).rank = g := by
        rw [rank_eq_card, Fintype.card_fin]
        intro v hv
        funext i
        have := congrFun hv i
        rw [mulVec_diagonal] at this
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 he.symm)
      have r3 : (Matrix.of fun (_ _ : Fin g) => -(e:ℂ)).rank ≤ 1 := by
        have := rank_classes (univ : Finset Unit) (Matrix.of fun (_ _ : Fin g) => -(e:ℂ)) (fun _ => ()) (fun _ => mem_univ _)
          (fun _ _ => -(e:ℂ)) fun i j => rfl
        simpa using this
      have := rank_add ((part k N g g δ₀ fun _ _ => e).submatrix f f) (Matrix.of fun _ _ => -(e:ℂ))
      rw [← dec, r2] at this
      omega
  · obtain ⟨x, hx⟩ := rect a (by omega) le_rfl fun h => absurd h (lt_irrefl _)
    exact ⟨x, by omega⟩

end FiniteMath.SymmTypes
