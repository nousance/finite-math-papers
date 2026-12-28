module

public import Review.ProductCompleteProof.Frame
public import Review.ProductCompleteProof.Lattice

@[expose] public section

/-! # The stored data

A nonsingular submatrix, further rows that generate the lattice of all row labels, and the sum
of the products of the coordinates over some of the column labels. -/

noncomputable section
namespace SignProjection.Complete

open Set Module

variable {d : ℕ} {I J I' J' : Type}

/-- The stored data. -/
abbrev Code (d : ℕ) :=
  ((Fin d → Fin d → Bool) × (Fin (extra d) → Fin d → Bool)) ×
    (Sym2 (Fin d) → Fin ((d+1).choose 2 + 1))

theorem card_code (d : ℕ) : Fintype.card (Code d) =
    2^(d * (d + extra d)) * ((d+1).choose 2 + 1)^((d+1).choose 2) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Sym2.card]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  ring_nf

def real {A : Type} (b : A → Bool) : A → ℝ := fun k => if b k then 1 else 0

def int (b : Fin d → Bool) : Fin d → ℤ := fun k => if b k then 1 else 0

def read {A : Type} (v : A → ℝ) : A → Bool := fun k => decide (v k = 1)

theorem real_read {A : Type} {v : A → ℝ} (h : Bits v) : real (read v) = v := by
  funext k
  rcases h k with e | e <;> simp [real, read, e]

/-- Integral vectors as real vectors. -/
def cast (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ℝ) := (Int.castAddHom ℝ).compLeft (Fin d)

theorem cast_int (b : Fin d → Bool) : cast d (int b) = real b := by
  funext k
  change ((if b k then (1:ℤ) else 0 : ℤ) : ℝ) = _
  by_cases h : b k <;> simp [real, h]

/-- The data belong to the table. -/
def Coded (M : Matrix I J ℝ) (c : Code d) : Prop :=
  ∃ (f : Frame M d) (n : ℕ) (g : Fin n → J),
    (∀ k, f.A k = real (c.1.1 k)) ∧
    AddSubgroup.closure (range f.x) =
      AddSubgroup.closure (range (Sum.elim (fun k => real (c.1.1 k)) fun k => real (c.1.2 k))) ∧
    (∀ j, squares (f.y j) ∈ Submodule.span ℝ (range fun k => squares (f.y (g k)))) ∧
    ∑ k, squares (f.y (g k)) = fun s => ((c.2 s : ℕ) : ℝ)

theorem same_code {M : Matrix I J ℝ} {M' : Matrix I' J' ℝ} (m : Full M) (m' : Full M')
    {c : Code d} (h : Coded M c) (h' : Coded M' c) :
    ∃ (e : I ≃ I') (g : J ≃ J'), ∀ i j, M i j = M' (e i) (g j) := by
  obtain ⟨f, n, g, a, l, s, t⟩ := h
  obtain ⟨f', n', g', a', l', s', t'⟩ := h'
  exact same_table m m' f f' (Matrix.ext fun i j => by rw [a, a']) (l.trans l'.symm) s s'
    (t.trans t'.symm)

theorem exists_code [Finite I] [Finite J] {M : Matrix I J ℝ} (m : Full M)
    (rank : ∃ (_ : Fintype J), M.rank = d) : ∃ c : Code d, Coded M c := by
  haveI := Fintype.ofFinite I
  obtain ⟨_, rank⟩ := rank
  obtain ⟨f⟩ := exists_frame M rank
  have bx (i) : Bits (f.x i) := fun k => m.bits _ _
  have byy (j) : Bits (f.y j) := fun k => m.bits _ _
  obtain ⟨n, g, le, gen⟩ := choose_basis f.y
  -- the lattice
  let S : Set (Fin d → ℤ) := range fun i => int (read (f.x i))
  let A : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun k => int (read (f.x (f.r k)))
  have castA : A.map (Int.castRingHom ℝ) = f.A := by
    ext k l
    exact congrFun ((cast_int _).trans (real_read (bx (f.r k)))) l
  have detA : A.det ≠ 0 := by
    intro h
    apply f.det
    change f.A.det = 0
    rw [← castA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  obtain ⟨l, hl, lat⟩ := generators A (fun i j => by
    change int _ j = 0 ∨ int _ j = 1
    unfold int
    split_ifs <;> simp) detA S (by rintro _ ⟨k, rfl⟩; exact ⟨f.r k, rfl⟩)
  have hl' (k) : ∃ b : Fin d → Bool, int b = l k := by
    rcases hl k with ⟨i, h⟩ | h
    · exact ⟨_, h⟩
    · exact ⟨fun _ => false, by rw [h]; funext; simp [int]⟩
  choose b hb using hl'
  -- the quadratic form
  have count (s : Sym2 (Fin d)) : ∃ q : Fin ((d+1).choose 2 + 1),
      ((q : ℕ) : ℝ) = ∑ k, squares (f.y (g k)) s := by
    classical
    refine ⟨⟨(Finset.univ.filter fun k => squares (f.y (g k)) s = 1).card, ?_⟩, ?_⟩
    · have := Finset.card_filter_le (Finset.univ : Finset (Fin n))
        fun k => squares (f.y (g k)) s = 1
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    · simp only [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases squares_bits (byy (g k)) s with h | h <;> simp [h]
  choose q hq using count
  refine ⟨((fun k => read (f.x (f.r k)), b), q), f, n, g, ?_, ?_, gen, ?_⟩
  · exact fun k => (real_read (bx (f.r k))).symm
  · have h := congrArg (AddSubgroup.map (cast d)) lat
    rw [AddMonoidHom.map_closure, AddMonoidHom.map_closure, ← range_comp, ← range_comp] at h
    have e : (cast d ∘ fun i => int (read (f.x i))) = f.x :=
      funext fun i => (cast_int _).trans (real_read (bx i))
    rw [e] at h
    rw [← h]
    congr 2
    funext k
    rcases k with k | k
    · exact cast_int _
    · change cast d (l k) = real (b k)
      rw [← hb, cast_int]
  · funext s
    rw [Finset.sum_apply]
    exact (hq s).symm

end SignProjection.Complete
