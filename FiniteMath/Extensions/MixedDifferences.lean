module

public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Four entries in the proof about arithmetic progressions.
The two differences in the labels are fixed modulo q. Two additional
residues determine the mixed difference modulo q squared. A cell
containing every starting letter cannot have two active shifts. -/

namespace Progression

/-- The integer alternating sum of the representatives of the four letters. -/
def mixed (q u v c s : ℤ) : ℤ :=
  (s + u + v + c) % q - (s + u) % q - (s + v) % q + s % q

variable {q u v c : ℤ}

private theorem bounds (hq : 3 ≤ q) (u v c s : ℤ) :
    -(2*(q-1)) ≤ mixed q u v c s ∧ mixed q u v c s ≤ 2*(q-1) := by
  have h (a : ℤ) : 0 ≤ a % q ∧ a % q < q :=
    ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a (by omega)⟩
  have := h (s+u+v+c)
  have := h (s+u)
  have := h (s+v)
  have := h s
  unfold mixed
  omega

private theorem jump (hq : 3 ≤ q) (s : ℤ) :
    s % q - (s-1) % q = if s % q = 0 then 1-q else 1 := by
  have h1 := Int.emod_nonneg s (show q ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos s (show 0 < q by omega)
  rw [← Int.emod_sub_emod s q 1]
  split
  · rename_i hs
    rw [hs]
    have eq : (-1 : ℤ) % q = q-1 := by
      calc
        _ = (0 % q - 1) % q := by simp
        _ = (q % q - 1) % q := by simp
        _ = (q-1) % q := Int.emod_sub_emod _ _ _
        _ = q-1 := Int.emod_eq_of_lt (by omega) (by omega)
    change 0 - (-1 : ℤ) % q = _
    rw [eq]
    omega
  · rw [Int.emod_eq_of_lt (show 0 ≤ s % q - 1 by omega) (by omega)]
    omega

private theorem shift_zero (hq : 3 ≤ q)
    (h : ∀ s t : ℤ, (s+c)%q - s%q = (t+c)%q - t%q) : c % q = 0 := by
  have eq := h 0 (-1)
  have h1 := jump hq c
  have h2 := jump hq 0
  rw [zero_add, show -1+c = c-1 by omega] at eq
  simp only [Int.zero_emod, zero_sub, ite_true] at h2 eq
  split at h1 <;> omega

/-- The width of the possible alternating sums is strictly below q squared
when q is at least three. Constancy modulo q squared therefore implies
constancy, and the jumps of the representatives identify the inactive shift. -/
theorem mixed_rigid (hq : 3 ≤ q)
    (h : ∀ s t : ℤ, mixed q u v c s ≡ mixed q u v c t [ZMOD q^2]) :
    c % q = 0 ∧ (u % q = 0 ∨ v % q = 0) := by
  have flat (s t : ℤ) : mixed q u v c s = mixed q u v c t := by
    have hs := bounds hq u v c s
    have ht := bounds hq u v c t
    have lt : 4*(q-1) < q^2 := by nlinarith [sq_nonneg (q - 3)]
    have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h s t).dvd (by omega)
    omega
  have inactive : u % q = 0 ∨ v % q = 0 := by
    have eq := flat 0 (-1)
    unfold mixed at eq
    have h1 := jump hq (u+v+c)
    have h2 := jump hq u
    have h3 := jump hq v
    have h4 := jump hq 0
    rw [zero_add, zero_add, show -1 + u + v + c = u+v+c-1 by omega,
      show -1 + u = u-1 by omega, show -1 + v = v-1 by omega] at eq
    simp only [Int.zero_emod, zero_sub, ite_true] at h4 eq
    by_contra! hne
    simp only [hne.1, ite_false] at h2
    simp only [hne.2, ite_false] at h3
    split at h1 <;> omega
  refine ⟨shift_zero hq ?_, inactive⟩
  intro s t
  have eq := flat (s-u-v) (t-u-v)
  unfold mixed at eq
  rw [show s-u-v+u = s-v by omega, show t-u-v+u = t-v by omega,
    sub_add_cancel, sub_add_cancel, sub_add_cancel, sub_add_cancel] at eq
  rcases inactive with hu | hv
  · have drop (i : ℤ) : (i-u)%q = i%q := by
      rw [← Int.sub_emod_emod, hu, sub_zero]
    rw [show s-u-v = s-v-u by omega, show t-u-v = t-v-u by omega,
      drop, drop, drop, drop] at eq
    omega
  · have drop (i : ℤ) : (i-v)%q = i%q := by
      rw [← Int.sub_emod_emod, hv, sub_zero]
    rw [drop, drop, drop, drop] at eq
    omega

variable {ι : Type*} [Fintype ι]

/-- One pair of rows and one pair of columns, with the four congruences
used to subdivide their possible starting values into cells. -/
def cell (q u v l r : ℤ) (z w : ι → ℤ) (s : ℤ) : Prop :=
  ∃ x y X Y A B : ι → ℤ,
    X - x = z + q • A ∧ Y - y = w + q • B ∧
    (z ⬝ᵥ y) ≡ u [ZMOD q] ∧ (x ⬝ᵥ w) ≡ v [ZMOD q] ∧
    (A ⬝ᵥ w) ≡ l [ZMOD q] ∧ (z ⬝ᵥ B) ≡ r [ZMOD q] ∧
    (x ⬝ᵥ y) ≡ s [ZMOD q] ∧
    (∀ i ∈ ({x,X} : Set (ι → ℤ)), ∀ j ∈ ({y,Y} : Set (ι → ℤ)),
      0 ≤ i ⬝ᵥ j ∧ i ⬝ᵥ j < q)

private theorem representative {s a : ℤ} (h : a ≡ s [ZMOD q]) (ha : 0 ≤ a ∧ a < q) :
    s % q = a :=
  h.symm.eq.trans (Int.emod_eq_of_lt ha.1 ha.2)

private theorem offset (a b : ℤ) : a + q * b ≡ a [ZMOD q] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-b, by ring⟩

variable {z w : ι → ℤ} {l r : ℤ}

private theorem cell_value {s : ℤ} (hc : cell q u v l r z w s) :
    mixed q u v (z ⬝ᵥ w) s ≡ (z ⬝ᵥ w) + q*(l+r) [ZMOD q^2] := by
  obtain ⟨x,y,X,Y,A,B,hX,hY,hu,hv,hl,hr,hxy,h⟩ := hc
  have h1 : ((X-x) ⬝ᵥ y) ≡ u [ZMOD q] := by
    rw [hX, add_dotProduct, smul_dotProduct, smul_eq_mul]
    exact (offset _ _).trans hu
  have h2 : (x ⬝ᵥ (Y-y)) ≡ v [ZMOD q] := by
    rw [hY, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact (offset _ _).trans hv
  have hm : ((X-x) ⬝ᵥ (Y-y)) ≡ (z ⬝ᵥ w) + q*(l+r) [ZMOD q^2] := by
    rw [hX, hY]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    obtain ⟨t, ht⟩ := (hl.add hr).dvd
    apply Int.modEq_iff_dvd.mpr
    refine ⟨t - A ⬝ᵥ B, ?_⟩
    rw [show l + r = q*t+((A ⬝ᵥ w)+(z ⬝ᵥ B)) by omega]
    ring
  have h3 : ((X-x) ⬝ᵥ (Y-y)) ≡ z ⬝ᵥ w [ZMOD q] :=
    (hm.of_dvd (show q ∣ q^2 from ⟨q, by ring⟩)).trans (offset _ _)
  have E1 : X ⬝ᵥ y ≡ s+u [ZMOD q] := by
    have h' := hxy.add h1
    rw [sub_dotProduct, add_sub_cancel] at h'
    exact h'
  have E2 : x ⬝ᵥ Y ≡ s+v [ZMOD q] := by
    have h' := hxy.add h2
    rw [dotProduct_sub, add_sub_cancel] at h'
    exact h'
  have E3 : X ⬝ᵥ Y ≡ s+u+v+(z ⬝ᵥ w) [ZMOD q] := by
    have h' := (E1.add h2).add h3
    simp only [sub_dotProduct, dotProduct_sub] at h'
    convert h' using 1
    ring
  unfold mixed
  rw [representative E3 (h X (by simp) Y (by simp)),
    representative E1 (h X (by simp) y (by simp)),
    representative E2 (h x (by simp) Y (by simp)),
    representative hxy (h x (by simp) y (by simp))]
  simp only [sub_dotProduct, dotProduct_sub] at hm
  convert hm using 1
  ring

/-- In an entire cell exhibiting all q starting letters the two shift vectors
are orthogonal modulo q, and at least one cross increment vanishes modulo q. -/
theorem four_entries (hq : 3 ≤ q) (h : ∀ s : ℤ, cell q u v l r z w s) :
    (z ⬝ᵥ w) % q = 0 ∧ (u % q = 0 ∨ v % q = 0) :=
  mixed_rigid hq (fun s t => (cell_value (h s)).trans (cell_value (h t)).symm)

#print axioms four_entries

end Progression
