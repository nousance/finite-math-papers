module

public import Review.DiagonalGivenRowsProof.Assemble
public import Review.DiagonalRowsProof.Mean

@[expose] public section

/-! # The mean of Y with prescribed rows, from the three-row tests -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalGiven
open Finset
open DiagonalLog
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.MarginPairs (DenseEnumeration)
open scoped Classical

theorem bit_eq (p : ℝ) (b : Bool) : MarginMatch.bit p b = (if b then 1 else 0) - p := by cases b <;> simp [MarginMatch.bit]

theorem Y_sum {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Y d H = DiagonalRows.YY (density n d) H := by
  have sy : ∀ i j, (W d H * (W d H).transpose) i j = MarginMatch.lap (density n d) (H i) (H j) := by
    intro i j; rw [Matrix.mul_apply, MarginMatch.lap]; exact sum_congr rfl fun l _ => by rw [bit_eq, bit_eq]; rfl
  rw [Y, DiagonalRows.YY, pow_two, Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [sy, sy, pow_two]; congr 1
  unfold MarginMatch.lap; exact sum_congr rfl fun l _ => mul_comm _ _

theorem meanY (cgm : DenseEnumeration) (h : ℕ) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) : MeanY h lam η := by
  intro ε hε
  obtain ⟨n₁, h1⟩ := DiagonalRows.mean_YY cgm h hl hη (half_pos hε)
  obtain ⟨n₂, h2⟩ := DiagonalRows.mean_YY cgm 0 hl hη (half_pos hε)
  refine ⟨max (max n₁ n₂) 1, fun m n hn hm hmn d e hde g1 g2 ρ u hu => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have k1 := (h1 m n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) hm hmn (density n d) g1 g2 d e (dens_mul hn1) (dens_mul' hn1 hde) ρ u
    (fun i => by simpa [MarginMatch.words] using hu i)).2
  have k2 := (h2 m n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) hm hmn (density n d) g1 g2 d e (dens_mul hn1) (dens_mul' hn1 hde)
    ⟨Fin.elim0, fun i => i.elim0⟩ Fin.elim0 (fun i => i.elim0)).2
  have yy : (Y d : (Fin m → Fin n → Bool) → ℝ) = DiagonalRows.YY (density n d) := funext (Y_sum d)
  have e1 : mean m n d e (Given ρ u) (Y d) = DiagonalRows.avU d e ρ u (DiagonalRows.YY (density n d)) := by
    have : DiagonalRows.comp d e ρ u = fam m n d e (Given ρ u) := by
      ext H; rw [mem_fam, DiagonalRows.comp, mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨mem_univ _, h.1, h.2⟩⟩
    rw [yy, DiagonalRows.avU, this, mean_eq]
  have e2 : mean m n d e (fun _ => True) (Y d) = DiagonalRows.avU d e (⟨Fin.elim0, fun i => i.elim0⟩ : Fin 0 ↪ Fin m) (Fin.elim0 : Fin 0 → Fin n → Bool) (DiagonalRows.YY (density n d)) := by
    have : DiagonalRows.comp d e (⟨Fin.elim0, fun i => i.elim0⟩ : Fin 0 ↪ Fin m) (Fin.elim0 : Fin 0 → Fin n → Bool) = fam m n d e fun _ => True := by
      ext H; rw [mem_fam, DiagonalRows.comp, mem_filter]
      exact ⟨fun h => ⟨h.2.1, trivial⟩, fun h => ⟨mem_univ _, h.1, fun i => i.elim0⟩⟩
    rw [yy, DiagonalRows.avU, this, mean_eq]
  have c : ∑ i, ∑ j with j ≠ i, MarginMatch.lap (density n d) (u i) (u j) ^ 2 = cross d u := by
    simp only [MarginMatch.lap, bit_eq]; rfl
  rw [← e1, c] at k1
  rw [← e2] at k2
  simp only [univ_eq_empty, sum_empty, sub_zero] at k2
  obtain ⟨a1, a2⟩ := abs_le.mp k1
  obtain ⟨b1, b2⟩ := abs_le.mp k2
  rw [abs_le]; constructor <;> linarith

end DiagonalGiven
