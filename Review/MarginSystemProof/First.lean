module

public import Review.MarginGoodProof.Parity
public import Review.MarginGoodProof.OddRing

@[expose] public section

/-! # The first precision separates -/

noncomputable section
namespace MarginSystem
open MarginGood Finset MarginCost
open scoped Classical

variable {m r : ℕ}

/-- The array obtained by reducing every column at its own precision. -/
def arr (t : Fin r → ℕ) (V : Fin m → Fin r → OddQ) (i : Fin m) : Grp t := fun l => red (t l) (V i l)

lemma red_parity {t : ℕ} (ht : 0 < t) (x : OddQ) (u : ℕ) (hu : u < 2) :
    (red t x).val % 2 = u ↔ par x = (u : ZMod 2) := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have h1 : par x = ((red t x).val : ZMod 2) := by
    change ZMod.castHom (by norm_num : 2 ∣ 2 ^ 1) (ZMod 2) (red 1 x) = _
    rw [← red_cast (s := 1) (t := t) ht x]
    have e : red t x = ((red t x).val : ZMod (2 ^ t)) := (ZMod.natCast_zmod_val _).symm
    conv_lhs => rw [e]
    rw [map_natCast, map_natCast]
  rw [h1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu]

/-- The first precision separates when both parities occur often. -/
lemma initial_separated {L W : ℕ} (hL : 0 < L) (I : Finset (Fin m)) (V : Fin m → Fin r → OddQ)
    (both : ∀ z : Fin r → ZMod 2, z ≠ 0 → ∀ u : ZMod 2, W ≤ #{i ∈ I | ∑ l, par (V i l) * z l = u}) :
    Separated I (W / (4 * 4 ^ L)) (arr (fun _ => L) V) := by
  apply separated_of_parity (t := fun _ => L) (fun _ => le_rfl)
  rintro w ⟨l₀, hl₀⟩
  let z : Fin r → ZMod 2 := fun l => if w l then 1 else 0
  have hz : z ≠ 0 := fun h => by have := congrFun h l₀; simp [z, hl₀] at this
  have key : ∀ i, ((parity w (arr (fun _ => L) V i) : ℕ) : ZMod 2) = ∑ l, par (V i l) * z l := by
    intro i
    unfold parity
    push_cast
    apply sum_congr rfl
    intro l _
    simp only [z]
    split_ifs
    · rw [mul_one]
      exact ((red_parity hL (V i l) _ (Nat.mod_lt _ two_pos)).1 rfl ▸ (ZMod.natCast_mod _ 2)).symm
    · simp
  constructor
  · refine (both z hz 0).trans (card_le_card fun i hi => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨h1, ?_⟩
    rw [← key, ZMod.natCast_eq_zero_iff] at h2
    omega
  · refine (both z hz 1).trans (card_le_card fun i hi => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨h1, ?_⟩
    rw [← key] at h2
    have : ((parity w (arr (fun _ => L) V i) : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by rw [h2]; simp
    rw [ZMod.natCast_eq_natCast_iff'] at this
    exact this

end MarginSystem
