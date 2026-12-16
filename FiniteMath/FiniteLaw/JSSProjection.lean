module

public import FiniteMath.FiniteLaw.JSSQuietHits

@[expose] public section

/-!
# Projecting one nonquiet character to the preceding precision

A failure at i+1 above a quiet level i must use a character nontrivial
on the reduction kernel. Taking the q-th power gives a character at i
whose image contains all q^L-th roots whenever L ≤ i.
-/

noncomputable section
namespace JSS
open Finset
open scoped Classical

variable {q J i L r b : ℕ} [Fact q.Prime]

theorem reduce_step_zero (x : G q (i+1) r) :
    reduce (Nat.le_succ i) x = 0 ↔ ∃ y, x = (q^i : ℕ) • y := by
  constructor
  · intro h
    have hdiv (k : Fin r) : q^i ∣ (x k).val := by
      rw [← ZMod.natCast_eq_zero_iff, lower_val (Nat.le_succ i)]
      exact congrFun h k
    choose t ht using hdiv
    refine ⟨fun k => (t k : D q (i+1)), ?_⟩
    funext k
    change x k = (q^i : ℕ) • (t k : D q (i+1))
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← ht k, ZMod.natCast_zmod_val]
  · rintro ⟨y, rfl⟩
    rw [map_nsmul, G_killed]

omit [Fact q.Prime] in
theorem descend_character (h : i ≤ J) (χ : AddChar (G q J r) ℂ)
    (hk : ∀ x, reduce h x = 0 → χ x = 1) :
    ∃ ψ : AddChar (G q i r) ℂ, ∀ x, ψ (reduce h x) = χ x := by
  choose lift hl using reduce_surjective (q := q) (r := r) h
  have he (x y) (hxy : reduce h x = reduce h y) : χ x = χ y := by
    conv_lhs => rw [← sub_add_cancel x y]
    rw [AddChar.map_add_eq_mul, hk _ (by rw [map_sub, hxy, sub_self]), one_mul]
  let ψ : AddChar (G q i r) ℂ :=
    { toFun := fun v => χ (lift v)
      map_zero_eq_one' := hk _ (hl _)
      map_add_eq_mul' := fun x y => (he _ (lift x + lift y)
        (by rw [hl, map_add, hl, hl])).trans (AddChar.map_add_eq_mul _ _ _) }
  exact ⟨ψ, fun x => he (lift _) x (hl _)⟩

variable {ι : Type} [Fintype ι]

theorem nonquiet_primitive {w : ι → ℝ} {a : ι → ℤ_[q]} {ρ : ℝ}
    {V : Fin b → G q (i+1) r}
    (hlow : Quiet w a ρ (fun j => reduce (Nat.le_succ i) (V j)))
    (hhigh : ¬Quiet w a ρ V) :
    ∃ χ : AddChar (G q (i+1) r) ℂ, (ρ < ∏ j, bias w a χ (V j)) ∧
      ∃ x : G q (i+1) r, χ ((q^i : ℕ) • x) ≠ 1 := by
  unfold Quiet at hhigh
  push Not at hhigh
  obtain ⟨χ, hχ, hbad⟩ := hhigh
  refine ⟨χ, hbad, ?_⟩
  by_contra! hn
  obtain ⟨ψ, hψ⟩ := descend_character (Nat.le_succ i) χ (by
    intro v hv
    obtain ⟨x, rfl⟩ := (reduce_step_zero v).mp hv
    exact hn x)
  have he : ψ.compAddMonoidHom (reduce (Nat.le_succ i)) = χ :=
    DFunLike.ext _ _ hψ
  have hp : ψ ≠ 0 := by
    intro hz
    apply hχ
    exact AddChar.eq_zero_iff.mpr fun x => (hψ x).symm.trans (by rw [hz]; rfl)
  rw [← he] at hbad
  simp_rw [bias_reduce] at hbad
  exact hbad.not_ge (hlow ψ hp)

/-- A uniform sample has a full grid of q^L equally spaced phases. -/
def Rich (L : ℕ) (ψ : AddChar (G q i r) ℂ) : Prop :=
  ∃ t : G q i r, (q^L : ℕ) • t = 0 ∧ orderOf (ψ t) = q^L

theorem project_rich (hL : 0 < L) (hi : L ≤ i) (χ : AddChar (G q (i+1) r) ℂ)
    (hχ : ∃ x : G q (i+1) r, χ ((q^i : ℕ) • x) ≠ 1) :
    ∃ ψ : AddChar (G q i r) ℂ, Rich L ψ ∧
      ∀ x, ψ (reduce (Nat.le_succ i) x) = χ (q • x) := by
  have hk (v : G q (i+1) r) (hv : reduce (Nat.le_succ i) v = 0) :
      χ (q • v) = 1 := by
    obtain ⟨u, rfl⟩ := (reduce_step_zero v).mp hv
    rw [smul_smul, ← pow_succ', G_killed, AddChar.map_zero_eq_one]
  obtain ⟨ψ, hψ⟩ := descend_character (Nat.le_succ i)
    (χ.compAddMonoidHom (nsmulAddMonoidHom q)) hk
  change ∀ x, ψ (reduce (Nat.le_succ i) x) = χ (q • x) at hψ
  obtain ⟨x, hx⟩ := hχ
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  let t := (q^(i-(l+1)) : ℕ) • reduce (Nat.le_succ i) x
  have ht : (q^(l+1) : ℕ) • t = 0 := by
    unfold t
    rw [smul_smul, ← pow_add, Nat.add_sub_of_le hi, G_killed]
  refine ⟨ψ, ⟨t, ht, orderOf_eq_prime_pow ?_ ?_⟩, hψ⟩
  · rw [← AddChar.map_nsmul_eq_pow]
    unfold t
    rw [smul_smul, ← map_nsmul, hψ, smul_smul, ← pow_add, ← pow_succ',
      show l + (i - (l+1)) + 1 = i by omega]
    exact hx
  · rw [← AddChar.map_nsmul_eq_pow, ht, AddChar.map_zero_eq_one]

def Near (L : ℕ) (ψ : AddChar (G q i r) ℂ) (v : G q i r) : Prop :=
  ‖ψ v - 1‖ < 1 / (q : ℝ)^L / 2

def Rare (L : ℕ) (V : Fin b → G q i r) : Prop :=
  ∃ ψ : AddChar (G q i r) ℂ, Rich L ψ ∧ b/2 ≤ #{j | Near L ψ (V j)}

/-- The constant H is independent of the level i, width r and block length b. -/
theorem exists_projection_cutoff [Nontrivial ι] (w : ι → ℝ) (a : ι → ℤ_[q])
    (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (ha : Function.Injective (fun x => PadicInt.toZMod (a x))) (hL : 0 < L)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ H : ℕ, ∀ {i r b : ℕ} (V : Fin b → G q (i+1) r), L ≤ i → 2 * H ≤ b →
      Quiet w a ρ (fun j => reduce (Nat.le_succ i) (V j)) →
      ¬Quiet w a ρ V → Rare L (fun j => reduce (Nat.le_succ i) (V j)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  let R := 1 / (q : ℝ)^L / 2 / q
  obtain ⟨d, hd, H, hH⟩ := bias_cutoff w a hpos hsum ha (show 0 < R by unfold R; positivity) hρ
  refine ⟨H, ?_⟩
  intro i r b V hi hb hlow hhigh
  obtain ⟨χ, hbad, x, hx⟩ := nonquiet_primitive hlow hhigh
  obtain ⟨ψ, hrich, hψ⟩ := project_rich hL hi (twist d χ)
    ⟨x, mt (twist_eq_one d hd (Nat.succ_pos _) χ _).mp hx⟩
  refine ⟨ψ, hrich, ?_⟩
  let far := univ.filter (fun j => R ≤ ‖twist d χ (V j) - 1‖)
  let near := univ.filter (fun j => Near L ψ (reduce (Nat.le_succ i) (V j)))
  have hf : #far < H := lt_of_not_ge fun he => hbad.not_ge (hH χ V he)
  have hc : b ≤ #far + #near := by
    refine le_trans ?_ (card_union_le far near)
    refine (show b = #(univ : Finset (Fin b)) by simp).le.trans ?_
    apply card_le_card
    intro j hj
    apply mem_union.mpr
    rcases le_or_gt R ‖twist d χ (V j) - 1‖ with h | h
    · exact Or.inl (mem_filter.mpr ⟨hj, h⟩)
    · right
      refine mem_filter.mpr ⟨hj, ?_⟩
      rw [Near, hψ, AddChar.map_nsmul_eq_pow]
      exact (chord_pow (AddChar.norm_apply _ _) q).trans_lt ((lt_div_iff₀' hq).mp h)
  change b/2 ≤ #near
  omega

end JSS
