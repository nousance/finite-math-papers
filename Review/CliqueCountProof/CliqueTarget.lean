module

public import Review.CliqueCountProof.CliqueCorrection

@[expose] public section
/-!
# Realizing a prescribed number of cliques

All parameters depend only on an upper bound 2^N on the leading place z.
The same vertex budget works simultaneously for all targets in the range.
-/
noncomputable section
namespace CliqueCounts

/-- Places kept free to bound the total contribution of the blocks. -/
def buffer (N s g : ℕ) := N + overhead s g + 2*(N+s+2*overhead s g+g+1)+1

/-- Additional vertices beyond the leading place of the target. -/
def reserve (N s g : ℕ) :=
  g + N*(N+s+2*overhead s g)/(2*s) + buffer N s g + 4*2^s*g + 3

variable {N s g m y z k : ℕ}

private lemma buffer_pos : 0 < buffer N s g := Nat.succ_pos _

private lemma small_sum (hk : k ≤ g + N*(N+s+2*overhead s g)/(2*s))
    (he : m + buffer N s g = z) :
    k*2^(m+N+overhead s g) ≤ 2^(z-1) := by
  let w := N+s+2*overhead s g+g+1
  have hm : N*(N+s+2*overhead s g)/(2*s) ≤ N*w :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by dsimp [w]; omega))
  have hw : k ≤ w*w := calc
    k ≤ w+N*w := hk.trans (Nat.add_le_add (by dsimp [w]; omega) hm)
    _ = (N+1)*w := by ring
    _ ≤ w*w := Nat.mul_le_mul_right _ (by dsimp [w]; omega)
  have hw' := hw.trans (Nat.mul_le_mul
    (Nat.lt_two_pow_self (n := w)).le (Nat.lt_two_pow_self (n := w)).le)
  apply (Nat.mul_le_mul_right _ hw').trans
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold buffer at he
  dsimp only [w]
  omega

private lemma big_count (hn : N < 2^g) (hs : 0 < s) (hp : 0 < g)
    (hz : z ≤ 2^N) (hfit : buffer N s g + g ≤ z) (hy : 2^z ≤ y) (hu : y < 2^(z+1)) :
    ∃ v ≤ z+reserve N s g, y ∈ spectrum v := by
  let m := z-buffer N s g
  have pos : 0 < buffer N s g := buffer_pos
  have he : m+buffer N s g = z := Nat.sub_add_cancel (by omega)
  obtain ⟨b,k,hb,hr,hk,h⟩ := schedule (show g ≤ m by omega) (by omega : m ≤ 2^N) hn hs hp
  obtain ⟨c,hc,p,hres⟩ := h.start (2^(z-1)) y
  have hsmall := hc.trans (small_sum hk he)
  have hle : 2^(z-1)+c ≤ y := by
    apply le_trans _ hy
    apply (Nat.add_le_add_left hsmall _).trans
    rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega)]
  have hgap : y-(2^(z-1)+c) < 2^(z-1+2) := by
    rw [show z-1+2 = z+1 by omega]
    exact (Nat.sub_le _ _).trans_lt hu
  obtain ⟨l,hl,f⟩ := Attaches.correct (by omega : b ≤ z-1+1) hgap
    ((Nat.modEq_iff_dvd' hle).mp hres)
  have H := ((p.grow (by omega : m ≤ z-1)).add f).mem
  rw [← add_assoc (2^(z-1)) c,Nat.add_sub_of_le hle] at H
  exact ⟨_,by unfold reserve; omega,H⟩

theorem target (hn : N < 2^g) (hs : 0 < s) (hp : 0 < g)
    (hz : z ≤ 2^N) (hy : 2^z ≤ y) (hu : y < 2^(z+1)) :
    ∃ v ≤ z+reserve N s g, y ∈ spectrum v := by
  by_cases fit : buffer N s g + g ≤ z
  · exact big_count hn hs hp hz fit hy hu
  obtain ⟨v,hv,h⟩ := simple_count hy hu
  have := Nat.zero_le (N*(N+s+2*overhead s g)/(2*s))
  exact ⟨v,by unfold reserve; omega,h⟩

end CliqueCounts
