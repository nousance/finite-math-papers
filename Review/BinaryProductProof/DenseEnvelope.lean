module

public import Review.BinaryProductProof.Deletion

@[expose] public section

/-!
# A size bound on sections larger than half a cube

For a reduced sign matrix with a rows and b columns of rank at most r,
a ≤ 2^(r−2) + 2^(2r−2−b), with the exponents read in the integers.
Use a scaled form to avoid fractions. The argument uses neither a
classification of small supports nor an enumeration.
-/

noncomputable section
namespace SignProjection

variable {h : ℕ} {D : Cut}

def Envelope (r a b : ℕ) := 4*a*2^b ≤ 2^r*2^b+2^r*2^r

lemma Envelope.mono {r a b b' : ℕ} (le : b ≤ b') (larger : Envelope r a b') :
    Envelope r a b := by
  unfold Envelope at *
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^b' by positivity)
  nlinarith only [Nat.mul_le_mul_left (2^b) larger, Nat.mul_le_mul_left (2^r*2^r)
    (Nat.pow_le_pow_right (show 0 < 2 by decide) le)]

lemma Cut.possible (D : Cut) (hr : D.S.rank ≤ h+1) (sat : D.S.Saturated)
    (big : 2^h < 2*D.S.a) : D.agree.rank = h ∧ Nonempty D.Frame := by
  have drop : D.agree.rank < D.S.rank := D.minimal.drop
  have high : h ≤ D.agree.rank := by
    by_contra! no
    have m := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show D.agree.rank+1 ≤ h by omega)
    rw [pow_succ] at m
    have bound : 2*D.a₀ ≤ 2^D.agree.rank := D.agree.a_bound
    have := D.a_eq
    have := D.a_le
    omega
  exact ⟨by omega,D.frame_exists (by omega) sat⟩

lemma Cut.Frame.changed_bound (F : D.Frame) : D.a₁ ≤ 2^D.y :=
  F.second_cap.trans (Nat.pow_le_pow_right (by decide) F.enough)

lemma Cut.Frame.small_projection (F : D.Frame) (rank : D.agree.rank = h)
    (small : D.c ≤ h) : Envelope (h+1) D.S.a D.S.b := by
  have a : 2*D.a₀ ≤ 2^h := by rw [← rank]; exact D.agree.a_bound
  have b : D.a₁*2^D.S.b ≤ 2^h*2^h := by
    apply (Nat.mul_le_mul_right _ F.changed_bound).trans
    rw [← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [D.c_eq] at small
    rw [D.b_eq]
    omega
  unfold Envelope
  rw [pow_succ,D.a_eq]
  nlinarith only [Nat.mul_le_mul_right (2^D.S.b) a,b]

lemma Cut.Frame.large_projection (F : D.Frame) (rank : D.agree.rank = h)
    (large : h < D.c) (ih : Envelope h D.a₀ D.c) :
    Envelope (h+1) D.S.a D.S.b := by
  have e : D.S.b = D.c+D.x := by rw [D.b_eq,D.c_eq]; omega
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) large.le
  have pos : 0 < D.x := D.pairs.a_pos
  unfold Envelope at ih ⊢
  rw [D.a_eq,e,pow_add,pow_succ]
  by_cases one : D.x = 1
  · rw [one]
    nlinarith only [ih,Nat.mul_le_mul_right (2^D.c) D.a_le]
  by_cases two : D.x = 2
  · rw [two]
    have t := F.ratio two.ge
    nlinarith only [ih,Nat.mul_le_mul_right (2^D.c) t,Nat.mul_le_mul_left (2^h) le]
  have upper : 8*D.a₀ ≤ 3*2^h := by
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show h+1 ≤ D.c from large)
    rw [pow_succ] at p
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^D.c by positivity)
    nlinarith only [ih,Nat.mul_le_mul_left (2^h) p]
  have degree : 3 ≤ D.p := by
    by_contra! no
    have t : 2*D.x ≤ 2^D.p := D.p_eq ▸ D.pairs.a_bound
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show D.p ≤ 2 by omega)
    norm_num at p
    omega
  have lower : 8*D.a₁ ≤ 2^h := by
    rw [← rank,← F.rank_eq,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < 2 by decide) degree) F.second_cap
  have both : 4*(D.a₀+D.a₁) ≤ 2^h*2 := by omega
  exact (Nat.mul_le_mul_right _ both).trans (Nat.le_add_right _ _)

theorem System.envelope (S : System) (r : ℕ) (rank : S.rank ≤ r) : Envelope r S.a S.b := by
  induction r generalizing S with
  | zero => have := S.rank_pos; omega
  | succ h ih =>
    by_cases small : S.b ≤ h+1
    · have cap := S.a_bound.trans (Nat.pow_le_pow_right (by decide) rank)
      have b := Nat.pow_le_pow_right (show 0 < 2 by decide) small
      unfold Envelope
      nlinarith only [Nat.mul_le_mul_right (2^S.b) cap,Nat.mul_le_mul_left (2^(h+1)) b]
    obtain ⟨T,eq,le,hr,sat,_⟩ := S.fill (l:=0) (fun _ _ _ => Nat.zero_le _)
    apply Envelope.mono le
    rw [← eq]
    by_cases low : 2*T.a ≤ 2^h
    · unfold Envelope
      rw [pow_succ]
      nlinarith only [Nat.mul_le_mul_right (2^T.b) low,Nat.zero_le (2^h*2^h)]
    obtain ⟨D,rfl⟩ := T.has_cut (by omega)
    obtain ⟨e,⟨F⟩⟩ := D.possible (hr.trans rank) sat (by omega)
    rcases le_or_gt D.c h with l|l
    · exact F.small_projection e l
    · exact F.large_projection e l (ih D.agree e.le)

end SignProjection
