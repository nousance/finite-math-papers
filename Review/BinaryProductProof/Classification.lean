module

public import Review.BinaryProductProof.EqualitySplit
public import Review.BinaryProductProof.ModelLift
public import Review.BinaryProductProof.ModelTransport

@[expose] public section

/-! # Classification of the entire signed table at equality -/

noncomputable section
namespace SignProjection.Model

open Hierarchy

variable {s k : ℕ}

private lemma cube_margin (hs : 4 ≤ s) : 2*(s-1) < H s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have e : H (n+1) = H n * 2 := by
      unfold H
      rw [Nat.add_sub_cancel,pow_step (by omega : 1 ≤ n)]
    rw [e]
    omega

/-- The level-zero side of length s is a basis. -/
theorem equality_zero (S : System) (hs : 1 ≤ s) (rank : S.rank ≤ s)
    (order : S.b ≤ S.a) (eq : S.a*S.b = target s 0) : Direct S s 0 := by
  simp only [target,add_zero,pow_zero,mul_one] at eq
  have cap : S.a ≤ H s := by
    have := S.a_bound.trans (Nat.pow_le_pow_right (by decide) rank)
    rw [pow_step hs] at this
    unfold H
    omega
  have upper : S.b ≤ s := by
    by_contra! large
    by_cases small : s < 4
    · have sq : (s+1)*(s+1) ≤ s*H s :=
        (Nat.mul_le_mul (large.trans_le order) large).trans_eq eq
      interval_cases s <;> norm_num [H] at sq
    have base : threshold (s-1) 1 = 2*s := by
      unfold threshold
      rw [Nat.sub_add_cancel hs,pow_one,mul_comm]
    have q := all_levels (s-1) 1 (by omega) S (by omega) (by rw [base]; omega)
      (by rw [base]; omega)
    have h : H s = H (s-1)*2 := pow_step (by omega : 1 ≤ s-1)
    unfold target at q
    rw [eq,h] at q
    have z := cube_margin (show 4 ≤ s by omega)
    rw [h] at z
    nlinarith only [q,z,congrArg (· * H (s-1)) (show s = s-1+1 by omega)]
  have ea : S.a = H s := by
    apply cap.antisymm
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.mul_comm (H s),← eq]
    exact Nat.mul_le_mul_left _ upper
  have eb : S.b = s := by
    apply Nat.eq_of_mul_eq_mul_left S.a_pos
    rw [eq,ea,mul_comm]
  exact direct_zero S hs ea eb

private lemma reverse_size {S : System} (h : Reverse S s k) : S.a = s*2^k := by
  obtain ⟨_,v,_⟩ := h
  have e := Fintype.card_congr v
  rw [card_tests,S.card_a] at e
  omega

/-- Order the two sides before the split. The exceptional 12 by 6
case can then occur only in the reverse orientation. -/
def Ordered (S : System) (s k : ℕ) : Prop :=
  Direct S s k ∨ Reverse S s k ∨ (s = 4 ∧ k = 1 ∧ Reverse S 3 2)

private lemma directed {S : System} (q : Ordered S s k) (c : S.b = s*2^k)
    (strict : S.b < S.a) : Direct S s k := by
  rcases q with h | h | ⟨rfl,rfl,h⟩
  · exact h
  · have := reverse_size h
    omega
  · obtain ⟨u,_,_⟩ := h
    have e := Fintype.card_congr u
    rw [card_points,Fintype.card_coe,S.card_b,c] at e
    norm_num at e

/-- Induct on the level. In the recursive branch each retained test
lifts in both ways at a single isolated point. -/
theorem classify_ordered (S : System) (hs : 1 ≤ s) (rank : S.rank ≤ s+k)
    (order : S.b ≤ S.a) (large : threshold s k < 2*S.b)
    (eq : S.a*S.b = target s k) : Ordered S s k := by
  induction k generalizing S with
  | zero => exact Or.inl (equality_zero S hs rank order eq)
  | succ k ih =>
    have pos : 1 ≤ k+1 := by omega
    have lower := half_lower hs pos
    have halfSize := half_eq s pos
    have high : half s (k+1) < S.b := by omega
    have prev : S.a*S.b ≤ prior s (k+1) := by
      have step := next_size s pos
      exact all_levels (s+1) (k+1-1) (by omega) S (by omega) (by omega) (by omega)
    have valid := valid_of_fit hs pos (by
      rw [sq]
      exact (Nat.mul_le_mul (high.trans_le order) high).trans prev)
    obtain ⟨D,rfl⟩ := S.has_cut (by omega)
    obtain ⟨F,fr⟩ := optimum_frame valid rank (by omega) large eq
    rcases split_optimum valid F fr high order prev eq with ⟨one,none,ct,ag⟩ | done
    · have size : D.c = s*2^k := by rw [pow_succ] at ct; nlinarith only [ct]
      have smaller : D.c < D.a₀ := by
        have a := D.a_eq
        have b := D.b_eq
        have c := D.c_eq
        omega
      have next : threshold s k < 2*D.c := by
        change half s (k+1) < _
        have b := D.b_eq
        have c := D.c_eq
        omega
      have rest := ih D.agree (by rw [← F.rank_eq]; omega) smaller.le next ag
      exact Or.inl (lift_direct one none (directed rest size smaller))
    · exact Or.inr done

/-- Either orientation of the canonical signed incidence matrix. -/
def Either {I J : Type} (A : I → J → ℝ) (s k : ℕ) : Prop :=
  Matches A s k ∨ Matches (fun j i => A i j) s k

def Classified {I J : Type} (A : I → J → ℝ) (s k : ℕ) : Prop :=
  Either A s k ∨ (s = 4 ∧ k = 1 ∧ Either A 3 2)

lemma classify_system (S : System) (hs : 1 ≤ s) (rank : S.rank ≤ s+k)
    (a : threshold s k < 2*S.a) (b : threshold s k < 2*S.b)
    (eq : S.a*S.b = target s k) : Classified (value S) s k := by
  rcases le_total S.b S.a with order | order
  · rcases classify_ordered S hs rank order b eq with d | r | ⟨e,f,r⟩
    · exact Or.inl (Or.inl d)
    · exact Or.inl (Or.inr r)
    · exact Or.inr ⟨e,f,Or.inr r⟩
  · have q := classify_ordered S.swap hs (by rwa [S.swap_rank] : S.swap.rank ≤ s+k)
      (by simpa) (by simpa) (by rwa [S.swap_a,S.swap_b,mul_comm])
    rcases q with d | r | ⟨e,f,r⟩
    · exact Or.inl (Or.inr (direct_swap S d))
    · exact Or.inl (Or.inl (reverse_swap S r))
    · exact Or.inr ⟨e,f,Or.inl (reverse_swap S r)⟩

lemma transport_either {I J I' J' : Type} {A : I → J → ℝ} {B : I' → J' → ℝ}
    (u : I ≃ I') (v : J ≃ J') (h : ∀ i j, B (u i) (v j) = A i j)
    (m : Either A s k) : Either B s k :=
  m.imp (transport u v h) (transport v u (fun j i => h i j))

theorem equality_sign {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (hsign : ∀ i j, IsSign (A i j))
    (row : Reduced A.row) (col : Reduced A.col)
    (hs : 1 ≤ s) (rank : A.rank ≤ s+k)
    (a : threshold s k < 2*Fintype.card I) (b : threshold s k < 2*Fintype.card J)
    (eq : Fintype.card I*Fintype.card J = target s k) :
    Classified (signedTable A) s k := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,ea,eb,r,u,v,e⟩ := realize_table A hsign row col
  rw [← ea,← eb] at eq
  rcases classify_system S hs (r.trans rank) (by rwa [ea]) (by rwa [eb]) eq with m|⟨x,y,m⟩
  · exact Or.inl (transport_either u v e m)
  · exact Or.inr ⟨x,y,transport_either u v e m⟩

end SignProjection.Model
