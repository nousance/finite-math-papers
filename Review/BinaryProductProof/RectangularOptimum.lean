module

public import Review.BinaryProductProof.WeightedEndpoint

@[expose] public section

/-!
# The two leading weights for arbitrary aspect ratio

The longer axis gets the larger set of types. Both sides must have
more types than the real rank. If their type counts tie, both must
satisfy the prescribed deletion condition.
-/

noncomputable section
namespace SignProjection.Labels

open Hierarchy

structure Level (l t : ℕ) : Prop where
  small : t ≤ 2
  pos : 1 ≤ l
  hi : l ≤ 2^t
  lo : 0 < t → 2^(t-1) < l

structure Eligible {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (r l : ℕ) : Prop where
  sign : ∀ i j, IsSign (M i j)
  row : Reduced M.row
  col : Reduced M.col
  rank : M.rank = r
  rows : r < Fintype.card I
  cols : r < Fintype.card J
  keepRows : Fintype.card J ≤ Fintype.card I → Survives M l
  keepCols : Fintype.card I ≤ Fintype.card J → Survives M.transpose l

variable {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ}
variable {m n r h a b l t : ℕ}

def side (h b : ℕ) := H h+2^(2*h-b)

def score (m n r t : ℕ) :=
  max (weight m n (3*2^(r-3)) (r+1))
      (weight m n (2^(r-2)+2^t) (2*(r-1)-t))

lemma score_eq (size : 5 ≤ h) (ht : t ≤ 2) :
    score m n (h+1) t =
      max (weight m n (side h (h+2)) (h+2))
          (weight m n (side h (2*h-t)) (2*h-t)) := by
  have eq : side h (h+2) = 3*2^(h-2) := by
    unfold side H
    rw [show 2*h-(h+2) = h-2 by omega,pow_step (show 1 ≤ h-1 by omega),
      show h-1-1 = h-2 by omega]
    ring
  rw [eq,score,side,show 2*h-(2*h-t) = t by omega,Nat.add_sub_cancel,
    show h+1-3 = h-2 by omega,show h+1-2 = h-1 by omega]
  rfl

lemma product_weight {c d : ℕ} (order : n ≤ m) (le : a ≤ c) (prod : a*b ≤ c*d) :
    weight m n a b ≤ weight m n c d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  have p := Nat.mul_le_mul (Nat.pow_le_pow_left prod n) (Nat.pow_le_pow_left le k)
  simp only [mul_pow] at p
  unfold weight
  rw [pow_add,pow_add]
  convert p using 1 <;> ring

lemma weight_small (S : System) (size : 5 ≤ h) (rank : S.rank ≤ h+1)
    (large : h+2 ≤ S.b) (ht : t ≤ 2) (below : S.b ≤ 2*h-t)
    (pos : 0 < m) (order : n ≤ m) :
    weight m n S.a S.b ≤ score m n (h+1) t := by
  rw [score_eq size ht]
  have cap := Boundary.below S size rank (by omega)
  have le : S.a ≤ side h S.b := by
    apply Nat.le_of_mul_le_mul_right _ S.b_pos
    rw [Nat.mul_comm (side h S.b)]
    exact cap
  refine (product_weight order le (Nat.mul_le_mul_right _ le)).trans
    (endpoints (side h) pos order large below ?_)
  intro j lo hi
  exact Boundary.convex (h:=h) (by omega) (by omega)

lemma weight_large (S : System) (size : 5 ≤ h) (rank : S.rank ≤ h+1)
    (sorted : S.b ≤ S.a) (lev : Level l t) (above : 2*h-t < S.b)
    (safe : Width (2*l) (space S.B)) (order : n ≤ m) :
    weight m n S.a S.b ≤ score m n (h+1) t := by
  have ht := lev.small
  have bound : S.a*S.b ≤ Boundary.second h := by
    by_cases low : S.a ≤ 2*h
    · exact (Nat.mul_le_mul low (sorted.trans low)).trans (Boundary.square size)
    obtain ⟨T,ea,eb,tr,sat,protectedRows⟩ := S.fill safe
    apply (Nat.mul_le_mul ea.ge eb).trans
    have base := tr.trans rank
    by_cases top : 2*h < T.b
    · exact Boundary.above T size base (by omega) top
    obtain ⟨D,rfl⟩ := T.has_cut (by omega)
    apply Boundary.boundary size base sat protectedRows (by omega)
    exact (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 2*h-D.S.b ≤ t-1 by omega)).trans_lt (lev.lo (by omega))
  have cap : Boundary.second h ≤ Boundary.value h (2*h-t) := by
    by_cases zero : t = 0
    · subst t
      simp only [Boundary.second, Boundary.value, Nat.sub_zero,Nat.sub_self,pow_zero]
      nlinarith only [Boundary.growth size,show h = h-1+1 by omega,
        congrArg (· * H h) (show h = h-1+1 by omega)]
    exact Boundary.comparison size (by omega)
  have w := bound.trans cap
  have le : S.a ≤ side h (2*h-t) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*h-t by omega)
    exact (Nat.mul_le_mul_right S.a above.le).trans ((Nat.mul_comm S.b S.a).le.trans w)
  rw [score_eq size ht]
  apply le_trans _ (le_max_right _ _)
  apply product_weight order le
  rw [Nat.mul_comm (side h (2*h-t))]
  exact w

theorem Eligible.oriented (p : Eligible M r l) (size : 6 ≤ r) (lev : Level l t)
    (sorted : Fintype.card J ≤ Fintype.card I) (pos : 0 < m) (order : n ≤ m) :
    weight m n (Fintype.card I) (Fintype.card J) ≤ score m n r t := by
  have row := p.rows
  have col := p.cols
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,ea,eb,tr,safe⟩ := realize_with_width M p.sign p.row p.col (p.keepRows sorted).width
  have eq := p.rank
  rw [← ea,← eb]
  obtain ⟨h,hr⟩ : ∃ h, r = h+1 := ⟨r-1, by omega⟩
  rw [hr]
  by_cases b : S.b ≤ 2*h-t
  · exact weight_small S (by omega) (by omega) (by omega) lev.small b pos order
  exact weight_large S (by omega) (by omega) (by omega) lev (by omega) safe order

theorem Eligible.swap (p : Eligible M r l) : Eligible M.transpose r l where
  sign i j := p.sign j i
  row := p.col
  col := p.row
  rank := M.rank_transpose.trans p.rank
  rows := p.cols
  cols := p.rows
  keepRows := p.keepCols
  keepCols := p.keepRows

theorem Eligible.bound (p : Eligible M r l) (size : 6 ≤ r) (lev : Level l t)
    (pos : 0 < m) (order : n ≤ m) :
    weight m n (Fintype.card I) (Fintype.card J) ≤ score m n r t := by
  rcases le_total (Fintype.card J) (Fintype.card I) with le|le
  · exact p.oriented size lev le pos order
  exact (product_weight order le (Nat.mul_comm _ _).le).trans
    (p.swap.oriented size lev le pos order)

lemma Eligible.sizes (p : Eligible M r l) :
    Fintype.card I ≤ 2^(r-1) ∧ Fintype.card J ≤ 2^(r-1) ∧
    Fintype.card I * Fintype.card J ≤ r*2^(r-1) := by
  have row := p.rows
  have col := p.cols
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,ea,eb,tr⟩ := realize M p.sign p.row p.col
  rw [p.rank] at tr
  have rp := S.rank_pos
  have a := S.a_bound.trans (Nat.pow_le_pow_right (by decide) tr)
  have b := S.b_bound.trans (Nat.pow_le_pow_right (by decide) tr)
  have ab := S.zero_bound tr
  rw [pow_step (by omega : 1 ≤ r)] at a b ab
  rw [← ea,← eb]
  exact ⟨by omega,by omega,by nlinarith only [ab]⟩

def available (m n r l : ℕ) : Set ℕ :=
  {p | ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (M : Matrix I J ℝ),
    Eligible M r l ∧ p = weight m n (Fintype.card I) (Fintype.card J)}

lemma attain (m n : ℕ) (size : 5 ≤ h) (cap : t+2 ≤ h) (pos : 1 ≤ l) (le : l ≤ 2^t) :
    weight m n (side h (2*h-t)) (2*h-t) ∈ available m n (h+1) l := by
  let g := h-(t+1)
  have ng : 1 ≤ g := by unfold g; omega
  have eq : h = g+t+1 := by unfold g; omega
  obtain ⟨rank,safe⟩ := Witness.survives ng pos le
  have larger : Fintype.card (Witness.Col g t) < Fintype.card (Witness.Row g t) := by
    rw [Witness.col_count,Witness.row_count]
    have bound := Boundary.growth size
    unfold H at bound
    rw [show h-1 = g+t by omega] at bound
    omega
  have large : h+1 < Fintype.card (Witness.Col g t) := by rw [Witness.col_count]; omega
  refine ⟨Witness.Row g t,Witness.Col g t,inferInstance,inferInstance,Witness.table g t,
    ⟨Witness.signed,Witness.row_reduced _ _,Witness.col_reduced _ _,by omega,large.trans larger,
      large,fun _ => safe,fun e => (not_le.mpr larger e).elim⟩,?_⟩
  rw [Witness.col_count,Witness.row_count,← eq,side,H,
    show h-1 = g+t by omega,show 2*h-(2*h-t) = t by omega]

theorem optimum (m n r l t : ℕ) (size : 6 ≤ r) (lev : Level l t)
    (pos : 0 < m) (order : n ≤ m) :
    IsGreatest (available m n r l) (score m n r t) := by
  constructor
  · obtain ⟨h,rfl⟩ : ∃ h, r = h+1 := ⟨r-1,by omega⟩
    have hs : 5 ≤ h := by omega
    have ht := lev.small
    have four := attain m n hs (t:=h-2) (by omega) lev.pos
      (lev.hi.trans (Nat.pow_le_pow_right (by decide) (by omega : t ≤ h-2)))
    have paired := attain m n hs (t:=t) (by omega) lev.pos lev.hi
    rw [show 2*h-(h-2) = h+2 by omega] at four
    rw [score_eq hs ht]
    exact (max_choice _ _).elim (fun e => e.symm ▸ four) (fun e => e.symm ▸ paired)
  · rintro _ ⟨I,J,fi,fj,M,p,rfl⟩
    exact p.bound size lev pos order

end SignProjection.Labels
