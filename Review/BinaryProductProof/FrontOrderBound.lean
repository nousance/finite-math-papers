module

public import Review.BinaryProductProof.FrontSetSizes

@[expose] public section

/-! # Optimizing the smaller side

The recursion can be followed backwards on two integer quotas. Taking
both quotas equal recovers the largest basic square and the largest
smaller dimension. The graph characterization does not require the
classification of the entries at an extremum. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m a b : ℕ}

theorem backstep :
    Below (m+1) (a,b) ↔ Below m ((a+1)/2,b-1) ∨ Below m (a-1,(b+1)/2) := by
  constructor
  · intro h
    obtain ⟨x,y,hd,⟨hx,hy⟩|⟨hx,hy⟩⟩ := h.cases
    · exact .inl ⟨(x,y), hd, Prod.mk_le_mk.2 ⟨by omega, by omega⟩⟩
    · exact .inr ⟨(x,y), hd, Prod.mk_le_mk.2 ⟨by omega, by omega⟩⟩
  · rintro (h | h)
    · exact h.double.mono (Prod.mk_le_mk.2 ⟨by omega, by omega⟩)
    · exact h.succ.mono (Prod.mk_le_mk.2 ⟨by omega, by omega⟩)

theorem raise_size {j : ℕ} (h : Below j (a,b)) (le : j ≤ m) : Below m (a,b) := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.double.mono (Prod.mk_le_mk.2 ⟨by omega, by omega⟩)

theorem start (m : ℕ) : Below m (m+1,m+1) := by
  induction m with
  | zero => exact Reach.zero.le_front
  | succ n ih => exact ih.double.mono (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)

/-- q is the greatest value for which both quotas can be at least q+1. -/
theorem largest (m : ℕ) :
    ∃ q, m ≤ q ∧ Below m (q+1,q+1) ∧ ∀ k, Below m (k+1,k+1) → k ≤ q := by
  obtain ⟨p,hp,_⟩ := start m
  obtain ⟨⟨a,b⟩, hf, max⟩ := Set.exists_max_image (front m)
    (fun p => min p.1 p.2) (front_finite m) ⟨p,hp⟩
  have ha := (front_reach hf).swap.lower
  have hb := (front_reach hf).lower
  refine ⟨min a b - 1, by omega, ⟨(a,b),hf,Prod.mk_le_mk.2 ⟨by omega, by omega⟩⟩, ?_⟩
  rintro k ⟨⟨x,y⟩, hh, le⟩
  have max' : min x y ≤ min a b := max (x,y) hh
  obtain ⟨hx,hy⟩ := Prod.mk_le_mk.1 le
  omega

def attained (m a b : ℕ) : Prop :=
  ∃ M : Matrix (Fin a) (Fin b) ℝ, M.rank = m ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
    Function.Injective M.row ∧ Function.Injective M.col ∧
    (∀ i, M.row i ≠ 0) ∧ (∀ j, M.col j ≠ 0)

theorem all_maxima (m : ℕ) :
    ∃ k, IsGreatest {n | attained m n n} k ∧
      IsGreatest {n | ∃ a b, attained m a b ∧ n = min a b} k ∧
      IsGreatest {n | ∃ G : SimpleGraph (Fin m),
        min {s : Set (Fin m) | G.IsClique s}.ncard {s : Set (Fin m) | G.IsIndepSet s}.ncard = n}
        (k+1) ∧ ∀ n, attained m n n ↔ m ≤ n ∧ n ≤ k := by
  obtain ⟨k,hk,cap,best⟩ := largest m
  have exists_k : attained m k k := basic_sizes.2 ⟨hk,hk,cap⟩
  refine ⟨k, ⟨exists_k, fun n hn => best n (basic_sizes.1 hn).2.2⟩,
    ⟨⟨k,k,exists_k,(min_self _).symm⟩,?_⟩, ⟨?_,?_⟩, ?_⟩
  · rintro _ ⟨a,b,h,rfl⟩
    exact best _ ((basic_sizes.1 h).2.2.mono (Prod.mk_le_mk.2 ⟨by omega,by omega⟩))
  · obtain ⟨⟨a,b⟩, ha, le⟩ := cap
    obtain ⟨G,_,hc,hi⟩ := (front_reach ha).graph
    refine ⟨G, ?_⟩
    rw [cl_cliques, cl_stable, hc, hi]
    have h : min a b - 1 ≤ k := best _ ⟨(a,b), ha,
      Prod.mk_le_mk.2 ⟨by have := (front_reach ha).swap.lower; omega,
        by have := (front_reach ha).lower; omega⟩⟩
    obtain ⟨hx,hy⟩ := Prod.mk_le_mk.1 le
    omega
  · rintro _ ⟨G,rfl⟩
    rw [cl_cliques, cl_stable]
    have b := graph_below G
    rw [Fintype.card_fin] at b
    have h := best (min (cl G Finset.univ) (cl Gᶜ Finset.univ)-1) (b.mono (Prod.mk_le_mk.2
      ⟨by have := cl_pos G Finset.univ; omega, by have := cl_pos Gᶜ Finset.univ; omega⟩))
    omega
  · intro n
    unfold attained
    rw [basic_sizes]
    exact ⟨fun h => ⟨h.1, best _ h.2.2⟩, fun h => ⟨h.1, h.1, cap.mono
      (Prod.mk_le_mk.2 ⟨Nat.add_le_add_right h.2 _, Nat.add_le_add_right h.2 _⟩)⟩⟩

end SignProjection.Front.Parity
