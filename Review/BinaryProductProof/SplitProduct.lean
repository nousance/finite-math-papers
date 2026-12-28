module

public import Review.BinaryProductProof.SplitEmbedding
public import Review.BinaryProductProof.SplitMatrix
public import Review.BinaryProductProof.BinaryProducts

@[expose] public section

/-! # Completion by a split graph, including the original binary pairings -/

noncomputable section
namespace SignProjection.Split

open Finset
open scoped Classical

variable {I J V : Type} {h : ℕ}

theorem completion [Fintype I] [Fintype J] (M : Matrix I J ℝ) (hs : 5 ≤ h)
    (sg : ∀ i j, IsSign (M i j)) (row : Reduced M.row) (col : Reduced M.col)
    (rank : M.rank ≤ h+1) (large : h+2 ≤ Fintype.card J)
    (order : Fintype.card J ≤ Fintype.card I)
    (high : (h+2)*C h < Fintype.card I*Fintype.card J) :
    ∃ (q k : ℕ) (V : Type) (_ : Fintype V) (G : Graph V),
      Regime h q k (Fintype.card J) ∧ Fintype.card V = h ∧ Embeds M G ∧
        ∃ D : Finset V, D.card = k ∧ (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.adj i j) ∧
          ∀ i ∉ D, ∀ j ∉ D, ¬ G.adj i j := by
  obtain ⟨q,k,P,reg,_,_⟩ := matrix M hs sg row col rank large order high
  obtain ⟨V,fv,G,size,em,part⟩ := P.sized_graph row col
  have := reg.2.2.1
  exact ⟨q,k,V,fv,G,reg,by omega,em,part⟩

def Pivot (A : I → J → ℝ) (i : I) (j : J) (G : Graph V) :=
  ∃ (u : I ↪ Stable G) (v : J ↪ Clique G), ∀ x y,
    1 - 2*A x y = board G (u x) (v y) * board G (u x) (v j) *
      board G (u i) (v y) * board G (u i) (v j)

private lemma pivot {A : I → J → ℝ} {i : I} {j : J} {G : Graph V}
    (row : ∀ y, A i y = 0) (col : ∀ x, A x j = 0)
    (e : Embeds (Matrix.of fun x y => 1 - 2*A x y) G) :
    Pivot A i j G := by
  obtain ⟨u,v,r,c,s,t,f⟩ := e
  refine ⟨u,v,fun x y => ?_⟩
  rw [← f,← f,← f,← f]
  simp only [Matrix.of_apply,row,col,mul_zero,sub_zero,mul_one]
  rcases s i with hi|hi <;> rcases s x with hx|hx <;>
    rcases t j with hj|hj <;> rcases t y with hy|hy <;> rw [hi,hx,hj,hy] <;> ring

variable {d : ℕ}

abbrev plus (A : Set (Fin d → ℝ)) := insert (0 : Fin d → ℝ) A

def zero (A : Set (Fin d → ℝ)) : ↥(plus A) := ⟨0,Set.mem_insert _ _⟩

def entries (A B : Set (Fin d → ℝ)) (i : plus A) (j : plus B) : ℝ :=
  i.val ⬝ᵥ j.val

private lemma rows_ok (A B : Set (Fin d → ℝ)) (fb : (plus B).Finite)
    (hb : Submodule.span ℝ B = ⊤) :
    Reduced (Matrix.of fun (i : plus A) (j : plus B) => 1 - 2*entries A B i j).row := by
  constructor
  · intro x y e
    apply Subtype.ext
    have span : Submodule.span ℝ (plus B) = ⊤ :=
      top_unique (hb ▸ Submodule.span_mono (Set.subset_insert 0 B))
    apply coordinates_unique fb.toFinset (by rwa [fb.coe_toFinset])
    intro v hv
    have eq : 1-2*(x.val ⬝ᵥ v) = 1-2*(y.val ⬝ᵥ v) := e ⟨v,fb.mem_toFinset.mp hv⟩
    linarith
  · intro x y e
    have h : 1-2*(x.val ⬝ᵥ 0) = -(1-2*(y.val ⬝ᵥ 0)) := e (zero B)
    simp at h
    linarith

private lemma eligible_rank (A B : Set (Fin d → ℝ)) (fa : (plus A).Finite)
    (fb : (plus B).Finite) [Fintype (plus A)] [Fintype (plus B)] :
    (Matrix.of fun (i : plus A) (j : plus B) => 1 - 2*entries A B i j).rank ≤ d+1 := by
  let u : ↥(plus A) → ↥fa.toFinset := fun i => ⟨i.val,fa.mem_toFinset.mpr i.property⟩
  let v : ↥(plus B) → ↥fb.toFinset := fun j => ⟨j.val,fb.mem_toFinset.mpr j.property⟩
  let N := Matrix.of fun (i : fa.toFinset) (j : fb.toFinset) => 1 - 2*(i.val ⬝ᵥ j.val)
  exact (N.rank_submatrix_le u v).trans (homogenize _ _)

private theorem ordered (A B : Set (Fin d → ℝ)) (hs : 5 ≤ d)
    (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤)
    (pairs : ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b = 0 ∨ a ⬝ᵥ b = 1)
    (large : d+2 ≤ (plus B).ncard) (order : (plus B).ncard ≤ (plus A).ncard)
    (high : (d+2)*C d < (plus A).ncard * (plus B).ncard) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Fintype.card V = d ∧ Pivot (entries A B) (zero A) (zero B) G := by
  have rev : ∀ b ∈ B, ∀ a ∈ A, b ⬝ᵥ a = 0 ∨ b ⬝ᵥ a = 1 := by
    intro b h a g
    rw [dotProduct_comm b a]
    exact pairs _ g _ h
  have fa : (plus A).Finite := (finite_binary hb pairs).insert 0
  have fb : (plus B).Finite := (finite_binary ha rev).insert 0
  let _ := fa.fintype
  let _ := fb.fintype
  let M := Matrix.of fun (i : plus A) (j : plus B) => 1 - 2*entries A B i j
  have sg : ∀ i j, IsSign (M i j) := by
    rintro ⟨a,h⟩ ⟨b,g⟩
    change IsSign (1 - 2*(a ⬝ᵥ b))
    rcases Set.mem_insert_iff.mp h with rfl|h
    · left; simp
    rcases Set.mem_insert_iff.mp g with rfl|g
    · left; simp
    rcases pairs _ h _ g with e|e <;> norm_num [e, IsSign]
  have cols : Reduced M.col := by
    have eq : M.transpose =
        Matrix.of fun (j : plus B) (i : plus A) => 1 - 2*entries B A j i := by
      ext j i
      simp only [M,entries,Matrix.transpose_apply,Matrix.of_apply,dotProduct_comm j.val i.val]
    change Reduced M.transpose.row
    rw [eq]
    exact rows_ok B A fa ha
  obtain ⟨_,_,V,fv,G,_,size,em,_⟩ := completion M hs sg (rows_ok A B fb hb) cols
    (eligible_rank A B fa fb) (by rwa [Set.fintypeCard_eq_ncard])
    (by rwa [Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard])
    (by rwa [Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard])
  exact ⟨V,fv,G,size,pivot (fun _ => by simp [entries,zero]) (fun _ => by simp [entries,zero]) em⟩

/-- The origins designate a pivot. This recovers the unmodified pairings,
including for sets which initially omitted their origins. -/
theorem binary (A B : Set (Fin d → ℝ)) (hs : 5 ≤ d)
    (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤)
    (pairs : ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b = 0 ∨ a ⬝ᵥ b = 1)
    (la : d+2 ≤ (plus A).ncard) (lb : d+2 ≤ (plus B).ncard)
    (high : (d+2)*C d < (plus A).ncard * (plus B).ncard) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V), Fintype.card V = d ∧
      (Pivot (entries A B) (zero A) (zero B) G ∨ Pivot (entries B A) (zero B) (zero A) G) := by
  rcases le_total (plus B).ncard (plus A).ncard with le|le
  · obtain ⟨V,fv,G,size,em⟩ := ordered A B hs ha hb pairs lb le high
    exact ⟨V,fv,G,size,.inl em⟩
  · have rev : ∀ b ∈ B, ∀ a ∈ A, b ⬝ᵥ a = 0 ∨ b ⬝ᵥ a = 1 := by
      intro b h a g
      rw [dotProduct_comm b a]
      exact pairs _ g _ h
    obtain ⟨V,fv,G,size,em⟩ := ordered B A hs hb ha rev la le (by rwa [mul_comm (plus B).ncard])
    exact ⟨V,fv,G,size,.inr em⟩

end SignProjection.Split
