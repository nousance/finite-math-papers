module

public import Review.BinaryProductProof.FrontParityTriangle

@[expose] public section

/-! # Classification of the entries in binary and sign matrices -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m : ℕ} {X Y : Type}

abbrev Stable (G : SimpleGraph (Fin m)) :=
  {t : Finset (Fin m) // G.IsIndepSet ↑t}

def incidence (G : SimpleGraph (Fin m)) : Matrix (Cliques G) (Stable G) ℝ :=
  Matrix.of fun C D => (C.val ∩ D.val).card

def Model (S : Matrix X Y ℝ) (G : SimpleGraph (Fin m)) : Prop :=
  ∃ (x : X ≃ Cliques G) (y : Y ≃ Stable G) (r : X → ℝ) (c : Y → ℝ),
    Signed r ∧ Signed c ∧
    ∀ i j, S i j = r i * c j * (1 - 2 * incidence G (x i) (y j))

def columns (M : Matrix X Y ℝ) : Set (X → ℝ) :=
  range M.col ∪ range fun y => 1 - M.col y

variable {M : Matrix X Y ℝ} [Fintype X] [Fintype Y]

namespace Extreme

theorem config (e : Extreme M m) : Config m (columns M) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := e.zeroes
  refine ⟨?_,?_, Or.inl ⟨y,hy⟩, fun u v h =>
    e.rows (funext fun j => h _ (Or.inl ⟨j,rfl⟩)), ?_⟩
  · rintro _ (⟨j,rfl⟩|⟨j,rfl⟩) i
    · exact e.bits _ _
    · rcases e.bits i j with h | h <;> simp [Matrix.col,h]
  · rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact Or.inr ⟨j,rfl⟩
    · exact Or.inl ⟨j,by simp⟩
  · let V := Submodule.span ℝ (range M.col)
    let W := Submodule.span ℝ {(1 : X → ℝ)}
    have le : Submodule.span ℝ (columns M) ≤ V ⊔ W := by
      refine Submodule.span_le.2 ?_
      rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
      · exact Submodule.mem_sup_left (Submodule.subset_span (mem_range_self j))
      · exact (V ⊔ W).sub_mem
          (Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _)))
          (Submodule.mem_sup_left (Submodule.subset_span (mem_range_self j)))
    have ne : (1 : X → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h x)
    have d := V.finrank_sup_add_finrank_inf_eq W
    have v : finrank ℝ V = m := (Matrix.finrank_span_range_col M).trans e.rank
    have w : finrank ℝ W = 1 := finrank_span_singleton ne
    rw [v,w] at d
    exact le_trans (Submodule.finrank_mono le) (Nat.le.intro d)

theorem count (e : Extreme M m) : (columns M).ncard = 2 * Fintype.card Y := by
  have disj : Disjoint (range M.col) (range fun y => 1 - M.col y) := by
    obtain ⟨x,hx⟩ := e.zeroes.1
    have z (y) : M x y = 0 := congrFun hx y
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u,rfl⟩ ⟨v,h⟩
    have eq := congrFun h x
    simp [Matrix.col,z] at eq
  have inj : Function.Injective fun y => 1 - M.col y := fun _ _ h =>
    e.cols (sub_right_inj.1 h)
  rw [columns, ncard_union_eq disj, ncard_range_of_injective e.cols,
    ncard_range_of_injective inj, Nat.card_eq_fintype_card, two_mul]

theorem table (e : Extreme M m) :
    ∃ G : SimpleGraph (Fin m), Threshold G ∧ IsTable (columns M) G := by
  obtain ⟨x,y,diag,low⟩ := e.triangle
  obtain ⟨p,hp⟩ := e.zeroes.1
  have flag : Flag (columns M) (fun i => M.col (y i)) :=
    ⟨fun i => Or.inl ⟨y i,rfl⟩, p, x, fun i => congrFun hp (y i), low, diag⟩
  exact e.config.table flag e.count e.pair

theorem model (e : Extreme M m) :
    ∃ G : SimpleGraph (Fin m), Threshold G ∧ Model (signs M) G := by
  obtain ⟨G,t,x,r,hr,iff⟩ := e.table
  choose D c stable hc eq using fun j => (iff (M.col j)).1 (Or.inl ⟨j,rfl⟩)
  let y : Y → Stable G := fun j => ⟨D j, stable j⟩
  have inj : Function.Injective y := by
    intro j k h
    have same : D j = D k := congrArg Subtype.val h
    obtain ⟨p,hp⟩ := e.zeroes.1
    have h₁ := eq j p
    have h₂ := eq k p
    rw [show M.col j p = 0 from congrFun hp j, mul_zero, sub_zero] at h₁
    rw [show M.col k p = 0 from congrFun hp k, mul_zero, sub_zero, ← same] at h₂
    rw [mul_assoc] at h₁ h₂
    have cc : c j = c k := mul_right_cancel₀
      (fun z => one_ne_zero (h₁.trans (by rw [z, mul_zero]))) (h₁.symm.trans h₂)
    refine e.cols (funext fun i => ?_)
    have a := eq j i
    rw [same, cc, ← eq k i] at a
    linarith
  have b : Fintype.card Y = Fintype.card (Stable G) := by
    have b' : Fintype.card (Stable G) = cl Gᶜ Finset.univ := by
      rw [Fintype.card_subtype, cl, Finset.powerset_univ]
      simp only [SimpleGraph.isClique_compl]
    have le := Fintype.card_le_of_injective y inj
    rw [b'] at le
    have a : Fintype.card X = cl G Finset.univ := (Fintype.card_congr x).trans (card_cliques G)
    have below := graph_below G
    rw [Fintype.card_fin] at below
    rw [b']
    exact (Prod.mk.inj (antichain e.pair ⟨a.le,le⟩ below)).2.symm
  refine ⟨G,t,x,Equiv.ofBijective y ((Fintype.bijective_iff_injective_and_card y).2
    ⟨inj,b⟩),r,c,hr,hc,fun i j => ?_⟩
  rw [mul_comm (r i)]
  exact eq j i

end Extreme

theorem sign_model {S : Matrix X Y ℝ} (hs : ∀ i j, S i j = 1 ∨ S i j = -1)
    (rows : Distinct S.row) (cols : Distinct S.col) (rank : S.rank = m+1)
    (pair : (Fintype.card X, Fintype.card Y) ∈ front m) :
    ∃ G : SimpleGraph (Fin m), Threshold G ∧ Model S G := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.1 ((Nat.succ_pos m).trans_le
    (front_reach (front_swap pair)).lower)
  obtain ⟨y⟩ := Fintype.card_pos_iff.1 ((Nat.succ_pos m).trans_le (front_reach pair).lower)
  obtain ⟨M,s,t,hs',ht,tw,eq,bin,hr,hc,-,-⟩ := normalize S hs rows cols x y
  have e : Extreme M m := ⟨bin,hr,hc,Nat.succ.inj (eq.symm.trans rank),pair⟩
  obtain ⟨G,h,X',Y',r,c,hr',hc',value⟩ := e.model
  refine ⟨G,h,X',Y',fun i => s i * r i,fun j => t j * c j,
    fun i => sign_mul (hs' i) (hr' i), fun j => sign_mul (ht j) (hc' j), fun i j => ?_⟩
  have a := value i j
  rw [← tw, twist_apply] at a
  calc
    S i j = s i * t j * (s i * (t j * S i j)) := by
      rw [show s i * t j * (s i * (t j * S i j)) = s i * s i * (t j * t j) * S i j by ring,
        sign_sq (hs' i), sign_sq (ht j), one_mul, one_mul]
    _ = _ := by rw [a]; ring

section Canonical

variable (G : SimpleGraph (Fin m))

private def rowUnit (i : Fin m) : Cliques G := ⟨{i}, by simp⟩
private def colUnit (i : Fin m) : Stable G := ⟨{i}, by
  rw [← SimpleGraph.isClique_compl]; simp⟩

private theorem rowUnit_entry (i : Fin m) (D : Stable G) :
    incidence G (rowUnit G i) D = if i ∈ D.val then 1 else 0 := by
  by_cases h : i ∈ D.val <;> simp [incidence,rowUnit,h]

private theorem colUnit_entry (C : Cliques G) (i : Fin m) :
    incidence G C (colUnit G i) = if i ∈ C.val then 1 else 0 := by
  by_cases h : i ∈ C.val <;> simp [incidence,colUnit,h]

theorem canonical_rank : (incidence G).rank = m := by
  apply le_antisymm
  · let A : Matrix (Cliques G) (Fin m) ℝ := Matrix.of fun C k => if k ∈ C.val then 1 else 0
    let B : Matrix (Fin m) (Stable G) ℝ := Matrix.of fun k D => if k ∈ D.val then 1 else 0
    have eq : incidence G = A * B := by
      ext C D
      simp only [incidence, Matrix.of_apply, Matrix.mul_apply, A, B]
      have filter : C.val ∩ D.val =
          Finset.univ.filter fun i => i ∈ C.val ∧ i ∈ D.val := by ext; simp
      rw [filter, ← Finset.sum_boole]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp_all
    rw [eq]
    exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans_eq (Fintype.card_fin m))
  · have eq : (incidence G).submatrix (rowUnit G) (colUnit G) = 1 := by
      ext i j
      rw [Matrix.submatrix_apply, rowUnit_entry, Matrix.one_apply]
      simp [colUnit]
    have le := (incidence G).rank_submatrix_le (rowUnit G) (colUnit G)
    rwa [eq, Matrix.rank_one, Fintype.card_fin] at le

theorem canonical_bits (C : Cliques G) (D : Stable G) :
    incidence G C D = 0 ∨ incidence G C D = 1 := by
  have le : (C.val ∩ D.val).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    obtain ⟨ic,id⟩ := Finset.mem_inter.1 hi
    obtain ⟨jc,jd⟩ := Finset.mem_inter.1 hj
    by_contra ne
    exact ((G.isClique_compl.2 D.property) id jd ne).2 (C.property ic jc ne)
  change ((C.val ∩ D.val).card : ℝ) = 0 ∨ ((C.val ∩ D.val).card : ℝ) = 1
  exact_mod_cast (show (C.val ∩ D.val).card = 0 ∨ (C.val ∩ D.val).card = 1 by omega)

theorem canonical_rows : Function.Injective (incidence G).row := by
  intro C C' h
  refine Subtype.ext ?_
  ext i
  have e : incidence G C (colUnit G i) = incidence G C' (colUnit G i) :=
    congrFun h (colUnit G i)
  rw [colUnit_entry, colUnit_entry] at e
  split_ifs at e <;> simp [*] at e ⊢

theorem canonical_cols : Function.Injective (incidence G).col := by
  intro D D' h
  refine Subtype.ext ?_
  ext i
  have e : incidence G (rowUnit G i) D = incidence G (rowUnit G i) D' :=
    congrFun h (rowUnit G i)
  rw [rowUnit_entry, rowUnit_entry] at e
  split_ifs at e <;> simp [*] at e ⊢

end Canonical

end SignProjection.Front.Parity
