module

public import Review.BinaryProductProof.DenseEnvelope
public import Review.BinaryProductProof.BinaryProducts

@[expose] public section

/-!
# Attainment of the bound for few column types

Take a star with j leaves and m isolated vertices. The rows are its
independent sets, and the columns are its cliques, including the empty ones.
An entry is one minus twice the size of the intersection. The number of rows
exceeds half the cube, which forces the rank from below.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

section Bounds
variable {I J : Type} [Fintype I] [Fintype J]

theorem matrix_envelope (M : Matrix I J ℝ) (hs : ∀ i j, IsSign (M i j))
    (hr : Reduced M.row) (hc : Reduced M.col) (r : ℕ) (rank : M.rank ≤ r) :
    Envelope r (Fintype.card I) (Fintype.card J) := by
  rcases isEmpty_or_nonempty I with h | h
  · simp [Envelope]
  rcases isEmpty_or_nonempty J with h' | h'
  · obtain ⟨i⟩ := h
    exact (hr.2 i i (fun k => h'.elim k)).elim
  obtain ⟨S,ea,eb,le⟩ := realize M hs hr hc
  rw [← ea,← eb]
  exact S.envelope r (le.trans rank)

theorem few_columns (M : Matrix I J ℝ) (hs : ∀ i j, IsSign (M i j))
    (hr : Reduced M.row) (hc : Reduced M.col) (r j : ℕ) (rank : M.rank ≤ r)
    (width : Fintype.card J = r+j) :
    2^(j+2) * Fintype.card I ≤ 2^r * (2^j+1) := by
  have h := matrix_envelope M hs hr hc r rank
  unfold Envelope at h
  rw [width,pow_add] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^r by positivity)
  rw [pow_add]
  nlinarith only [h]

/-- At most half a cube of row types occurs in smaller rank. -/
theorem half_cube (M : Matrix I J ℝ) (hs : ∀ i j, IsSign (M i j))
    (hr : Reduced M.row) (hc : Reduced M.col) [Nonempty I] [Nonempty J] :
    2 * Fintype.card I ≤ 2^M.rank := by
  obtain ⟨S,ea,_,le⟩ := realize M hs hr hc
  rw [← ea]
  exact S.a_bound.trans (Nat.pow_le_pow_right (by decide) le)

end Bounds

theorem binary_envelope {d : ℕ} (A B : Set (Fin d → ℝ))
    (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤)
    (pairs : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) :
    2 * A.ncard * 2^B.ncard ≤ 2^d * 2^B.ncard + 2^(2*d+1) := by
  have fa := finite_binary hb pairs
  have fb := finite_binary (A:=B) ha (by
    intro v hv u hu
    rw [dotProduct_comm v u]
    exact pairs u hu v hv)
  rw [Set.ncard_eq_toFinset_card A fa,Set.ncard_eq_toFinset_card B fb]
  obtain ⟨U,V,M,ua,vb,signed,row,col,rank⟩ := binary_reduction fa.toFinset fb.toFinset
    (by rwa [fa.coe_toFinset]) (by rwa [fb.coe_toFinset])
    (by simpa only [fa.mem_toFinset,fb.mem_toFinset])
  have h := matrix_envelope M signed row col (d+1) rank
  rw [Fintype.card_coe,Fintype.card_coe] at h
  have h := Envelope.mono vb h
  unfold Envelope at h
  have e : 2^(2*d+1) = 2^d*2^d*2 := by ring
  rw [e]
  rw [pow_succ] at h
  nlinarith only [h,Nat.mul_le_mul_right (2^#fb.toFinset) ua]

namespace Star

variable {j m : ℕ}

/-- An independent set: the centre alone or a set of leaves, with a set of
isolated vertices. -/
abbrev Rows (j m : ℕ) := Option (Fin j → Bool) × (Fin m → Bool)

/-- Cliques: empty, the centre, a leaf, a leaf with the centre, an isolate. -/
abbrev Cols (j m : ℕ) := (Bool ⊕ (Fin j × Bool)) ⊕ Fin m

def sign (b : Bool) : ℝ := if b then -1 else 1

def centre (i : Rows j m) : Bool := i.1.isNone
def leaf (i : Rows j m) (k : Fin j) : Bool := (i.1.map (· k)).getD false

/-- Whether an independent set meets a clique. -/
def code (i : Rows j m) : Cols j m → Bool
  | .inl (.inl b) => b && centre i
  | .inl (.inr (k,b)) => (b && centre i) || leaf i k
  | .inr k => i.2 k

def table (j m : ℕ) : Matrix (Rows j m) (Cols j m) ℝ := Matrix.of fun i c => sign (code i c)

lemma sign_isSign (b : Bool) : IsSign (sign b) := by cases b <;> simp [sign,IsSign]

lemma sign_inj {b c : Bool} (h : sign b = sign c) : b = c := by
  cases b <;> cases c <;> simp [sign] at h ⊢ <;> linarith

lemma rows_reduced : Reduced (table j m).row := by
  constructor
  · intro i i' h
    have h : ∀ c, code i c = code i' c := fun c => sign_inj (h c)
    have c : centre i = centre i' := by simpa [code] using h (.inl (.inl true))
    have l : ∀ k, leaf i k = leaf i' k := fun k => by simpa [code] using h (.inl (.inr (k,false)))
    have t : i.2 = i'.2 := funext fun k => h (.inr k)
    obtain ⟨u,t₁⟩ := i
    obtain ⟨v,t₂⟩ := i'
    refine Prod.ext ?_ t
    cases u <;> cases v <;> simp [centre,leaf] at c l ⊢
    exact funext l
  · intro i i' h
    have h : sign (code i (.inl (.inl false))) = -sign (code i' (.inl (.inl false))) :=
      h (.inl (.inl false))
    simp [code,sign] at h
    linarith

/-- The centre alone, one leaf, and one isolated vertex separate the columns. -/
def mid : Rows j m := (none, fun _ => false)
def one (k : Fin j) : Rows j m := (some fun l => decide (l = k), fun _ => false)
def iso (k : Fin m) : Rows j m := (some fun _ => false, fun l => decide (l = k))

lemma code_iso (k : Fin m) (c : Cols j m) : code (iso k) c = true ↔ c = .inr k := by
  rcases c with (b | ⟨l,b⟩) | l <;> simp [code,iso,centre,leaf]

lemma code_one (k : Fin j) (c : Cols j m) :
    code (one k) c = true ↔ ∃ b, c = .inl (.inr (k,b)) := by
  rcases c with (b | ⟨l,b⟩) | l <;> simp [code,one,centre,leaf]

lemma cols_reduced : Reduced (table j m).col := by
  constructor
  · intro c c' h
    have h : ∀ i, code i c = code i c' := fun i => sign_inj (h i)
    have middle := h mid
    rcases c with (b | ⟨k,b⟩) | k
    · rcases c' with (b' | ⟨l,b'⟩) | l
      · simp [code,mid,centre] at middle
        rw [middle]
      · obtain ⟨_,no⟩ := (code_one l _).mp ((h (one l)).trans ((code_one l _).mpr ⟨b',rfl⟩))
        simp at no
      · have no := (code_iso l _).mp ((h (iso l)).trans ((code_iso l _).mpr rfl))
        simp at no
    · obtain ⟨b',rfl⟩ := (code_one k _).mp ((h (one k)).symm.trans ((code_one k _).mpr ⟨b,rfl⟩))
      simp [code,mid,centre,leaf] at middle
      rw [middle]
    · exact ((code_iso k _).mp ((h (iso k)).symm.trans ((code_iso k _).mpr rfl))).symm
  · intro c c' h
    have h : sign (code (some fun _ => false, fun _ => false) c) =
      -sign (code (some fun _ => false, fun _ => false) c') :=
    h (some fun _ => false, fun _ => false)
    have zero (c : Cols j m) : code (some fun _ => false, fun _ => false) c = false := by
      rcases c with (b | ⟨l,b⟩) | l <;> simp [code,centre,leaf]
    rw [zero,zero] at h
    simp [sign] at h
    linarith

/-- The constant, the centre, the leaves and the isolated vertices. -/
def basis : (Bool ⊕ Fin j) ⊕ Fin m → Cols j m
  | .inl (.inl b) => .inl (.inl b)
  | .inl (.inr k) => .inl (.inr (k,false))
  | .inr k => .inr k

lemma rank_le : (table j m).rank ≤ j+m+2 := by
  let u (k : (Bool ⊕ Fin j) ⊕ Fin m) := (table j m).col (basis k)
  have mem (k) : u k ∈ Submodule.span ℝ (Set.range u) := Submodule.subset_span ⟨k,rfl⟩
  rw [← Matrix.finrank_span_range_col]
  have le : Submodule.span ℝ (Set.range (table j m).col) ≤ Submodule.span ℝ (Set.range u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨(b | ⟨k,_ | _⟩) | k,rfl⟩
    · exact mem (.inl (.inl b))
    · exact mem (.inl (.inr k))
    · have e : (table j m).col (.inl (.inr (k,true))) =
          u (.inl (.inl true)) + u (.inl (.inr k)) - u (.inl (.inl false)) := by
        funext ⟨i,t⟩
        change sign (code (i,t) (.inl (.inr (k,true)))) = sign (code (i,t) (.inl (.inl true))) +
          sign (code (i,t) (.inl (.inr (k,false)))) - sign (code (i,t) (.inl (.inl false)))
        cases i with
        | none => simp [code,centre,leaf,sign]
        | some f => cases h : f k <;> simp [code,centre,leaf,sign,h]
      rw [e]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (mem _) (mem _)) (mem _)
    · exact mem (.inr k)
  apply (Submodule.finrank_mono le).trans ((finrank_range_le_card u).trans _)
  simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  omega

lemma card_rows : Fintype.card (Rows j m) = 2^(j+m)+2^m := by
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin]
  ring

lemma card_cols : Fintype.card (Cols j m) = j+m+2+j := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

lemma rank_eq : (table j m).rank = j+m+2 := by
  apply le_antisymm rank_le
  by_contra! less
  have half := half_cube (table j m) (fun _ _ => sign_isSign _) rows_reduced cols_reduced
  have p := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show (table j m).rank ≤ j+m+1 by omega)
  have pos : 0 < 2^m := by positivity
  rw [card_rows] at half
  rw [pow_succ] at p
  omega

end Star
end SignProjection
