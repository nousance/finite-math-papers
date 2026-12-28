module

public import Review.BinaryProductProof.SplitGraph

@[expose] public section

/-! # Embedding a sign pattern in a split graph

The base direction represents an empty choice of stable vertex. A tagged
row selects its tag in the clique and may select unlinked stable vertices.
A column selects its direction, when present, and linked clique vertices.
Their intersection records the negative entries of the oriented table. -/

noncomputable section
namespace SignProjection.Split.Pattern

open Finset
open scoped Classical

variable {I J : Type} {q k : ℕ} {A : I → J → ℝ}
variable (P : Pattern A q k)

private abbrev Vertex := ↥((univ : Finset (Fin q)).erase P.base) ⊕ Fin k

private lemma vertex_count : Fintype.card P.Vertex + 1 = q + k := by
  unfold Vertex
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  have h := card_erase_add_one (mem_univ P.base)
  rw [card_fin] at h
  omega

private def edge : P.Vertex → P.Vertex → Prop
  | .inl _, .inl _ => False
  | .inl u, .inr t => P.link u.val t = true
  | .inr t, .inl u => P.link u.val t = true
  | .inr t, .inr w => t ≠ w

private lemma split_parts :
    ∃ C : Finset P.Vertex, C.card = k ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → P.edge i j) ∧
      ∀ i ∉ C, ∀ j ∉ C, ¬ P.edge i j := by
  refine ⟨(univ : Finset (Fin k)).image Sum.inr, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ Sum.inr_injective, card_fin]
  · intro i hi j hj ne
    obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    obtain ⟨w, _, rfl⟩ := mem_image.mp hj
    exact fun e => ne (congrArg Sum.inr e)
  · rintro (u|t) hu (v|w) hv <;> simp [edge] at *

private def network : Graph P.Vertex where
  adj := P.edge
  symm := by
    rintro (u|t) (v|w) e
    · exact e
    · exact e
    · exact e
    · exact Ne.symm e
  irrefl := by
    rintro (u|t)
    · exact id
    · exact fun ne => ne rfl
  parts := by
    obtain ⟨C, _, h⟩ := P.split_parts
    exact ⟨C, h⟩

private def phase (i : I) : ℝ :=
  match P.tag i with
  | none => P.x i P.base
  | some _ => P.row i

private lemma phase_sign (i : I) : IsSign (P.phase i) := by
  unfold phase
  cases P.tag i
  · exact P.sx i P.base
  · exact P.sr i

private def free (i : I) (u : Fin q) : Prop := ∀ t, P.tag i = some t → P.link u t ≠ true

private def inRow (i : I) : P.Vertex → Prop
  | .inl u => P.free i u.val ∧ P.phase i * P.x i u.val = -1
  | .inr t => P.tag i = some t

private def inColumn (j : J) : P.Vertex → Prop
  | .inl u => u.val = P.group j
  | .inr t => P.link (P.group j) t = true ∧ P.y j t = -1

private def stable (i : I) : Stable P.network := by
  refine ⟨univ.filter (P.inRow i), ?_⟩
  intro a ha b hb
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  change ¬ P.edge a b
  rcases a with u | t <;> rcases b with v | w
  · exact id
  · exact ha'.1 w hb'
  · exact hb'.1 t ha'
  · exact fun ne => ne (Option.some.inj (ha'.symm.trans hb'))

private def clique (j : J) : Clique P.network := by
  refine ⟨univ.filter (P.inColumn j), ?_⟩
  intro a ha b hb ne
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  change P.edge a b
  rcases a with u | t <;> rcases b with v | w
  · exact (ne (congrArg Sum.inl (Subtype.ext (ha'.trans hb'.symm)))).elim
  · change u.val = P.group j at ha'
    change P.link u.val w = true
    rw [ha']
    exact hb'.1
  · change v.val = P.group j at hb'
    change P.link v.val t = true
    rw [hb']
    exact ha'.1
  · exact fun e => ne (congrArg Sum.inr e)

private lemma sign_square {x : ℝ} (h : IsSign x) : x * x = 1 := by
  rcases h with rfl | rfl <;> norm_num

private lemma read_free {i : I} {j : J} (h : P.free i (P.group j)) :
    P.col j * A i j = P.x i (P.group j) := by
  cases ht : P.tag i with
  | none => exact P.ordinary i ht j
  | some t => rw [P.exceptional i t ht j, ite_eq_right (h t ht)]

private lemma read_linked {i : I} {j : J} {t : Fin k}
    (ht : P.tag i = some t) (h : P.link (P.group j) t = true) :
    P.phase i * (P.col j * A i j) = P.y j t := by
  rw [P.exceptional i t ht j, ite_eq_left h]
  simp only [phase, ht, ← mul_assoc, sign_square (P.sr i), one_mul]

private lemma free_base (i : I) (h : P.free i P.base) :
    P.phase i * P.x i P.base = 1 := by
  cases ht : P.tag i with
  | none => simp only [phase, ht, sign_square (P.sx i P.base)]
  | some t => exact (h t ht (P.all t)).elim

private lemma linked {i : I} {u : Fin q} (h : ¬ P.free i u) :
    ∃ t, P.tag i = some t ∧ P.link u t = true := by
  unfold free at h
  push Not at h
  exact h

private lemma signed (i : I) (j : J) : IsSign (P.phase i * (P.col j * A i j)) := by
  by_cases h : P.free i (P.group j)
  · rw [P.read_free h]
    exact (P.phase_sign i).times (P.sx _ _)
  · obtain ⟨t, ht, he⟩ := P.linked h
    rw [P.read_linked ht he]
    exact P.sy _ _

private lemma hit (i : I) (j : J) :
    ¬ Disjoint (P.stable i).val (P.clique j).val ↔ P.phase i * (P.col j * A i j) = -1 := by
  rw [Finset.not_disjoint_iff]
  simp only [stable, clique, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u|t, h₁, h₂⟩
    · change u.val = P.group j at h₂
      change P.free i u.val ∧ P.phase i * P.x i u.val = -1 at h₁
      rw [h₂] at h₁
      rw [P.read_free h₁.1]
      exact h₁.2
    · rw [P.read_linked h₁ h₂.1]
      exact h₂.2
  · intro hn
    by_cases hf : P.free i (P.group j)
    · rw [P.read_free hf] at hn
      have ne : P.group j ≠ P.base := by
        intro e
        rw [e] at hf hn
        rw [P.free_base i hf] at hn
        norm_num at hn
      exact ⟨.inl ⟨P.group j, mem_erase.mpr ⟨ne, mem_univ _⟩⟩, ⟨hf, hn⟩, rfl⟩
    · obtain ⟨t, ht, he⟩ := P.linked hf
      rw [P.read_linked ht he] at hn
      exact ⟨.inr t, ht, he, hn⟩

private lemma table (i : I) (j : J) :
    P.phase i * (P.col j * A i j) = board P.network (P.stable i) (P.clique j) := by
  rw [board, Matrix.of_apply]
  split
  · rename_i dis
    exact (P.signed i j).resolve_right (fun he => (P.hit i j).mpr he dis)
  · rename_i overlap
    exact (P.hit i j).mp overlap

private lemma reduced_inj {X Y W : Type} {a : X → Y → ℝ} (h : Reduced a)
    (f : X → W) (s : X → ℝ) (hs : ∀ i, IsSign (s i))
    (same : ∀ i i', f i = f i' → ∀ j, s i * a i j = s i' * a i' j) :
    Function.Injective f := by
  intro i i' e
  rcases (hs i').eq_or_neg (hs i) with hsign | hsign
  · apply h.1
    intro j
    apply mul_left_cancel₀ (sign_ne_zero (hs i))
    rw [same i i' e j, hsign]
  · exfalso
    apply h.2 i i'
    intro j
    apply mul_left_cancel₀ (sign_ne_zero (hs i))
    rw [same i i' e j, hsign, neg_mul, mul_neg]

variable {M : Matrix I J ℝ}

/-- The embedding remembers the number of clique vertices exactly, even
when some tags never occur in the input pattern. -/
theorem sized_graph (P : Pattern (fun i j => M i j) q k)
    (r : Reduced M.row) (c : Reduced M.col) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Fintype.card V + 1 = q + k ∧ Embeds M G ∧
      ∃ C : Finset V, C.card = k ∧
        (∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.adj i j) ∧
        ∀ i ∉ C, ∀ j ∉ C, ¬ G.adj i j := by
  have rows : Function.Injective P.stable := by
    refine reduced_inj r _ P.phase P.phase_sign ?_
    intro i i' e j
    apply mul_left_cancel₀ (sign_ne_zero (P.sc j))
    change P.col j * (P.phase i * M i j) = P.col j * (P.phase i' * M i' j)
    rw [mul_left_comm, mul_left_comm (P.col j), P.table, P.table, e]
  have cols : Function.Injective P.clique := by
    refine reduced_inj c _ P.col P.sc ?_
    intro j j' e i
    apply mul_left_cancel₀ (sign_ne_zero (P.phase_sign i))
    change P.phase i * (P.col j * M i j) = P.phase i * (P.col j' * M i j')
    rw [P.table, P.table, e]
  refine ⟨P.Vertex, inferInstance, P.network, P.vertex_count, ?_, P.split_parts⟩
  exact ⟨⟨P.stable, rows⟩, ⟨P.clique, cols⟩, P.phase, P.col, P.phase_sign, P.sc, P.table⟩

/-- A reduced pattern is a signed submatrix of the disjointness board. -/
theorem graph (P : Pattern (fun i j => M i j) q k)
    (r : Reduced M.row) (c : Reduced M.col) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Fintype.card V + 1 = q + k ∧ Embeds M G := by
  obtain ⟨V, hV, G, size, embedding, _⟩ := P.sized_graph r c
  exact ⟨V, hV, G, size, embedding⟩

end SignProjection.Split.Pattern
