module

public import Review.BinaryProductProof.OriginCount
public import Review.BinaryProductProof.MoreTable

@[expose] public section

/-! # Equality for stable sets and cliques

The incidence vectors of the stable sets and of the cliques form a pair of spanning sets
with scalar products zero and one. The list of extremal pairs gives the graphs. -/

noncomputable section
namespace SignProjection.Graphs

open Set Polytope Origin
open scoped Classical

variable {d k m : ℕ}

def ind (S : Set (Fin d)) : Space d := S.indicator fun _ => 1
def inc (F : Set (Set (Fin d))) : Set (Space d) := ind '' F

theorem ind_or (S : Set (Fin d)) (i : Fin d) : ind S i = 0 ∨ ind S i = 1 := by
  by_cases h : i ∈ S <;> simp [ind, h]

theorem ind_one {S : Set (Fin d)} {i : Fin d} : ind S i = 1 ↔ i ∈ S := by
  by_cases h : i ∈ S <;> simp [ind, h]

theorem ind_injective : Function.Injective (ind : Set (Fin d) → Space d) := by
  intro S T e
  ext i; rw [← ind_one, ← ind_one, e]

theorem ind_single (i : Fin d) : ind {i} = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [ind]
  · simp [ind, h]

/-- A zero-one vector is the vector of its support. -/
theorem of_bits {x : Space d} (h : ∀ i, x i = 0 ∨ x i = 1) : ind {i | x i = 1} = x := by
  funext i
  rcases h i with e | e <;> simp [ind, e]

variable (G : SimpleGraph (Fin d))

variable {G} in
theorem dot_eq {S C : Set (Fin d)} (hS : S ∈ stable G) (hC : C ∈ cliq G) :
    ind S ⬝ᵥ ind C = if Disjoint S C then 0 else 1 := by
  split
  · next h =>
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases a : i ∈ S
    · simp [ind, disjoint_left.1 h a]
    · simp [ind, a]
  · next h =>
    obtain ⟨i, a, b⟩ := not_disjoint_iff.1 h
    rw [dotProduct, Finset.sum_eq_single i]
    · rw [ind_one.2 a, ind_one.2 b, one_mul]
    · intro j _ ne
      by_cases a' : j ∈ S
      · have : j ∉ C := fun b' => hS a' a ne (hC b' b ne)
        simp [ind, this]
      · simp [ind, a']
    · simp

theorem span_inc {F : Set (Set (Fin d))} (h : Full F) : Submodule.span ℝ (inc F) = ⊤ := by
  refine span_top fun z hz => funext fun i => ?_
  have := hz _ ⟨{i}, h.2 i, rfl⟩
  simpa [ind_single] using this

theorem pair : Pair (inc (stable G)) (inc (cliq G)) := by
  refine ⟨span_inc (stable_full G), span_inc (cliq_full G), ?_⟩
  rintro _ ⟨S, hS, rfl⟩ _ ⟨C, hC, rfl⟩
  rw [dot_eq hS hC]; split <;> simp

theorem inc_card (F : Set (Set (Fin d))) : (inc F).ncard = F.ncard :=
  ncard_image_of_injective _ ind_injective

/-! ## The table determines the graph -/

theorem image_equiv {F E : Set (Set (Fin d))} {T : Space d ≃ₗ[ℝ] Space d}
    (h : T '' inc F = inc E) : ∃ e : F ≃ E, ∀ S, T (ind S.val) = ind (e S).val := by
  have each : ∀ S : F, ∃ S' : E, T (ind S.val) = ind S'.val := by
    intro S
    have : T (ind S.val) ∈ inc E := by rw [← h]; exact ⟨_, ⟨_, S.property, rfl⟩, rfl⟩
    obtain ⟨S', hS', e⟩ := this
    exact ⟨⟨S', hS'⟩, e.symm⟩
  choose e he using each
  refine ⟨.ofBijective e ⟨?_, ?_⟩, he⟩
  · intro S S' eq
    have : T (ind S.val) = T (ind S'.val) := by rw [he, he, eq]
    exact Subtype.ext (ind_injective (T.injective this))
  · intro S'
    have : ind S'.val ∈ T '' inc F := by rw [h]; exact ⟨_, S'.property, rfl⟩
    obtain ⟨_, ⟨S, hS, rfl⟩, eq⟩ := this
    refine ⟨⟨S, hS⟩, Subtype.ext (ind_injective ?_)⟩
    rw [← he, eq]

theorem iso_of_equivalent {G H : SimpleGraph (Fin d)}
    (h : Equivalent (inc (stable G)) (inc (cliq G)) (inc (stable H)) (inc (cliq H))) :
    Nonempty (G ≃g H) ∨ Nonempty (Gᶜ ≃g H) := by
  have zero : ∀ {K : SimpleGraph (Fin d)} {S C : Set (Fin d)}, S ∈ stable K → C ∈ cliq K →
      (Disjoint S C ↔ ind S ⬝ᵥ ind C = 0) := by
    intro K S C hS hC
    rw [dot_eq hS hC]; split <;> simp [*]
  obtain ⟨T, S, dot, ⟨a, b⟩ | ⟨a, b⟩⟩ := h <;> obtain ⟨e, he⟩ := image_equiv a <;>
    obtain ⟨f, hf⟩ := image_equiv b
  · refine Or.inl (determines.1 ⟨e, f, fun U C => ?_⟩)
    rw [zero U.property C.property, zero (e U).property (f C).property, ← he, ← hf, dot]
  · refine Or.inr (determines_compl.1 ⟨e, f, fun U C => ?_⟩)
    rw [zero U.property C.property, disjoint_comm, zero (f C).property (e U).property, ← he, ← hf,
      dotProduct_comm (S _), dot, dotProduct_comm]

/-! ## The join of a clique and a stable set -/

def join (d m : ℕ) : SimpleGraph (Fin d) where
  Adj i j := i ≠ j ∧ (m ≤ i.val ∨ m ≤ j.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem stable_join : inc (stable (join d m)) = wordPoints m := by
  ext x; constructor
  · rintro ⟨S, hS, rfl⟩
    by_cases h : ∃ i ∈ S, m ≤ i.val
    · obtain ⟨i, hi, le⟩ := h
      refine Or.inr ⟨i, le, ?_⟩
      rw [← ind_single]
      congr 1
      refine Subset.antisymm (fun j hj => ?_) (singleton_subset_iff.2 hi)
      by_contra ne
      exact hS hj hi ne ⟨ne, Or.inr le⟩
    · push Not at h
      refine Or.inl ⟨fun i _ => ind_or S i, fun i le => ?_⟩
      exact (ind_or S i).resolve_right fun e => absurd (h i (ind_one.1 e)) (by omega)
  · rintro (⟨a, b⟩ | ⟨i, le, rfl⟩)
    · refine ⟨{i | x i = 1}, ?_, of_bits fun i => ?_⟩
      · rintro i hi j hj - ⟨-, le | le⟩
        · have := b i le; rw [hi] at this; exact one_ne_zero this
        · have := b j le; rw [hj] at this; exact one_ne_zero this
      · rcases lt_or_ge i.val m with lt | le
        · exact a i lt
        · exact Or.inl (b i le)
    · exact ⟨{i}, (stable_full _).2 i, ind_single i⟩

theorem cliq_join : inc (cliq (join d m)) = wordTests m := by
  ext y; constructor
  · rintro ⟨C, hC, rfl⟩
    refine ⟨ind_or C, fun i j hi hj a b => ?_⟩
    by_contra ne
    have := (hC (ind_one.1 a) (ind_one.1 b) ne).2
    omega
  · rintro ⟨a, one⟩
    refine ⟨{i | y i = 1}, fun i hi j hj ne => ⟨ne, ?_⟩, of_bits a⟩
    by_contra no
    exact ne (one i j (by omega) (by omega) hi hj)

theorem join_counts (le : m ≤ d) : (stable (join d m)).ncard = 2^m+(d-m) ∧
    (cliq (join d m)).ncard = (m+1)*2^(d-m) := by
  have := (word_facts (d := d) (k := d-m) (by omega)).2
  rw [← inc_card, ← inc_card, stable_join, cliq_join]
  rwa [show d-(d-m) = m by omega] at this

theorem join_top : join d 0 = ⊤ := by
  ext i j; simp [join]

theorem join_bot : join d d = ⊥ := by
  ext i j
  have := i.isLt
  have := j.isLt
  simp only [join, SimpleGraph.bot_adj, iff_false]
  omega

/-! ## A test that is one against every other point -/

variable {G} in
theorem top_of_special (h : Special (inc (stable G)) (inc (cliq G))) : G = ⊤ := by
  obtain ⟨_, ⟨C, hC, rfl⟩, h⟩ := h
  have all : ∀ i, i ∈ C := by
    intro i
    have := h (ind {i}) ⟨_, (stable_full G).2 i, rfl⟩ fun z => by
      have := congrFun z i
      rw [ind_one.2 (mem_singleton i)] at this
      exact one_ne_zero this
    rw [ind_single, single_dotProduct, one_mul] at this
    exact ind_one.1 this
  ext i j
  exact ⟨fun a => a.ne, fun ne => hC (all i) (all j) ne⟩

variable {G} in
theorem special_graph (h : Special (inc (stable G)) (inc (cliq G)) ∨
    Special (inc (cliq G)) (inc (stable G))) : G = ⊤ ∨ G = ⊥ := by
  rcases h with h | h
  · exact Or.inl (top_of_special h)
  · right
    have : Gᶜ = ⊤ := top_of_special (by rwa [stable_compl, cliq_compl])
    rwa [compl_eq_top] at this

theorem top_counts : (stable (⊤ : SimpleGraph (Fin d))).ncard = d+1 ∧
    (cliq (⊤ : SimpleGraph (Fin d))).ncard = 2^d := by
  have := join_counts (Nat.zero_le d)
  rw [join_top] at this
  simp only [pow_zero, Nat.sub_zero, zero_add, one_mul] at this
  omega

theorem bot_counts : (stable (⊥ : SimpleGraph (Fin d))).ncard = 2^d ∧
    (cliq (⊥ : SimpleGraph (Fin d))).ncard = d+1 := by
  have := join_counts (le_refl d)
  rw [join_bot, Nat.sub_self, pow_zero] at this
  omega

end SignProjection.Graphs
