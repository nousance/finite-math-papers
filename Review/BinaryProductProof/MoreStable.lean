module

public import Review.BinaryProductProof.MoreGraph

@[expose] public section

/-! # The bound for graphs, its equality cases and the origin -/

noncomputable section
namespace SignProjection.Graphs

open Set Polytope Origin
open scoped Classical

variable {V : Type} {d k m s : ℕ}

def Passes (d k a b : ℕ) : Prop :=
  k ≤ d ∧ (k = 0 ∨ ((d-k+2)*2^k < 2*a ∧ (d-k+2)*2^k < 2*b))

theorem passes_iff {a b : ℕ} : Passes d k a b ↔ Eligible d k a b := by
  unfold Passes Eligible
  rw [mul_comm (2^k) (d-k+2)]

/-! ## On the vertex set `Fin d` -/

theorem bound_fin (G : SimpleGraph (Fin d)) (test : Passes d k (stable G).ncard (cliq G).ncard) :
    (stable G).ncard * (cliq G).ncard ≤ (2^(d-k)+k)*2^k*(d-k+1) := by
  have := (pair G).bound (k := k) (by rw [inc_card, inc_card]; exact passes_iff.1 test)
  rwa [inc_card, inc_card] at this

/-- The complete and the empty graph fail the test at positive levels. -/
theorem small_side (pos : 1 ≤ k) (le : k ≤ d) : 2*(d+1) ≤ 2^k*(d-k+2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' pos
  have grow : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  rw [Nat.add_sub_cancel, pow_succ]
  nlinarith [Nat.zero_le (m*j)]

theorem word_iso {G : SimpleGraph (Fin d)} (m : ℕ)
    (h : Equivalent (inc (stable G)) (inc (cliq G)) (wordPoints m) (wordTests m)) :
    Nonempty (G ≃g join d m) ∨ Nonempty (Gᶜ ≃g join d m) := by
  rw [← stable_join, ← cliq_join] at h
  exact iso_of_equivalent h

theorem unit_special' (hs : 1 ≤ s) (le : s ≤ d) :
    Special (unitPoints (d := d) s) (unitTests s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  exact unit_special m j

theorem trivial_of_unit {G : SimpleGraph (Fin d)} (hs : 1 ≤ s) (le : s ≤ d)
    (h : Equivalent (inc (stable G)) (inc (cliq G)) (unitPoints s) (unitTests s)) :
    G = ⊤ ∨ G = ⊥ := special_graph (h.special (Or.inl (unit_special' hs le)))

theorem classify_fin (G : SimpleGraph (Fin d)) (test : Passes d k (stable G).ncard (cliq G).ncard)
    (eq : (stable G).ncard * (cliq G).ncard = (2^(d-k)+k)*2^k*(d-k+1)) :
    Nonempty (G ≃g join d (d-k)) ∨ Nonempty (Gᶜ ≃g join d (d-k)) ∨
      (d = 4 ∧ k = 1 ∧ (Nonempty (G ≃g join d 2) ∨ Nonempty (Gᶜ ≃g join d 2))) := by
  have x : Extremal d k (inc (stable G)) (inc (cliq G)) :=
    ⟨pair G, by rw [inc_card, inc_card]; exact passes_iff.1 test, by rw [inc_card, inc_card]; exact eq⟩
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · exact (word_iso d x.list_zero).imp id Or.inl
  · have le := test.1
    have no : ∀ s, 1 ≤ s → s ≤ d →
        ¬ Equivalent (inc (stable G)) (inc (cliq G)) (unitPoints s) (unitTests s) := by
      intro s hs hd h
      have sm := small_side pos le
      have t := (passes_iff.1 test).2.resolve_left (by omega)
      rcases trivial_of_unit hs hd h with rfl | rfl
      · rw [top_counts.1] at t; omega
      · rw [bot_counts.2] at t; omega
    rcases x.list (by omega) with h | ⟨-, h⟩ | ⟨rfl, rfl, h | h⟩
    · exact (word_iso _ h).imp id Or.inl
    · exact (no _ (by omega) (by omega) h).elim
    · exact Or.inr (Or.inr ⟨rfl, rfl, word_iso 2 h⟩)
    · exact (no 3 (by norm_num) (by norm_num) h).elim

/-! ## On any finite vertex set -/

theorem same_counts {W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Nonempty (G ≃g H) ∨ Nonempty (Gᶜ ≃g H)) :
    (stable G).ncard * (cliq G).ncard = (stable H).ncard * (cliq H).ncard := by
  rcases h with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · rw [(counts φ).1, (counts φ).2]
  · rw [← (counts φ).1, ← (counts φ).2, compl_counts.1, compl_counts.2, mul_comm]

variable [Fintype V] (G : SimpleGraph V)

theorem graph_bound (dim : Fintype.card V = d)
    (test : Passes d k (stable G).ncard (cliq G).ncard) :
    (stable G).ncard * (cliq G).ncard ≤ (2^(d-k)+k)*2^k*(d-k+1) := by
  have c := counts (G.overFinIso dim)
  rw [c.1, c.2] at test ⊢
  exact bound_fin _ test

theorem join_value (le : k ≤ d) : (stable (join d (d-k))).ncard * (cliq (join d (d-k))).ncard =
    (2^(d-k)+k)*2^k*(d-k+1) := by
  rw [(join_counts (Nat.sub_le d k)).1, (join_counts (Nat.sub_le d k)).2,
    show d-(d-k) = k by omega]
  ring

theorem graph_equality (dim : Fintype.card V = d)
    (test : Passes d k (stable G).ncard (cliq G).ncard) :
    (stable G).ncard * (cliq G).ncard = (2^(d-k)+k)*2^k*(d-k+1) ↔
      Nonempty (G ≃g join d (d-k)) ∨ Nonempty (Gᶜ ≃g join d (d-k)) ∨
      (d = 4 ∧ k = 1 ∧ (Nonempty (G ≃g join d 2) ∨ Nonempty (Gᶜ ≃g join d 2))) := by
  constructor
  · intro eq
    let φ := G.overFinIso dim
    have c := counts φ
    rw [c.1, c.2] at test eq
    have lift : ∀ {m}, Nonempty (G.overFin dim ≃g join d m) → Nonempty (G ≃g join d m) :=
      fun ⟨ψ⟩ => ⟨φ.trans ψ⟩
    have lift' : ∀ {m}, Nonempty ((G.overFin dim)ᶜ ≃g join d m) → Nonempty (Gᶜ ≃g join d m) :=
      fun ⟨ψ⟩ => ⟨(complIso φ).trans ψ⟩
    exact (classify_fin _ test eq).imp lift (Or.imp lift' (And.imp_right
      (And.imp_right (Or.imp lift lift'))))
  · rintro (h | h | ⟨rfl, rfl, h⟩)
    · rw [same_counts (Or.inl h), join_value test.1]
    · rw [same_counts (Or.inr h), join_value test.1]
    · rw [same_counts h, (join_counts (by norm_num)).1, (join_counts (by norm_num)).2]
      norm_num

theorem graph_attained (pos : 1 ≤ k) (le : k ≤ d) :
    (∃ G : SimpleGraph (Fin d), Passes d k (stable G).ncard (cliq G).ncard ∧
      (stable G).ncard * (cliq G).ncard = (2^(d-k)+k)*2^k*(d-k+1)) ↔
    (d-k+2)*2^k ≤ 2^(d-k+1) := by
  constructor
  · rintro ⟨G, test, eq⟩
    exact (attained pos le).1 ⟨_, _, pair G, by rw [inc_card, inc_card]; exact passes_iff.1 test,
      by rw [inc_card, inc_card]; exact eq⟩
  · intro h
    have x := word_extremal pos le h
    refine ⟨join d (d-k), ?_, join_value le⟩
    rw [passes_iff, ← inc_card, ← inc_card, stable_join, cliq_join]
    exact x.2.1

/-! ## The first two levels -/

omit [Fintype V] in
theorem iso_bot {W : Type} {G : SimpleGraph V} (φ : G ≃g (⊥ : SimpleGraph W)) : G = ⊥ := by
  ext v w
  rw [← φ.map_adj_iff]; simp

theorem trivial_iff (dim : Fintype.card V = d) :
    (Nonempty (G ≃g join d (d-0)) ∨ Nonempty (Gᶜ ≃g join d (d-0)) ∨
      (d = 4 ∧ 0 = 1 ∧ (Nonempty (G ≃g join d 2) ∨ Nonempty (Gᶜ ≃g join d 2)))) ↔
    G = ⊤ ∨ G = ⊥ := by
  rw [Nat.sub_zero, join_bot]
  constructor
  · rintro (⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | ⟨-, h, -⟩)
    · exact Or.inr (iso_bot φ)
    · exact Or.inl (by rw [← compl_eq_bot]; exact iso_bot φ)
    · exact absurd h (by norm_num)
  · have base : Nonempty ((⊥ : SimpleGraph V) ≃g (⊥ : SimpleGraph (Fin d))) :=
      ⟨⟨Fintype.equivFinOfCardEq dim, by simp⟩⟩
    rintro (rfl | rfl)
    · right; left; rw [compl_top]; exact base
    · exact Or.inl base

/-- A graph with a missing edge has another stable set besides the points. -/
theorem more_stable (G : SimpleGraph (Fin d)) (ne : G ≠ ⊤) : d+2 ≤ (stable G).ncard := by
  by_contra! few
  have sub : stable (⊤ : SimpleGraph (Fin d)) ⊆ stable G := fun S hS i hi j hj a b =>
    hS hi hj a b.ne
  have eq := eq_of_subset_of_ncard_le sub (by rw [top_counts.1]; omega) (toFinite _)
  apply ne
  ext i j
  refine ⟨fun a => a.ne, fun a => ?_⟩
  by_contra no
  have : ({i, j} : Set (Fin d)) ∈ stable G := by
    rw [← cliq_compl]
    exact SimpleGraph.isClique_pair.2 fun _ => (G.compl_adj i j).2 ⟨a, no⟩
  rw [← eq] at this
  exact this (Or.inl rfl) (Or.inr rfl) a a

theorem second_step (dim : Fintype.card V = d) (h1 : G ≠ ⊤) (h2 : G ≠ ⊥) :
    (stable G).ncard * (cliq G).ncard ≤ d*(2^d+2) := by
  let φ := G.overFinIso dim
  have a : G.overFin dim ≠ ⊤ := by
    intro e
    apply h1
    rw [← compl_eq_bot]
    have ψ := complIso φ
    rw [e, compl_top] at ψ
    exact iso_bot ψ
  have b : (G.overFin dim)ᶜ ≠ ⊤ := by
    intro e
    apply h2
    rw [compl_eq_top] at e
    have ψ := φ
    rw [e] at ψ
    exact iso_bot ψ
  have pos : 1 ≤ d := by
    by_contra no
    obtain rfl : d = 0 := by omega
    exact a (Subsingleton.elim _ _)
  have x := more_stable _ a
  have y := more_stable _ b
  rw [compl_counts.1] at y
  have c := counts φ
  have := graph_bound (k := 1) G dim ⟨pos, Or.inr (by rw [c.1, c.2]; omega)⟩
  refine this.trans_eq ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' pos
  rw [Nat.add_sub_cancel, pow_succ]; ring

theorem first_steps (dim : Fintype.card V = d) :
    (stable G).ncard * (cliq G).ncard ≤ (d+1)*2^d ∧
    ((stable G).ncard * (cliq G).ncard = (d+1)*2^d ↔ G = ⊤ ∨ G = ⊥) ∧
    (G ≠ ⊤ → G ≠ ⊥ → (stable G).ncard * (cliq G).ncard ≤ d*(2^d+2)) := by
  have e : (2^(d-0)+0)*2^0*(d-0+1) = (d+1)*2^d := by
    rw [Nat.sub_zero, add_zero, pow_zero, mul_one, mul_comm]
  have t : Passes d 0 (stable G).ncard (cliq G).ncard := ⟨Nat.zero_le _, Or.inl rfl⟩
  refine ⟨e ▸ graph_bound G dim t, ?_, second_step G dim⟩
  rw [← e, graph_equality G dim t, trivial_iff G dim]

/-! ## No graph has an isolated unit as origin -/

theorem not_unit (hs : 3 ≤ s) (le : s ≤ d) (G : SimpleGraph (Fin d)) :
    ¬ Equivalent (inc (stable G)) (inc (cliq G)) (unitPoints s) (unitTests s) := by
  intro h
  have t := trivial_of_unit (by omega) le h
  have c := h.card
  rw [inc_card, inc_card] at c
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  have u := unit_sizes (m+2) j
  rw [show m+2+1 = m+3 by omega] at u
  rw [u.1, u.2] at c
  have g1 : m + 1 ≤ 2^m := Nat.lt_two_pow_self
  have g2 : j + 1 ≤ 2^j := Nat.lt_two_pow_self
  have p1 : 2^(m+2) = 2^m*4 := by rw [pow_add]; norm_num
  have p2 : 2^(j+1) = 2^j*2 := pow_succ 2 j
  have p3 : 2^(m+3+j) = 2^m*8*2^j := by rw [pow_add, pow_add]; norm_num
  have big : 2^m*4 + (j+1) < 2^m*8*2^j := by nlinarith
  have big' : 2^m*4 ≠ m+3 := by omega
  rcases t with rfl | rfl
  · rw [top_counts.1, top_counts.2, p1, p2, p3] at c; omega
  · rw [bot_counts.1, bot_counts.2, p1, p2, p3] at c; omega

end SignProjection.Graphs
