module

public import Review.CubeSectionSearchProof.Decide

@[expose] public section
/-! # Deciding membership in the set of independence densities -/

noncomputable section
namespace CubeSearch
open Finset
open scoped Classical

/-- The set `x` is independent for the relation `g`. -/
def Ind (n g x : ℕ) : Prop := ∀ i < n, ∀ j < n, bit g (i*n+j) = 1 → bit x i = 1 → bit x j = 1 → i = j

def icnt (n g : ℕ) : ℕ := ∑ x ∈ range (2^n), if Ind n g x then 1 else 0

lemma pind {α : Type} [Primcodable α] {n g x : α → ℕ} (hn : Primrec n) (hg : Primrec g) (hx : Primrec x) :
    PrimrecPred fun a => Ind (n a) (g a) (x a) := by
  have h : PrimrecPred fun a : ℕ × ℕ × ℕ => Ind a.1 a.2.1 a.2.2 := by unfold Ind; prim
  have h2 := h.comp (hn.pair (hg.pair hx))
  exact h2
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible refine pind ?_ ?_ ?_)

lemma picnt {α : Type} [Primcodable α] {n g : α → ℕ} (hn : Primrec n) (hg : Primrec g) :
    Primrec fun a => icnt (n a) (g a) := by
  have h : Primrec fun a : ℕ × ℕ => icnt a.1 a.2 := by unfold icnt; prim
  have h2 := h.comp (hn.pair hg)
  exact h2
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible refine picnt ?_ ?_)

lemma icnt_eq {n g : ℕ} (F : Finset (Finset (Fin n))) (h : ∀ x < 2^n, (Ind n g x ↔ pt n x ∈ F)) :
    icnt n g = #F := by
  obtain ⟨c, _, hc⟩ := exists_bits (2^n) (Ind n g)
  rw [← cnt_eq F fun x hx => (hc x hx).trans (h x hx)]
  refine sum_congr rfl fun x hx => ?_
  have := hc x (mem_range.mp hx)
  rcases bit_le c x with h | h
  · rw [h, ite_eq_right]; rw [← this, h]; norm_num
  · rw [h, ite_eq_left]; rwa [← this]

/-- The numbers of independent sets. -/
lemma graph_iff {n q : ℕ} : (∃ G : SimpleGraph (Fin n), q = #(CubeStrict.indep G)) ↔
    ∃ g < 2^(n*n), icnt n g = q := by
  have hin : ∀ i j : Fin n, (i:ℕ)*n+j < n*n := fun i j => by
    have h1 := i.2; have h2 := j.2
    calc (i:ℕ)*n+j < i*n + n := by omega
      _ = (i+1)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ h1
  constructor
  · rintro ⟨G, rfl⟩
    obtain ⟨g, hg, hg'⟩ := exists_bits (n*n) fun t => ∃ i j : Fin n, t = i*n+j ∧ G.Adj i j
    refine ⟨g, hg, icnt_eq _ fun x _ => ?_⟩
    rw [CubeStrict.mem_indep]
    have hadj : ∀ i j : Fin n, bit g (i*n+j) = 1 ↔ G.Adj i j := by
      intro i j
      rw [hg' _ (hin i j)]
      constructor
      · rintro ⟨i', j', h, hG⟩
        have hj : (j:ℕ) = j' := by
          have := congrArg (· % n) h
          simpa [Nat.add_mod, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] using this
        have hi : (i:ℕ) = i' := by
          have h3 : (i:ℕ)*n = i'*n := by omega
          exact Nat.eq_of_mul_eq_mul_right (by have := j.2; omega) h3
        rwa [Fin.ext hi, Fin.ext hj]
      · exact fun h => ⟨i, j, rfl, h⟩
    constructor
    · intro h i hi j hj hne hG
      exact hne (Fin.ext (h i i.2 j j.2 ((hadj i j).mpr hG) (mem_pt.mp hi) (mem_pt.mp hj)))
    · intro h i hi j hj h1 h2 h3
      by_contra hne
      exact h (mem_coe.mpr (mem_pt.mpr h2 : (⟨i, hi⟩ : Fin n) ∈ pt n x)) (mem_coe.mpr (mem_pt.mpr h3 : (⟨j, hj⟩ : Fin n) ∈ pt n x))
        (fun h => hne (congrArg Fin.val h)) ((hadj ⟨i, hi⟩ ⟨j, hj⟩).mp h1)
  · rintro ⟨g, hg, rfl⟩
    refine ⟨SimpleGraph.fromRel fun i j : Fin n => bit g (i*n+j) = 1, icnt_eq _ fun x _ => ?_⟩
    rw [CubeStrict.mem_indep]
    constructor
    · intro h i hi j hj hne hG
      rw [SimpleGraph.fromRel_adj] at hG
      rcases hG.2 with hG | hG
      · exact hne (Fin.ext (h i i.2 j j.2 hG (mem_pt.mp hi) (mem_pt.mp hj)))
      · exact hne (Fin.ext (h j j.2 i i.2 hG (mem_pt.mp hj) (mem_pt.mp hi)).symm)
    · intro h i hi j hj h1 h2 h3
      by_contra hne
      have hne' : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => hne (congrArg Fin.val h)
      exact h (mem_coe.mpr (mem_pt.mpr h2 : (⟨i, hi⟩ : Fin n) ∈ pt n x)) (mem_coe.mpr (mem_pt.mpr h3 : (⟨j, hj⟩ : Fin n) ∈ pt n x))
        hne' ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne', Or.inl h1⟩)

lemma indep_pos {n : ℕ} (G : SimpleGraph (Fin n)) : 0 < #(CubeStrict.indep G) :=
  card_pos.mpr ⟨∅, CubeStrict.mem_indep.mpr (by simp)⟩

lemma graph_dim {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (a:ℝ)/b ∈ graphD ↔
    ∃ g < 2^(big b * big b), icnt (big b) g * b = a * 2^big b := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  constructor
  · rintro ⟨k, q, ⟨G, rfl⟩, h⟩
    rw [CubeStrict.indep_ncard] at h
    obtain ⟨G', h'⟩ := CubeStrict.graphs_at (by positivity) (big_controls ha hb) (big_cut ha hb) G
      (by rw [h]; field_simp) (N := big b) le_rfl
    obtain ⟨g, hg, hg'⟩ := graph_iff.mp ⟨G', rfl⟩
    refine ⟨g, hg, ?_⟩
    rw [hg']
    rw [div_mul_eq_mul_div, eq_div_iff hbR.ne'] at h'
    exact_mod_cast h'
  · rintro ⟨g, hg, h⟩
    obtain ⟨G, hG⟩ := graph_iff.mpr ⟨g, hg, rfl⟩
    refine ⟨big b, _, ⟨G, rfl⟩, ?_⟩
    rw [CubeStrict.indep_ncard, ← hG, div_eq_div_iff hbR.ne' (by positivity)]
    exact_mod_cast h.symm

/-- Membership in the set of independence densities is decidable. -/
theorem graphs_computable : ComputablePred fun p : ℕ × ℕ => (p.1:ℝ)/p.2 ∈ graphD := by
  have h : PrimrecPred fun p : ℕ × ℕ => ¬ p.1 = 0 ∧ ¬ p.2 = 0 ∧
      ∃ g < 2^(big p.2 * big p.2), icnt (big p.2) g * p.2 = p.1 * 2^big p.2 := by prim
  refine h.computablePred.of_eq fun ⟨a, b⟩ => ?_
  dsimp only
  by_cases h0 : a = 0 ∨ b = 0
  · have h1 : (a:ℝ)/b = 0 := by rcases h0 with h | h <;> simp [h]
    rw [h1]
    refine ⟨fun h => by tauto, ?_⟩
    rintro ⟨k, q, ⟨G, rfl⟩, h⟩
    rw [CubeStrict.indep_ncard] at h
    have h2 : (0:ℝ) < #(CubeStrict.indep G) := by exact_mod_cast indep_pos G
    have h3 : (0:ℝ) < (#(CubeStrict.indep G) : ℝ) / 2^k := by positivity
    linarith
  · rw [not_or] at h0
    rw [graph_dim (Nat.pos_of_ne_zero h0.1) (Nat.pos_of_ne_zero h0.2)]
    exact ⟨fun h => h.2.2, fun h => ⟨h0.1, h0.2, h⟩⟩

end CubeSearch
