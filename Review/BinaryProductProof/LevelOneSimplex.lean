module

public import Review.BinaryProductProof.LevelOneSign
public import Review.BinaryProductProof.LevelOneCube

@[expose] public section

/-! # Two parallel simplex facets

Suppose that both facets of a parallel pair have `d` vertices and that there are many
facet directions. Differences of vertices on the second facet are then differences of
vertices on the first. So the second simplex is a reflection of the first one, or a
translate. A translate leaves at most `d + 1` directions. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical
open Slab (Side side_total)

variable {d : ℕ} {K : Set (Space d)} {o : Space d}

theorem turn_one {x y : ℝ} (hx : IsSign x) (hy : IsSign y) (h : x = 1 ↔ y = 1) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | rfl | norm_num at h

theorem turn_sign {x : ℝ} (hx : IsSign x) (b : Bool) : IsSign (turn b x) := by
  rcases hx with rfl | rfl <;> cases b <;> simp [turn, IsSign]

/-- The data of two parallel facets with `d` vertices each, seen from the first one. -/
structure Simplices (K : Set (Space d)) (o : Space d) (y : Direction K o) where
  a : Fin d → Vertex K
  b : Fin d → Vertex K
  up : ∀ i, table K o (a i) y = 1
  down : ∀ i, table K o (b i) y = -1
  inj : Function.Injective b
  allUp : ∀ x, table K o x y = 1 → ∃ i, a i = x
  allDown : ∀ x, table K o x y = -1 → ∃ i, b i = x
  basis : Basis (Fin d) ℝ (Space d)
  coe : ∀ i, basis i = (a i).val - o

theorem simplices_exist [Fintype (Vertex K)] (h : TwoLevel K) (y : Direction K o)
    (cA : Fintype.card (Side (table K o) y false) = d)
    (cB : Fintype.card (Side (table K o) y true) = d) : Nonempty (Simplices K o y) := by
  let ea := (Fintype.equivFinOfCardEq cA).symm
  let eb := (Fintype.equivFinOfCardEq cB).symm
  have up : ∀ i, table K o (ea i).val y = 1 := fun i => by simpa [turn] using (ea i).property
  have down : ∀ i, table K o (eb i).val y = -1 := fun i => by simpa [turn] using (eb i).property
  have allUp : ∀ x, table K o x y = 1 → ∃ i, (ea i).val = x := fun x hx => by
    obtain ⟨i, e⟩ := ea.surjective ⟨x, by simpa [turn] using hx⟩
    exact ⟨i, congrArg Subtype.val e⟩
  have allDown : ∀ x, table K o x y = -1 → ∃ i, (eb i).val = x := fun x hx => by
    obtain ⟨i, e⟩ := eb.surjective ⟨x, by simpa [turn] using hx⟩
    exact ⟨i, congrArg Subtype.val e⟩
  have sp : Submodule.span ℝ (range fun i => (ea i).val.val - o) = ⊤ := by
    rw [← h.1.tight_span y.property.1]
    congr 1; ext w; constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (ea i).val.property, table_one.1 (up i), rfl⟩
    · rintro ⟨x, hx, one, rfl⟩
      obtain ⟨i, e⟩ := allUp ⟨x, hx⟩ (table_one.2 one)
      exact ⟨i, by change (ea i).val.val - o = _; rw [e]⟩
  refine ⟨⟨fun i => (ea i).val, fun i => (eb i).val, up, down,
    fun i j e => eb.injective (Subtype.ext e), allUp, allDown,
    basisOfTopLeSpanOfCardEqFinrank _ sp.ge (by simp), fun i => ?_⟩⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

namespace Simplices
variable {y : Direction K o}

/-- Two directions that agree up to sign on the first facet are equal. -/
theorem separate [Fintype (Vertex K)] [Fintype (Direction K o)] (D : Simplices K o y)
    (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K) (hy : y ∈ pairs K o)
    (p q : Bool × Direction K o)
    (e : ∀ i, turn p.1 (table K o (D.a i) p.2) = turn q.1 (table K o (D.a i) q.2)) : p = q := by
  refine ((h.table dp ho).projected hy false).unique p q fun x => ?_
  obtain ⟨i, e'⟩ := D.allUp x.val (by simpa [turn] using x.property)
  have := e i
  rw [e'] at this
  exact this

/-- The coefficients of a difference of two vertices on the second facet. -/
def coef (D : Simplices K o y) (j j' : Fin d) (i : Fin d) : ℝ :=
  D.basis.repr ((D.b j).val - (D.b j').val) i

theorem sum_coef (D : Simplices K o y) (j j' : Fin d) :
    ∑ i, D.coef j j' i • ((D.a i).val - o) = (D.b j).val - (D.b j').val := by
  simp only [← D.coe]
  exact D.basis.sum_repr _

theorem coef_zero (D : Simplices K o y) (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K)
    (j j' : Fin d) : ∑ i, D.coef j j' i = 0 := by
  have e := congrArg (fun w => y.val ⬝ᵥ w) (D.sum_coef j j')
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, table_one.1 (D.up _), mul_one] at e
  rw [e]
  obtain ⟨c, -, two, -⟩ := h.level dp ho y.property.1
  have v : ∀ j, y.val ⬝ᵥ ((D.b j).val - o) = c := fun j =>
    (two _ (D.b j).property).resolve_left (table_neg.1 (D.down j))
  rw [show (D.b j).val - (D.b j').val = ((D.b j).val - o) - ((D.b j').val - o) by abel,
    dotProduct_sub, v, v, sub_self]

/-- Every direction gives a sign word on the first simplex. -/
def word (D : Simplices K o y) (p : Bool × Direction K o) (i : Fin d) : Bool :=
  decide (turn p.1 (table K o (D.a i) p.2) = 1)

theorem word_allowed (D : Simplices K o y) (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K)
    (j j' : Fin d) (p : Bool × Direction K o) :
    LevelOne.allowed (∑ i, LevelOne.contribution (D.coef j j') (D.word p) i) := by
  obtain ⟨σ, f⟩ := p
  obtain ⟨α, β, col⟩ := h.column dp ho f
  have term : ∀ i, LevelOne.contribution (D.coef j j') (D.word (σ, f)) i =
      turn σ (D.coef j j' i * table K o (D.a i) f) := by
    intro i
    rcases table_sign (D.a i) f with e | e <;> cases σ <;>
      norm_num [LevelOne.contribution, word, turn, e]
  have lin : ∀ g : Fin d → ℝ, ∑ i, turn σ (g i) = turn σ (∑ i, g i) := by
    intro g; cases σ <;> simp [turn]
  have total : ∑ i, D.coef j j' i * table K o (D.a i) f =
      table K o (D.b j) f - table K o (D.b j') f := by
    have e := congrArg (fun w => β ⬝ᵥ w) (D.sum_coef j j')
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at e
    have z := D.coef_zero h dp ho j j'
    calc ∑ i, D.coef j j' i * table K o (D.a i) f
        = α * ∑ i, D.coef j j' i + ∑ i, D.coef j j' i * (β ⬝ᵥ ((D.a i).val - o)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [col]; ring
      _ = _ := by
          rw [z, e, col, col, show (D.b j).val - (D.b j').val =
            ((D.b j).val - o) - ((D.b j').val - o) by abel, dotProduct_sub]
          ring
  simp_rw [term]
  rw [lin, total]
  rcases table_sign (D.b j) f with e | e <;> rcases table_sign (D.b j') f with e' | e' <;>
    cases σ <;> rw [e, e'] <;> norm_num [turn, LevelOne.allowed]

/-- A translate of the first simplex leaves few directions. -/
theorem few_of_translate [Fintype (Vertex K)] [Fintype (Direction K o)] (D : Simplices K o y)
    (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K) (hy : y ∈ pairs K o)
    (π : Fin d → Fin d) (onto : Function.Surjective π) (τ : Space d)
    (shift : ∀ j, (D.b j).val = (D.a (π j)).val + τ) : Fintype.card (Direction K o) ≤ d + 1 := by
  -- a direction with both signs on the first simplex has only one negative value there
  have one : ∀ (f : Direction K o) (i₁ i₂ i₃ : Fin d), table K o (D.a i₁) f = -1 →
      table K o (D.a i₂) f = -1 → table K o (D.a i₃) f = 1 → i₁ = i₂ := by
    intro f i₁ i₂ i₃ e₁ e₂ e₃
    by_contra ne
    obtain ⟨α, β, col⟩ := h.column dp ho f
    have moved : ∀ j, table K o (D.b j) f = table K o (D.a (π j)) f + β ⬝ᵥ τ := by
      intro j
      rw [col, col, shift, show (D.a (π j)).val + τ - o = ((D.a (π j)).val - o) + τ by abel,
        dotProduct_add]; ring
    have flat : β ⬝ᵥ τ = 0 := by
      obtain ⟨j₁, r₁⟩ := onto i₁
      obtain ⟨j₃, r₃⟩ := onto i₃
      have m₁ := moved j₁
      have m₃ := moved j₃
      rw [r₁, e₁] at m₁
      rw [r₃, e₃] at m₃
      rcases table_sign (D.b j₁) f with a | a <;> rcases table_sign (D.b j₃) f with b | b <;>
        rw [a] at m₁ <;> rw [b] at m₃ <;> linarith
    have vanish : ∀ φ : Space d →ₗ[ℝ] ℝ, (∀ i, i ≠ i₁ → i ≠ i₂ → φ (D.basis i) = 0) → φ τ = 0 →
        φ = 0 := by
      intro φ zero hτ
      have off : ∀ i, table K o (D.a i) f = 1 → φ ((D.a i).val - o) = 0 := by
        intro i e
        rw [← D.coe]
        refine zero i ?_ ?_ <;> rintro rfl
        · rw [e₁] at e; norm_num at e
        · rw [e₂] at e; norm_num at e
      refine LinearMap.ext_on (h.1.tight_span f.property.1) ?_
      rintro _ ⟨x, hx, t, rfl⟩
      have t : table K o ⟨x, hx⟩ f = 1 := table_one.2 t
      rcases table_sign (⟨x, hx⟩ : Vertex K) y with s | s
      · obtain ⟨i, e⟩ := D.allUp _ s
        have ex : (D.a i).val = x := congrArg Subtype.val e
        rw [← ex, LinearMap.zero_apply]
        exact off i (by rw [e, t])
      · obtain ⟨j, e⟩ := D.allDown _ s
        have ex : (D.b j).val = x := congrArg Subtype.val e
        rw [← ex, LinearMap.zero_apply, shift,
          show (D.a (π j)).val + τ - o = ((D.a (π j)).val - o) + τ by abel, map_add, hτ, add_zero]
        refine off _ ?_
        have := moved j
        rw [flat, add_zero, e, t] at this
        exact this.symm
    have at₁ : D.basis.coord i₁ (D.basis i₁) = 1 := by simp
    have at₂ : D.basis.coord i₂ (D.basis i₂) = 1 := by simp
    have at₁₂ : D.basis.coord i₁ (D.basis i₂) = 0 := by simp [Ne.symm ne]
    have at₂₁ : D.basis.coord i₂ (D.basis i₁) = 0 := by simp [ne]
    have away₁ : ∀ i, i ≠ i₁ → D.basis.coord i₁ (D.basis i) = 0 := fun i n => by
      simp [n]
    have away₂ : ∀ i, i ≠ i₂ → D.basis.coord i₂ (D.basis i) = 0 := fun i n => by
      simp [n]
    have mixed := vanish (D.basis.coord i₂ τ • D.basis.coord i₁ - D.basis.coord i₁ τ • D.basis.coord i₂)
      (fun i n₁ n₂ => by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, away₁ i n₁, away₂ i n₂]
        simp)
      (by rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul]; ring)
    have τ₁ : D.basis.coord i₁ τ = 0 := by
      have := congrArg (fun φ : Space d →ₗ[ℝ] ℝ => φ (D.basis i₂)) mixed
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, at₁₂, at₂, smul_eq_mul,
        LinearMap.zero_apply] at this
      linarith
    have last := vanish (D.basis.coord i₁) (fun i n _ => away₁ i n) τ₁
    rw [last] at at₁
    norm_num at at₁
  let Φ : Direction K o → Option (Fin d) := fun f =>
    if c : ∃ i i', table K o (D.a i) f = -1 ∧ table K o (D.a i') f = 1 then some c.choose else none
  have inj : Function.Injective Φ := by
    intro f g e
    by_cases cf : ∃ i i', table K o (D.a i) f = -1 ∧ table K o (D.a i') f = 1 <;>
      by_cases cg : ∃ i i', table K o (D.a i) g = -1 ∧ table K o (D.a i') g = 1 <;>
      simp only [Φ, cf, cg, dite_true, dite_false, Option.some.injEq, reduceCtorEq] at e
    · obtain ⟨f', nf, pf⟩ := cf.choose_spec
      obtain ⟨g', ng, pg⟩ := cg.choose_spec
      rw [← e] at ng
      have := D.separate h dp ho hy (false, f) (false, g) fun i => by
        change table K o (D.a i) f = table K o (D.a i) g
        refine turn_one (table_sign _ _) (table_sign _ _) ⟨fun a => ?_, fun a => ?_⟩
        · by_contra b
          have b := (table_sign (D.a i) g).resolve_left b
          rw [one g i _ g' b ng pg, nf] at a
          norm_num at a
        · by_contra b
          have b := (table_sign (D.a i) f).resolve_left b
          rw [one f i _ f' b nf pf, ng] at a
          norm_num at a
      exact congrArg Prod.snd this
    · have const : ∀ f : Direction K o,
          (¬ ∃ i i', table K o (D.a i) f = -1 ∧ table K o (D.a i') f = 1) →
          ∃ σ, ∀ i, turn σ (table K o (D.a i) f) = 1 := by
        intro f no
        by_cases p : ∃ i, table K o (D.a i) f = 1
        · obtain ⟨i', p⟩ := p
          refine ⟨false, fun i => ?_⟩
          exact (table_sign (D.a i) f).resolve_right fun n => no ⟨i, i', n, p⟩
        · refine ⟨true, fun i => ?_⟩
          change -table K o (D.a i) f = 1
          rw [(table_sign (D.a i) f).resolve_left fun q => p ⟨i, q⟩, neg_neg]
      obtain ⟨σ, hσ⟩ := const f cf
      obtain ⟨ρ, hρ⟩ := const g cg
      exact congrArg Prod.snd (D.separate h dp ho hy (σ, f) (ρ, g) fun i => (hσ i).trans (hρ i).symm)
  have := Fintype.card_le_of_injective Φ inj
  simpa using this

theorem coef_sub (D : Simplices K o y) (j k l : Fin d) :
    D.coef j l - D.coef k l = D.coef j k := by
  have e : (D.b j).val - (D.b k).val =
      ((D.b j).val - (D.b l).val) - ((D.b k).val - (D.b l).val) := by abel
  have m := map_sub D.basis.repr ((D.b j).val - (D.b l).val) ((D.b k).val - (D.b l).val)
  funext i
  change D.basis.repr _ i - D.basis.repr _ i = D.basis.repr _ i
  rw [e, m]; rfl

theorem coef_eq_zero (D : Simplices K o y) {j k : Fin d} (e : D.coef j k = 0) : j = k := by
  have := D.sum_coef j k
  simp only [e, Pi.zero_apply, zero_smul, Finset.sum_const_zero] at this
  exact D.inj (Subtype.ext (sub_eq_zero.1 this.symm))

theorem coef_edge (D : Simplices K o y) {j k p q : Fin d} (ne : p ≠ q) (plus : D.coef j k p = 1)
    (minus : D.coef j k q = -1) (rest : ∀ i, i ≠ p → i ≠ q → D.coef j k i = 0) :
    (D.b j).val - (D.b k).val = (D.a p).val - (D.a q).val := by
  rw [← D.sum_coef]
  have eq : D.coef j k = Pi.single p 1 - Pi.single q 1 := by
    funext i
    by_cases e₁ : i = p
    · subst e₁; simpa [ne] using plus
    · by_cases e₂ : i = q
      · subst e₂; simpa [e₁] using minus
      · simpa [e₁, e₂] using rest i e₁ e₂
  rw [eq]
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  abel

def words [Fintype (Direction K o)] (D : Simplices K o y) : Finset (Fin d → Bool) :=
  Finset.univ.image D.word

theorem words_card [Fintype (Vertex K)] [Fintype (Direction K o)] (D : Simplices K o y)
    (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K) (hy : y ∈ pairs K o) :
    D.words.card = 2 * Fintype.card (Direction K o) := by
  have inj : Function.Injective D.word := by
    intro p q e
    refine D.separate h dp ho hy p q fun i => ?_
    refine turn_one (turn_sign (table_sign _ _) _) (turn_sign (table_sign _ _) _) ?_
    exact decide_eq_decide.1 (congrFun e i)
  rw [words, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool]

theorem words_allowed [Fintype (Direction K o)] (D : Simplices K o y) (h : TwoLevel K)
    (dp : 1 ≤ d) (ho : o ∈ interior K) (j j' : Fin d) (x : Fin d → Bool) (hx : x ∈ D.words) :
    LevelOne.allowed (∑ i, LevelOne.contribution (D.coef j j') x i) := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
  exact D.word_allowed h dp ho j j' p

/-- Differences on the second simplex are differences on the first one. -/
theorem edges [Fintype (Vertex K)] [Fintype (Direction K o)] (D : Simplices K o y)
    (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K) (hy : y ∈ pairs K o)
    (dense : 7 * 2 ^ (d - 1) < 8 * Fintype.card (Direction K o)) (j₀ : Fin d) :
    ∃ f g : {j : Fin d // j ≠ j₀} → Fin d,
      ((∀ j k, f j = f k) ∨ (∀ j k, g j = g k)) ∧ (∀ j, f j ≠ g j) ∧
      ∀ j, (D.b j.val).val - (D.b j₀).val = (D.a (f j)).val - (D.a (g j)).val := by
  have density : ∀ inst : Fintype (Fin d → Bool), 7 * @Fintype.card _ inst < 8 * D.words.card := by
    intro inst
    have c : @Fintype.card _ inst = 2 ^ d := by
      rw [← Nat.card_eq_fintype_card, Nat.card_fun]; simp
    rw [D.words_card h dp ho hy, c]
    have : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  let c : {j : Fin d // j ≠ j₀} → Fin d → ℝ := fun j => D.coef j.val j₀
  have cs : ∀ j k, c j - c k = D.coef j.val k.val := fun j k => D.coef_sub j.val k.val j₀
  have nz : ∀ j, c j ≠ 0 := fun j e => j.property (D.coef_eq_zero e)
  have inj : Function.Injective c := fun j k e =>
    Subtype.ext (D.coef_eq_zero (by rw [← cs, e, sub_self]))
  have diff : ∀ j k, ∀ x ∈ D.words,
      LevelOne.allowed (∑ i, LevelOne.contribution (c j - c k) x i) := by
    intro j k
    rw [cs]
    exact D.words_allowed h dp ho j.val k.val
  obtain ⟨f, g, common, edge⟩ := LevelOne.simplex D.words (density _) c nz inj
    (fun j => D.coef_zero h dp ho j.val j₀) (fun j => D.words_allowed h dp ho j.val j₀) diff
  refine ⟨f, g, common, fun j => (edge j).1, fun j => ?_⟩
  obtain ⟨ne, plus, minus, rest⟩ := edge j
  exact D.coef_edge ne plus minus rest

/-- The second simplex is a reflection or a translate of the first one. -/
theorem reflect_or_translate [Fintype (Vertex K)] [Fintype (Direction K o)] (D : Simplices K o y)
    (h : TwoLevel K) (big : 2 ≤ d) (ho : o ∈ interior K) (hy : y ∈ pairs K o)
    (dense : 7 * 2 ^ (d - 1) < 8 * Fintype.card (Direction K o)) :
    ∃ π : Fin d → Fin d, Function.Surjective π ∧
      ((∃ t, ∀ j, (D.b j).val = t - (D.a (π j)).val) ∨
       ∃ t, ∀ j, (D.b j).val = (D.a (π j)).val + t) := by
  let j₀ : Fin d := ⟨0, by omega⟩
  let j₁ : Fin d := ⟨1, by omega⟩
  have n₁ : j₁ ≠ j₀ := by simp [j₀, j₁, Fin.ext_iff]
  obtain ⟨f, g, common, ne, move⟩ := D.edges h (by omega) ho hy dense j₀
  -- the assignment of vertices, completed at the base vertex
  have complete : ∀ (u : {j : Fin d // j ≠ j₀} → Fin d) (p : Fin d), Function.Injective u →
      (∀ j, u j ≠ p) → ∃ π : Fin d → Fin d, Function.Surjective π ∧ π j₀ = p ∧
        ∀ j, π j.val = u j := by
    intro u p iu ne
    refine ⟨fun j => if e : j = j₀ then p else u ⟨j, e⟩, ?_, by simp, fun j => by simp [j.property]⟩
    refine Finite.injective_iff_surjective.1 fun j k e => ?_
    by_cases ej : j = j₀ <;> by_cases ek : k = j₀ <;> simp only [ej, ek, dite_true, dite_false] at e
    · rw [ej, ek]
    · exact (ne _ e.symm).elim
    · exact (ne _ e).elim
    · exact congrArg Subtype.val (iu e)
  have recover : ∀ j k : {j : Fin d // j ≠ j₀}, (D.b j.val).val - (D.b j₀).val =
      (D.b k.val).val - (D.b j₀).val → j = k := fun j k e =>
    Subtype.ext (D.inj (Subtype.ext (sub_left_injective e)))
  rcases common with cf | cg
  · have fp : ∀ j, f j = f ⟨j₁, n₁⟩ := fun j => cf _ _
    generalize f ⟨j₁, n₁⟩ = p at fp
    obtain ⟨π, onto, base, other⟩ := complete g p
      (fun j k e => recover j k (by rw [move, move, fp, fp, e]))
      (fun j e => ne j (by rw [fp, e]))
    refine ⟨π, onto, Or.inl ⟨(D.b j₀).val + (D.a p).val, fun j => ?_⟩⟩
    by_cases e : j = j₀
    · rw [e, base]; abel
    · have := move ⟨j, e⟩
      rw [fp] at this
      rw [other ⟨j, e⟩, ← sub_eq_zero]
      rw [← sub_eq_zero] at this
      rw [← this]; abel
  · have gp : ∀ j, g j = g ⟨j₁, n₁⟩ := fun j => cg _ _
    generalize g ⟨j₁, n₁⟩ = p at gp
    obtain ⟨π, onto, base, other⟩ := complete f p
      (fun j k e => recover j k (by rw [move, move, gp, gp, e]))
      (fun j e => ne j (by rw [gp, e]))
    refine ⟨π, onto, Or.inr ⟨(D.b j₀).val - (D.a p).val, fun j => ?_⟩⟩
    by_cases e : j = j₀
    · rw [e, base]; abel
    · have := move ⟨j, e⟩
      rw [gp] at this
      rw [other ⟨j, e⟩, ← sub_eq_zero]
      rw [← sub_eq_zero] at this
      rw [← this]; abel

end Simplices

theorem TwoLevel.cross_of_simplices [Fintype (Vertex K)] [Fintype (Direction K o)]
    (h : TwoLevel K) (big : 4 ≤ d) (ho : o ∈ interior K) (y : Direction K o) (hy : y ∈ pairs K o)
    (cA : Fintype.card (Side (Polytope.table K o) y false) = d)
    (cB : Fintype.card (Side (Polytope.table K o) y true) = d)
    (dense : 7 * 2 ^ (d - 1) < 8 * Fintype.card (Direction K o)) : AffineEquivalent K cross := by
  have dp : 1 ≤ d := by omega
  obtain ⟨D⟩ := simplices_exist h y cA cB
  obtain ⟨π, onto, ⟨t, rel⟩ | ⟨t, rel⟩⟩ := D.reflect_or_translate h (by omega) ho hy dense
  · refine h.cross_of_centre dp (fun i => (D.a i).val) t ?_
    ext x; constructor
    · intro hx
      rcases table_sign (⟨x, hx⟩ : Vertex K) y with s | s
      · obtain ⟨i, e⟩ := D.allUp _ s
        exact Or.inl ⟨i, congrArg Subtype.val e⟩
      · obtain ⟨j, e⟩ := D.allDown _ s
        exact Or.inr ⟨π j, (rel j).symm.trans (congrArg Subtype.val e)⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact (D.a i).property
      · obtain ⟨j, rfl⟩ := onto i
        change _ - _ ∈ _
        rw [← rel]; exact (D.b j).property
  · have few := D.few_of_translate h dp ho hy π onto t rel
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 4 := ⟨d - 4, by omega⟩
    have grow : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    rw [show n + 4 - 1 = n + 3 by omega, pow_add] at dense
    omega

end SignProjection.Polytope
