module

public import Mathlib.Computability.RE
public import Mathlib.Tactic

@[expose] public section
/-! # Primitive recursive functions and predicates in applied form

The closure lemmas of Mathlib, restated so that `prim` can apply them to a function given by a term. -/

namespace CubeSearch
open Finset

variable {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]

section
variable {f g : α → ℕ} {p q : α → Prop}

lemma pid : Primrec fun a : α => a := Primrec.id
lemma pfst {f : α → β × σ} (h : Primrec f) : Primrec fun a => (f a).1 := Primrec.fst.comp h
lemma psnd {f : α → β × σ} (h : Primrec f) : Primrec fun a => (f a).2 := Primrec.snd.comp h
lemma ppair {f : α → β} {g : α → σ} (h : Primrec f) (h' : Primrec g) : Primrec fun a => (f a, g a) :=
  h.pair h'
lemma padd (h : Primrec f) (h' : Primrec g) : Primrec fun a => f a + g a := Primrec.nat_add.comp h h'
lemma psub (h : Primrec f) (h' : Primrec g) : Primrec fun a => f a - g a := Primrec.nat_sub.comp h h'
lemma pmul (h : Primrec f) (h' : Primrec g) : Primrec fun a => f a * g a := Primrec.nat_mul.comp h h'
lemma pdiv (h : Primrec f) (h' : Primrec g) : Primrec fun a => f a / g a := Primrec.nat_div.comp h h'
lemma pmod (h : Primrec f) (h' : Primrec g) : Primrec fun a => f a % g a := Primrec.nat_mod.comp h h'
lemma pmax (h : Primrec f) (h' : Primrec g) : Primrec fun a => max (f a) (g a) := Primrec.nat_max.comp h h'
lemma ppow (h : Primrec f) (h' : Primrec g) : Primrec fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp h h'

lemma pnot (h : PrimrecPred p) : PrimrecPred fun a => ¬ p a := h.not
lemma pand (h : PrimrecPred p) (h' : PrimrecPred q) : PrimrecPred fun a => p a ∧ q a := h.and h'
lemma por (h : PrimrecPred p) (h' : PrimrecPred q) : PrimrecPred fun a => p a ∨ q a := h.or h'
lemma pimp (h : PrimrecPred p) (h' : PrimrecPred q) : PrimrecPred fun a => (p a → q a) :=
  (h.not.or h').of_eq fun a => by tauto
lemma piff (h : PrimrecPred p) (h' : PrimrecPred q) : PrimrecPred fun a => (p a ↔ q a) :=
  ((pimp h h').and (pimp h' h)).of_eq fun a => by tauto
lemma peq {f g : α → β} (h : Primrec f) (h' : Primrec g) : PrimrecPred fun a => f a = g a :=
  Primrec.eq.comp h h'
lemma ple (h : Primrec f) (h' : Primrec g) : PrimrecPred fun a => f a ≤ g a := Primrec.nat_le.comp h h'
lemma plt (h : Primrec f) (h' : Primrec g) : PrimrecPred fun a => f a < g a := Primrec.nat_lt.comp h h'

lemma pite {f g : α → β} [DecidablePred p] (h : PrimrecPred p) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if p a then f a else g a := Primrec.ite h hf hg

lemma pball {n : α → ℕ} {r : α → ℕ → Prop} (hn : Primrec n) (h : PrimrecPred fun q : α × ℕ => r q.1 q.2) :
    PrimrecPred fun a => ∀ x < n a, r a x := by
  have h1 : PrimrecRel fun (x : ℕ) (a : α) => r a x := h.comp (Primrec.snd.pair Primrec.fst)
  exact ((PrimrecRel.forall_mem_list h1).comp (Primrec.list_range.comp hn) Primrec.id).of_eq fun a => by simp

lemma pbex {n : α → ℕ} {r : α → ℕ → Prop} (hn : Primrec n) (h : PrimrecPred fun q : α × ℕ => r q.1 q.2) :
    PrimrecPred fun a => ∃ x < n a, r a x := by
  have h1 : PrimrecRel fun (x : ℕ) (a : α) => r a x := h.comp (Primrec.snd.pair Primrec.fst)
  exact ((PrimrecRel.exists_mem_list h1).comp (Primrec.list_range.comp hn) Primrec.id).of_eq fun a => by simp

lemma psum {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (h : Primrec fun q : α × ℕ => f q.1 q.2) :
    Primrec fun a => ∑ i ∈ range (n a), f a i :=
  (Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp hn) h)).of_eq fun _ => rfl

lemma pgetD {l : α → List ℕ} {n : α → ℕ} (h : Primrec l) (h' : Primrec n) :
    Primrec fun a => (l a).getD (n a) 0 := (Primrec.list_getD 0).comp h h'
lemma plen {l : α → List β} (h : Primrec l) : Primrec fun a => (l a).length := Primrec.list_length.comp h
lemma ptake {l : α → List β} {n : α → ℕ} (h' : Primrec n) (h : Primrec l) :
    Primrec fun a => (l a).take (n a) := Primrec.list_take.comp h' h
lemma pdrop {l : α → List β} {n : α → ℕ} (h' : Primrec n) (h : Primrec l) :
    Primrec fun a => (l a).drop (n a) := Primrec.list_drop.comp h' h
lemma pcons {l : α → List β} {n : α → β} (h' : Primrec n) (h : Primrec l) :
    Primrec fun a => n a :: l a := Primrec.list_cons.comp h' h
lemma psome {f : α → β} (h : Primrec f) : Primrec fun a => some (f a) := Primrec.option_some.comp h
lemma pdec {f : α → ℕ} [Inhabited β] (h : Primrec f) :
    Primrec fun a => ((Encodable.decode (f a) : Option β).getD default) :=
  Primrec.option_getD.comp (Primrec.decode.comp h) (Primrec.const _)

end

/-- One step of `prim`. Later modules add rules for their functions. -/
syntax "prim_step" : tactic
macro_rules | `(tactic| prim_step) => `(tactic| (first
  | with_reducible assumption
  | with_reducible exact Primrec.const _
  | with_reducible exact pid
  | with_reducible refine pfst ?_
  | with_reducible refine psnd ?_
  | (with_reducible refine pball ?_ ?_ <;> beta_reduce)
  | (with_reducible refine pbex ?_ ?_ <;> beta_reduce)
  | (with_reducible refine psum ?_ ?_ <;> beta_reduce)
  | with_reducible refine peq ?_ ?_
  | with_reducible refine ple ?_ ?_
  | with_reducible refine plt ?_ ?_
  | with_reducible refine pand ?_ ?_
  | with_reducible refine por ?_ ?_
  | with_reducible refine piff ?_ ?_
  | with_reducible refine pnot ?_
  | with_reducible refine pimp ?_ ?_
  | with_reducible refine pite ?_ ?_ ?_
  | with_reducible refine padd ?_ ?_
  | with_reducible refine psub ?_ ?_
  | with_reducible refine pmul ?_ ?_
  | with_reducible refine pdiv ?_ ?_
  | with_reducible refine pmod ?_ ?_
  | with_reducible refine pmax ?_ ?_
  | with_reducible refine ppow ?_ ?_
  | with_reducible refine pgetD ?_ ?_
  | with_reducible refine plen ?_
  | with_reducible refine ptake ?_ ?_
  | with_reducible refine pdrop ?_ ?_
  | with_reducible refine pcons ?_ ?_
  | with_reducible refine psome ?_
  | with_reducible refine ppair ?_ ?_
  | with_reducible refine pdec ?_))

/-- Prove that a term is primitive recursive. -/
macro "prim" : tactic => `(tactic| repeat' prim_step)

/-- Bit `i` of `x`. -/
def bit (x i : ℕ) : ℕ := x / 2^i % 2

lemma pbit {f g : α → ℕ} (h : Primrec f) (h' : Primrec g) : Primrec fun a => bit (f a) (g a) := by
  unfold bit; prim

macro_rules | `(tactic| prim_step) => `(tactic| with_reducible refine pbit ?_ ?_)

/-- Decide by a search that always ends. -/
theorem decide_by_search {P : α → Prop} {p q : α → ℕ → Prop} (hp : PrimrecPred fun a : α × ℕ => p a.1 a.2)
    (hq : PrimrecPred fun a : α × ℕ => q a.1 a.2) (h1 : ∀ a n, p a n → P a) (h2 : ∀ a n, q a n → ¬ P a)
    (h3 : ∀ a, P a → ∃ n, p a n) (h4 : ∀ a, ¬ P a → ∃ n, q a n) : ComputablePred P := by
  classical
  have hex : ∀ a, ∃ n, p a n ∨ q a n := fun a => by
    by_cases h : P a
    · exact (h3 a h).imp fun _ => Or.inl
    · exact (h4 a h).imp fun _ => Or.inr
  have hf := Computable.find (P := fun a n => p a n ∨ q a n) (hp.or hq).computablePred hex
  have h5 : Computable fun a => decide (p a (Nat.find (hex a))) :=
    (hp.computablePred.decide).comp (Computable.id.pair hf)
  refine h5.computablePred.of_eq fun a => ⟨h1 a _, fun h => ?_⟩
  exact (Nat.find_spec (hex a)).resolve_right fun h' => h2 a _ h' h

end CubeSearch
