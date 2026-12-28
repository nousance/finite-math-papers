module

public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section
/-!
# Commands on stacks

A small structured language for machines with finitely many stacks. A command has a relation `Run`
that counts its steps. The main result `sim` says that the machine built from a command takes the
same number of steps, so everything about running times can be proved for commands.
-/
namespace CliqueMachine
open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type}

inductive Cmd (Γ : K → Type) : Type
  | skip
  | push (k : K) (a : Γ k)
  | seq (c d : Cmd Γ)
  /-- Remove the top of stack k and go on according to it. -/
  | pop (k : K) (f : Option (Γ k) → Cmd Γ)
  /-- Repeat while the top of stack k satisfies p. -/
  | loop (k : K) (p : Option (Γ k) → Bool) (c : Cmd Γ)

infixr:67 " ;; " => Cmd.seq

abbrev Stacks (Γ : K → Type) := ∀ k, List (Γ k)

inductive Run : Cmd Γ → Stacks Γ → Stacks Γ → ℕ → Prop
  | skip (S) : Run .skip S S 1
  | push (k a S) : Run (.push k a) S (Function.update S k (a :: S k)) 1
  | seq {c d S S' S'' t t'} : Run c S S' t → Run d S' S'' t' → Run (.seq c d) S S'' (t+t')
  | pop {k f S S' t} : Run (f (S k).head?) (Function.update S k (S k).tail) S' t →
      Run (.pop k f) S S' (t+1)
  | stop {k p c S} : p (S k).head? = false → Run (.loop k p c) S S 1
  | again {k p c S S' S'' t t'} : p (S k).head? = true → Run c S S' t → Run (.loop k p c) S' S'' t' →
      Run (.loop k p c) S S'' (t+t'+1)

/-! ## Labels and code -/

/-- The places of a command. -/
def Lab : Cmd Γ → Type
  | .skip => Unit
  | .push _ _ => Unit
  | .seq c d => Lab c ⊕ Lab d
  | .pop _ f => Option (Σ o, Lab (f o))
  | .loop _ _ c => Option (Lab c)

def entry : (c : Cmd Γ) → Lab c
  | .skip => ()
  | .push _ _ => ()
  | .seq c _ => .inl (entry c)
  | .pop _ _ => none
  | .loop _ _ _ => none

@[instance_reducible] noncomputable def labFintype [∀ k, Fintype (Γ k)] : (c : Cmd Γ) → Fintype (Lab c)
  | .skip => inferInstanceAs (Fintype Unit)
  | .push _ _ => inferInstanceAs (Fintype Unit)
  | .seq c d => @instFintypeSum _ _ (labFintype c) (labFintype d)
  | .pop _ f => 
    letI : ∀ o, Fintype (Lab (f o)) := fun o => labFintype (f o)
    inferInstanceAs (Fintype (Option (Σ o, Lab (f o))))
  | .loop _ _ c => @instFintypeOption _ (labFintype c)

/-- The finite memory: the symbol that was read last. -/
abbrev Mem (Γ : K → Type) := Σ k, Option (Γ k)

def Mem.get (v : Mem Γ) (k : K) : Option (Γ k) := if h : v.1 = k then h ▸ v.2 else none

omit [DecidableEq K] in
@[simp] lemma Mem.get_mk [DecidableEq K] (k : K) (o : Option (Γ k)) : Mem.get (⟨k, o⟩ : Mem Γ) k = o := by
  simp [Mem.get]

/-- The statement at each place. The function `i` names the places, and `x` is the place after it. -/
def code {Λ : Type} : (c : Cmd Γ) → (Lab c → Λ) → Λ → Lab c → TM2.Stmt Γ Λ (Mem Γ)
  | .skip, _, x, _ => .goto fun _ => x
  | .push k a, _, x, _ => .push k (fun _ => a) (.goto fun _ => x)
  | .seq c d, i, _, .inl l => code c (i ∘ .inl) (i (.inr (entry d))) l
  | .seq _ d, i, x, .inr l => code d (i ∘ .inr) x l
  | .pop k f, i, _, none => .pop k (fun _ o => ⟨k, o⟩) (.goto fun v => i (some ⟨v.get k, entry (f (v.get k))⟩))
  | .pop _ f, i, x, some ⟨o, l⟩ => code (f o) (fun l => i (some ⟨o, l⟩)) x l
  | .loop k p c, i, x, none => .peek k (fun _ o => ⟨k, o⟩)
      (.branch (fun v => p (v.get k)) (.goto fun _ => i (some (entry c))) (.goto fun _ => x))
  | .loop _ _ c, i, _, some l => code c (i ∘ some) (i none) l

/-- `t` steps of the machine. -/
def Steps {Λ : Type} (M : Λ → TM2.Stmt Γ Λ (Mem Γ)) (t : ℕ) (a b : TM2.Cfg Γ Λ (Mem Γ)) : Prop :=
  (flip bind (TM2.step M))^[t] (some a) = some b

section
variable {Λ : Type} {M : Λ → TM2.Stmt Γ Λ (Mem Γ)}

lemma Steps.trans {t t' : ℕ} {a b c : TM2.Cfg Γ Λ (Mem Γ)} (h : Steps M t a b) (h' : Steps M t' b c) :
    Steps M (t+t') a c := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

lemma Steps.one {a b : TM2.Cfg Γ Λ (Mem Γ)} (h : TM2.step M a = some b) : Steps M 1 a b := h

/-- The machine takes exactly as many steps as the command. -/
theorem sim {c : Cmd Γ} {S S' : Stacks Γ} {t : ℕ} (h : Run c S S' t) :
    ∀ (i : Lab c → Λ) (x : Λ), (∀ l, M (i l) = code c i x l) → ∀ v, ∃ v',
      Steps M t ⟨some (i (entry c)), v, S⟩ ⟨some x, v', S'⟩ := by
  induction h with
  | skip S => intro i x h v; exact ⟨v, .one (by simp [TM2.step, h, code])⟩
  | push k a S => intro i x h v; exact ⟨v, .one (by simp [TM2.step, h, code])⟩
  | @seq c d S S' S'' t t' _ _ h1 h2 =>
    intro i x h v
    obtain ⟨v1, s1⟩ := h1 (i ∘ .inl) (i (.inr (entry d))) (fun l => h (.inl l)) v
    obtain ⟨v2, s2⟩ := h2 (i ∘ .inr) x (fun l => h (.inr l)) v1
    exact ⟨v2, s1.trans s2⟩
  | @pop k f S S' t _ h1 =>
    intro i x h v
    obtain ⟨v1, s1⟩ := h1 (fun l => i (some ⟨_, l⟩)) x (fun l => h (some ⟨_, l⟩)) ⟨k, (S k).head?⟩
    refine ⟨v1, ?_⟩
    rw [Nat.add_comm]
    refine Steps.trans (.one ?_) s1
    change some (TM2.stepAux (M (i none)) v S) = _
    rw [show M (i none) = _ from h none]
    simp only [code, TM2.stepAux]
    have := Mem.get_mk k (S k).head?
    generalize Mem.get (⟨k, (S k).head?⟩ : Mem Γ) k = z at this
    subst this
    rfl
  | @stop k p c S h0 =>
    intro i x h v
    refine ⟨⟨k, (S k).head?⟩, .one ?_⟩
    change some (TM2.stepAux (M (i none)) v S) = _
    rw [show M (i none) = _ from h none]
    simp only [code, TM2.stepAux, Mem.get_mk, h0, Bool.cond_false]
  | @again k p c S S' S'' t t' h0 _ _ h1 h2 =>
    intro i x h v
    obtain ⟨v1, s1⟩ := h1 (i ∘ some) (i none) (fun l => h (some l)) ⟨k, (S k).head?⟩
    obtain ⟨v2, s2⟩ := h2 i x h v1
    refine ⟨v2, ?_⟩
    rw [show t+t'+1 = 1+(t+t') by omega]
    refine Steps.trans (.one ?_) (s1.trans s2)
    change some (TM2.stepAux (M (i none)) v S) = _
    rw [show M (i none) = _ from h none]
    simp only [code, TM2.stepAux, Mem.get_mk, h0, Bool.cond_true, Function.comp]

end

/-- The machine that runs a command, with input stack k₀ and output stack k₁. -/
noncomputable def machine [Fintype K] [∀ k, Fintype (Γ k)] (c : Cmd Γ) (k₀ k₁ : K) : FinTM2 where
  K := K
  k₀ := k₀
  k₁ := k₁
  Γ := Γ
  Λ := Option (Lab c)
  main := some (entry c)
  ΛFin := @instFintypeOption _ (labFintype c)
  σ := Mem Γ
  initialState := ⟨k₀, none⟩
  m := fun
    | none => .load (fun _ => ⟨k₀, none⟩) .halt
    | some l => code c some none l

/-- A command that turns the start position into the end position gives a machine for this output. -/
theorem outputs [Fintype K] [∀ k, Fintype (Γ k)] {c : Cmd Γ} {k₀ k₁ : K} {l : List (Γ k₀)} {l' : List (Γ k₁)}
    {t T : ℕ} (h : Run c (initList (machine c k₀ k₁) l).stk (haltList (machine c k₀ k₁) l').stk t)
    (ht : t+1 ≤ T) : Nonempty (TM2OutputsInTime (machine c k₀ k₁) l (some l') T) := by
  obtain ⟨v, s⟩ := sim (M := (machine c k₀ k₁).m) h some none (fun _ => rfl) ⟨k₀, none⟩
  refine ⟨⟨⟨t+1, ?_⟩, ht⟩⟩
  have := s.trans (c := haltList (machine c k₀ k₁) l') (.one (by rfl))
  exact this

/-- The command takes S to S' in at most T steps. -/
def Does (c : Cmd Γ) (S S' : Stacks Γ) (T : ℕ) : Prop := ∃ t ≤ T, Run c S S' t

section
variable {c d : Cmd Γ} {S S' S'' : Stacks Γ} {T T' U : ℕ}

lemma Does.mono (h : Does c S S' T) (hU : T ≤ U) : Does c S S' U :=
  let ⟨t, ht, r⟩ := h; ⟨t, ht.trans hU, r⟩

lemma Does.seq (h : Does c S S' T) (h' : Does d S' S'' T') : Does (c ;; d) S S'' (T+T') :=
  let ⟨_, ht, r⟩ := h; let ⟨_, ht', r'⟩ := h'; ⟨_, Nat.add_le_add ht ht', r.seq r'⟩

lemma Does.skip : Does (.skip : Cmd Γ) S S 1 := ⟨1, le_rfl, .skip S⟩

lemma Does.push {k : K} {a : Γ k} (h : Function.update S k (a :: S k) = S') : Does (.push k a) S S' 1 :=
  ⟨1, le_rfl, h ▸ .push k a S⟩

lemma Does.pop {k : K} {f : Option (Γ k) → Cmd Γ} {o : Option (Γ k)} (ho : (S k).head? = o)
    (h : Function.update S k (S k).tail = S') (h' : Does (f o) S' S'' T) :
    Does (.pop k f) S S'' (T+1) :=
  let ⟨_, ht, r⟩ := h'; ⟨_, Nat.succ_le_succ ht, .pop (by rw [ho, h]; exact r)⟩

/-- The next two are for calculating forward. -/
lemma Does.popThen {k : K} {f : Option (Γ k) → Cmd Γ}
    (h : Does (f (S k).head?) (Function.update S k (S k).tail) S' T) : Does (.pop k f) S S' (T+1) :=
  .pop rfl rfl h

lemma Does.pushThen {k : K} {a : Γ k} (h : Does d (Function.update S k (a :: S k)) S' T) :
    Does (.push k a ;; d) S S' (T+1) :=
  ((Does.push rfl).seq h).mono (by omega)

lemma Does.stop {k : K} {p : Option (Γ k) → Bool} (h : p (S k).head? = false) : Does (.loop k p c) S S 1 :=
  ⟨1, le_rfl, .stop h⟩

lemma Does.again {k : K} {p : Option (Γ k) → Bool} (h : p (S k).head? = true) (h1 : Does c S S' T)
    (h2 : Does (.loop k p c) S' S'' T') : Does (.loop k p c) S S'' (T+T'+1) :=
  let ⟨_, ht, r⟩ := h1; let ⟨_, ht', r'⟩ := h2
  ⟨_, Nat.succ_le_succ (Nat.add_le_add ht ht'), .again h r r'⟩

/-- A loop with n rounds of at most T steps each. -/
lemma Does.rounds {k : K} {p : Option (Γ k) → Bool} {n : ℕ} (F : ℕ → Stacks Γ)
    (h : ∀ j < n, p (F j k).head? = true ∧ Does c (F j) (F (j+1)) T) (h' : p (F n k).head? = false) :
    Does (.loop k p c) (F 0) (F n) (n*(T+1)+1) := by
  induction n generalizing F with
  | zero => simpa using Does.stop h'
  | succ n ih =>
    have := ih (fun j => F (j+1)) (fun j hj => h (j+1) (by omega)) h'
    refine (Does.again (h 0 (by omega)).1 (h 0 (by omega)).2 this).mono ?_
    rw [Nat.succ_mul]; omega

end
end CliqueMachine
