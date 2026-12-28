module

public import Review.CliqueMachineProof.MachineOutput
public import Review.CliqueMachineProof.MachineDefs
public import Review.CliqueMoreProof.CliqueFinds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section
/-!
# The machines that find the graphs

The command for the program of `CliqueConstruction` runs after a command that reads the input. The
time is polynomial in n. The last part shows that it cannot be polynomial in the length of the
input when n is written in binary, because the output has n² digits.
-/
noncomputable section
namespace CliqueMachine
open FiniteMath.Verification.CliqueConstruction Polynomial Computability Turing Filter
open FiniteMath.Verification.CliqueMachine (InRange Input Graph Solves matrix unary binary cliqueCount)
open scoped Classical

/-! ## The matrix as a list -/

lemma grid (f : ℕ → Bool) (n m : ℕ) : (List.range m).flatMap (fun i => (List.range n).map fun j => f (i*n+j)) =
    (List.range (m*n)).map f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    simp [Function.comp_def]

lemma matrix_eq {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ → Bool) (h : ∀ i j : Fin n, G.Adj i j ↔ f (i*n+j)) :
    matrix ⟨n, G⟩ = (List.range (n*n)).map f := by
  rw [← grid]
  have e : ∀ {β : Type} (g : ℕ → β), (List.finRange n).map (fun i : Fin n => g i.val) = (List.range n).map g := by
    intro β g
    rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl
  unfold matrix
  rw [List.flatMap_def, List.flatMap_def, ← e]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [← e]
  refine List.map_congr_left fun j _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact h i j

/-- The entries of the matrix, numbered row after row. -/
def entries {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ) : Bool := decide (∃ i j : Fin n, p = i*n+j ∧ G.Adj i j)

lemma entries_eq {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : G.Adj i j ↔ entries G (i*n+j) := by
  unfold entries
  rw [decide_eq_true_iff]
  refine ⟨fun h => ⟨i, j, rfl, h⟩, ?_⟩
  rintro ⟨i', j', h, hG⟩
  have hn : 0 < n := i.pos
  have h1 : i = i' := by
    have := congrArg (· / n) h
    simp only [mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt j'.isLt] at this
    exact Fin.ext (by simpa using this)
  subst h1
  have h2 : j = j' := Fin.ext (by omega)
  exact h2 ▸ hG

lemma matrix_length (G : Graph) : (matrix G).length = G.1^2 := by
  rw [matrix_eq G.2 _ (entries_eq G.2)]; simp [pow_two]

lemma matrix_injective : Function.Injective matrix := by
  rintro ⟨n, G⟩ ⟨m, H⟩ h
  have hl := congrArg List.length h
  rw [matrix_length, matrix_length] at hl
  obtain rfl : n = m := Nat.pow_left_injective (n := 2) (by decide) hl
  rw [matrix_eq G _ (entries_eq G), matrix_eq H _ (entries_eq H)] at h
  have : G = H := by
    ext i j
    rw [entries_eq G, entries_eq H]
    have hp : i.val*n+j.val < n*n := by
      have := Nat.mul_le_mul_right n (show i.val+1 ≤ n from i.isLt)
      rw [add_one_mul] at this; have := j.isLt; omega
    rw [List.map_inj_left.mp h _ (List.mem_range.mpr hp)]
  rw [this]

/-! ## The range -/

lemma InRange.bounds {n y : ℕ} (h : InRange n y) : 0 < n ∧ n < y ∧ y ≤ 2^n ∧ y.size ≤ n+1 := by
  obtain ⟨t, N, g, s, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hr : 3 ≤ FiniteMath.Verification.CliqueMachine.reserve N s g := Nat.le_add_left 3 _
  have hy : y ≤ 2^n := h7.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨by omega, h6, hy, ?_⟩
  rw [Nat.size_le, pow_succ]; have := Nat.two_pow_pos n; omega

lemma unary_length (a : Input) : (unary a).length = a.1.1 + a.1.2.size := by
  change ((unaryEncodeNat a.1.1).map Sum.inl ++ (encodeNat a.1.2).map Sum.inr).length = _
  rw [encode_nat, encode_unary]; simp [bits_length]

lemma binary_length (a : Input) : (binary a).length = a.1.1.size + a.1.2.size := by
  change ((encodeNat a.1.1).map Sum.inl ++ (encodeNat a.1.2).map Sum.inr).length = _
  rw [encode_nat, encode_nat]; simp [bits_length]

/-! ## The program for cliques on a machine -/

/-- The graph that the program finds. -/
lemma exists_graph (a : Input) : ∃ G : Graph, Solves G a ∧
    matrix G = (List.range (a.1.1*a.1.1)).map (CliqueMore.Code.main.run [a.1.1, a.1.2]).1.testBit := by
  obtain ⟨⟨n, y⟩, t, N, g, s, h1, h2, h3, h4, h5, h6, h7⟩ := a
  obtain ⟨G, hG, ha⟩ := CliqueMore.Code.main_finds h1 h2 h3 h5 h6 h7
  refine ⟨⟨n, G⟩, ⟨rfl, ?_⟩, matrix_eq G _ ha⟩
  refine Eq.trans ?_ hG
  unfold cliqueCount
  congr

def graph (a : Input) : Graph := (exists_graph a).choose
lemma graph_solves (a : Input) : Solves (graph a) a := (exists_graph a).choose_spec.1
lemma graph_matrix (a : Input) : matrix (graph a) =
    (List.range (a.1.1*a.1.1)).map (CliqueMore.Code.main.run [a.1.1, a.1.2]).1.testBit := (exists_graph a).choose_spec.2

/-- The start and the end position of a command are those of its machine. -/
lemma run_machine {c : Com} {l : List (Bool ⊕ Bool)} {l' : List Bool} {T U : ℕ}
    (h : Does c (N l [] [] [] []) (N [] l' [] [] []) T) (hT : T+1 ≤ U) :
    Nonempty (TM2OutputsInTime (machine c .I .O) l (some l') U) := by
  obtain ⟨t, ht, r⟩ := h
  refine outputs (t := t) ?_ (by omega)
  have e1 : (initList (machine c .I .O) l).stk = N l [] [] [] [] := by funext k; cases k <;> rfl
  have e2 : (haltList (machine c .I .O) l').stk = N [] l' [] [] [] := by funext k; cases k <;> rfl
  rw [e1, e2]
  exact r

/-- A bound for the time in terms of n. -/
lemma time_bound : ∃ Q : ℕ[X], ∀ a : Input, Does (main CliqueMore.Code.main) (N [] [] [] [a.1.1, a.1.2] [])
    (N [] (matrix (graph a)) [] [] []) (Q.eval a.1.1) := by
  obtain ⟨Q, hQ⟩ := main_does CliqueMore.Code.main
  refine ⟨Q.comp (C (5*10^7)*X^11 + C 2*X + C 1), fun a => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := InRange.bounds a.2
  have h := hQ a.1.1 a.1.2
  rw [← graph_matrix] at h
  refine h.mono ?_
  rw [eval_comp]
  refine eval_mono Q ?_
  have ht := CliqueMore.Code.main_time h1 h3
  have : 5*10^7*a.1.1^5*a.1.1.size^6 ≤ 5*10^7*a.1.1^11 := by
    calc _ ≤ 5*10^7*a.1.1^5*a.1.1^6 := by gcongr; exact size_self _
      _ = _ := by ring
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  omega

lemma outputs_congr {c : Com} {l l₁ : List (Bool ⊕ Bool)} {l' l₂ : List Bool} {T : ℕ} (e1 : l₁ = l) (e2 : l₂ = l')
    (h : Nonempty (TM2OutputsInTime (machine c .I .O) l (some l') T)) :
    Nonempty (TM2OutputsInTime (machine c .I .O) l₁ (some l₂) T) := by
  subst e1 e2; exact h

/-- The alphabets of the machine are those of the encodings, so no renaming is needed. -/
lemma outputs_id {c : Com} {l : List (Bool ⊕ Bool)} {l' : List Bool} {T : ℕ}
    (h : Nonempty (TM2OutputsInTime (machine c .I .O) l (some l') T)) :
    Nonempty (TM2OutputsInTime (machine c .I .O) (l.map (Equiv.refl (Bool ⊕ Bool)).symm)
      (some (l'.map (Equiv.refl Bool).symm)) T) :=
  outputs_congr (List.map_id l) (List.map_id l') h

theorem machine_unary : Nonempty (TM2ComputableInPolyTime unary matrix graph) := by
  obtain ⟨Q, hQ⟩ := time_bound
  have key (a : Input) : Nonempty (TM2OutputsInTime (machine (inputUnary ;; main CliqueMore.Code.main) .I .O)
      (unary a) (some (matrix (graph a))) ((Q + C 100*(X+C 1)^2).eval (unary a).length)) := by
    refine run_machine ((inputUnary_does (n := a.1.1) (y := a.1.2)).seq (hQ a)) ?_
    have hl := unary_length a
    have h1 := eval_mono Q (show a.1.1 ≤ (unary a).length by omega)
    have h2 := le_square (unary a).length
    have h3 : a.1.1*(17*a.1.1+43) ≤ 43*((unary a).length+1)^2 := by
      calc _ ≤ ((unary a).length+1)*(43*((unary a).length+1)) := by gcongr <;> omega
        _ = _ := by ring
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    generalize ((unary a).length+1)^2 = q at *
    omega
  exact ⟨{
    tm := machine (inputUnary ;; main CliqueMore.Code.main) .I .O
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Q + C 100*(X+C 1)^2
    outputsFun := fun a => (outputs_id (key a)).some }⟩

/-- The same when n is written in binary. The time is polynomial in n. -/
theorem machine_binary : ∃ (M : TM2ComputableAux (Bool ⊕ Bool) Bool) (time : ℕ[X]), ∀ a : Input,
    Nonempty (TM2OutputsInTime M.tm ((binary a).map M.inputAlphabet.symm)
      (some ((matrix (graph a)).map M.outputAlphabet.symm)) (time.eval a.1.1)) := by
  obtain ⟨Q, hQ⟩ := time_bound
  refine ⟨⟨machine (inputBinary ;; main CliqueMore.Code.main) .I .O, Equiv.refl _, Equiv.refl _⟩,
    Q + C 100*(X+C 1), fun a => outputs_id (run_machine
      ((inputBinary_does (n := a.1.1) (y := a.1.2)).seq (hQ a)) ?_)⟩
  obtain ⟨h1, h2, h3, h4⟩ := InRange.bounds a.2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  omega

/-! ## No machine is polynomial in the length of the binary input -/

section
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The number of symbols that a statement can write on stack k. -/
def pushes (k : K) : TM2.Stmt Γ Λ σ → ℕ
  | .push k' _ q => (if k' = k then 1 else 0) + pushes k q
  | .peek _ _ q => pushes k q
  | .pop _ _ q => pushes k q
  | .load _ q => pushes k q
  | .branch _ q r => pushes k q + pushes k r
  | .goto _ => 0
  | .halt => 0

lemma step_length (k : K) (q : TM2.Stmt Γ Λ σ) : ∀ v S,
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes k q := by
  induction q with
  | push k' f q ih =>
    intro v S
    refine (ih _ _).trans ?_
    simp only [pushes]
    by_cases h : k' = k
    · subst h; simp; omega
    · rw [Function.update_of_ne (Ne.symm h)]; omega
  | peek k' f q ih => intro v S; exact ih _ _
  | pop k' f q ih =>
    intro v S
    refine (ih _ _).trans ?_
    simp only [pushes]
    by_cases h : k' = k
    · subst h; simp
    · rw [Function.update_of_ne (Ne.symm h)]
  | load f q ih => intro v S; exact ih _ _
  | branch f q r h1 h2 =>
    intro v S
    have := h1 v S
    have := h2 v S
    simp only [TM2.stepAux, pushes]
    cases f v <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  | goto f => intro v S; exact Nat.le_add_right _ _
  | halt => intro v S; exact Nat.le_add_right _ _

lemma steps_length (M : Λ → TM2.Stmt Γ Λ σ) (k : K) (c : ℕ) (hc : ∀ l, pushes k (M l) ≤ c) (t : ℕ) :
    ∀ a b : TM2.Cfg Γ Λ σ, (flip Bind.bind (TM2.step M))^[t] (some a) = some b →
      (b.stk k).length ≤ (a.stk k).length + t*c := by
  induction t with
  | zero => intro a b h; obtain rfl := Option.some.inj h; simp
  | succ t ih =>
    intro a b h
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨d, hd, hb⟩ := Option.bind_eq_some_iff.mp h
    have h1 := ih a d hd
    obtain ⟨l, v, S⟩ := d
    cases l with
    | none => simp [TM2.step] at hb
    | some l =>
      obtain rfl := Option.some.inj hb
      have h2 := step_length k (M l) v S
      have h3 := hc l
      rw [Nat.succ_mul]
      simp only at h1
      omega
end

lemma init_length (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) : ((initList tm l).stk k).length ≤ l.length := by
  by_cases h : k = tm.k₀
  · subst h; simp [initList]
  · simp [initList, h]

/-- The output of a machine is not longer than its input and a constant times its time. -/
lemma output_length (tm : FinTM2) : ∃ c, ∀ l l' T, Nonempty (TM2OutputsInTime tm l (some l') T) →
    l'.length ≤ l.length + T*c := by
  let _ := tm.ΛFin
  refine ⟨∑ q, pushes tm.k₁ (tm.m q), fun l l' T h => ?_⟩
  obtain ⟨⟨⟨t, h⟩, ht⟩⟩ := h
  have := steps_length tm.m tm.k₁ _ (fun q => Finset.single_le_sum (f := fun q => pushes tm.k₁ (tm.m q))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)) t _ _ h
  have e1 : ((haltList tm l').stk tm.k₁).length = l'.length := by simp [haltList]
  have e2 := init_length tm l tm.k₁
  rw [e1] at this
  exact this.trans (Nat.add_le_add e2 (Nat.mul_le_mul_right _ ht))

/-- A polynomial is smaller than the powers of two. -/
lemma poly_lt (P : ℕ[X]) : ∀ᶠ n : ℕ in atTop, P.eval n < 2^n := by
  have h : (fun n : ℕ => ((P.eval n : ℕ) : ℝ)) =o[atTop] fun n : ℕ => (2:ℝ)^n := by
    simp only [eval_eq_sum_range, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    exact Asymptotics.IsLittleO.fun_sum fun k _ => (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k one_lt_two).const_mul_left _
  filter_upwards [h.def (c := 1/2) (by norm_num)] with n hn
  have h2 : (0:ℝ) < 2^n := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h2.le] at hn
  have : ((P.eval n : ℕ) : ℝ) < ((2^n : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- For n = 2^N the range contains n+1. -/
lemma range_power {N : ℕ} (hN : (C 50*(X+C 1)^2 : ℕ[X]).eval N < 2^N) : InRange (2^N) (2^N+1) := by
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X] at hN
  have h0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; norm_num at hN
    · exact h
  have hp := Nat.two_pow_pos N
  refine ⟨N+1, N, N, 1, le_rfl, Nat.lt_two_pow_self, one_pos, h0, ?_, by omega, by rw [pow_succ]; omega⟩
  have h1 : N*(N+1+2*(2*N+8))/(2*1) ≤ N*(5*N+17) := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by omega))
  simp only [FiniteMath.Verification.CliqueMachine.reserve, FiniteMath.Verification.CliqueMachine.buffer,
    FiniteMath.Verification.CliqueMachine.overhead, pow_one]
  have h2 : 50*(N+1)^2 = N*(5*N+17) + (45*(N*N) + 83*N + 50) := by ring
  have h3 := Nat.zero_le (N*N)
  norm_num only at h1 ⊢
  omega

/-- When n is written in binary, the output is too long for a time polynomial in the length of the input. -/
theorem no_machine : ¬ ∃ f : Input → Graph, (∀ a, Solves (f a) a) ∧
    Nonempty (TM2ComputableInPolyTime binary matrix f) := by
  rintro ⟨f, hf, ⟨M⟩⟩
  obtain ⟨c, hc⟩ := output_length M.tm
  set P : ℕ[X] := X + M.time*C c with hP
  obtain ⟨N, h1, h2⟩ := ((poly_lt (C 50*(X+C 1)^2)).and (poly_lt (P.comp (C 2*X + C 3)))).exists
  let a : Input := ⟨(2^N, 2^N+1), range_power h1⟩
  have key := hc _ _ _ ⟨M.outputsFun a⟩
  rw [List.length_map, List.length_map, matrix_length, (hf a).1, binary_length] at key
  have s1 : (2^N).size ≤ N+1 := by rw [Nat.size_le, pow_succ]; have := Nat.two_pow_pos N; omega
  have s2 : (2^N+1).size ≤ N+2 := by rw [Nat.size_le, pow_succ, pow_succ]; have := Nat.two_pow_pos N; omega
  have h3 := eval_mono P (show (2^N).size + (2^N+1).size ≤ 2*N+3 by omega)
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X] at h2
  have h4 : (2^N)^2 ≤ P.eval ((2^N).size + (2^N+1).size) := by
    rw [hP, eval_add, eval_mul, eval_C, eval_X]; exact key
  have h5 : 2^N ≤ (2^N)^2 := Nat.le_self_pow (by decide) _
  omega

/-- For large n the range reaches up to 2^(n-D). -/
theorem range_large : ∃ D : ℕ → ℕ, ∀ᶠ n : ℕ in atTop, FiniteMath.Verification.CliqueMachine.Precise n (D n) ∧
    ∀ y, n < y → y ≤ 2^(n - D n) → InRange n y := by
  refine ⟨CliqueCounts.Build.budget, ?_⟩
  have h := CliqueCounts.Window.precision (fun n => (n:ℝ) - CliqueCounts.Build.budget n) (by
    filter_upwards [CliqueCounts.endpoint_window] with n h
    exact ⟨by linarith, by linarith [h.1, h.2]⟩)
  filter_upwards [h, CliqueCounts.Build.works, CliqueCounts.Build.enough] with n h hw he
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [sub_sub_cancel] at h1 h2 h3
  refine ⟨⟨h1, h2, h3⟩, fun y lo hi => ⟨_, _, _, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, ?_, lo, hi⟩⟩
  change n - CliqueCounts.Build.budget n + CliqueCounts.Build.budget n ≤ n
  omega

end CliqueMachine
