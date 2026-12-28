module

public import Review.CliqueMachineProof.MachineOutput

@[expose] public section
/-!
# Every program on a machine

Here the input lies on the stack of numbers from the start, and the output is the whole value.
-/
noncomputable section
namespace CliqueMachine
open FiniteMath.Verification.CliqueConstruction Polynomial Computability Turing

variable {L : List ℕ} {a : ℕ}

lemma enc_tape (e : List ℕ) : (e.flatMap fun a => (encodeNat a).map some ++ [none]) = enc e := by
  induction e with
  | nil => rfl
  | cons a e ih => rw [List.flatMap_cons, ih, enc, encode_nat, List.append_assoc]; rfl

lemma enc_length (e : List ℕ) : (enc e).length = wt e := by
  induction e with
  | nil => rfl
  | cons a e ih => rw [enc, List.length_append, List.length_cons, ih, List.length_map, bits_length, wt_cons]; omega

/-- Move the top number to the output. -/
def writeTop : Com := takeX ;; pour .X .O some

lemma writeTop_does : Does writeTop (N [] [] [] (a :: L) []) (N [] a.bits [] L []) (6*a.size+4) := by
  have h := pour_does (k := .X) (k' := .O) (by decide) (φ := some) a.bits.reverse (m := a.bits.reverse)
    (r := []) (S := st [] [] (enc L) (encW []) (a.bits.reverse ++ []) [] [] [] []) rfl rfl rfl
  simp only [up_O, up_X, st_O, List.length_reverse, bits_length, List.reverse_reverse, List.append_nil] at h
  have h' := takeX_does (i := []) (o := []) (a := a) (L := L) (w := encW []) (x := []) (y := []) (z := []) (c := []) (d := [])
  rw [List.append_nil] at h'
  exact (h'.seq h).mono (by omega)

lemma clearV_does {o : List Bool} : Does (clear .V) (N [] o [] L []) (N [] o [] [] []) (3*wt L+1) := by
  have h := clear_does (k := .V) (enc L) (S := N [] o [] L []) rfl
  simp only [N, up_V, enc_length] at h
  exact h

theorem simulate (p : Program) (k : ℕ) : ∃ (M : TM2ComputableAux (Option Bool) Bool) (time : ℕ[X]),
    ∀ e : List ℕ, e.length = k →
      Nonempty (TM2OutputsInTime M.tm ((e.flatMap fun a => (encodeNat a).map some ++ [none]).map M.inputAlphabet.symm)
        (some ((encodeNat (p.run e).1).map M.outputAlphabet.symm))
        (time.eval ((p.run e).2 + (e.flatMap fun a => (encodeNat a).map some ++ [none]).length))) := by
  obtain ⟨B, hB⟩ := compile p
  refine ⟨⟨machine (comp p (List.range k) ;; writeTop ;; clear .V) .V .O, Equiv.refl (Option Bool), Equiv.refl Bool⟩,
    B + C 10*(X + C 1), fun e he => ?_⟩
  rw [enc_tape, encode_nat, enc_length]
  have h1 := hB [] [] (List.range k) e e [] ⟨by
    refine List.ext_getElem (by simp [he]) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, h1], by simp [he]⟩
  obtain ⟨t, ht, r⟩ := h1.seq (writeTop_does.seq clearV_does)
  have s1 := value_size p e
  have key : Nonempty (TM2OutputsInTime (machine (comp p (List.range k) ;; writeTop ;; clear .V) .V .O) (enc e)
      (some (p.run e).1.bits) ((B + C 10*(X + C 1)).eval ((p.run e).2 + wt e))) := by
    refine outputs (t := t) ?_ ?_
    · have e1 : (initList (machine (comp p (List.range k) ;; writeTop ;; clear .V) .V .O) (enc e)).stk =
        N [] [] [] e [] := by funext k; cases k <;> rfl
      have e2 : (haltList (machine (comp p (List.range k) ;; writeTop ;; clear .V) .V .O) (p.run e).1.bits).stk =
        N [] (p.run e).1.bits [] [] [] := by funext k; cases k <;> rfl
      rw [e1, e2]
      exact r
    · simp only [eval_add, eval_mul, eval_C, eval_X]
      omega
  have same : ∀ {l l₁ : List (Option Bool)} {l' l₂ : List Bool} {T : ℕ}, l₁ = l → l₂ = l' →
      Nonempty (TM2OutputsInTime (machine (comp p (List.range k) ;; writeTop ;; clear .V) .V .O) l (some l') T) →
      Nonempty (TM2OutputsInTime (machine (comp p (List.range k) ;; writeTop ;; clear .V) .V .O) l₁ (some l₂) T) := by
    rintro l _ l' _ T rfl rfl h; exact h
  exact same (List.map_id _) (List.map_id _) key

end CliqueMachine
