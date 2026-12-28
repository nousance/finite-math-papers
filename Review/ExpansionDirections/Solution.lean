module

public import Review.ExpansionProof.DirectionProofBridge

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Module Finset
open scoped Classical

namespace CopyDirections

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m k : ℕ}

/-- The fibres of B are the blocks. Free real coordinates on the blocks
give signed copies on the labelled coordinates. -/
def copies (B : Fin m → Fin k) (ε : Fin m → Bool) : Space m :=
  Submodule.span ℝ (Set.range (fun u : Fin k → ℝ =>
    fun i => (if ε i then (1:ℝ) else -1) * u (B i)))

def sizes (B : Fin m → Fin k) (j : Fin k) : ℕ :=
  (univ.filter fun i => B i = j).card

def signSpan (V : Space m) : Space m :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 1 ∨ x i = -1}

def ternarySpan (V : Space m) : Space m :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1}

/-- Real one-dimensional extensions of the copy space spanned by signs. -/
def Strict (B : Fin m → Fin k) (ε : Fin m → Bool) (V : Space m) : Prop :=
  copies B ε ≤ V ∧ finrank ℝ V = k+1 ∧ signSpan V = V

/-- Real one-dimensional extensions spanned by ternary vectors whose
accepted signs fail to span the whole extension. -/
def Extra (B : Fin m → Fin k) (ε : Fin m → Bool) (V : Space m) : Prop :=
  copies B ε ≤ V ∧ finrank ℝ V = k+1 ∧ ternarySpan V = V ∧ signSpan V ≠ V

def Nonbinary (B : Fin m → Fin k) (a : Fin m → Fin 3) : Prop :=
  (∀ j, ∃ i, B i = j ∧ a i = 0) ∧ (∃ i, a i = 1) ∧ (∃ i, a i = 2)

def extension (B : Fin m → Fin k) (ε : Fin m → Bool) (a : Fin m → Fin 3) : Space m :=
  copies B ε ⊔ Submodule.span ℝ {fun i =>
    (if ε i then (1:ℝ) else -1) * (((a i).val:ℝ)-1)}

/-- Simultaneous reversal subtracts each digit from the maximum in
its own block. -/
def Reversed (B : Fin m → Fin k) (a b : Fin m → Fin 3) : Prop :=
  ∀ i, (a i).val + (b i).val =
    (univ.filter fun j => B j = B i).sup (fun j => (b j).val)

/-- The unique middle label i lies in the block j with both endpoints,
or belongs to a separate pair. -/
def Marked (B : Fin m → Fin k) (a : Fin m → Fin 3) : Prop :=
  ∃ i j, (∀ l, a l = 1 ↔ l = i) ∧ (∀ l, a l = 2 → B l = j) ∧
    (j = B i ∨ sizes B (B i) = 2)

def bits (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def accepted (V : Space m) : Finset (Fin m → Bool) :=
  univ.filter fun y => bits y ∈ V

def active (V : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1:ℝ) ∉ V

/-- Each summand is the ratio of acceptance with one forced zero to
ordinary sign acceptance. The unused bit at i is counted both ways. -/
def gain (V : Space m) : ℝ :=
  ∑ i ∈ active V,
    (((univ : Finset (Fin m → Bool)).filter fun y => Function.update (bits y) i 0 ∈ V).card : ℝ)
      / (accepted V).card

def sigma (V : Space m) : ℝ :=
  4 * (∑ y ∈ accepted V, ∑ i ∈ active V, ∑ j ∈ active V with i < j,
    bits y i * bits y j) / (accepted V).card

/-- One positive representative per block removes the common sign
of the labels within that block. -/
abbrev Orientations (r : Fin k → Fin m) :=
  {ε : Fin m → Bool // ∀ j, ε (r j) = true}

def factor (l : ℕ) (ξ : ℝ) : ℝ :=
  (∑ i ∈ range (l+1), (l.choose i : ℝ) *
    Real.exp (2*ξ*(((l:ℝ)-2*i)^2-l))) / 2^l

end CopyDirections

open CopyDirections

namespace CopyDirections

variable {m k : ℕ} (C : Core.SignedCopy m k) {V : Space m}

private theorem copies_eq : copies C.block C.orient = C.space :=
  DirectionProof.copy_span C

private theorem sizes_eq : sizes C.block = C.size := funext C.card_labels

private theorem strict_iff :
    Strict C.block C.orient V ↔ V ∈ C.incident := by
  rw [Strict, copies_eq, C.incident_iff_closed, signSpan, DirectionProof.sign_span]

private theorem extra_iff :
    Extra C.block C.orient V ↔ V ∈ C.extra := by
  rw [Extra, copies_eq, C.extra_iff, ternarySpan, DirectionProof.ternary_span,
    signSpan, DirectionProof.sign_span]
  rfl

private theorem extension_eq (a : Fin m → Fin 3) :
    extension C.block C.orient a = C.extend (C.direction a) := by
  rw [extension, copies_eq]
  rfl

private theorem marked_iff (a : Fin m → Fin 3) :
    Marked C.block a ↔ C.maximalDirection a := by
  rw [Marked, sizes_eq]
  rfl

private theorem gain_eq (V : Space m) : gain V = Expansion.gain V := by
  rw [Expansion.gain_eq_card]
  rfl

private theorem sigma_eq (V : Space m) : sigma V = Expansion.sigma V := rfl

end CopyDirections

/-- Count actual subspaces with one new sign direction. -/
theorem strict_direction_count :
    ∀ (m k : ℕ) (B : Fin m → Fin k) (r : Fin k → Fin m) (ε : Fin m → Bool),
      (∀ j, B (r j) = j) → (∀ j, ε (r j) = true) →
      ∃ L : Finset (Space m), (∀ V, V ∈ L ↔ Strict B ε V) ∧
        2 * L.card + 1 = ∏ j, (2^sizes B j - 1) := by
  intro m k B r ε hB hε
  let C : Core.SignedCopy m k := ⟨B, r, ε, hB, hε⟩
  refine ⟨C.incident, fun _ => (strict_iff C).symm, ?_⟩
  change 2 * C.incident.card + 1 = ∏ j, (2^sizes C.block j - 1)
  rw [sizes_eq C]
  exact C.card_incident

#print axioms strict_direction_count

/-- The geometric count of all extra ternary extensions, each counted once.
Write the numerator without truncated subtraction. -/
theorem nonbinary_direction_count :
    ∀ (m k : ℕ) (B : Fin m → Fin k) (r : Fin k → Fin m) (ε : Fin m → Bool),
      (∀ j, B (r j) = j) → (∀ j, ε (r j) = true) →
      ∃ L : Finset (Space m), (∀ V, V ∈ L ↔ Extra B ε V) ∧
        2 * L.card + 2 * (∏ j, (2^sizes B j - 1)) =
          (∏ j, (3^sizes B j - 2^sizes B j)) + 1 := by
  intro m k B r ε hB hε
  let C : Core.SignedCopy m k := ⟨B, r, ε, hB, hε⟩
  refine ⟨C.extra, fun _ => (extra_iff C).symm, ?_⟩
  change 2 * C.extra.card + 2 * (∏ j, (2^sizes C.block j - 1)) =
    (∏ j, (3^sizes C.block j - 2^sizes C.block j)) + 1
  rw [sizes_eq C]
  exact C.card_extra

#print axioms nonbinary_direction_count

/-- Normalized codes give all extra spaces, with precisely the common
reversal ambiguity. Each such space has exactly two codes. -/
theorem quotient_direction_codes :
    ∀ (m k : ℕ) (B : Fin m → Fin k) (r : Fin k → Fin m) (ε : Fin m → Bool),
      (∀ j, B (r j) = j) → (∀ j, ε (r j) = true) →
      (∀ V, Extra B ε V ↔ ∃ a, Nonbinary B a ∧ extension B ε a = V) ∧
      (∀ a b, Nonbinary B a → Nonbinary B b →
        (extension B ε a = extension B ε b ↔ a = b ∨ Reversed B a b)) ∧
      ∀ V, Extra B ε V →
        ((univ.filter (Nonbinary B)).filter fun a => extension B ε a = V).card = 2 := by
  intro m k B r ε hB hε
  let C : Core.SignedCopy m k := ⟨B, r, ε, hB, hε⟩
  refine ⟨fun V => ?_, ?_, ?_⟩
  · change Extra C.block C.orient V ↔
      ∃ a, C.nonbinary a ∧ extension C.block C.orient a = V
    simp only [extra_iff C, extension_eq C, C.mem_extra]
  · intro a b ha hb
    change extension C.block C.orient a = extension C.block C.orient b ↔ _
    rw [extension_eq C, extension_eq C, C.direction_eq_iff ha hb, DirectionProof.reverse_iff]
    rfl
  · intro V hV
    have h := C.extra_fiber ((extra_iff C).mp hV)
    change ((univ.filter C.nonbinary).filter (fun a => extension C.block C.orient a = V)).card = 2
    exact (congrArg Finset.card (filter_congr fun a _ =>
      show extension C.block C.orient a = V ↔ C.extend (C.direction a) = V by
        rw [extension_eq C])).trans h

#print axioms quotient_direction_codes

/-- Characterize equality in the one-zero gain bound. Every other
nonbinary direction has gain at most one. -/
theorem one_zero_gain :
    ∀ (m k : ℕ) (B : Fin m → Fin k) (r : Fin k → Fin m) (ε : Fin m → Bool),
      (∀ j, B (r j) = j) → (∀ j, ε (r j) = true) →
      gain (copies B ε) = 0 ∧
      ∀ V, Extra B ε V →
        (gain V = 2 ∨ gain V ≤ 1) ∧ (k+2 = m → gain V = 2) ∧
        (gain V = 2 ↔ ∃ a, Nonbinary B a ∧ Marked B a ∧ extension B ε a = V) := by
  intro m k B r ε hB hε
  let C : Core.SignedCopy m k := ⟨B, r, ε, hB, hε⟩
  constructor
  · change gain (copies C.block C.orient) = 0
    rw [copies_eq C, gain_eq, C.copy_gain]
  intro V hV
  have hv := (extra_iff C).mp hV
  simp only [gain_eq]
  refine ⟨C.extra_gain_cases hv, fun hd => C.extra_gain_defect_one hd hv, ?_⟩
  change Expansion.gain V = 2 ↔
    ∃ a, C.nonbinary a ∧ Marked C.block a ∧ extension C.block C.orient a = V
  simp only [C.extra_gain_eq_two_iff hv, marked_iff C, extension_eq C]

#print axioms one_zero_gain

/-- The two marked shapes counted on the original labelled blocks. -/
theorem gain_two_direction_count :
    ∀ (m k : ℕ) (B : Fin m → Fin k) (r : Fin k → Fin m) (ε : Fin m → Bool),
      (∀ j, B (r j) = j) → (∀ j, ε (r j) = true) →
      ∃ L : Finset (Space m), (∀ V, V ∈ L ↔ Extra B ε V ∧ gain V = 2) ∧
        L.card = (∑ j, sizes B j * (2^(sizes B j - 2) - 1)) +
          ∑ i, if sizes B i = 2 then ∑ j ∈ univ.erase i, (2^sizes B j - 2) else 0 := by
  intro m k B r ε hB hε
  let C : Core.SignedCopy m k := ⟨B, r, ε, hB, hε⟩
  refine ⟨C.extra.filter (fun V => Expansion.gain V = 2), fun V => ?_, ?_⟩
  · rw [mem_filter, gain_eq]
    exact and_congr_left' (extra_iff C).symm
  · have hsize : sizes B = C.size := sizes_eq C
    rw [hsize]
    exact C.card_maximal

#print axioms gain_two_direction_count

/-- The signs accepted by an extra space span exactly the parent copy
space. Its quadratic bias coefficient is the same sum of block imbalances. -/
theorem copy_sigma_formula :
    ∀ (m k : ℕ) (B : Fin m → Fin k) (r : Fin k → Fin m) (ε : Fin m → Bool),
      (∀ j, B (r j) = j) → (∀ j, ε (r j) = true) →
      sigma (copies B ε) =
        2 * ∑ j, ((∑ i with B i = j, bits ε i)^2 - (sizes B j : ℝ)) ∧
      ∀ V, Extra B ε V → signSpan V = copies B ε ∧ sigma V = sigma (copies B ε) := by
  intro m k B r ε hB hε
  let C : Core.SignedCopy m k := ⟨B, r, ε, hB, hε⟩
  have he : copies B ε = C.space := copies_eq C
  have hs : sizes B = C.size := sizes_eq C
  simp only [sigma_eq, he, hs]
  refine ⟨C.copy_sigma, fun V hV => ?_⟩
  have hv := (extra_iff C).mp hV
  rw [signSpan, DirectionProof.sign_span]
  exact ⟨C.extra_span hv, (C.extra_sigma hv).trans C.copy_sigma.symm⟩

#print axioms copy_sigma_formula

/-- Average the exponential of the conditional correlation sum over all
relative orientations of a fixed partition. -/
theorem copy_orientation_average :
    ∀ (m k : ℕ) (B : Fin m → Fin k) (r : Fin k → Fin m), (∀ j, B (r j) = j) →
      Fintype.card (Orientations r) = 2^(m-k) ∧
      Function.Injective (fun ε : Orientations r => copies B ε.val) ∧
      ∀ ξ : ℝ, (∑ ε : Orientations r, Real.exp (sigma (copies B ε.val) * ξ)) / 2^(m-k) =
        ∏ j, factor (sizes B j) ξ := by
  intro m k B r hB
  let C : Core.SignedCopy m k := ⟨B, r, fun _ => true, hB, fun _ => rfl⟩
  have hsize : sizes B = C.size := sizes_eq C
  have he (ε : Orientations r) : copies B ε.val = (C.reorient ε).space := copies_eq (C.reorient ε)
  refine ⟨C.card_orientations, ?_, fun ξ => ?_⟩
  · intro x y h
    change copies B x.val = copies B y.val at h
    rw [he, he] at h
    exact C.reorient_injective h
  · have ha := C.orientation_average ξ
    rw [C.card_orientations, Nat.cast_pow, Nat.cast_ofNat] at ha
    simp only [he, sigma_eq, hsize]
    exact ha

#print axioms copy_orientation_average

end FiniteMath.Boundary.Verification
end
