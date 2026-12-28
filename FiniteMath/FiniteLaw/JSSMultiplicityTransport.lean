module

public import FiniteMath.FiniteLaw.JSSMultiplicitySameSide
public import FiniteMath.FiniteLaw.JSSMultiplierReduction
public import FiniteMath.FiniteLaw.JSSSpecializeMultiplicative

@[expose] public section

/-!
# Transport of canonical event labels

An injective assignment of allowed multipliers that preserves their action
on the alphabet transports labels injectively and preserves their events.
This separates the finite characteristic specialization from the event
counting, so the same-side overlap estimate applies to the original field.
-/

noncomputable section
namespace JSS.Multiplicity
open Finset Matrix
open scoped Classical

variable {F E : Type*} [Field F] [Field E]
variable {G : Finset F} {H : Finset E} {n k : ℕ}

def mapPropLabel (f : G → H) (P : PropLabel G n k) : PropLabel H n k :=
  ⟨P.1, f ∘ P.2⟩

def mapRowLabel (f : G → H) : RowLabel G n k → RowLabel H n k
  | .inl Z => .inl Z
  | .inr P => .inr (mapPropLabel f P)

omit [Field F] [Field E] in
theorem mapPropLabel_injective {f : G → H} (hf : Function.Injective f) :
    Function.Injective (mapPropLabel (n := n) (k := k) f) := by
  rintro ⟨S, p⟩ ⟨T, r⟩ h
  have hST := congrArg Sigma.fst h
  dsimp [mapPropLabel] at hST
  subst T
  have he : f ∘ p = f ∘ r := eq_of_heq (Sigma.mk.inj h).2
  have hp : p = r := funext fun i => hf (congrFun he i)
  subst r
  rfl

omit [Field F] [Field E] in
theorem mapRowLabel_injective {f : G → H} (hf : Function.Injective f) :
    Function.Injective (mapRowLabel (n := n) (k := k) f) := by
  intro L M h
  cases L with
  | inl Z =>
    cases M with
    | inl W => exact congrArg Sum.inl (Sum.inl.inj h)
    | inr Q => cases h
  | inr P =>
    cases M with
    | inl W => cases h
    | inr Q => exact congrArg Sum.inr (mapPropLabel_injective hf (Sum.inr.inj h))

variable {ι : Type} {a : ι → F} {b : ι → E}

/-- The scalar pair-incidence predicate is all that the transport needs. -/
theorem propSpace_map_iff (f : G → H)
    (hact : ∀ g : G, ∀ i j, a i = (g : F) * a j ↔ b i = (f g : E) * b j)
    (P : PropLabel G n k) (x : Fin n → ι) :
    a ∘ x ∈ propSpace P ↔ b ∘ x ∈ propSpace (mapPropLabel f P) := by
  change (∀ i ∈ P.1.val, a (x i) = propMultiplier P i * a (x (anchor P.1))) ↔
    (∀ i ∈ P.1.val, b (x i) = propMultiplier (mapPropLabel f P) i * b (x (anchor P.1)))
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  by_cases he : i = anchor P.1
  · subst i
    have hanchor : anchor (mapPropLabel f P).1 = anchor P.1 := rfl
    rw [propMultiplier_anchor, ← hanchor, propMultiplier_anchor]
    simp
  · have hi' : i ∈ P.1.val.erase (anchor P.1) := mem_erase.mpr ⟨he, hi⟩
    have hp : propMultiplier P i = (P.2 ⟨i, hi'⟩ : F) :=
      propMultiplier_erase P ⟨i, hi'⟩
    have hq : propMultiplier (mapPropLabel f P) i = (f (P.2 ⟨i, hi'⟩) : E) :=
      propMultiplier_erase (mapPropLabel f P) ⟨i, hi'⟩
    rw [hp, hq]
    exact hact (P.2 ⟨i, hi'⟩) (x i) (x (anchor P.1))

theorem rowSpace_map_iff (f : G → H) (hz : ∀ i, a i = 0 ↔ b i = 0)
    (hact : ∀ g : G, ∀ i j, a i = (g : F) * a j ↔ b i = (f g : E) * b j)
    (L : RowLabel G n k) (x : Fin n → ι) :
    a ∘ x ∈ rowSpace L ↔ b ∘ x ∈ rowSpace (mapRowLabel f L) := by
  cases L with
  | inl Z =>
    change (∀ i ∈ Z.val, a (x i) = 0) ↔ ∀ i ∈ Z.val, b (x i) = 0
    exact forall_congr' fun i => forall_congr' fun _ => hz (x i)
  | inr P => exact propSpace_map_iff f hact P x

theorem rowEvent_map_iff (f : G → H) (hz : ∀ i, a i = 0 ↔ b i = 0)
    (hact : ∀ g : G, ∀ i j, a i = (g : F) * a j ↔ b i = (f g : E) * b j)
    (L : RowLabel G n k) (X : Matrix (Fin n) (Fin n) ι) :
    rowEvent L (X.map a) ↔ rowEvent (mapRowLabel f L) (X.map b) := by
  exact forall_congr' fun j => rowSpace_map_iff f hz hact L (X.col j)

section Prime

variable {q : ℕ} [Fact q.Prime] [Fintype ι]
variable {w : ι → ℝ} {b : ι → ZMod q} {H : Finset (ZMod q)}

/-- An actual same-side overlap bound in an arbitrary original field,
after an injective multiplier-action specialization to a prime field. -/
theorem transported_same_side_mass_le (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hb : Function.Injective b) (hn : ∃ i j, w i ≠ w j)
    (hH : (0 : ZMod q) ∉ H) (hk : 0 < k)
    (f : G → H) (hf : Function.Injective f) (hz : ∀ i, a i = 0 ↔ b i = 0)
    (hact : ∀ g : G, ∀ i j, a i = (g : F) * a j ↔ b i = (f g : ZMod q) * b j)
    (L M : RowLabel G n k) (hne : L ≠ M) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι =>
      rowEvent L (X.map a) ∧ rowEvent M (X.map a)) ≤
      (max ((∑ i, if a i = 0 then w i else 0) ^ (k + 1))
        (∑ i, w i ^ (k + 2))) ^ n := by
  have he : (fun X : Matrix (Fin n) (Fin n) ι =>
      rowEvent L (X.map a) ∧ rowEvent M (X.map a)) =
      (fun X => rowEvent (mapRowLabel f L) (X.map b) ∧
        rowEvent (mapRowLabel f M) (X.map b)) := by
    funext X
    exact propext (and_congr (rowEvent_map_iff f hz hact L X) (rowEvent_map_iff f hz hact M X))
  rw [he]
  have h := same_side_mass_le hw hs hb hn hH hk (mapRowLabel f L) (mapRowLabel f M)
    (fun h => hne (mapRowLabel_injective hf h))
  have hzero : (∑ i, if a i = 0 then w i else 0) =
      ∑ i, if b i = 0 then w i else 0 := by
    apply sum_congr rfl
    intro i _
    by_cases hi : b i = 0 <;> simp [hz i, hi]
  rwa [hzero]

/-- The transport hypotheses follow from the actual prime-field reduction
of law-preserving multipliers. No separate label correspondence is assumed. -/
theorem reduced_same_side_mass_le (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hb : Function.Injective b) (hn : ∃ i j, w i ≠ w j)
    (hz : ∀ i, b i = 0 ↔ a i = 0)
    (hprod : ∀ i j l m, a i * a j = a l * a m → b i * b j = b l * b m)
    (hG : ∀ t ∈ G, JSS.Multipliers.IsLawMultiplier w a t) (hk : 0 < k)
    (L M : RowLabel G n k) (hne : L ≠ M) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι =>
      rowEvent L (X.map a) ∧ rowEvent M (X.map a)) ≤
      (max ((∑ i, if a i = 0 then w i else 0) ^ (k + 1))
        (∑ i, w i ^ (k + 2))) ^ n := by
  have hnz : ∃ i, a i ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hn
    by_cases hi : a i = 0
    · refine ⟨j, ?_⟩
      intro hj
      exact hij (congrArg w (ha (hi.trans hj.symm)))
    · exact ⟨i, hi⟩
  choose u hp he using fun g : G =>
    JSS.Multipliers.reduce_multiplier w a ha b hb hz hprod hnz (hG g.val g.property)
  have hu : Function.Injective u := JSS.Multipliers.reduction_injective w a b
    Subtype.val Subtype.val_injective (fun g => hG g.val g.property) hnz u he
  let H : Finset (ZMod q) := univ.image fun g : G => (u g : ZMod q)
  let f : G → H := fun g => ⟨u g, mem_image_of_mem _ (mem_univ g)⟩
  have hf : Function.Injective f := by
    intro g h hgh
    apply hu
    apply Units.ext
    exact congrArg Subtype.val hgh
  have hH : (0 : ZMod q) ∉ H := by
    intro hz'
    obtain ⟨g, _, hg⟩ := mem_image.mp hz'
    exact (u g).ne_zero hg
  exact transported_same_side_mass_le hw hs hb hn hH hk f hf (fun i => (hz i).symm)
    (fun g i j => (he g j i).symm) L M hne

/-- A single smaller base applies to every original-field canonical pair. -/
theorem reduced_same_side_uniform_base (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hb : Function.Injective b) (hn : ∃ i j, w i ≠ w j)
    (hz : ∀ i, b i = 0 ↔ a i = 0)
    (hprod : ∀ i j l m, a i * a j = a l * a m → b i * b j = b l * b m)
    (hG : ∀ t ∈ G, JSS.Multipliers.IsLawMultiplier w a t) (hk : 0 < k) :
    ∃ θ : ℝ, 0 ≤ θ ∧
      θ < max ((∑ i, if a i = 0 then w i else 0) ^ k) (∑ i, w i ^ (k + 1)) ∧
      ∀ (n : ℕ) (L M : RowLabel G n k), L ≠ M →
        JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι =>
          rowEvent L (X.map a) ∧ rowEvent M (X.map a)) ≤ θ ^ n := by
  refine ⟨max ((∑ i, if a i = 0 then w i else 0) ^ (k + 1))
    (∑ i, w i ^ (k + 2)), ?_, ?_, ?_⟩
  · exact (sum_nonneg fun i _ => pow_nonneg (hw i).le _).trans (le_max_right _ _)
  · have h := JSS.Extremizer.optimal_base_succ_lt (JSS.symbolMass w b)
      (JSS.symbolMass_nonneg fun i => (hw i).le) (JSS.Extremizer.symbolMass_sum hs)
      (JSS.Extremizer.symbolMass_nonuniform hb hw hn) hk
    have hzero : (∑ i, if b i = 0 then w i else 0) =
        ∑ i, if a i = 0 then w i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : a i = 0 <;> simp [hz i, hi]
    simpa only [JSS.Extremizer.symbolMass_zero, JSS.Extremizer.symbolMass_collision hb,
      Nat.add_assoc, hzero] using h
  · intro n L M hne
    exact reduced_same_side_mass_le hw hs ha hb hn hz hprod hG hk L M hne

/-- Both row-row and column-column pairs obey the same smaller-base bound. -/
theorem reduced_same_orientation_mass_le (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hb : Function.Injective b) (hn : ∃ i j, w i ≠ w j)
    (hz : ∀ i, b i = 0 ↔ a i = 0)
    (hprod : ∀ i j l m, a i * a j = a l * a m → b i * b j = b l * b m)
    (hG : ∀ t ∈ G, JSS.Multipliers.IsLawMultiplier w a t) (hk : 0 < k)
    (L M : Label G n k) (he : L.1 = M.1) (hne : L ≠ M) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι =>
      labelEvent L (X.map a) ∧ labelEvent M (X.map a)) ≤
      (max ((∑ i, if a i = 0 then w i else 0) ^ (k + 1))
        (∑ i, w i ^ (k + 2))) ^ n := by
  rcases L with ⟨e, L⟩
  rcases M with ⟨f, M⟩
  dsimp at he
  subst f
  have hLM : L ≠ M := fun h => hne (Prod.ext rfl h)
  have h := reduced_same_side_mass_le hw hs ha hb hn hz hprod hG hk L M hLM
  cases e with
  | false => simpa only [labelEvent, Bool.false_eq_true, ite_false] using h
  | true =>
    have ht := JSS.Sparse.mass_transpose (w := w)
      (fun X : Matrix (Fin n) (Fin n) ι => rowEvent L (X.map a) ∧ rowEvent M (X.map a))
    simpa only [labelEvent, ite_true, Matrix.transpose_map] using ht.le.trans h

end Prime

section Original

variable [Algebra ℚ F] [Fintype ι] {w : ι → ℝ}

/-- Same-side intersections in the original characteristic-zero field have
one uniformly smaller exponential base. The prime-field specialization
and injective transport of all canonical labels are constructed inside. -/
theorem same_side_original_uniform_base (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hn : ∃ i j, w i ≠ w j)
    (hG : ∀ t ∈ G, JSS.Multipliers.IsLawMultiplier w a t) (hk : 0 < k) :
    ∃ θ : ℝ, 0 ≤ θ ∧
      θ < max ((∑ i, if a i = 0 then w i else 0) ^ k) (∑ i, w i ^ (k + 1)) ∧
      ∀ (n : ℕ) (L M : RowLabel G n k), L ≠ M →
        JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι =>
          rowEvent L (X.map a) ∧ rowEvent M (X.map a)) ≤ θ ^ n := by
  obtain ⟨q, hq, _, b, heq, hz, _, hprod, _⟩ :=
    JSS.exists_specialization_multiplicative a 0
  have : Fact q.Prime := hq
  let c : ι → ZMod q := fun i => PadicInt.toZMod (b i)
  have hc : Function.Injective c := fun i j hij => ha ((heq i j).mp hij)
  exact reduced_same_side_uniform_base hw hs ha hc hn hz
    (fun i j l m hij => (hprod i j l m).mpr hij) hG hk

end Original

end JSS.Multiplicity
