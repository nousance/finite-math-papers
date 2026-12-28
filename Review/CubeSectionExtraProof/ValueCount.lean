module

public import Review.CubeSectionExtraProof.PowerEquations
public import Mathlib.Order.Fin.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
/-!
# Counting the values of sums of powers of two

The binary expansion chooses one name for each value. For values with a bounded
number of binary digits the names form a semilinear set.
-/
noncomputable section
namespace CubeSections.Quasi
open Finset
open scoped Classical

/-- The increasing lists of `b` exponents whose sum of powers is in `S k`,
with `k` in the extra coordinate. -/
def names (S : ℕ → Set ℕ) (b : ℕ) : Set (Vec (Option (Fin b))) :=
  {z | (StrictMono fun i => z (some i)) ∧ ∑ i, 2^z (some i) ∈ S (z none)}

/-- Few binary digits, with a semilinear set of names for each number of digits. -/
def Named (S : ℕ → Set ℕ) : Prop :=
  (∃ B, ∀ k, ∀ n ∈ S k, ∃ F : Finset ℕ, #F ≤ B ∧ ∑ i ∈ F, 2^i = n) ∧
  ∀ b, IsSemilinearSet (names S b)

lemma Named.union {D : Type} [Finite D] {S : D → ℕ → Set ℕ} (h : ∀ d, Named (S d)) :
    Named fun k => ⋃ d, S d k := by
  have := Fintype.ofFinite D
  constructor
  · choose B hB using fun d => (h d).1
    refine ⟨univ.sup B,fun k n hn => ?_⟩
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hn
    obtain ⟨F,hF,e⟩ := hB d k n hd
    exact ⟨F,hF.trans (le_sup (mem_univ d)),e⟩
  · intro b
    have : names (fun k => ⋃ d, S d k) b = ⋃ d, names (S d) b := by
      ext z
      simp only [names,Set.mem_ofPred_eq,Set.mem_iUnion]
      tauto
    rw [this]
    exact .iUnion fun d => (h d).2 b

private lemma digits_inj {E F : Finset ℕ} (h : ∑ i ∈ E, 2^i = ∑ i ∈ F, 2^i) : E = F :=
  CliqueCounts.Digits.unique h

/-- The sizes named by semilinear sets are counted by a quasi-polynomial. -/
theorem Named.quasi {S : ℕ → Set ℕ} (h : Named S) (fin : ∀ k, (S k).Finite) :
    IsQuasi fun k => ((S k).ncard : ℚ) := by
  obtain ⟨⟨B,hB⟩,hs⟩ := h
  let w (b : ℕ) : Vec (Option (Fin b)) →+ ℕ := coord none
  let v (b : ℕ) (z : Vec (Option (Fin b))) : ℕ := ∑ i, 2^z (some i)
  have v_image {b : ℕ} {z : Vec (Option (Fin b))} (hz : StrictMono fun i => z (some i)) :
      ∑ i ∈ univ.image (fun i => z (some i)), 2^i = v b z := by
    rw [sum_image hz.injective.injOn]
  have inj (b k : ℕ) : Set.InjOn (v b) (slice (w b) (names S b) k) := by
    rintro y ⟨hy,ky⟩ z ⟨hz,kz⟩ e
    have := digits_inj ((v_image hy.1).trans (e.trans (v_image hz.1).symm))
    have h2 : (fun i => y (some i)) = fun i => z (some i) := by
      apply (StrictMono.range_inj_of_wellFoundedLT hy.1 hz.1).mp
      have := congrArg (fun F : Finset ℕ => (F : Set ℕ)) this
      simpa using this
    funext i
    cases i with
    | none => exact ky.trans kz.symm
    | some i => exact congrFun h2 i
  have maps (b k : ℕ) : v b '' slice (w b) (names S b) k ⊆ S k := by
    rintro _ ⟨z,⟨hz,rfl⟩,rfl⟩
    exact hz.2
  have thin (b : ℕ) : Thin (w b) (names S b) := fun k =>
    Set.Finite.of_finite_image ((fin k).subset (maps b k)) (inj b k)
  have total (n : ℕ) : IsQuasi fun k => ∑ b ∈ range n, count (w b) (names S b) k := by
    induction n with
    | zero => simpa using IsQuasi.zero
    | succ n ih =>
      simp only [sum_range_succ]
      exact ih.add (semilinear_quasi (hs n) (thin n))
  refine (total (B+1)).congr (.of_forall fun k => ?_)
  have cover : S k = ⋃ b ∈ range (B+1), v b '' slice (w b) (names S b) k := by
    ext n
    constructor
    · intro hn
      obtain ⟨F,hF,rfl⟩ := hB k n hn
      simp only [Set.mem_iUnion,mem_range,exists_prop]
      let z : Vec (Option (Fin #F)) := fun i => i.elim k (F.orderEmbOfFin rfl)
      have hz : StrictMono fun i => z (some i) := (F.orderEmbOfFin rfl).strictMono
      have e : v _ z = ∑ i ∈ F, 2^i := by
        rw [← v_image hz]
        congr 1
        change univ.image (F.orderEmbOfFin rfl) = F
        ext i
        simp
      exact ⟨#F,by omega,z,⟨⟨hz,by change v _ z ∈ S k; rwa [e]⟩,rfl⟩,e⟩
    · intro hn
      simp only [Set.mem_iUnion,exists_prop] at hn
      obtain ⟨b,_,hn⟩ := hn
      exact maps b k hn
  have dis : (range (B+1) : Set ℕ).PairwiseDisjoint fun b => v b '' slice (w b) (names S b) k := by
    intro b _ c _ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y,⟨hy,_⟩,rfl⟩ ⟨z,⟨hz,_⟩,e⟩
    have := congrArg card (digits_inj ((v_image hy.1).trans (e.symm.trans (v_image hz.1).symm)))
    rw [card_image_of_injective _ hy.1.injective,card_image_of_injective _ hz.1.injective] at this
    exact hne (by simpa using this)
  have eq : (S k).ncard = ∑ b ∈ range (B+1), (slice (w b) (names S b) k).ncard := by
    calc
      (S k).ncard = (⋃ b ∈ range (B+1), v b '' slice (w b) (names S b) k).ncard := by rw [← cover]
      _ = ∑ b ∈ range (B+1), (v b '' slice (w b) (names S b) k).ncard := by
        have e1 (b) : v b '' slice (w b) (names S b) k =
            (((fin k).subset (maps b k)).toFinset : Set ℕ) := by simp
        rw [show (⋃ b ∈ range (B+1), v b '' slice (w b) (names S b) k) =
          ((range (B+1)).biUnion fun b => ((fin k).subset (maps b k)).toFinset : Finset ℕ) by
            simp]
        rw [Set.ncard_coe_finset,card_biUnion]
        · exact sum_congr rfl fun b _ => by
            rw [Set.ncard_eq_toFinset_card _ ((fin k).subset (maps b k))]
        · intro b hb c hc hne
          have d := dis hb hc hne
          simp only [Function.onFun] at d ⊢
          rwa [← disjoint_coe,← e1,← e1]
      _ = _ := sum_congr rfl fun b _ => (inj b k).ncard_image
  rw [eq]
  push_cast
  rfl

/-- The sizes given by one shape: a sum of powers of two with exponents affine in `μ`. -/
def shaped {κ ℓ : Type} (I : Finset ℓ) (o : ℓ → ℕ) (f : ℓ → (Vec κ →+ ℕ)) (c : ℕ) (g : Vec κ →+ ℕ)
    (α : ℝ) (k : ℕ) : Set ℕ :=
  {n | ∃ μ, c + g μ = k ∧ n = ∑ i ∈ I, 2^(o i + f i μ) ∧ α*2^k ≤ (n:ℝ)}

theorem shaped_named {κ ℓ : Type} [Finite κ] (I : Finset ℓ) (o : ℓ → ℕ) (f : ℓ → (Vec κ →+ ℕ))
    (c : ℕ) (g : Vec κ →+ ℕ) (α : ℝ) (le : ∀ i μ, f i μ ≤ g μ) : Named (shaped I o f c g α) := by
  constructor
  · refine ⟨#I,?_⟩
    rintro k n ⟨μ,_,rfl,_⟩
    exact few_digits _ rfl _
  intro b
  let dense : Set (Vec κ) := {μ | α*2^(c + g μ) ≤ ((∑ i ∈ I, 2^(o i + f i μ) : ℕ) : ℝ)}
  have hd : IsSemilinearSet dense := by
    rw [← compl_compl dense]
    refine IsSemilinearSet.compl (upper_semilinear fun x hx y => ?_)
    have hx : ((∑ i ∈ I, 2^(o i + f i x) : ℕ) : ℝ) < α*2^(c + g x) := not_le.mp hx
    change ¬(α*2^(c + g (x+y)) ≤ ((∑ i ∈ I, 2^(o i + f i (x+y)) : ℕ) : ℝ))
    rw [not_le]
    calc
      ((∑ i ∈ I, 2^(o i + f i (x+y)) : ℕ) : ℝ) ≤ ((∑ i ∈ I, 2^(o i + f i x) : ℕ) : ℝ)*2^g y := by
        push_cast
        rw [sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [← pow_add,map_add,← add_assoc]
        exact pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (Nat.add_le_add_left (le i y) _)
      _ < α*2^(c + g x)*2^g y := mul_lt_mul_of_pos_right hx (show (0:ℝ) < 2^g y by positivity)
      _ = α*2^(c + g (x+y)) := by rw [map_add,← add_assoc,pow_add (2:ℝ) (c+g x),mul_assoc]
  let Ω := Option (Fin b) ⊕ κ
  let e : Fin b ⊕ ℓ → (Vec Ω →+ ℕ) := Sum.elim (fun i => coord (.inl (some i)))
    (fun i => (f i).comp (pull Sum.inr))
  have h1 : IsSemilinearSet {z : Vec Ω | ∑ i : Fin b, 2^z (.inl (some i)) =
      ∑ i ∈ I, 2^(o i + f i (pull Sum.inr z))} := by
    have := powers_semilinear e _ (S := univ.map .inl) (T := I.map .inr) rfl
      (by rw [disjoint_left]; simp) (Sum.elim 0 o)
    simpa [e] using this
  have h2 : IsSemilinearSet {z : Vec Ω | c + g (pull Sum.inr z) = z (.inl none)} := by
    have := equal_semilinear (ι := Ω) c 0 (g.comp (pull Sum.inr)) (coord (.inl none))
    simpa using this
  have h3 : IsSemilinearSet {z : Vec Ω | pull Sum.inr z ∈ dense} := hd.preimage (pull Sum.inr)
  have h4 := ((h1.inter h2).inter h3).proj' (p := fun (z : Vec (Option (Fin b))) (μ : Vec κ) =>
    (∑ i : Fin b, 2^z (some i) = ∑ i ∈ I, 2^(o i + f i μ) ∧ c + g μ = z none) ∧ μ ∈ dense)
  have h5 : IsSemilinearSet {z : Vec (Option (Fin b)) | StrictMono fun i => z (some i)} := by
    have : {z : Vec (Option (Fin b)) | StrictMono fun i => z (some i)} =
        ⋂ i : Fin b, ⋂ j : Fin b, {z | i < j → z (some i) < z (some j)} := by
      ext z
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,StrictMono]
    rw [this]
    refine .iInter fun i => .iInter fun j => ?_
    by_cases h : i < j
    · have := less_semilinear (ι := Option (Fin b)) 1 0 (coord (some i)) (coord (some j))
      simpa [h,Nat.lt_iff_add_one_le,add_comm] using this
    · simp [h,IsSemilinearSet.univ]
  convert h5.inter h4 using 1
  ext z
  simp only [names,shaped,Set.mem_ofPred_eq,Set.mem_inter_iff]
  refine and_congr_right fun _ => exists_congr fun μ => ?_
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨⟨h2,h1⟩,?_⟩
    change α*2^(c + g μ) ≤ _
    rwa [h1,← h2]
  · rintro ⟨⟨h2,h1⟩,h3⟩
    refine ⟨h1,h2,?_⟩
    rw [h2,← h1]
    exact h3

end CubeSections.Quasi
