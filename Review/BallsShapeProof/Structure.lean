module

public import Review.BallsShapeProof.Strip

@[expose] public section

/-! The two short spaces of a difference of small rank. -/

noncomputable section
namespace BallsShape
open Finset Module
open scoped Classical
open BallsFill BallsEnt

variable {n : ℕ}

def sgn (a : Fin 3) : ℝ := if a = 0 then 0 else if a = 1 then 1 else -1

def Tern (v : Fin n → ℝ) : Prop := ∀ i, ∃ a, v i = sgn a

def supp (v : Fin n → ℝ) : Finset (Fin n) := univ.filter fun i => v i ≠ 0

/-- A vector with at most K nonzero entries. -/
def vec {K : ℕ} (π : Fin K → Fin n × Fin 3) : Fin n → ℝ := fun i => ∑ m, if (π m).1 = i then sgn (π m).2 else 0

lemma exists_vec {K : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) (hv : Tern v) (hK : #(supp v) ≤ K) : ∃ π : Fin K → Fin n × Fin 3, vec π = v := by
  choose s hs using hv
  let e := (supp v).equivFin
  refine ⟨fun m => if h : m.1 < #(supp v) then ((e.symm ⟨m.1, h⟩).1, s (e.symm ⟨m.1, h⟩).1) else (⟨0, hn⟩, 0), ?_⟩
  funext i
  unfold vec
  by_cases hi : i ∈ supp v
  · let m0 : Fin K := ⟨(e ⟨i, hi⟩).1, (e ⟨i, hi⟩).2.trans_le hK⟩
    rw [Finset.sum_eq_single m0]
    · have h : m0.1 < #(supp v) := (e ⟨i, hi⟩).2
      have h2 : e.symm ⟨m0.1, h⟩ = ⟨i, hi⟩ := by simp [m0]
      simp only [h, dite_true, h2, ite_true]
      exact (hs i).symm
    · intro m _ hm
      by_cases h : m.1 < #(supp v)
      · simp only [h, dite_true]
        rw [ite_eq_right]
        intro h3
        apply hm
        have h4 : e.symm ⟨m.1, h⟩ = ⟨i, hi⟩ := Subtype.ext h3
        have h5 := congrArg e h4
        rw [Equiv.apply_symm_apply] at h5
        have h6 : m.1 = (e ⟨i, hi⟩).1 := congrArg Fin.val h5
        exact Fin.ext h6
      · simp [h, sgn]
    · intro h; exact absurd (mem_univ _) h
  · have h0 : v i = 0 := by
      by_contra h; exact hi (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [h0]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h : m.1 < #(supp v)
    · simp only [h, dite_true]
      rw [ite_eq_right]
      intro h3; exact hi (h3 ▸ (e.symm ⟨m.1, h⟩).2)
    · simp [h, sgn]

abbrev Par (r K n : ℕ) := Fin r → Fin K → Fin n × Fin 3

def space {r K : ℕ} (π : Par r K n) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range fun a => vec (π a))

def psupp {r K : ℕ} (π : Par r K n) : Finset (Fin n) := univ.image fun q : Fin r × Fin K => (π q.1 q.2).1

lemma psupp_card {r K : ℕ} (π : Par r K n) : #(psupp π) ≤ r * K := by
  refine card_image_le.trans ?_; simp

lemma space_off {r K : ℕ} (π : Par r K n) : ∀ u ∈ space π, ∀ i, i ∉ psupp π → u i = 0 := by
  intro u hu i hi
  unfold space at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    refine Finset.sum_eq_zero fun m _ => ite_eq_right fun h => ?_
    exact absurd (mem_image.2 ⟨(a, m), mem_univ _, h⟩) hi
  | zero => rfl
  | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [Pi.smul_apply, hx, smul_zero]

lemma exists_par {r K : ℕ} (hn : 1 ≤ n) {κ : Type} [Finite κ] (v : κ → Fin n → ℝ) (ht : ∀ k, Tern (v k)) (hK : ∀ k, #(supp (v k)) ≤ K)
    (hr : finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ r) : ∃ π : Par r K n, space π = Submodule.span ℝ (Set.range v) := by
  obtain ⟨μ, a, hinj, hsp, hli⟩ := exists_linearIndependent' ℝ v
  have : Finite μ := Finite.of_injective a hinj
  have : Fintype μ := Fintype.ofFinite μ
  have hc : Fintype.card μ ≤ r := by
    rw [← finrank_span_eq_card hli, hsp]; exact hr
  let e := Fintype.equivFin μ
  let w : Fin r → Fin n → ℝ := fun m => if h : m.1 < Fintype.card μ then v (a (e.symm ⟨m.1, h⟩)) else 0
  have hw : ∀ m, ∃ π : Fin K → Fin n × Fin 3, vec π = w m := by
    intro m
    by_cases h : m.1 < Fintype.card μ
    · simp only [w, h, dite_true]; exact exists_vec hn _ (ht _) (hK _)
    · simp only [w, h, dite_false]
      exact exists_vec hn 0 (fun _ => ⟨0, by simp [sgn]⟩) (by simp [supp])
  choose π hπ using hw
  refine ⟨π, ?_⟩
  rw [← hsp]
  unfold space
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    simp only [hπ]
    by_cases h : m.1 < Fintype.card μ
    · simp only [w, h, dite_true]
      exact Submodule.subset_span ⟨_, rfl⟩
    · simp only [w, h, dite_false]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span ⟨⟨(e k).1, (e k).2.trans_le hc⟩, ?_⟩
    simp only [hπ, w, (e k).2, dite_true]
    simp

/-! ### Columns of a matrix of small rank -/

/-- At most r coordinates distinguish the columns. -/
lemma exists_palette {r : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.rank ≤ r) (ht : ∀ i j, ∃ a, D i j = sgn a) :
    ∃ f : Fin n → Fin r → Fin 3, ∀ j j', f j = f j' → ∀ i, D i j = D i j' := by
  choose s hs using ht
  obtain ⟨μ, a, hinj, hsp, hli⟩ := exists_linearIndependent' ℝ D.row
  have : Finite μ := Finite.of_injective a hinj
  have : Fintype μ := Fintype.ofFinite μ
  have hc : Fintype.card μ ≤ r := by
    rw [← finrank_span_eq_card hli, hsp, ← Matrix.rank_eq_finrank_span_row]; exact hD
  let e := Fintype.equivFin μ
  refine ⟨fun j m => if h : m.1 < Fintype.card μ then s (a (e.symm ⟨m.1, h⟩)) j else 0, fun j j' h => ?_⟩
  have h1 : ∀ k, D (a k) j = D (a k) j' := by
    intro k
    have := congrFun h ⟨(e k).1, (e k).2.trans_le hc⟩
    simp only [(e k).2, dite_true] at this
    rw [hs, hs]; simp at this; rw [this]
  intro i
  have h2 : D.row i ∈ Submodule.span ℝ (Set.range (D.row ∘ a)) := by rw [hsp]; exact Submodule.subset_span ⟨i, rfl⟩
  have h3 : ∀ v ∈ Submodule.span ℝ (Set.range (D.row ∘ a)), v j = v j' := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact h1 k
    | zero => rfl
    | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy]
    | smul c x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx]
  exact h3 _ h2

/-- The columns that vanish off I and the rows off I. -/
lemma dims_add {D : Matrix (Fin n) (Fin n) ℝ} (I J : Finset (Fin n)) (h0 : ∀ i, i ∉ I → ∀ j, j ∉ J → D i j = 0) :
    finrank ℝ (Submodule.span ℝ (Set.range fun j : {j // j ∉ J} => D.col j.1)) +
      finrank ℝ (Submodule.span ℝ (Set.range fun i : {i // i ∉ I} => D.row i.1)) ≤ D.rank := by
  let C : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range D.col)
  let π : (Fin n → ℝ) →ₗ[ℝ] ({i // i ∉ I} → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have hC : finrank ℝ C = D.rank := D.finrank_span_range_col
  have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict C)
  have h2 : finrank ℝ (LinearMap.range (π.domRestrict C)) = finrank ℝ (Submodule.span ℝ (Set.range fun i : {i // i ∉ I} => D.row i.1)) := by
    let M : Matrix {i // i ∉ I} (Fin n) ℝ := Matrix.of fun i j => D i.1 j
    have e1 : LinearMap.range (π.domRestrict C) = Submodule.span ℝ (Set.range M.col) := by
      have : LinearMap.range (π.domRestrict C) = C.map π := by
        ext w; simp only [LinearMap.mem_range, Submodule.mem_map]
        constructor
        · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
      rw [this, Submodule.map_span, ← Set.range_comp]; rfl
    rw [e1, M.finrank_span_range_col, Matrix.rank_eq_finrank_span_row]; rfl
  have h3 : finrank ℝ (Submodule.span ℝ (Set.range fun j : {j // j ∉ J} => D.col j.1)) ≤ finrank ℝ (LinearMap.ker (π.domRestrict C)) := by
    rw [← Submodule.finrank_map_subtype_eq C (LinearMap.ker (π.domRestrict C))]
    refine Submodule.finrank_mono ?_
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨D.col j.1, Submodule.subset_span ⟨j.1, rfl⟩⟩, funext fun i => h0 i.1 i.2 j.1 j.2, rfl⟩
  omega

/-! ### Long columns -/

lemma diff_val (X Y : Table n) (i j : Fin n) : difference Y X i j = (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0 := rfl

lemma diff_tern (X Y : Table n) (i j : Fin n) : ∃ a, difference Y X i j = sgn a := by
  rw [diff_val]
  rcases h1 : Y i j <;> rcases h2 : X i j
  · exact ⟨0, by simp [sgn]⟩
  · exact ⟨2, by simp [sgn]⟩
  · exact ⟨1, by simp [sgn]⟩
  · exact ⟨0, by simp [sgn]⟩

lemma diff_col (X Y : Table n) (j : Fin n) : (fun i => difference Y X i j) = dif (cw Y j) (cw X j) := rfl

lemma diff_row (X Y : Table n) (i : Fin n) : (fun j => difference Y X i j) = dif (Y i) (X i) := rfl

def long (K : ℕ) (X Y : Table n) : Finset (Fin n) := univ.filter fun j => K < #(supp fun i => difference Y X i j)

lemma long_card {r K k : ℕ} {γ η p : ℝ} (hη : 0 ≤ η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) (hKk : K ≤ k) {X Y : Table n} (hX : Pat k γ p X)
    (hr : (difference Y X).rank ≤ r) : (#(long K X Y) : ℝ) ≤ 3 ^ r * (n * ((1 - η) ^ K + γ)) := by
  obtain ⟨f, hf⟩ := exists_palette _ hr (diff_tern X Y)
  have e : #(long K X Y) = ∑ t : Fin r → Fin 3, #{j ∈ long K X Y | f j = t} :=
    Finset.card_eq_sum_card_fiberwise (fun j _ => mem_coe.2 (mem_univ _))
  have hcol : ∀ t : Fin r → Fin 3, (#{j ∈ long K X Y | f j = t} : ℝ) ≤ n * ((1 - η) ^ K + γ) := by
    intro t
    rcases Finset.eq_empty_or_nonempty {j ∈ long K X Y | f j = t} with h | ⟨j0, hj0⟩
    · obtain h2 | h2 := Nat.eq_zero_or_pos n
      · subst h2; rw [h]; simp
      have hγ : 0 ≤ (1 - η) ^ K + γ := by
        have h3 := hX ∅ (by simp) (fun _ => true)
        have h4 : 0 ≤ γ * n := (abs_nonneg _).trans h3
        have h5 : (0 : ℝ) < n := by exact_mod_cast h2
        have h6 : 0 ≤ γ := nonneg_of_mul_nonneg_left h4 h5
        have : 0 ≤ (1 - η) ^ K := pow_nonneg (by linarith) K
        linarith
      rw [h]; simp only [card_empty, Nat.cast_zero]; positivity
    · obtain ⟨hl, hft⟩ := mem_filter.1 hj0
      obtain ⟨A, hA, hAK⟩ := Finset.exists_subset_card_eq (mem_filter.1 hl).2.le
      have h3 := (abs_le.1 (hX A (by omega) (fun i => decide (difference Y X i j0 = -1)))).2
      have h4 : ∏ i ∈ A, bit p (decide (difference Y X i j0 = -1)) ≤ (1 - η) ^ K := by
        rw [← hAK, ← prod_const]
        refine Finset.prod_le_prod₀ (fun i _ => bit_nonneg (by linarith) (by linarith) _) fun i _ => ?_
        unfold bit; split_ifs <;> linarith
      have h5 : #{j ∈ long K X Y | f j = t} ≤ #{j | ∀ i ∈ A, X i j = decide (difference Y X i j0 = -1)} := by
        refine Finset.card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩
        have h6 := hf j j0 ((mem_filter.1 hj).2.trans hft.symm) i
        rw [← h6]
        have h7 : difference Y X i j ≠ 0 := by rw [h6]; exact (mem_filter.1 (hA hi)).2
        revert h7
        rw [diff_val]
        rcases h8 : Y i j <;> rcases h9 : X i j <;> simp <;> norm_num
      have h5' : (#{j ∈ long K X Y | f j = t} : ℝ) ≤ #{j | ∀ i ∈ A, X i j = decide (difference Y X i j0 = -1)} := by exact_mod_cast h5
      have h8 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
      linarith
  rw [e]; push_cast
  refine (Finset.sum_le_card_nsmul _ _ _ fun t _ => hcol t).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]; congr 1; simp

end BallsShape
