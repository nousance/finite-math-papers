module

public import Review.CliqueCountProof.CliqueInterval

@[expose] public section
/-!
# Locating a summand below each binary digit

If at most 2^w powers of two sum to an integer with bit j set,
one summand has its exponent in [j-w,j]. No uniqueness of the
original exponents is assumed.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

def binarySum (E : Finset ℕ) := ∑ e ∈ E, (2:ℕ)^e
def Separated (E : Finset ℕ) (gap : ℕ) :=
  ∀ i ∈ E, ∀ j ∈ E, i < j → i+gap < j

namespace Digits
variable {ι : Type*} {E : Finset ℕ} {j w : ℕ}

private lemma low_sum (A : Finset ι) (f : ι → ℕ) (j : ℕ) :
    (∑ x ∈ A, 2^(f x)) % 2^(j+1) =
      (∑ x ∈ A with f x ≤ j, 2^(f x)) % 2^(j+1) := by
  have hd : 2^(j+1) ∣ ∑ x ∈ A with ¬ f x ≤ j, (2:ℕ)^f x :=
    dvd_sum fun x hx => pow_dvd_pow _ (Nat.lt_of_not_ge (mem_filter.mp hx).2)
  obtain ⟨m,he⟩ := hd
  rw [← sum_filter_add_sum_filter_not A (fun x => f x ≤ j) (fun x => (2:ℕ)^f x),he,
    Nat.add_mul_mod_self_left]

private lemma geom (n : ℕ) : (∑ i ∈ range n, (2:ℕ)^i) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

theorem large {a : ℕ} (hj : j ∈ E) (ha : a ∈ E) (hne : a ≠ j) :
    2^j < binarySum E := by
  rw [binarySum,← add_sum_erase _ _ hj]
  exact Nat.lt_add_of_pos_right (sum_pos (fun _ _ => Nat.two_pow_pos _)
    ⟨a,mem_erase.mpr ⟨hne,ha⟩⟩)

theorem bit (hj : j ∈ E) : 2^j ≤ binarySum E % 2^(j+1) := by
  have sub : E.filter (· ≤ j) ⊆ range (j+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  have ht : (∑ i ∈ E with i ≤ j, (2:ℕ)^i) < 2^(j+1) :=
    (sum_le_sum_of_subset sub).trans_lt (by have := geom (j+1); omega)
  rw [binarySum,low_sum E (fun x => x) j,Nat.mod_eq_of_lt ht]
  exact single_le_sum (f := fun i => (2:ℕ)^i) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨hj,le_rfl⟩)

lemma bounded (h : E ⊆ range j) : binarySum E < 2^j :=
  (sum_le_sum_of_subset h).trans_lt (by have := geom j; omega)

lemma bit_iff : j ∈ E ↔ 2^j ≤ binarySum E % 2^(j+1) := by
  refine ⟨bit,fun h => ?_⟩
  by_contra hn
  have hs : E.filter (· ≤ j) ⊆ range j := by
    intro i hi
    obtain ⟨hi,hij⟩ := mem_filter.mp hi
    exact mem_range.mpr (lt_of_le_of_ne hij (fun e => hn (e ▸ hi)))
  rw [binarySum,low_sum E (fun x => x) j] at h
  exact (bounded hs).not_ge (h.trans (Nat.mod_le _ _))

theorem unique : Function.Injective binarySum := by
  intro S T eq
  ext j
  rw [bit_iff,bit_iff,eq]

theorem source {A : Finset ι} {f : ι → ℕ} (ha : #A ≤ 2^w)
    (he : (∑ x ∈ A, 2^(f x)) = binarySum E) (hj : j ∈ E) :
    ∃ x ∈ A, f x ≤ j ∧ j ≤ f x + w := by
  have h := bit hj
  rw [← he,low_sum A f j] at h
  replace h := h.trans (Nat.mod_le _ _)
  let S := A.filter (fun x => f x ≤ j)
  have hs : #S ≤ 2^w := (card_filter_le _ _).trans ha
  have ne : S.Nonempty := by
    by_contra! hz
    change 2^j ≤ ∑ x ∈ S, 2^f x at h
    rw [hz,sum_empty] at h
    exact (Nat.two_pow_pos j).not_ge h
  obtain ⟨x,hx,mx⟩ := exists_max_image S f ne
  refine ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,?_⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [add_comm,pow_add]
  have hb := sum_le_card_nsmul S (fun i => 2^f i) ((2:ℕ)^f x)
    (fun i hi => Nat.pow_le_pow_right (by decide) (mx i hi))
  exact h.trans (hb.trans (Nat.mul_le_mul_right _ hs))

variable {A : Finset ι} {f : ι → ℕ} {g : ℕ}

theorem representatives [Nonempty ι] (ha : #A ≤ 2^w)
    (he : (∑ x ∈ A, 2^(f x)) = binarySum E) :
    ∃ r : ℕ → ι, ∀ j ∈ E, r j ∈ A ∧ f (r j) ≤ j ∧ j ≤ f (r j) + w := by
  choose! r hr using fun j (hj : j ∈ E) => source ha he hj
  exact ⟨r,hr⟩

/-- When there are no more summands than separated digits, the matching
is exact and accounts for all summands. -/
theorem exact_image [Nonempty ι] (ha : #A ≤ 2^w) (hc : #A ≤ #E) (hw : w ≤ g)
    (he : (∑ x ∈ A, 2^(f x)) = binarySum E) (hs : Separated E g) :
    A.image f = E ∧ Set.InjOn f A := by
  obtain ⟨r,hr⟩ := representatives ha he
  have hz : Set.InjOn (fun j => f (r j)) E := by
    intro i hi j hj eq
    dsimp only at eq
    have h1 := hr i hi
    have h2 := hr j hj
    rcases lt_trichotomy i j with h|h|h
    · have := hs i hi j hj h; omega
    · exact h
    · have := hs j hj i hi h; omega
  have hinj : Set.InjOn r E := fun _ hi _ hj eq => hz hi hj (congrArg f eq)
  have hA : E.image r = A := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun j hj => (hr j hj).1) (by rw [card_image_iff.mpr hinj]; exact hc)
  rw [← hA,sum_image hinj] at he
  have exact' (j) (hj : j ∈ E) : f (r j) = j := by
    by_contra h
    apply (not_lt_of_ge he.ge)
    unfold binarySum
    apply sum_lt_sum (fun i hi => Nat.pow_le_pow_right (by decide) (hr i hi).2.1)
    exact ⟨j,hj,Nat.pow_lt_pow_right (by decide) (lt_of_le_of_ne (hr j hj).2.1 h)⟩
  have hEq : A.image f = E := by
    rw [← hA,image_image]
    exact (image_congr (g := id) exact').trans image_id
  exact ⟨hEq,card_image_iff.mp (by rw [hEq,← hA,card_image_iff.mpr hinj])⟩

end Digits
end CliqueCounts
