module

public import Review.MarginTailProof.Moment

@[expose] public section

/-! # Orthogonality on the affine set of lifts -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginCost MarginGain
open scoped Classical ComplexConjugate

abbrev Word (n : ℕ) := Fin n → Bool
abbrev OddIndex (k : ℕ) := Fin (2 ^ k)

variable {n d s h k m : ℕ}

def multiplier (z : OddIndex k) := 2 * z.val + 1

def residue (u : Point n s) (x : Word n) := freq u x - u none

def character (u : Point n s) (x : Word n) (z : OddIndex k) :=
  e (multiplier z • ZMod.toAddCircle (residue u x))

def signVal (i : Slots m) (a : ZMod (2 ^ s)) : ZMod (2 ^ s) :=
  Sum.elim (fun _ => a) (fun _ => -a) i

/-- A combination of the incidence rows with signed odd coefficients,
evaluated on one balanced direction. -/
def test (x : Slots m → Word n) (z : Slots m → OddIndex k) (w : Lift n) : ZMod (2 ^ (k + 1)) :=
  ∑ i, signVal i (multiplier (z i) • residue (reduce (k + 1) w) (x i))

def delta (h s : ℕ) (w : Lift n) : Point n s := reduce s ((2 ^ h : ℕ) • w)

lemma delta_mem {w : Lift n} (hw : Balanced d w) (h s : ℕ) : delta h s w ∈ plane n d s := by
  apply in_plane
  unfold Balanced at *
  simp only [Pi.smul_apply, nsmul_eq_mul, ← mul_sum]
  rw [mul_left_comm, hw, mul_left_comm]

lemma cut_delta (hs : h ≤ s) (w : Lift n) : cut h (delta h s w) = 0 := by
  rw [delta, cut_reduce hs]
  funext i
  simp only [reduce, Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
    Pi.zero_apply]

lemma add_plane {u v : Point n s} (hu : u ∈ plane n d s) (hv : v ∈ plane n d s) :
    u + v ∈ plane n d s := by
  obtain ⟨x, hx, rfl⟩ := mem_points.1 hu
  obtain ⟨y, hy, rfl⟩ := mem_points.1 hv
  exact mem_points.2 ⟨x + y, (hyperplane n d).add_mem hx hy,
    funext fun i => by simp⟩

lemma neg_plane {u : Point n s} (hu : u ∈ plane n d s) : -u ∈ plane n d s := by
  obtain ⟨x, hx, rfl⟩ := mem_points.1 hu
  exact mem_points.2 ⟨-x, (hyperplane n d).neg_mem hx, funext fun i => by simp⟩

lemma add_cell {v : Point n h} {u b : Point n (s + 1)}
    (hu : u ∈ cell ∅ d v) (hb : b ∈ plane n d (s + 1)) (h0 : cut h b = 0) (hs : h ≤ s + 1) :
    u + b ∈ cell ∅ d v := by
  obtain ⟨r, hc⟩ := mem_filter.1 hu
  refine mem_filter.2 ⟨mem_sdiff.2 ⟨add_plane (mem_sdiff.1 r).1 hb, notMem_empty _⟩, ?_⟩
  rw [← hc]
  have eq : cut h (u + b) = cut h u + cut h b := by
    funext i
    exact map_add (ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2 ^ h))) _ _
  rw [eq, h0, add_zero]

lemma sum_delta {w : Lift n} (hs : h ≤ s + 1) (v : Point n h) (hw : Balanced d w)
    (f : Point n (s + 1) → ℂ) :
    ∑ u ∈ cell ∅ d v, f (u + delta h (s + 1) w) = ∑ u ∈ cell ∅ d v, f u := by
  let b := delta h (s + 1) w
  have bp : b ∈ plane n d (s + 1) := delta_mem hw _ _
  have bh : cut h b = 0 := cut_delta hs w
  have bneg : cut h (-b) = 0 := by
    rw [← neg_zero, ← bh]
    funext i
    exact map_neg (ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2 ^ h))) _
  exact sum_bij' (fun u _ => u + b) (fun u _ => u + -b)
    (fun _ hu => add_cell hu bp bh hs) (fun _ hu => add_cell hu (neg_plane bp) bneg hs)
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => rfl)

lemma residue_add (u v : Point n s) (x : Word n) :
    residue (u + v) x = residue u x + residue v x := by
  have f : freq (u + v) x = freq u x + freq v x := by
    unfold freq
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases x i <;> simp
  unfold residue
  rw [f, Pi.add_apply]; abel

lemma char_add (u v : Point n s) (x : Word n) (z : OddIndex k) :
    character (u + v) x z = character u x z * character v x z := by
  simp only [character, residue_add, map_add, smul_add, e_add]

lemma residue_reduce (w : Lift n) (s : ℕ) (x : Word n) :
    residue (reduce s w) x =
      red s ((∑ i, if x i then w (some i) else 0) - w none) := by
  rw [map_sub, map_sum]
  unfold residue freq reduce
  congr 1
  apply sum_congr rfl
  intro i _
  cases x i <;> simp

lemma circle_delta (hk : h + (k + 1) = s + 1) (w : Lift n) (x : Word n) :
    ZMod.toAddCircle (residue (delta h (s + 1) w) x) =
      ZMod.toAddCircle (residue (reduce (k + 1) w) x) := by
  unfold delta
  rw [residue_reduce, residue_reduce]
  let a := (∑ i, if x i then w (some i) else 0) - w none
  have eq : (∑ i, if x i then ((2 ^ h : ℕ) • w) (some i) else 0) - ((2 ^ h : ℕ) • w) none =
      (2 ^ h : ℕ) • a := by
    unfold a
    simp only [Pi.smul_apply, smul_sub, smul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    cases x i <;> simp
  rw [eq, map_nsmul, nsmul_eq_mul']
  have z := lift_phase (by omega : k + 1 ≤ s + 1) a 1
  rw [show s + 1 - (k + 1) = h by omega, mul_one, Nat.cast_one, mul_one] at z
  exact z

lemma char_signed (u : Point n s) (x : Word n) (z : OddIndex k) (i : Slots m) :
    signed i (character u x z) = e (ZMod.toAddCircle (signVal i (multiplier z • residue u x))) := by
  cases i with
  | inl j => simp only [signed, signVal, Sum.elim_inl, character, map_nsmul]
  | inr j =>
    simp only [signed, signVal, Sum.elim_inr, character, map_neg, map_nsmul, e_neg]
    exact (eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact e_conj _))

lemma char_shift (hk : h + (k + 1) = s + 1) (u : Point n (s + 1)) (w : Lift n)
    (x : Word n) (z : OddIndex k) :
    character (u + delta h (s + 1) w) x z =
      character u x z * character (reduce (k + 1) w) x z := by
  rw [char_add]
  unfold character
  rw [circle_delta hk]

def summand {A : Type} (word : A → Word n) (y : Fin n → T)
    (u : Point n s) (a : A) (z : OddIndex k) := atom (word a) y * character u (word a) z

lemma summand_norm {A : Type} (word : A → Word n) (y : Fin n → T)
    (u : Point n s) (a : A) (z : OddIndex k) : ‖summand word y u a z‖ = 1 := by
  simp [summand, character, atom_norm, e_norm]

lemma signed_mul (i : Slots m) (x y : ℂ) : signed i (x * y) = signed i x * signed i y := by
  cases i <;> simp [signed]

theorem orthogonal {A : Type} (word : A → Word n) (y : Fin n → T)
    (hk : h + (k + 1) = s + 1) (v : Point n h) (x : Slots m → A) (z : Slots m → OddIndex k)
    (w : Lift n) (hw : Balanced d w) (ne : test (word ∘ x) z w ≠ 0) :
    ∑ u ∈ cell (∅ : Finset (Point n (s + 1))) d v, term (summand word y) x z u = 0 := by
  let F : Point n (s + 1) → ℂ := term (summand word y) x z
  let b := e (ZMod.toAddCircle (test (word ∘ x) z w))
  have nb : b ≠ 1 := fun h => ne (ZMod.toAddCircle_eq_zero.1 (e_eq_one h))
  have eq (u : Point n (s + 1)) : F (u + delta h (s + 1) w) = F u * b := by
    unfold F term b test
    rw [map_sum, e_sum, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    unfold summand
    rw [char_shift hk, ← mul_assoc, signed_mul, char_signed]
    rfl
  have sum := sum_delta (by omega : h ≤ s + 1) v hw F
  simp_rw [eq] at sum
  rw [← sum_mul] at sum
  exact (mul_eq_zero.1 (show (∑ u ∈ cell ∅ d v, F u) * (b - 1) = 0 by
    rw [mul_sub, sum, mul_one, sub_self])).resolve_right (sub_ne_zero.2 nb)

end MarginPoly.Tail
