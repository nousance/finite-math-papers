module

public import Review.CubeSectionProof.Sparsity

@[expose] public section
/-!
# How many integer vectors can be distinguished by parity?

Suppose any two letters admit some real linear functional whose
difference on them is ±1 and whose differences on all letters are
integers. Encode words by successive doubling in each coordinate.
With r coordinates, injectivity for every word length gives at most
2^r letters. No assumption of integral coefficients is needed.
-/
noncomputable section
namespace CubeSections.Packing
open Finset
open scoped Classical

variable {ι α : Type*} {m K : ℕ}

def eval (u : Finset ι) (a : ι → ℝ) (v : ι → ℕ) := ∑ i ∈ u, a i * v i

def word (v : α → ι → ℕ) (w : Fin m → α) (i : ι) := ∑ j, 2^j.val * v (w j) i

lemma shift (v : α → ι → ℕ) (w : Fin (m+1) → α) (i : ι) :
    word v w i = v (w 0) i + 2*word v (fun j : Fin m => w j.succ) i := by
  unfold word
  rw [Fin.sum_univ_succ,mul_sum]
  simp [pow_succ',mul_assoc]

lemma bounded {v : α → ι → ℕ} {i : ι} (hp : 0 < K) (hv : ∀ x, v x i ≤ K)
    (w : Fin m → α) : word v w i < K*2^m := by
  suffices h : word v w i + K ≤ K*2^m by omega
  induction m with
  | zero => simp [word]
  | succ m ih =>
    rw [shift,pow_succ,← mul_assoc]
    have := ih (fun j => w j.succ)
    have := hv (w 0)
    omega

private lemma next (u : Finset ι) (a : ι → ℝ) (v : α → ι → ℕ) (w : Fin (m+1) → α) :
    eval u a (word v w) =
      eval u a (v (w 0)) + 2 * eval u a (word v (fun j : Fin m => w j.succ)) := by
  unfold eval
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [shift]
  push_cast
  ring

def Integral (u : Finset ι) (v : α → ι → ℕ) (a : ι → ℝ) :=
  ∀ x y, ∃ z : ℤ, eval u a (v x) - eval u a (v y) = z

def Distinguishes (u : Finset ι) (v : α → ι → ℕ) :=
  ∀ x y, x ≠ y → ∃ a, Integral u v a ∧
    (eval u a (v x) - eval u a (v y) = 1 ∨ eval u a (v x) - eval u a (v y) = -1)

private lemma integral_word {u : Finset ι} {v : α → ι → ℕ} {a : ι → ℝ} (ha : Integral u v a)
    (w z : Fin m → α) : ∃ j : ℤ, eval u a (word v w) - eval u a (word v z) = j := by
  induction m with
  | zero => exact ⟨0,by simp [eval,word]⟩
  | succ m ih =>
    obtain ⟨j,hj⟩ := ha (w 0) (z 0)
    obtain ⟨l,hl⟩ := ih (fun i => w i.succ) (fun i => z i.succ)
    refine ⟨j+2*l,?_⟩
    rw [next,next]
    push_cast
    linarith

lemma injective {u : Finset ι} {v : α → ι → ℕ} (h : Distinguishes u v)
    (w z : Fin m → α) (he : ∀ i ∈ u, word v w i = word v z i) : w = z := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have eq : w 0 = z 0 := by
      by_contra hne
      obtain ⟨a,ha,hpair⟩ := h _ _ hne
      obtain ⟨j,hj⟩ := integral_word ha (fun i : Fin m => w i.succ) (fun i => z i.succ)
      have ht : eval u a (word v w) = eval u a (word v z) :=
        sum_congr rfl fun i hi => by rw [he i hi]
      rw [next,next] at ht
      rcases hpair with hh|hh
      · have hz : 2*(j:ℝ) = -1 := by linarith
        have : 2*j = -1 := by exact_mod_cast hz
        omega
      · have hz : 2*(j:ℝ) = 1 := by linarith
        have : 2*j = 1 := by exact_mod_cast hz
        omega
    have tail : (fun i : Fin m => w i.succ) = fun i => z i.succ := by
      apply ih
      intro i hi
      have hh := he i hi
      rw [shift,shift,eq] at hh
      omega
    funext i
    exact Fin.cases eq (congrFun tail) i

private lemma remove_constant {a b c : ℕ} (hb : 0 < b)
    (h : ∀ m : ℕ, a^m ≤ c*b^m) : a ≤ b := by
  by_contra! ha
  have growth (m : ℕ) : (b+m)*b^m ≤ (b+1)^(m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      apply le_trans _ (Nat.mul_le_mul_right (b+1) ih)
      rw [pow_succ]
      nlinarith [Nat.zero_le (m*b^m)]
  have hx := (growth (c*b)).trans ((Nat.pow_le_pow_left ha _).trans (h (c*b+1)))
  rw [pow_succ,mul_comm (b^(c*b)),← mul_assoc] at hx
  have := Nat.le_of_mul_le_mul_right hx (pow_pos hb _)
  omega

theorem card_bound [Fintype α] {u : Finset ι} {v : α → ι → ℕ} (hp : 0 < K)
    (hv : ∀ x, ∀ i ∈ u, v x i ≤ K) (h : Distinguishes u v) :
    Fintype.card α ≤ 2^#u := by
  apply remove_constant (c := K^#u) (Nat.two_pow_pos _)
  intro m
  let f : (Fin m → α) → ↥u → Fin (K*2^m) := fun w i =>
    ⟨word v w i, bounded hp (fun x => hv x _ i.property) w⟩
  have hi : Function.Injective f :=
    fun w z e => injective h w z (fun i hi => congrArg Fin.val (congrFun e ⟨i,hi⟩))
  have hs := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    Fintype.card_fin,mul_pow,← pow_mul,Nat.mul_comm m, pow_mul] at hs
  exact hs

end CubeSections.Packing
