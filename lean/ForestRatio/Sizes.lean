import ForestRatio.Poly
import ForestRatio.Coef
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The two constant totals of Section 3 of the paper

For a finite family of sizes `l i`, `i ∈ S`, let `e_k` be the elementary symmetric polynomials.  `xi` and `eta` are the
two combinations of the `e_k` used as weights.  `I_id` says that a forest with `d + 1` components sends out the constant
`Iout`, `O_id` that a forest with `d + 2` components receives the constant `(d + 1) n ^ 2 A_0`.
-/

set_option linter.unusedSectionVars false

namespace ForestRatio
open Polynomial Finset

variable {ι : Type*} [DecidableEq ι]

/-- `k`-th elementary symmetric polynomial of the `l i`, `i ∈ S`. -/
noncomputable def esy (l : ι → ℚ) (S : Finset ι) (k : ℕ) : ℚ := (gen l S).coeff k

lemma esy_zero (l : ι → ℚ) (S : Finset ι) : esy l S 0 = 1 := gen_coeff_zero l S

lemma esy_succ (l : ι → ℚ) {S : Finset ι} {i : ι} (hi : i ∈ S) (k : ℕ) :
    esy l S (k + 1) = esy l (S.erase i) (k + 1) + l i * esy l (S.erase i) k := by
  rw [esy, gen_erase l hi, coeff_add, coeff_C_mul, coeff_X_mul]; rfl

lemma esy_nonneg {l : ι → ℚ} {S : Finset ι} (h : ∀ i ∈ S, 0 ≤ l i) (k : ℕ) : 0 ≤ esy l S k :=
  gen_coeff_nonneg h k

lemma N1 (l : ι → ℚ) (S : Finset ι) (k : ℕ) :
    ∑ i ∈ S, l i * esy l (S.erase i) k = (k + 1) * esy l S (k + 1) := by
  have h := congrArg (fun p : ℚ[X] => p.coeff k) (derivative_gen l S)
  simp only [coeff_derivative, finsetSum_coeff, coeff_C_mul] at h
  simp only [esy]; rw [← h]; ring

lemma esy_one (l : ι → ℚ) (S : Finset ι) : esy l S 1 = ∑ i ∈ S, l i := by
  have := N1 l S 0
  simp only [esy_zero, mul_one] at this
  rw [this]; simp

lemma N2 (l : ι → ℚ) (S : Finset ι) (k : ℕ) :
    ∑ i ∈ S, l i ^ 2 * esy l (S.erase i) k = (∑ i ∈ S, l i) * esy l S (k + 1) - (k + 2) * esy l S (k + 2) := by
  have h1 := N1 l S (k + 1)
  have h2 : ∑ i ∈ S, l i ^ 2 * esy l (S.erase i) k
      = ∑ i ∈ S, (l i * esy l S (k + 1) - l i * esy l (S.erase i) (k + 1)) :=
    sum_congr rfl fun i hi => by rw [esy_succ l hi]; ring
  rw [h2, sum_sub_distrib, h1, sum_mul]; push_cast; ring

lemma N3 (l : ι → ℚ) (S : Finset ι) (k : ℕ) :
    ∑ i ∈ S, esy l (S.erase i) k = (S.card - k) * esy l S k := by
  cases k with
  | zero => simp [esy_zero]
  | succ k =>
    have h2 : ∑ i ∈ S, esy l (S.erase i) (k + 1)
        = ∑ i ∈ S, (esy l S (k + 1) - l i * esy l (S.erase i) k) :=
      sum_congr rfl fun i hi => by rw [esy_succ l hi]; ring
    rw [h2, sum_sub_distrib, N1, sum_const, nsmul_eq_mul]; push_cast; ring

lemma N4 (l : ι → ℚ) (S : Finset ι) (k : ℕ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, l i * l j * esy l ((S.erase i).erase j) k
      = (k + 1) * (k + 2) * esy l S (k + 2) := by
  have h : ∀ i ∈ S, ∑ j ∈ S.erase i, l i * l j * esy l ((S.erase i).erase j) k
      = (k + 1) * (l i * esy l (S.erase i) (k + 1)) := fun i _ => by
    have := N1 l (S.erase i) k
    rw [mul_left_comm, ← this, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl h, ← mul_sum, N1]; push_cast; ring

lemma N5 (l : ι → ℚ) (S : Finset ι) (k : ℕ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, l i ^ 2 * esy l ((S.erase i).erase j) k
      = (S.card - 1 - k) * ((∑ i ∈ S, l i) * esy l S (k + 1) - (k + 2) * esy l S (k + 2)) := by
  have h : ∀ i ∈ S, ∑ j ∈ S.erase i, l i ^ 2 * esy l ((S.erase i).erase j) k
      = (S.card - 1 - k) * (l i ^ 2 * esy l (S.erase i) k) := fun i hi => by
    rw [← mul_sum, N3, card_erase_of_mem hi, Nat.cast_sub (card_pos.2 ⟨i, hi⟩)]; push_cast; ring
  rw [sum_congr rfl h, ← mul_sum, N2]

lemma esy_eq_zero (l : ι → ℚ) (S : Finset ι) {k : ℕ} (h : S.card < k) : esy l S k = 0 := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at h; omega⟩
    simp [esy, gen, coeff_one]
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [esy_succ l (mem_insert_self i S), erase_insert hi, ih (by omega), ih (by omega)]; ring

/-- `ξ` of the paper for `s = d + 2`, as a function of the sizes of the components not involved. -/
noncomputable def xi (n : ℚ) (d : ℕ) (l : ι → ℚ) (S : Finset ι) : ℚ := ∑ k ∈ range (d + 1), Ak n d k * esy l S k

/-- `η` of the paper for `s = d + 2`. -/
noncomputable def eta (n : ℚ) (d : ℕ) (l : ι → ℚ) (S : Finset ι) : ℚ := ∑ k ∈ range (d + 1), Ck n d k * esy l S k

lemma xi_nonneg {n : ℚ} (hn : 0 < n) (d : ℕ) {l : ι → ℚ} {S : Finset ι} (h : ∀ i ∈ S, 0 ≤ l i) : 0 ≤ xi n d l S :=
  sum_nonneg fun k _ => mul_nonneg (Ak_pos hn d k).le (esy_nonneg h k)

lemma xi_pos {n : ℚ} (hn : 0 < n) (d : ℕ) {l : ι → ℚ} {S : Finset ι} (h : ∀ i ∈ S, 0 ≤ l i) : 0 < xi n d l S :=
  sum_pos' (fun k _ => mul_nonneg (Ak_pos hn d k).le (esy_nonneg h k))
    ⟨0, mem_range.2 (Nat.succ_pos d), by rw [esy_zero, mul_one]; exact Ak_pos hn d 0⟩

lemma eta_nonneg {n : ℚ} (hn : 0 < n) (d : ℕ) {l : ι → ℚ} {S : Finset ι} (h : ∀ i ∈ S, 0 ≤ l i) : 0 ≤ eta n d l S :=
  sum_nonneg fun k _ => mul_nonneg (Ck_nonneg hn d k) (esy_nonneg h k)

/-- What a forest with `d + 2` components receives. -/
def Oin (n : ℚ) (d : ℕ) : ℚ := (d + 1) * n ^ 2 * Ak n d 0

lemma Oin_pos {n : ℚ} (hn : 0 < n) (d : ℕ) : 0 < Oin n d := mul_pos (by positivity) (Ak_pos hn d 0)

/-- Identity (O), written as a sum over ordered pairs of components. -/
lemma O_id (n : ℚ) (d : ℕ) (l : ι → ℚ) (S : Finset ι) (hc : S.card = d + 2) (hs : ∑ i ∈ S, l i = n) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, (l i ^ 2 * xi n d l ((S.erase i).erase j)
      + l i * l j / 2 * (eta n d l ((S.erase i).erase j) - xi n d l ((S.erase i).erase j))) = Oin n d := by
  have h1 : ∑ i ∈ S, ∑ j ∈ S.erase i, (l i ^ 2 * xi n d l ((S.erase i).erase j)
      + l i * l j / 2 * (eta n d l ((S.erase i).erase j) - xi n d l ((S.erase i).erase j)))
      = ∑ k ∈ range (d + 1), (Ak n d k * ∑ i ∈ S, ∑ j ∈ S.erase i, l i ^ 2 * esy l ((S.erase i).erase j) k
        + (Ck n d k - Ak n d k) / 2 * ∑ i ∈ S, ∑ j ∈ S.erase i, l i * l j * esy l ((S.erase i).erase j) k) := by
    simp only [mul_sum]
    rw [sum_add_distrib, sum_comm, sum_comm (s := range (d + 1)), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_comm (s := range (d + 1)), ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [xi, eta, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have h2 : ∀ k ∈ range (d + 1), (Ak n d k * ∑ i ∈ S, ∑ j ∈ S.erase i, l i ^ 2 * esy l ((S.erase i).erase j) k
        + (Ck n d k - Ak n d k) / 2 * ∑ i ∈ S, ∑ j ∈ S.erase i, l i * l j * esy l ((S.erase i).erase j) k)
      = (d + 1 - k : ℚ) * n * Ak n d k * esy l S (k + 1)
        - (d + 1 - (k + 1 : ℕ) : ℚ) * n * Ak n d (k + 1) * esy l S (k + 1 + 1) := fun k hk => by
    have := R1 n (Nat.lt_succ_iff.1 (mem_range.1 hk))
    rw [N4, N5, hs, hc]; push_cast
    linear_combination esy l S (k + 2) * this
  rw [h1, sum_congr rfl h2,
    sum_range_sub' (fun k => (d + 1 - k : ℚ) * n * Ak n d k * esy l S (k + 1)), esy_one, hs, Oin]
  push_cast; ring

/-- What a forest with `d + 1` components sends out. -/
def Iout (n : ℚ) (d : ℕ) : ℚ :=
  (Ak n d 0 * (n - 1) / 2 + Ck n d 0) * n - Ck n d 0 * (d + 1) - Ck n d 1 * d * n

/-- Identity (I). -/
lemma I_id (n : ℚ) (d : ℕ) (l : ι → ℚ) (S : Finset ι) (hc : S.card = d + 1) (hs : ∑ i ∈ S, l i = n) :
    ∑ i ∈ S, (xi n d l (S.erase i) * (l i * (l i - 1) / 2) + eta n d l (S.erase i) * (l i - 1)) = Iout n d := by
  have h1 : ∑ i ∈ S, (xi n d l (S.erase i) * (l i * (l i - 1) / 2) + eta n d l (S.erase i) * (l i - 1))
      = ∑ k ∈ range (d + 1), (Ak n d k / 2 * (∑ i ∈ S, l i ^ 2 * esy l (S.erase i) k
        - ∑ i ∈ S, l i * esy l (S.erase i) k)
        + Ck n d k * (∑ i ∈ S, l i * esy l (S.erase i) k - ∑ i ∈ S, esy l (S.erase i) k)) := by
    simp only [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [xi, eta, sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have h2 : ∀ k ∈ range (d + 1), (Ak n d k / 2 * (∑ i ∈ S, l i ^ 2 * esy l (S.erase i) k
        - ∑ i ∈ S, l i * esy l (S.erase i) k)
        + Ck n d k * (∑ i ∈ S, l i * esy l (S.erase i) k - ∑ i ∈ S, esy l (S.erase i) k))
      = Ak n d k / 2 * ((n - (k + 1)) * esy l S (k + 1) - (k + 2) * esy l S (k + 2))
        + Ck n d k * ((k + 1) * esy l S (k + 1) - (d + 1 - k) * esy l S k) := fun k _ => by
    rw [N1, N2, N3, hs, hc]; push_cast; ring
  rw [h1, sum_congr rfl h2, sum_range_succ']
  have h3 : ∀ k ∈ range d, (Ak n d (k + 1) / 2 * ((n - ((k + 1 : ℕ) + 1)) * esy l S (k + 1 + 1)
        - ((k + 1 : ℕ) + 2) * esy l S (k + 1 + 2))
        + Ck n d (k + 1) * (((k + 1 : ℕ) + 1) * esy l S (k + 1 + 1) - (d + 1 - (k + 1 : ℕ)) * esy l S (k + 1)))
      = ((k + 2) * Ak n d k / 2 * esy l S (k + 2) - (d - k) * Ck n d (k + 1) * esy l S (k + 1))
        - (((k + 1 : ℕ) + 2) * Ak n d (k + 1) / 2 * esy l S (k + 1 + 2)
          - (d - (k + 1 : ℕ)) * Ck n d (k + 1 + 1) * esy l S (k + 1 + 1)) := fun k hk => by
    have := R2 n (Nat.succ_le_of_lt (mem_range.1 hk))
    push_cast
    linear_combination esy l S (k + 2) * this
  rw [sum_congr rfl h3, sum_range_sub' (fun k => ((k + 2) * Ak n d k / 2 * esy l S (k + 2)
    - (d - k) * Ck n d (k + 1) * esy l S (k + 1)))]
  simp only [esy_zero, esy_one, hs, zero_add]
  rw [esy_eq_zero l S (k := d + 2) (by omega), Iout]
  push_cast
  ring

end ForestRatio
