import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Algebra of the weights on one rooted tree

`gen l S = ∏ (1 + l i X)` is the generating polynomial of a finite family of branch sizes, and `Phi M` is the linear
functional `X ^ k ↦ k! / M ^ k`.  The weights `kap`, `tau`, `xr` of the proof are expressed through `Phi M P` and
`Phi M (X * P)`; the two identities `S_id` and `D_id` are (S) and (D) of the paper.
-/

set_option linter.unusedSectionVars false

namespace ForestRatio
open Polynomial Finset

variable {ι : Type*} [DecidableEq ι]

/-- Generating polynomial of the elementary symmetric polynomials of the numbers `l i`, `i ∈ S`. -/
noncomputable def gen (l : ι → ℚ) (S : Finset ι) : ℚ[X] := ∏ i ∈ S, (1 + C (l i) * X)

lemma gen_erase (l : ι → ℚ) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    gen l S = gen l (S.erase i) + C (l i) * (X * gen l (S.erase i)) := by
  rw [gen, ← mul_prod_erase _ _ hi, gen]; ring

lemma gen_congr {l l' : ι → ℚ} {S : Finset ι} (h : ∀ i ∈ S, l i = l' i) : gen l S = gen l' S :=
  prod_congr rfl fun i hi => by rw [h i hi]

lemma gen_coeff_nonneg {l : ι → ℚ} {S : Finset ι} (h : ∀ i ∈ S, 0 ≤ l i) (k : ℕ) :
    0 ≤ (gen l S).coeff k := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp only [gen, prod_empty, coeff_one]; split_ifs <;> norm_num
  | insert i S hi ih =>
    have h1 := ih fun j hj => h j (mem_insert_of_mem hj)
    have h2 := gen_erase l (mem_insert_self i S)
    rw [erase_insert hi] at h2
    rw [h2, coeff_add, coeff_C_mul]
    refine add_nonneg (h1 k) (mul_nonneg (h i (mem_insert_self i S)) ?_)
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact h1 k

lemma gen_coeff_zero (l : ι → ℚ) (S : Finset ι) : (gen l S).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, gen, eval_prod]
  exact prod_eq_one fun i _ => by simp

lemma derivative_gen (l : ι → ℚ) (S : Finset ι) :
    derivative (gen l S) = ∑ i ∈ S, C (l i) * gen l (S.erase i) := by
  rw [gen, derivative_prod_finset]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_add, derivative_one, zero_add, derivative_C_mul, derivative_X, mul_one, mul_comm, gen]

lemma mono_coeff_zero (k : ℕ) (a : ℚ) : (monomial (k + 1) a : ℚ[X]).coeff 0 = 0 :=
  coeff_monomial_of_ne a (Nat.succ_ne_zero k).symm

/-- The functional `X ^ k ↦ k! / M ^ k`. -/
noncomputable def Phi (M : ℚ) : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun k => ((k.factorial : ℚ) / M ^ k) • LinearMap.id

lemma Phi_monomial (M : ℚ) (k : ℕ) (a : ℚ) : Phi M (monomial k a) = k.factorial / M ^ k * a := by
  simp [Phi, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

lemma Phi_C_mul (M a : ℚ) (p : ℚ[X]) : Phi M (C a * p) = a * Phi M p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma Phi_derivative {M : ℚ} (hM : M ≠ 0) (p : ℚ[X]) :
    Phi M (derivative p) = M * (Phi M p - p.coeff 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]; ring
  | monomial k a =>
    cases k with
    | zero => rw [Phi_monomial]; simp
    | succ k =>
      rw [derivative_monomial, Phi_monomial, Phi_monomial, mono_coeff_zero,
        Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-- A linear functional that is nonnegative on monomials is nonnegative on polynomials with nonnegative coefficients. -/
lemma map_nonneg_of (L : ℚ[X] →ₗ[ℚ] ℚ) (hL : ∀ k (a : ℚ), 0 ≤ a → 0 ≤ L (monomial k a)) {p : ℚ[X]}
    (hp : ∀ k, 0 ≤ p.coeff k) : 0 ≤ L p := by
  rw [p.as_sum_support, map_sum]
  exact sum_nonneg fun k _ => hL k _ (hp k)

lemma Phi_nonneg {M : ℚ} (hM : 0 < M) {p : ℚ[X]} (hp : ∀ k, 0 ≤ p.coeff k) : 0 ≤ Phi M p :=
  map_nonneg_of _ (fun k a ha => by rw [Phi_monomial]; positivity) hp

lemma X_mul_coeff_nonneg {p : ℚ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (k : ℕ) : 0 ≤ (X * p).coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul]; exact hp k

lemma coeff_zero_le_Phi {M : ℚ} (hM : 0 < M) {p : ℚ[X]} (hp : ∀ k, 0 ≤ p.coeff k) :
    p.coeff 0 ≤ Phi M p := by
  have := map_nonneg_of (Phi M - lcoeff ℚ 0) (fun k a ha => by
    rw [LinearMap.sub_apply, Phi_monomial, lcoeff_apply]
    cases k with
    | zero => simp
    | succ k => rw [mono_coeff_zero, sub_zero]; positivity) hp
  rw [LinearMap.sub_apply, lcoeff_apply] at this
  linarith

/-- `Φ (X P') + Φ P = M Φ (X P)`. -/
lemma Phi_X_mul_derivative {M : ℚ} (hM : M ≠ 0) (p : ℚ[X]) :
    Phi M (X * derivative p) = M * Phi M (X * p) - Phi M p := by
  have h := Phi_derivative hM (X * p)
  rw [derivative_mul, derivative_X, one_mul, map_add] at h
  simp only [mul_coeff_zero, coeff_X_zero, zero_mul, sub_zero] at h
  linarith

lemma two_Phi_le {M : ℚ} (hM : 0 < M) {p : ℚ[X]} (hp : ∀ k, 0 ≤ p.coeff k) :
    2 * Phi M p - p.coeff 0 ≤ M * Phi M (X * p) := by
  have := map_nonneg_of (Phi M ∘ₗ LinearMap.mulLeft ℚ X ∘ₗ derivative - Phi M + lcoeff ℚ 0) (fun k a ha => by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [Phi_monomial, lcoeff_apply, derivative_monomial]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, X_mul_monomial, Phi_monomial, mono_coeff_zero, add_zero]
      have : (0 : ℚ) ≤ (k + 1).factorial / M ^ (k + 1) := by positivity
      push_cast
      nlinarith [mul_nonneg this (mul_nonneg ha (Nat.cast_nonneg (α := ℚ) k))]) hp
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    lcoeff_apply] at this
  rw [Phi_X_mul_derivative hM.ne'] at this
  linarith

/-- The factor `κ`; `M` is the number of vertices of the tree minus one, `P` belongs to the other branches. -/
noncomputable def kap (M : ℚ) (P : ℚ[X]) : ℚ := (M + 1) ^ 2 / M * Phi M (X * P)

/-- The summand `τ` for a branch of size `b`. -/
noncomputable def tau (M b : ℚ) (P : ℚ[X]) : ℚ :=
  -1 / 2 + (M + 1) / M * Phi M P - (M + 1) / M * b / 2 * Phi M (X * P)

/-- The weight `x` of the edge from the root to a branch of size `b`. -/
noncomputable def xr (M b : ℚ) (P : ℚ[X]) : ℚ :=
  (b - 1) / 2 - (M + 1) / M * (b - 1) * Phi M P + (M + 1) * b / 2 * Phi M (X * P)

lemma sum_sq_Phi (M : ℚ) (l : ι → ℚ) (S : Finset ι) :
    ∑ i ∈ S, l i ^ 2 * Phi M (X * gen l (S.erase i))
      = (∑ i ∈ S, l i) * Phi M (gen l S) - Phi M (derivative (gen l S)) := by
  rw [derivative_gen, map_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := congrArg (Phi M) (gen_erase l hi)
  rw [map_add, Phi_C_mul] at h
  rw [Phi_C_mul, h]; ring

/-- Identity (S): the total weight of a tree with root branches of sizes `l i`. -/
lemma S_id (l : ι → ℚ) (S : Finset ι) {M : ℚ} (hM : M ≠ 0) (hsum : ∑ i ∈ S, l i = M) :
    ∑ i ∈ S, (xr M (l i) (gen l (S.erase i)) + kap M (gen l (S.erase i)) * (l i * (l i - 1) / 2)
      + tau M (l i) (gen l (S.erase i)) * (l i - 1)) = (M + 1) * M / 2 := by
  have h1 : ∀ i ∈ S, xr M (l i) (gen l (S.erase i)) + kap M (gen l (S.erase i)) * (l i * (l i - 1) / 2)
      + tau M (l i) (gen l (S.erase i)) * (l i - 1)
      = (M + 1) / 2 * (l i ^ 2 * Phi M (X * gen l (S.erase i))) := by
    intro i _
    rw [xr, kap, tau]; field_simp; ring
  rw [sum_congr rfl h1, ← mul_sum, sum_sq_Phi, Phi_derivative hM, gen_coeff_zero, hsum]; ring

/-- Identity (D): what a two-component forest receives; `l i` are the branch sizes at the root in its own component,
`b` is the size of the other component. -/
lemma D_id (l : ι → ℚ) (S : Finset ι) {M b : ℚ} (hM : M ≠ 0) (hsum : ∑ i ∈ S, l i + b = M) :
    b * xr M b (gen l S) + ∑ i ∈ S, (kap M (gen l (S.erase i)) * l i ^ 2
      + tau M (l i + b) (gen l (S.erase i)) * (l i * b)) = (∑ i ∈ S, l i + 1) ^ 2 := by
  have h2 : ∑ i ∈ S, l i * Phi M (gen l (S.erase i)) = M * (Phi M (gen l S) - 1) := by
    have := Phi_derivative hM (gen l S)
    rw [gen_coeff_zero, derivative_gen, map_sum] at this
    rw [← this]; exact sum_congr rfl fun i _ => by rw [Phi_C_mul]
  have h3 : ∑ i ∈ S, l i * Phi M (X * gen l (S.erase i)) = M * Phi M (X * gen l S) - Phi M (gen l S) := by
    rw [← Phi_X_mul_derivative hM, derivative_gen, mul_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Phi_C_mul]; congr 1; ring
  have h4 := sum_sq_Phi M l S
  rw [Phi_derivative hM, gen_coeff_zero] at h4
  have h1 : ∀ i ∈ S, kap M (gen l (S.erase i)) * l i ^ 2 + tau M (l i + b) (gen l (S.erase i)) * (l i * b)
      = ((M + 1) ^ 2 / M - (M + 1) / M * b / 2) * (l i ^ 2 * Phi M (X * gen l (S.erase i)))
        - b / 2 * l i + (M + 1) / M * b * (l i * Phi M (gen l (S.erase i)))
        - (M + 1) / M * b ^ 2 / 2 * (l i * Phi M (X * gen l (S.erase i))) := by
    intro i _
    rw [kap, tau]; ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum, h2, h3, h4, xr]
  have h5 : ∑ i ∈ S, l i = M - b := by linarith
  rw [h5]; field_simp; ring

section nonneg
variable {l : ι → ℚ} {S : Finset ι} {M b : ℚ}

lemma kap_nonneg (hl : ∀ i ∈ S, 0 ≤ l i) (hM : 0 < M) : 0 ≤ kap M (gen l S) :=
  mul_nonneg (by positivity) (Phi_nonneg hM (X_mul_coeff_nonneg (gen_coeff_nonneg hl)))

lemma b_Phi_le (hl : ∀ i ∈ S, 0 ≤ l i) (hM : 0 < M) (hsum : ∑ i ∈ S, l i + b = M) :
    b * Phi M (X * gen l S) ≤ Phi M (gen l S) := by
  have h3 : ∑ i ∈ S, l i * Phi M (X * gen l (S.erase i)) = M * Phi M (X * gen l S) - Phi M (gen l S) := by
    rw [← Phi_X_mul_derivative hM.ne', derivative_gen, mul_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Phi_C_mul]; congr 1; ring
  have h4 : ∑ i ∈ S, l i * Phi M (X * gen l (S.erase i)) ≤ ∑ i ∈ S, l i * Phi M (X * gen l S) := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hl i hi)
    have h := congrArg (fun p => Phi M (X * p)) (gen_erase l hi)
    have h' : X * (gen l (S.erase i) + C (l i) * (X * gen l (S.erase i)))
        = X * gen l (S.erase i) + C (l i) * (X * (X * gen l (S.erase i))) := by ring
    simp only [h', map_add, Phi_C_mul] at h
    have h0 : ∀ k, 0 ≤ (gen l (S.erase i)).coeff k :=
      gen_coeff_nonneg fun j hj => hl j (mem_of_mem_erase hj)
    have := mul_nonneg (hl i hi) (Phi_nonneg hM (X_mul_coeff_nonneg (X_mul_coeff_nonneg h0)))
    linarith
  rw [← sum_mul, h3] at h4
  have h5 : ∑ i ∈ S, l i = M - b := by linarith
  rw [h5] at h4; linarith

lemma tau_pos (hl : ∀ i ∈ S, 0 ≤ l i) (hM : 0 < M) (hsum : ∑ i ∈ S, l i + b = M) :
    0 < tau M b (gen l S) := by
  have h1 := b_Phi_le hl hM hsum
  have h2 := coeff_zero_le_Phi hM (gen_coeff_nonneg hl)
  rw [gen_coeff_zero] at h2
  have h3 : 1 < (M + 1) / M := by rw [lt_div_iff₀ hM]; linarith
  rw [tau]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℚ) ≤ (M + 1) / M)]

lemma tau_nonneg (hl : ∀ i ∈ S, 0 ≤ l i) (hM : 0 < M) (hsum : ∑ i ∈ S, l i + b = M) :
    0 ≤ tau M b (gen l S) := (tau_pos hl hM hsum).le

lemma xr_pos (hl : ∀ i ∈ S, 0 ≤ l i) (hb : 0 < b) (hM : 0 < M) (hsum : ∑ i ∈ S, l i + b = M) :
    0 < xr M b (gen l S) := by
  have h1 := two_Phi_le hM (gen_coeff_nonneg hl)
  have h2 := coeff_zero_le_Phi hM (gen_coeff_nonneg hl)
  rw [gen_coeff_zero] at h1 h2
  have hbM : b ≤ M := by linarith [sum_nonneg hl]
  have h3 : xr M b (gen l S) = (b - 1) / 2
      + (M + 1) / M * ((1 - b) * Phi M (gen l S) + b / 2 * (M * Phi M (X * gen l S))) := by
    rw [xr]; field_simp; ring
  have h4 : 1 - b / 2 ≤ (1 - b) * Phi M (gen l S) + b / 2 * (M * Phi M (X * gen l S)) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]
  have h5 : 0 < (b - 1) / 2 + (M + 1) / M * (1 - b / 2) := by
    have : (b - 1) / 2 + (M + 1) / M * (1 - b / 2) = (M + 2 - b) / (2 * M) := by field_simp; ring
    rw [this]; exact div_pos (by linarith) (by linarith)
  rw [h3]
  have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℚ) ≤ (M + 1) / M)
  linarith

lemma xr_nonneg (hl : ∀ i ∈ S, 0 ≤ l i) (hb : 0 < b) (hM : 0 < M) (hsum : ∑ i ∈ S, l i + b = M) :
    0 ≤ xr M b (gen l S) := (xr_pos hl hb hM hsum).le

end nonneg

end ForestRatio
