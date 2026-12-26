import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficients `A k`, `C k` of Section 3 of the paper

In the paper `b r = r! [t^r] e^{2nt} (1-t)^N (1-2t)^{-2}` with `N = n - s + 1`.  Here the three factors are built by
recurrences: `hs` (without the last factor), `gs` (one division by `1 - 2t`), `bs` (two divisions).
-/

namespace ForestRatio

/-- `r! [t^r] e^{2nt} (1-t)^N`. -/
def hs (n s : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => n + s - 1
  | r + 2 => (n + s + r) * hs n s (r + 1) - 2 * n * (r + 1) * hs n s r

/-- `r! [t^r] e^{2nt} (1-t)^N (1-2t)^{-1}`. -/
def gs (n s : ℚ) : ℕ → ℚ
  | 0 => 1
  | r + 1 => hs n s (r + 1) + 2 * (r + 1) * gs n s r

/-- `r! [t^r] e^{2nt} (1-t)^N (1-2t)^{-2}`. -/
def bs (n s : ℚ) : ℕ → ℚ
  | 0 => 1
  | r + 1 => gs n s (r + 1) + 2 * (r + 1) * bs n s r

/-- `(s+1+r) f r - 2 r n f (r-1)`. -/
def cOf (n s : ℚ) (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => (s + 1) * f 0
  | r + 1 => (s + 1 + (r + 1)) * f (r + 1) - 2 * (r + 1) * n * f r

section pos
variable {n s : ℚ} (hn : 0 < n)
include hn

lemma hs_pos (hs1 : 1 ≤ s) (r : ℕ) (hr : (r : ℚ) ≤ s) : 0 < hs n s r ∧ (∀ q, r = q + 1 → n * hs n s q ≤ hs n s r) := by
  induction r with
  | zero => exact ⟨by simp [hs], fun q h => by omega⟩
  | succ r ih =>
    push_cast at hr
    obtain ⟨h1, h2⟩ := ih (by linarith)
    cases r with
    | zero =>
      have : n * 1 ≤ n + s - 1 := by linarith
      refine ⟨by simp only [hs]; linarith, fun q h => ?_⟩
      obtain rfl : q = 0 := by omega
      simpa only [hs] using this
    | succ r =>
      have h3 := h2 r rfl
      push_cast at hr
      have h4 : n * hs n s (r + 1) ≤ hs n s (r + 2) := by
        rw [hs]
        have h5 : 0 ≤ (r + 1 : ℚ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h3 h5, mul_nonneg (by linarith : (0 : ℚ) ≤ s - (r + 1 + 1)) h1.le]
      refine ⟨lt_of_lt_of_le (mul_pos hn h1) h4, fun q h => ?_⟩
      obtain rfl : q = r + 1 := by omega
      exact h4

lemma c_hs_nonneg (hs1 : 1 ≤ s) (r : ℕ) (hr : (r : ℚ) ≤ s) : 0 ≤ cOf n s (hs n s) r := by
  cases r with
  | zero => simp only [cOf, hs]; linarith
  | succ r =>
    obtain ⟨h1, h2⟩ := hs_pos hn hs1 (r + 1) hr
    have h3 := h2 r rfl
    push_cast at hr
    rw [cOf]
    have h5 : 0 ≤ (r + 1 : ℚ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h5, mul_nonneg (by linarith : (0 : ℚ) ≤ s - (r + 1)) h1.le]

lemma gs_pos (hs1 : 1 ≤ s) (r : ℕ) (hr : (r : ℚ) ≤ s) : 0 < gs n s r ∧ 0 ≤ cOf n s (gs n s) r := by
  induction r with
  | zero => simp only [cOf, gs]; constructor <;> linarith
  | succ r ih =>
    obtain ⟨h1, h2⟩ := hs_pos hn hs1 (r + 1) hr
    have h3 := c_hs_nonneg hn hs1 (r + 1) hr
    push_cast at hr
    obtain ⟨h4, h5⟩ := ih (by linarith)
    have h6 : 0 ≤ (r + 1 : ℚ) := by positivity
    refine ⟨by rw [gs]; positivity, ?_⟩
    have h7 : cOf n s (gs n s) (r + 1) = cOf n s (hs n s) (r + 1) + 2 * (r + 1) * (cOf n s (gs n s) r + gs n s r) := by
      cases r with
      | zero => simp only [cOf, gs, hs]; push_cast; ring
      | succ r =>
        have e1 : gs n s (r + 1 + 1) = hs n s (r + 1 + 1) + 2 * ((r + 1 : ℕ) + 1) * gs n s (r + 1) := rfl
        have e2 : gs n s (r + 1) = hs n s (r + 1) + 2 * (r + 1) * gs n s r := rfl
        simp only [cOf]; push_cast at e1 ⊢
        linear_combination (s + 1 + (r + 1 + 1)) * e1 - 2 * n * (r + 1 + 1) * e2
    rw [h7]
    have := mul_nonneg h6 (add_nonneg h5 h4.le)
    linarith

lemma bs_pos (hs1 : 1 ≤ s) (r : ℕ) (hr : (r : ℚ) ≤ s) : 0 < bs n s r ∧ 0 ≤ cOf n s (bs n s) r := by
  induction r with
  | zero => simp only [cOf, bs]; constructor <;> linarith
  | succ r ih =>
    obtain ⟨h1, h3⟩ := gs_pos hn hs1 (r + 1) hr
    push_cast at hr
    obtain ⟨h4, h5⟩ := ih (by linarith)
    have h6 : 0 ≤ (r + 1 : ℚ) := by positivity
    refine ⟨by rw [bs]; positivity, ?_⟩
    have h7 : cOf n s (bs n s) (r + 1) = cOf n s (gs n s) (r + 1) + 2 * (r + 1) * (cOf n s (bs n s) r + bs n s r) := by
      cases r with
      | zero => simp only [cOf, bs, gs]; push_cast; ring
      | succ r =>
        have e1 : bs n s (r + 1 + 1) = gs n s (r + 1 + 1) + 2 * ((r + 1 : ℕ) + 1) * bs n s (r + 1) := rfl
        have e2 : bs n s (r + 1) = gs n s (r + 1) + 2 * (r + 1) * bs n s r := rfl
        simp only [cOf]; push_cast at e1 ⊢
        linear_combination (s + 1 + (r + 1 + 1)) * e1 - 2 * n * (r + 1 + 1) * e2
    rw [h7]
    have := mul_nonneg h6 (add_nonneg h5 h4.le)
    linarith

end pos

/-- Recurrence of `gs`: `(1-t)(1-2t) G' = [2n(1-t)(1-2t) - N(1-2t) + 2(1-t)] G`. -/
lemma gs_rec (n s : ℚ) (r : ℕ) :
    gs n s (r + 3) = (3 * (r + 2) + n + s + 1) * gs n s (r + 2)
      - (2 * (r + 2) * (r + 1) + (r + 2) * (4 * n + 2 * s)) * gs n s (r + 1) + 4 * n * (r + 2) * (r + 1) * gs n s r := by
  have g1 : gs n s (r + 3) = hs n s (r + 3) + 2 * ((r + 2 : ℕ) + 1) * gs n s (r + 2) := rfl
  have g2 : gs n s (r + 2) = hs n s (r + 2) + 2 * ((r + 1 : ℕ) + 1) * gs n s (r + 1) := rfl
  have g3 : gs n s (r + 1) = hs n s (r + 1) + 2 * (r + 1) * gs n s r := rfl
  have h1 : hs n s (r + 3) = (n + s + (r + 1 : ℕ)) * hs n s (r + 2) - 2 * n * ((r + 1 : ℕ) + 1) * hs n s (r + 1) := rfl
  push_cast at *
  linear_combination g1 + h1 - (n + s + r + 1) * g2 + 2 * n * (r + 2) * g3

/-- Recurrence of `bs`, i.e. (R2) of the paper: `b (r+1) = (N + r) b r + 2 c r - 2 r c (r-1)`. -/
lemma bs_rec (n s : ℚ) (r : ℕ) :
    bs n s (r + 2) = (n - s + 1 + (r + 1)) * bs n s (r + 1) + 2 * cOf n s (bs n s) (r + 1)
      - 2 * (r + 1) * cOf n s (bs n s) r := by
  induction r with
  | zero => simp only [cOf, bs, gs, hs]; push_cast; ring
  | succ r ih =>
    have b1 : bs n s (r + 3) = gs n s (r + 3) + 2 * ((r + 2 : ℕ) + 1) * bs n s (r + 2) := rfl
    have b2 : bs n s (r + 2) = gs n s (r + 2) + 2 * ((r + 1 : ℕ) + 1) * bs n s (r + 1) := rfl
    have b3 : bs n s (r + 1) = gs n s (r + 1) + 2 * (r + 1) * bs n s r := rfl
    have hg := gs_rec n s r
    cases r with
    | zero =>
      simp only [cOf, bs, gs, hs]; push_cast; ring
    | succ r =>
      have b4 : bs n s (r + 1) = gs n s (r + 1) + 2 * (r + 1) * bs n s r := rfl
      simp only [cOf] at ih ⊢
      push_cast at *
      linear_combination b1 + hg - (3 * (r + 3) + n + s + 1) * b2
        + (2 * (r + 3) * (r + 2) + (r + 3) * (4 * n + 2 * s)) * b3 - 4 * n * (r + 3) * (r + 2) * b4
        + 2 * (r + 3) * ih

lemma bs_rec_zero (n s : ℚ) : bs n s 1 = (n - s + 1) * bs n s 0 + 2 * cOf n s (bs n s) 0 := by
  simp only [cOf, bs, gs, hs]; push_cast; ring

/-- The coefficient of `e_k` in `ξ`, for `s = d + 2`; used for `k ≤ d`. -/
def Ak (n : ℚ) (d k : ℕ) : ℚ := (k + 1).factorial * bs n (d + 2) (d - k)

/-- The coefficient of `e_k` in `η`, for `s = d + 2`; used for `k ≤ d`. -/
def Ck (n : ℚ) (d k : ℕ) : ℚ := k.factorial * cOf n (d + 2) (bs n (d + 2)) (d - k)

lemma Ak_pos {n : ℚ} (hn : 0 < n) (d k : ℕ) : 0 < Ak n d k := by
  have : ((d - k : ℕ) : ℚ) ≤ d := by exact_mod_cast Nat.sub_le d k
  exact mul_pos (by positivity) (bs_pos hn (by linarith [Nat.cast_nonneg (α := ℚ) d]) _ (by linarith)).1

lemma Ck_nonneg {n : ℚ} (hn : 0 < n) (d k : ℕ) : 0 ≤ Ck n d k := by
  have : ((d - k : ℕ) : ℚ) ≤ d := by exact_mod_cast Nat.sub_le d k
  exact mul_nonneg (by positivity) (bs_pos hn (by linarith [Nat.cast_nonneg (α := ℚ) d]) _ (by linarith)).2

/-- (R1): the coefficient of `e_{k+2}` in (O) vanishes. -/
lemma R1 (n : ℚ) {d k : ℕ} (hk : k ≤ d) :
    Ck n d k * ((k + 1) * (k + 2) / 2)
      = Ak n d k * ((k + 2) * (2 * (d + 2) - k - 1) / 2) - (d - k) * n * Ak n d (k + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : k + r - k = r := by omega
  rw [Ck, Ak, Ak, e1, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  cases r with
  | zero => simp only [cOf]; push_cast; ring
  | succ r =>
    have e2 : k + (r + 1) - (k + 1) = r := by omega
    rw [e2, cOf]; push_cast; ring

/-- (R2): the coefficient of `e_{k+2}` in (I) vanishes. -/
lemma R2 (n : ℚ) {d k : ℕ} (hk : k + 1 ≤ d) :
    (n - (k + 2)) * Ak n d (k + 1) / 2 + (k + 2) * Ck n d (k + 1)
      = (k + 2) * Ak n d k / 2 + (d - (k + 1)) * Ck n d (k + 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : k + 1 + r - k = r + 1 := by omega
  have e2 : k + 1 + r - (k + 1) = r := by omega
  rw [Ck, Ck, Ak, Ak, e1, e2, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  cases r with
  | zero =>
    have h := bs_rec_zero n ((k + 1 + 0 : ℕ) + 2)
    push_cast at h ⊢
    rw [h]; ring
  | succ r =>
    have e3 : k + 1 + (r + 1) - (k + 2) = r := by omega
    have h := bs_rec n ((k + 1 + (r + 1) : ℕ) + 2) r
    rw [e3, show r + 1 + 1 = r + 2 from rfl, h]; push_cast; ring

end ForestRatio
