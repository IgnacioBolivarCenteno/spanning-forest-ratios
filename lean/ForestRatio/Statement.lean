import ForestRatio.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat

/-!
# The statements

Conjectures 5.10, 5.8 and 5.7 of Bencs and Csikvari (arXiv 2609.18611 v1), as propositions; they are proved in `ForestRatio/Main.lean`.
`Fintype.card V` is the number `n` of vertices, so `⊤ : SimpleGraph V` is `K_n`.
-/

namespace ForestRatio

universe u

/-- Conjecture 5.10: for `2 ≤ s ≤ n`, inclusion between the forests of `K_n` with `s` and with `s - 1` components has the
normalized matching property (stated from both sides). -/
def Conjecture510 : Prop := ∀ (V : Type u) [Fintype V] (s : ℕ), 2 ≤ s → s ≤ Fintype.card V →
  NormalizedMatching (spanningForests (⊤ : SimpleGraph V) s) (spanningForests ⊤ (s - 1)) (fun F F' => F ≤ F') ∧
  NormalizedMatching (spanningForests (⊤ : SimpleGraph V) (s - 1)) (spanningForests ⊤ s) (fun F' F => F ≤ F')

/-- Conjecture 5.8: `F_s(G) / F_{s-1}(G) ≥ F_s(K_n) / F_{s-1}(K_n)` for connected `G`, with equality only for `K_n`. -/
def Conjecture58 : Prop := ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (s : ℕ), G.Connected → 2 ≤ s →
  s ≤ Fintype.card V →
  (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) (s - 1)
      ≤ (numForests G s : ℚ) / numForests G (s - 1) ∧
  ((numForests G s : ℚ) / numForests G (s - 1)
      = (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) (s - 1) ↔ G = ⊤)

/-- Conjecture 5.7: `F_s(G) / T(G) ≥ F_s(K_n) / T(K_n)` for connected `G`, with equality only for `K_n`; `T = F_1`. -/
def Conjecture57 : Prop := ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (s : ℕ), G.Connected → 2 ≤ s →
  s ≤ Fintype.card V →
  (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) 1
      ≤ (numForests G s : ℚ) / numForests G 1 ∧
  ((numForests G s : ℚ) / numForests G 1
      = (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) 1 ↔ G = ⊤)

end ForestRatio
