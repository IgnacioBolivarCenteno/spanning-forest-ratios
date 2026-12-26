import ForestRatio.Main
import ForestRatio.Sanity

/-!
# Spanning forests with a given number of components

The theorems, written out with only `IsSpanningForest`, `numForests`, `spanningForests` and `NormalizedMatching` from
`ForestRatio/Defs.lean`. The vertex set `V` is any finite type, `Fintype.card V` is the number `n` of vertices, and
`⊤ : SimpleGraph V` is the complete graph `K_n`.
-/

open ForestRatio

/-- Conjecture 5.8 of Bencs and Csikvari (arXiv 2609.18611 v1). -/
theorem ratio_of_consecutive_counts {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (s : ℕ)
    (h2 : 2 ≤ s) (hs : s ≤ Fintype.card V) :
    (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) (s - 1)
        ≤ (numForests G s : ℚ) / numForests G (s - 1) ∧
    ((numForests G s : ℚ) / numForests G (s - 1)
        = (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) (s - 1) ↔ G = ⊤) :=
  conjecture58 V G s hG h2 hs

/-- Conjecture 5.7; `numForests G 1` is the number of spanning trees. -/
theorem ratio_to_trees {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (s : ℕ)
    (h2 : 2 ≤ s) (hs : s ≤ Fintype.card V) :
    (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) 1
        ≤ (numForests G s : ℚ) / numForests G 1 ∧
    ((numForests G s : ℚ) / numForests G 1
        = (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) 1 ↔ G = ⊤) :=
  conjecture57 V G s hG h2 hs

/-- Conjecture 5.10, with the neighbourhoods of sets on either side. -/
theorem normalized_matching {V : Type*} [Fintype V] (s : ℕ) (h2 : 2 ≤ s) (hs : s ≤ Fintype.card V) :
    NormalizedMatching (spanningForests (⊤ : SimpleGraph V) s) (spanningForests ⊤ (s - 1)) (fun F F' => F ≤ F') ∧
    NormalizedMatching (spanningForests (⊤ : SimpleGraph V) (s - 1)) (spanningForests ⊤ s) (fun F' F => F ≤ F') :=
  conjecture510 V s h2 hs

#print axioms ratio_of_consecutive_counts
#print axioms ratio_to_trees
#print axioms normalized_matching
#print axioms ForestRatio.exists_weights
#print axioms ForestRatio.numForests_mul_le
