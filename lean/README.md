# Lean proof of the three conjectures

The theorems are Conjectures 5.7, 5.8 and 5.10 of [Bencs and Csikvári, arXiv 2609.18611](https://arxiv.org/abs/2609.18611), that is, Theorem 1.1 of
[the note](../note.pdf). They are proved without further hypotheses, and nothing is quoted from the literature. Corollary 1.2 of the note
(random forests that grow, the LYM inequality) is not in Lean.

## The statements

From `ForestRatio.lean`, where they are written out:

```lean
/-- Conjecture 5.8 of Bencs and Csikvari (arXiv 2609.18611 v1). -/
theorem ratio_of_consecutive_counts {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (s : ℕ)
    (h2 : 2 ≤ s) (hs : s ≤ Fintype.card V) :
    (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) (s - 1)
        ≤ (numForests G s : ℚ) / numForests G (s - 1) ∧
    ((numForests G s : ℚ) / numForests G (s - 1)
        = (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) (s - 1) ↔ G = ⊤)

/-- Conjecture 5.7; `numForests G 1` is the number of spanning trees. -/
theorem ratio_to_trees {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (s : ℕ)
    (h2 : 2 ≤ s) (hs : s ≤ Fintype.card V) :
    (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) 1
        ≤ (numForests G s : ℚ) / numForests G 1 ∧
    ((numForests G s : ℚ) / numForests G 1
        = (numForests (⊤ : SimpleGraph V) s : ℚ) / numForests (⊤ : SimpleGraph V) 1 ↔ G = ⊤)

/-- Conjecture 5.10, with the neighbourhoods of sets on either side. -/
theorem normalized_matching {V : Type*} [Fintype V] (s : ℕ) (h2 : 2 ≤ s) (hs : s ≤ Fintype.card V) :
    NormalizedMatching (spanningForests (⊤ : SimpleGraph V) s) (spanningForests ⊤ (s - 1)) (fun F F' => F ≤ F') ∧
    NormalizedMatching (spanningForests (⊤ : SimpleGraph V) (s - 1)) (spanningForests ⊤ s) (fun F' F => F ≤ F')
```

The definitions to read, from `ForestRatio/Defs.lean`:

```lean
structure IsSpanningForest (G : SimpleGraph V) (s : ℕ) (F : SimpleGraph V) : Prop where
  /-- every edge of `F` is an edge of `G` -/
  le : F ≤ G
  /-- `F` has no cycle -/
  isAcyclic : F.IsAcyclic
  /-- `F` has `s` components -/
  card_components : Nat.card F.ConnectedComponent = s

def spanningForests (G : SimpleGraph V) (s : ℕ) : Set (SimpleGraph V) := {F | IsSpanningForest G s F}

noncomputable def numForests (G : SimpleGraph V) (s : ℕ) : ℕ := (spanningForests G s).ncard

def NormalizedMatching {α β : Type*} (A : Set α) (B : Set β) (E : α → β → Prop) : Prop :=
  ∀ S ⊆ A, S.ncard * B.ncard ≤ {b ∈ B | ∃ a ∈ S, E a b}.ncard * A.ncard
```

`SimpleGraph`, `IsAcyclic`, `Connected` and `ConnectedComponent` are those of Mathlib. `V` is any finite set of vertices, `Fintype.card V` is n,
and `⊤` is the complete graph. A forest is a graph on all of `V`, so an isolated vertex counts as a component. `NormalizedMatching` is
the inequality |N(S)| / |B| >= |S| / |A| multiplied out; the article asks for it for subsets of the side with s components, the
theorem has both sides. A quotient by 0 is 0 in Lean, but for connected G and 2 <= s <= n no denominator is 0.

Two more results: `ForestRatio.exists_weights` gives the weights with the sums 1/F_s(K_n) and 1/F_{s-1}(K_n), positive exactly on the pairs
of a forest and a larger one, and `ForestRatio.numForests_mul_le` is the inequality of 5.8, multiplied out, for graphs that need not be connected.

## Build

With [elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads the compiled Mathlib library. The second compiles 14 files, in about a minute and with less than 2 GB of
memory. The last one, `ForestRatio.lean`, prints the axioms, which are `propext`, `Classical.choice` and `Quot.sound`. `native_decide` is not used.

`lake build` was run in a copy of this folder, offline, with Mathlib v4.36.0 already installed. `lake exe cache get` was not run.

## Contents

The labels (S), (D), (S'), (D'), (I), (O), (R1), (R2) are those of the note.

| File in `ForestRatio/` | Content |
|---|---|
| `Defs`, `Statement` | the definitions, with small examples; the conjectures as propositions |
| `Poly` | the linear map X^k -> k!/M^k, the numbers kappa, tau, x, the identities (S) and (D), positivity |
| `Coef` | the coefficients A_k and C_k, positivity, (R1) and (R2) |
| `Sizes` | sums of elementary symmetric polynomials, (I) and (O) |
| `Comp` | components of a graph, branches at a root, adding an edge |
| `Rooted` | the weights on a rooted tree, (S') and (D') |
| `Flow`, `Count` | the weights between forests, the two constant sums, double counting |
| `Exists` | a connected graph has forests with s components that separate two given vertices |
| `Weights` | the form of 5.10 with weights |
| `Sanity` | the numbers of forests of K_3 (3, 3, 1) and K_4 (16, 15, 6, 1) from the definitions |
| `Main` | the theorems |

The files were written by agents running Anthropic's Claude Opus 5.6.
