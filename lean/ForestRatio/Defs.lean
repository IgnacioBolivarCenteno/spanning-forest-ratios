import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-!
# Spanning forests with a given number of components, and the normalized matching property

Source: Bencs and Csikvari, arXiv 2609.18611 v1, Section 5.6.  A graph on the vertex set `V` is a term
`G : SimpleGraph V` (no loops, no multiple edges); `F ≤ G` means that every edge of `F` is an edge of `G`; the complete
graph on `V` is `⊤` and the graph without edges is `⊥`.
-/

namespace ForestRatio

variable {V : Type*}

/-- `F` is a spanning forest of `G` with exactly `s` components: a graph on the same vertex set `V`, all of whose edges
are edges of `G`, without cycles, and with `s` connected components (an isolated vertex is a component). -/
structure IsSpanningForest (G : SimpleGraph V) (s : ℕ) (F : SimpleGraph V) : Prop where
  /-- every edge of `F` is an edge of `G` -/
  le : F ≤ G
  /-- `F` has no cycle -/
  isAcyclic : F.IsAcyclic
  /-- `F` has `s` components -/
  card_components : Nat.card F.ConnectedComponent = s

/-- The set of the spanning forests of `G` with `s` components (labelled: two forests are equal if they have the same
edges). -/
def spanningForests (G : SimpleGraph V) (s : ℕ) : Set (SimpleGraph V) := {F | IsSpanningForest G s F}

/-- `F_s(G)`: the number of spanning forests of `G` with `s` components.  `F_1(G)` is the number of spanning trees. -/
noncomputable def numForests (G : SimpleGraph V) (s : ℕ) : ℕ := (spanningForests G s).ncard

/-- Normalized matching property of the bipartite graph with sides `A` and `B` and adjacency `E`: every set `S ⊆ A`
satisfies `|S| / |A| ≤ |N(S)| / |B|`, where `N(S) ⊆ B` is the set of neighbours of `S`; here multiplied out. -/
def NormalizedMatching {α β : Type*} (A : Set α) (B : Set β) (E : α → β → Prop) : Prop :=
  ∀ S ⊆ A, S.ncard * B.ncard ≤ {b ∈ B | ∃ a ∈ S, E a b}.ncard * A.ncard

/-! ### Sanity checks -/

/-- The empty graph is a spanning forest of every graph on 4 vertices, with 4 components. -/
example (G : SimpleGraph (Fin 4)) : IsSpanningForest G 4 ⊥ where
  le := bot_le
  isAcyclic := SimpleGraph.isAcyclic_bot
  card_components := by
    rw [Nat.card_congr (Equiv.ofBijective (fun v => (⊥ : SimpleGraph (Fin 4)).connectedComponentMk v) ⟨?_, ?_⟩).symm]
    · simp
    · intro u v h
      have := SimpleGraph.ConnectedComponent.exact h
      rwa [SimpleGraph.reachable_bot] at this
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩

/-- A spanning forest with one component is the same thing as a spanning tree. -/
example (G T : SimpleGraph V) : IsSpanningForest G 1 T ↔ T ≤ G ∧ T.IsTree := by
  constructor
  · intro h
    refine ⟨h.le, ⟨?_, h.isAcyclic⟩⟩
    obtain ⟨h1, h2⟩ := Nat.card_eq_one_iff_unique.1 h.card_components
    exact SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 (by
      obtain ⟨c⟩ := h2
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, fun w => SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2.isAcyclic, Nat.card_eq_one_iff_unique.2 ⟨h2.connected.preconnected.subsingleton_connectedComponent, ?_⟩⟩
    obtain ⟨v⟩ := h2.connected.nonempty
    exact ⟨T.connectedComponentMk v⟩

/-- A star with two leaves, `A = {0}`, `B = {0, 1}`, has the property. -/
example : NormalizedMatching ({0} : Set (Fin 1)) (Set.univ : Set (Fin 2)) (fun _ _ => True) := by
  intro S hS
  rcases Set.subset_singleton_iff_eq.1 hS with rfl | rfl <;> simp

/-- Two disjoint edges and an isolated vertex on the second side fail it. -/
example : ¬ NormalizedMatching (Set.univ : Set (Fin 2)) (Set.univ : Set (Fin 3)) (fun a b => a.val = b.val) := by
  intro h
  have h1 := h Set.univ subset_rfl
  have h2 : {b ∈ (Set.univ : Set (Fin 3)) | ∃ a ∈ (Set.univ : Set (Fin 2)), a.val = b.val} = {0, 1} := by
    ext b; fin_cases b <;> simp [Fin.exists_fin_two]
  rw [h2, Set.ncard_pair (by decide)] at h1
  simp [Set.ncard_univ] at h1

end ForestRatio
