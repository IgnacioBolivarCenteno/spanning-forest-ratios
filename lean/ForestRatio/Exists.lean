import ForestRatio.Defs
import ForestRatio.Count

/-!
# Counting components in two ways, and existence of forests in a connected graph
-/

set_option linter.unusedSectionVars false

namespace ForestRatio
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The number of vertex sets of components is the number of components. -/
lemma card_comps (K : SimpleGraph V) : Nat.card K.ConnectedComponent = (comps K).card := by
  let _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
  let f : K.ConnectedComponent → Finset V := fun c => univ.filter fun z => K.connectedComponentMk z = c
  have hf : Function.Injective f := by
    intro c c' h
    induction c using ConnectedComponent.ind with
    | h v =>
      have h1 : v ∈ f (K.connectedComponentMk v) := by simp [f]
      rw [h] at h1
      exact (mem_filter.1 h1).2
  have h2 : comps K = univ.image f := by
    ext C
    simp only [mem_comps, mem_image, mem_univ, true_and]
    have h3 : ∀ v, f (K.connectedComponentMk v) = comp K v := fun v => by
      ext z
      simp only [f, mem_filter, mem_univ, true_and, mem_comp, ConnectedComponent.eq]
      exact reachable_comm
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, h3 v⟩
    · rintro ⟨c, rfl⟩
      induction c using ConnectedComponent.ind with
      | h v => exact ⟨v, (h3 v).symm⟩
  rw [h2, card_image_of_injective _ hf, Nat.card_eq_fintype_card, card_univ]

lemma spanningForests_eq (G : SimpleGraph V) (s : ℕ) :
    spanningForests G s = ↑((good V s).filter fun K => K ≤ G) := by
  ext K
  rw [mem_coe, mem_filter, mem_good, ← card_comps]
  exact ⟨fun h => ⟨⟨h.isAcyclic, h.card_components⟩, h.le⟩, fun h => ⟨h.2, h.1.1, h.1.2⟩⟩

lemma spanningForests_top (s : ℕ) : spanningForests (⊤ : SimpleGraph V) s = ↑(good V s) := by
  rw [spanningForests_eq, filter_true_of_mem fun _ _ => le_top]

lemma numForests_eq (G : SimpleGraph V) (s : ℕ) : numForests G s = ((good V s).filter fun K => K ≤ G).card := by
  rw [numForests, spanningForests_eq, Set.ncard_coe_finset]

lemma numForests_top (s : ℕ) : numForests (⊤ : SimpleGraph V) s = (good V s).card := by
  rw [numForests, spanningForests_top, Set.ncard_coe_finset]

lemma card_comps_bot : (comps (⊥ : SimpleGraph V)).card = Fintype.card V := by
  rw [comps, card_image_of_injective, card_univ]
  intro v w h
  have := comp_eq_iff.1 h
  rwa [reachable_bot] at this

/-- In a connected graph, two different vertices are separated by a spanning forest with any number `s ≥ 2` of
components. -/
lemma exists_forest_sep {G : SimpleGraph V} (hG : G.Connected) {x y : V} (hxy : x ≠ y) (t : ℕ)
    (ht : t + 2 ≤ Fintype.card V) :
    ∃ F ≤ G, F.IsAcyclic ∧ (comps F).card + t = Fintype.card V ∧ ¬ F.Reachable x y := by
  induction t with
  | zero => exact ⟨⊥, bot_le, isAcyclic_bot, card_comps_bot, by rwa [reachable_bot]⟩
  | succ t ih =>
    obtain ⟨F, hF, hFa, hFc, hFxy⟩ := ih (by omega)
    have h1 : ({comp F x, comp F y} : Finset (Finset V)).card < (comps F).card :=
      lt_of_le_of_lt card_le_two (by omega)
    obtain ⟨C, hC, hC'⟩ := exists_mem_notMem_of_card_lt_card h1
    obtain ⟨w, rfl⟩ := mem_comps.1 hC
    rw [mem_insert, mem_singleton, not_or, comp_eq_iff, comp_eq_iff] at hC'
    obtain ⟨p⟩ := hG.preconnected w x
    obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart {z | F.Reachable w z} (Reachable.refl w) hC'.1
    have hd1' : F.Reachable w d.fst := hd1
    have hd2' : ¬ F.Reachable w d.snd := hd2
    have hab : ¬ F.Reachable d.fst d.snd := fun h => hd2' (hd1'.trans h)
    refine ⟨F ⊔ edge d.fst d.snd, sup_le hF ((edge_le_iff G).2 (Or.inr d.adj)),
      hFa.sup_edge_of_not_reachable hab, ?_, ?_⟩
    · have := card_comps_add hab
      omega
    · rw [reach_add]
      rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
      · exact hFxy h
      · exact hC'.1 (hd1'.trans h.symm)
      · exact hC'.2 (hd1'.trans h)

lemma numForests_pos {G : SimpleGraph V} (hG : G.Connected) {s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ Fintype.card V) :
    0 < numForests G s := by
  rw [numForests_eq, card_pos]
  rcases Nat.eq_or_lt_of_le h1 with rfl | h2
  · obtain ⟨T, hT, hT'⟩ := hG.exists_isTree_le
    obtain ⟨v⟩ := hG.nonempty
    refine ⟨T, mem_filter.2 ⟨mem_good.2 ⟨hT'.isAcyclic, ?_⟩, hT⟩⟩
    rw [card_eq_one]
    refine ⟨comp T v, ?_⟩
    ext C
    rw [mem_comps, mem_singleton]
    exact ⟨fun ⟨w, hw⟩ => hw ▸ comp_eq_iff.2 (hT'.connected.preconnected w v), fun h => ⟨v, h.symm⟩⟩
  · obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
    obtain ⟨F, hF, hFa, hFc, _⟩ := exists_forest_sep hG hxy (Fintype.card V - s) (by omega)
    exact ⟨F, mem_filter.2 ⟨mem_good.2 ⟨hFa, by omega⟩, hF⟩⟩

end ForestRatio
