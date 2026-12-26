import ForestRatio.Exists

/-!
# The weight form of the normalized matching property

Bencs and Csikvari state (arXiv 2609.18611 v1, after Definition 5.9) that the normalized matching property is equivalent to the existence of
nonnegative weights on the edges of the bipartite graph with constant sums `1 / |A|` and `1 / |B|`.  The flow gives such
weights directly, and they are strictly positive on every edge.
-/

set_option linter.unusedSectionVars false

namespace ForestRatio
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Two forests, one inside the other, with the same number of components are equal. -/
lemma eq_of_le_of_card {F K : SimpleGraph V} (hK : K.IsAcyclic) (h : F ≤ K)
    (hc : (comps F).card = (comps K).card) : F = K := by
  have h1 := (hK.anti h).ncard_edgeSet_add_card_connectedComponent
  have h2 := hK.ncard_edgeSet_add_card_connectedComponent
  rw [card_comps] at h1 h2
  exact edgeSet_inj.1 (Set.eq_of_subset_of_ncard_le (edgeSet_subset_edgeSet.2 h) (by omega) (Set.toFinite _))

/-- If the forest `F` lies in the forest `K` and has one component more, then `K` is `F` plus one edge. -/
lemma exists_edge {d : ℕ} {F K : SimpleGraph V} (hF : F ∈ good V (d + 2)) (hK : K ∈ good V (d + 1)) (h : F ≤ K) :
    ∃ u v, ¬ F.Reachable u v ∧ F ⊔ edge u v = K := by
  obtain ⟨hFa, hFc⟩ := mem_good.1 hF
  obtain ⟨hKa, hKc⟩ := mem_good.1 hK
  obtain ⟨u, v, huv, hn⟩ : ∃ u v, K.Adj u v ∧ ¬ F.Adj u v := by
    by_contra h1
    push Not at h1
    have : F = K := le_antisymm h fun a b hab => h1 a b hab
    rw [this] at hFc; omega
  have h2 : ¬ F.Reachable u v := fun h3 => by
    refine isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hKa huv) (h3.mono fun a b hab => ?_)
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨h hab, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hn hab
    · exact hn hab.symm
  have h4 := card_comps_add h2
  exact ⟨u, v, h2, eq_of_le_of_card hKa (sup_le h ((edge_le_iff K).2 (Or.inr huv))) (by omega)⟩

/-- Flow from `K` to `F`. -/
noncomputable def flow (d : ℕ) (F K : SimpleGraph V) : ℚ :=
  ∑ x ∈ (Lset {F}).filter (fun x => (join x).1 = K), phi' d (join x)

lemma flow_nonneg (d : ℕ) (F K : SimpleGraph V) : 0 ≤ flow d F K := sum_nonneg fun _ _ => phi_nonneg _ _ _ _

lemma flow_pos {d : ℕ} {F K : SimpleGraph V} (hF : F ∈ good V (d + 2)) (hK : K ∈ good V (d + 1)) (h : F ≤ K) :
    0 < flow d F K := by
  obtain ⟨u, v, huv, rfl⟩ := exists_edge hF hK h
  refine sum_pos' (fun _ _ => phi_nonneg _ _ _ _) ⟨⟨F, u, v, u⟩, mem_filter.2 ⟨mem_Lset.2
    ⟨mem_singleton_self F, huv, Reachable.refl u⟩, rfl⟩, ?_⟩
  exact phi_pos d (reach_add.2 (Or.inr (Or.inl ⟨Reachable.refl u, Reachable.refl v⟩)))
    (fun h : v = u => huv (h ▸ Reachable.refl v))

lemma flow_eq_zero {d : ℕ} {F K : SimpleGraph V} (h : ¬ F ≤ K) : flow d F K = 0 := by
  rw [flow, filter_eq_empty_iff.2, sum_empty]
  rintro ⟨F', r, v, u⟩ hx rfl
  obtain ⟨h1, _⟩ := mem_Lset.1 hx
  rw [mem_singleton] at h1
  subst h1
  exact h le_sup_left

lemma flow_in {d : ℕ} {F : SimpleGraph V} (hF : F ∈ good V (d + 2)) :
    ∑ K ∈ good V (d + 1), flow d F K = Oin (Fintype.card V) d := by
  have h := sum_Lset d (singleton_subset_iff.2 hF)
  rw [card_singleton, Nat.cast_one, one_mul] at h
  rw [← h]
  refine sum_fiberwise_of_maps_to ?_ _
  rintro ⟨F', r, v, u⟩ hx
  obtain ⟨h1, h2, h3⟩ := mem_Lset.1 hx
  rw [mem_singleton] at h1
  subst h1
  exact join_good hF fun h => h2 (h3.trans h)

lemma flow_out {d : ℕ} {K : SimpleGraph V} (hK : K ∈ good V (d + 1)) :
    ∑ F ∈ good V (d + 2), flow d F K = Iout (Fintype.card V) d := by
  have h := sum_Rset d (singleton_subset_iff.2 hK)
  rw [card_singleton, Nat.cast_one, one_mul] at h
  have h1 : Rset {K} = ((Lset (good V (d + 2))).filter fun x => (join x).1 = K).image join := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (Rset_subset d (A := good V (d + 2)) (singleton_subset_iff.2 hK)
        (fun _ _ F hF _ => hF) hy)
      exact mem_image.2 ⟨x, mem_filter.2 ⟨hx, mem_singleton.1 (mem_Rset.1 hy).1⟩, rfl⟩
    · intro hy
      obtain ⟨⟨F, r, v, u⟩, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨hx, h2⟩ := mem_filter.1 hx
      obtain ⟨_, h3, h4⟩ := mem_Lset.1 hx
      exact mem_Rset.2 ⟨mem_singleton.2 h2, fun h : v = r => h3 (h ▸ Reachable.refl v),
        reach_add.2 (Or.inr (Or.inl ⟨h4, Reachable.refl v⟩))⟩
  rw [← h, h1, sum_image ((join_injOn _).mono (coe_subset.2 (filter_subset _ _)))]
  simp only [flow, sum_filter]
  conv_rhs => rw [Lset, sum_sigma]
  refine sum_congr rfl fun F _ => ?_
  rw [Lset, sum_sigma, sum_singleton]

/-- **Conjecture 5.10, weight form**, with strictly positive weights: for `2 ≤ s ≤ n` there is a weight function on pairs
(forest `F` of `K_n` with `s` components, forest `K` with `s - 1` components), positive exactly when `F ⊆ K`, with sum
`1 / F_s(K_n)` over all `K` for each `F` and sum `1 / F_{s-1}(K_n)` over all `F` for each `K`. -/
theorem exists_weights {s : ℕ} (h2 : 2 ≤ s) (hs : s ≤ Fintype.card V) :
    ∃ w : SimpleGraph V → SimpleGraph V → ℚ,
      (∀ F ∈ spanningForests (⊤ : SimpleGraph V) s, ∀ K ∈ spanningForests (⊤ : SimpleGraph V) (s - 1),
        0 ≤ w F K ∧ (0 < w F K ↔ F ≤ K)) ∧
      (∀ F ∈ spanningForests (⊤ : SimpleGraph V) s,
        ∑ᶠ K ∈ spanningForests (⊤ : SimpleGraph V) (s - 1), w F K = 1 / numForests (⊤ : SimpleGraph V) s) ∧
      (∀ K ∈ spanningForests (⊤ : SimpleGraph V) (s - 1),
        ∑ᶠ F ∈ spanningForests (⊤ : SimpleGraph V) s, w F K = 1 / numForests (⊤ : SimpleGraph V) (s - 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 2 := ⟨s - 2, by omega⟩
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty V := ⟨v⟩
  have hO := Oin_pos hn d
  have hg2 : (0 : ℚ) < (good V (d + 2)).card := by
    exact_mod_cast numForests_top (V := V) (d + 2) ▸ numForests_pos connected_top (by omega) hs
  have hg1 : (0 : ℚ) < (good V (d + 1)).card := by
    exact_mod_cast numForests_top (V := V) (d + 1) ▸ numForests_pos connected_top (by omega) (by omega)
  have ht := flow_total V d
  rw [show d + 2 - 1 = d + 1 from rfl, spanningForests_top, spanningForests_top, numForests_top, numForests_top]
  have hpos : 0 < (good V (d + 2)).card * Oin (Fintype.card V) d := mul_pos hg2 hO
  refine ⟨fun F K => flow d F K / ((good V (d + 2)).card * Oin (Fintype.card V) d), ?_, ?_, ?_⟩
  · intro F hF K hK
    refine ⟨div_nonneg (flow_nonneg _ _ _) hpos.le, fun h => ?_, fun h => div_pos (flow_pos hF hK h) hpos⟩
    by_contra h1
    simp only [flow_eq_zero h1, zero_div, lt_self_iff_false] at h
  · intro F hF
    rw [finsum_mem_coe_finset, ← sum_div, flow_in hF]
    field_simp
  · intro K hK
    rw [finsum_mem_coe_finset, ← sum_div, flow_out hK, ← ht]
    have hI : 0 < Iout (Fintype.card V) d := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hg1.le (not_lt.1 h)
      linarith
    field_simp

end ForestRatio
