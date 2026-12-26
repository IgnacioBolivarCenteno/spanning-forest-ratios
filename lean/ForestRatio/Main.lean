import ForestRatio.Statement
import ForestRatio.Exists
import ForestRatio.Weights

/-!
# Main theorems

* `forests_normalizedMatching`, `forests_normalizedMatching_down`: Conjecture 5.10, from both sides.
* `numForests_mul_le`, `numForests_mul_eq_iff`: Conjecture 5.8, multiplied out, with the case of equality.
* `numForests_mul_lt`, `numForests_mul_tree_lt`: strict inequalities of 5.8 and 5.7 for connected `G ≠ K_n`.
* `exists_weights` (in `ForestRatio/Weights.lean`): the weight form of 5.10, with strictly positive weights.
* `conjecture510`, `conjecture58`, `conjecture57`: the statements of `ForestRatio/Statement.lean`.
-/

namespace ForestRatio
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Passing from the flow inequality to the inequality between cardinalities. -/
lemma cancel_flow {a b k l : ℕ} {I O : ℚ} (hO : 0 < O) (ht : (k : ℚ) * I = l * O) (h : (b : ℚ) * I ≤ a * O) :
    b * l ≤ a * k := by
  have h1 : ((b * l : ℕ) : ℚ) * O ≤ ((a * k : ℕ) : ℚ) * O := by
    push_cast
    calc (b : ℚ) * l * O = b * I * k := by linear_combination (-(b : ℚ)) * ht
      _ ≤ a * O * k := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)
      _ = a * k * O := by ring
  exact_mod_cast le_of_mul_le_mul_right h1 hO

/-- **Conjecture 5.10.** For `2 ≤ s ≤ n`, every set `S` of forests of `K_n` with `s` components satisfies
`|S| F_{s-1}(K_n) ≤ |N(S)| F_s(K_n)`, where `N(S)` is the set of forests with `s - 1` components that contain a member
of `S`. -/
theorem forests_normalizedMatching {s : ℕ} (h2 : 2 ≤ s) (hs : s ≤ Fintype.card V) :
    NormalizedMatching (spanningForests (⊤ : SimpleGraph V) s) (spanningForests ⊤ (s - 1)) (fun F F' => F ≤ F') := by
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 2 := ⟨s - 2, by omega⟩
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hO := Oin_pos hn d
  intro S hS
  rw [show d + 2 - 1 = d + 1 from rfl, spanningForests_top, spanningForests_top] at *
  set N : Finset (SimpleGraph V) := (good V (d + 1)).filter fun K => ∃ F ∈ S, F ≤ K with hN
  have h3 : {b ∈ (↑(good V (d + 1)) : Set (SimpleGraph V)) | ∃ a ∈ S, a ≤ b} = ↑N := by
    ext K; simp [hN]
  rw [h3, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card']
  have h4 := flow_up d (A := S.toFinset) (B := N) (fun F hF => mem_coe.1 (hS (Set.mem_toFinset.1 hF)))
    (filter_subset _ _) fun F hF K hK h => mem_filter.2 ⟨hK, F, Set.mem_toFinset.1 hF, h⟩
  have h5 := flow_total V d
  have h6 : ((S.toFinset.card * (good V (d + 1)).card : ℕ) : ℚ) * Oin (Fintype.card V) d
      ≤ ((N.card * (good V (d + 2)).card : ℕ) : ℚ) * Oin (Fintype.card V) d := by
    push_cast
    calc (S.toFinset.card : ℚ) * (good V (d + 1)).card * Oin (Fintype.card V) d
        = S.toFinset.card * Oin (Fintype.card V) d * (good V (d + 1)).card := by ring
      _ ≤ N.card * Iout (Fintype.card V) d * (good V (d + 1)).card :=
        mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
      _ = N.card * (good V (d + 2)).card * Oin (Fintype.card V) d := by linear_combination (N.card : ℚ) * h5
  exact_mod_cast le_of_mul_le_mul_right h6 hO

/-- **Conjecture 5.10, from the other side.** Every set `S` of forests of `K_n` with `s - 1` components satisfies
`|S| F_s(K_n) ≤ |N(S)| F_{s-1}(K_n)`, where `N(S)` is the set of forests with `s` components contained in a member of
`S`. -/
theorem forests_normalizedMatching_down {s : ℕ} (h2 : 2 ≤ s) (hs : s ≤ Fintype.card V) :
    NormalizedMatching (spanningForests (⊤ : SimpleGraph V) (s - 1)) (spanningForests ⊤ s) (fun F' F => F ≤ F') := by
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 2 := ⟨s - 2, by omega⟩
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  intro S hS
  rw [show d + 2 - 1 = d + 1 from rfl, spanningForests_top, spanningForests_top] at *
  set N : Finset (SimpleGraph V) := (good V (d + 2)).filter fun F => ∃ K ∈ S, F ≤ K with hN
  have h3 : {b ∈ (↑(good V (d + 2)) : Set (SimpleGraph V)) | ∃ a ∈ S, b ≤ a} = ↑N := by
    ext K; simp [hN]
  rw [h3, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card']
  exact cancel_flow (Oin_pos hn d) (flow_total V d)
    (flow_down d (A := N) (B := S.toFinset) (filter_subset _ _)
      (fun F hF => mem_coe.1 (hS (Set.mem_toFinset.1 hF)))
      fun K hK F hF h => mem_filter.2 ⟨hF, K, Set.mem_toFinset.1 hK, h⟩)

/-- **Conjecture 5.8, multiplied out.** `F_s(K_n) F_{s-1}(G) ≤ F_s(G) F_{s-1}(K_n)` for every graph `G` on `n` vertices
(connectedness is not needed in this form). -/
theorem numForests_mul_le (G : SimpleGraph V) {s : ℕ} (h2 : 2 ≤ s) (hs : s ≤ Fintype.card V) :
    numForests (⊤ : SimpleGraph V) s * numForests G (s - 1)
      ≤ numForests G s * numForests (⊤ : SimpleGraph V) (s - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 2 := ⟨s - 2, by omega⟩
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  rw [show d + 2 - 1 = d + 1 from rfl, numForests_top, numForests_top, numForests_eq, numForests_eq,
    mul_comm (good V (d + 2)).card]
  exact cancel_flow (Oin_pos hn d) (flow_total V d) (flow_down d (filter_subset _ _) (filter_subset _ _)
    fun K hK F hF h => mem_filter.2 ⟨hF, h.trans (mem_filter.1 hK).2⟩)

/-- The inequality of Conjecture 5.8 is strict for connected `G ≠ K_n`. -/
theorem numForests_mul_lt {G : SimpleGraph V} (hG : G.Connected) (hne : G ≠ ⊤) {s : ℕ} (h2 : 2 ≤ s)
    (hs : s ≤ Fintype.card V) :
    numForests (⊤ : SimpleGraph V) s * numForests G (s - 1)
      < numForests G s * numForests (⊤ : SimpleGraph V) (s - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 2 := ⟨s - 2, by omega⟩
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hk : 0 < numForests (⊤ : SimpleGraph V) (d + 1) :=
    numForests_pos (hG.mono le_top) (by omega) (by omega)
  obtain ⟨x, y, hxy, hadj⟩ : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.2 fun a b hab => h a b hab.ne)
  obtain ⟨F, hF, hFa, hFc, hFxy⟩ := exists_forest_sep hG hxy (Fintype.card V - (d + 2)) (by omega)
  rw [numForests_top] at hk
  rw [show d + 2 - 1 = d + 1 from rfl, numForests_top, numForests_top, numForests_eq, numForests_eq]
  have h4 := flow_down_lt d (A := (good V (d + 2)).filter fun K => K ≤ G)
    (B := (good V (d + 1)).filter fun K => K ≤ G) (filter_subset _ _) (filter_subset _ _)
    (fun K hK F hF h => mem_filter.2 ⟨hF, h.trans (mem_filter.1 hK).2⟩)
    (mem_filter.2 ⟨mem_good.2 ⟨hFa, by omega⟩, hF⟩) hFxy fun h => hadj ((mem_filter.1 h).2 (by
      rw [sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩))
  have h5 := flow_total V d
  set a := ((good V (d + 2)).filter fun K => K ≤ G).card
  set b := ((good V (d + 1)).filter fun K => K ≤ G).card
  have h6 : (((good V (d + 2)).card * b : ℕ) : ℚ) * Oin (Fintype.card V) d
      < ((a * (good V (d + 1)).card : ℕ) : ℚ) * Oin (Fintype.card V) d := by
    push_cast
    calc ((good V (d + 2)).card : ℚ) * b * Oin (Fintype.card V) d
        = b * Iout (Fintype.card V) d * (good V (d + 1)).card := by linear_combination (-(b : ℚ)) * h5
      _ < a * Oin (Fintype.card V) d * (good V (d + 1)).card :=
        mul_lt_mul_of_pos_right h4 (by exact_mod_cast hk)
      _ = a * (good V (d + 1)).card * Oin (Fintype.card V) d := by ring
  exact_mod_cast lt_of_mul_lt_mul_right h6 (Oin_pos hn d).le

/-- Equality in Conjecture 5.8 holds only for the complete graph. -/
theorem numForests_mul_eq_iff {G : SimpleGraph V} (hG : G.Connected) {s : ℕ} (h2 : 2 ≤ s)
    (hs : s ≤ Fintype.card V) :
    numForests G s * numForests (⊤ : SimpleGraph V) (s - 1)
      = numForests (⊤ : SimpleGraph V) s * numForests G (s - 1) ↔ G = ⊤ := by
  constructor
  · intro h
    by_contra hne
    exact absurd h (numForests_mul_lt hG hne h2 hs).ne'
  · rintro rfl; rfl

/-- **Conjecture 5.7, multiplied out**, for connected `G ≠ K_n` (strict inequality). -/
theorem numForests_mul_tree_lt {G : SimpleGraph V} (hG : G.Connected) (hne : G ≠ ⊤) {s : ℕ} (h2 : 2 ≤ s)
    (hs : s ≤ Fintype.card V) :
    numForests (⊤ : SimpleGraph V) s * numForests G 1 < numForests G s * numForests (⊤ : SimpleGraph V) 1 := by
  induction s, h2 using Nat.le_induction with
  | base => exact numForests_mul_lt hG hne le_rfl hs
  | succ s h2 ih =>
    have h1 := ih (by omega)
    have h3 := numForests_mul_lt hG hne (s := s + 1) (by omega) hs
    rw [Nat.add_sub_cancel] at h3
    have hg : 0 < numForests G s := numForests_pos hG (by omega) (by omega)
    have hk : 0 < numForests (⊤ : SimpleGraph V) s := numForests_pos (hG.mono le_top) (by omega) (by omega)
    have h4 := Nat.mul_lt_mul'' h3 h1
    refine lt_of_mul_lt_mul_right (a := numForests G s * numForests (⊤ : SimpleGraph V) s) ?_ (Nat.zero_le _)
    calc _ = numForests (⊤ : SimpleGraph V) (s + 1) * numForests G s
          * (numForests (⊤ : SimpleGraph V) s * numForests G 1) := by ring
      _ < _ := h4
      _ = _ := by ring

theorem conjecture510 : Conjecture510 := fun _ _ _ h2 hs =>
  ⟨forests_normalizedMatching h2 hs, forests_normalizedMatching_down h2 hs⟩

omit [Fintype V] in
/-- Ratio form of a strict or trivial comparison. -/
lemma ratio_form {G : SimpleGraph V} {a b k l : ℕ} (hb : 0 < b) (hl : 0 < l) (h1 : G ≠ ⊤ → k * b < a * l)
    (h2 : G = ⊤ → a = k ∧ b = l) :
    (k : ℚ) / l ≤ (a : ℚ) / b ∧ ((a : ℚ) / b = (k : ℚ) / l ↔ G = ⊤) := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hl' : (0 : ℚ) < l := by exact_mod_cast hl
  by_cases h : G = ⊤
  · obtain ⟨rfl, rfl⟩ := h2 h
    exact ⟨le_rfl, fun _ => h, fun _ => rfl⟩
  · have h3 : (k : ℚ) / l < (a : ℚ) / b := by
      rw [div_lt_div_iff₀ hl' hb']; exact_mod_cast h1 h
    exact ⟨h3.le, fun h4 => absurd h4 h3.ne', fun h4 => absurd h4 h⟩

theorem conjecture58 : Conjecture58 := fun _ _ _ _ hG h2 hs =>
  ratio_form (numForests_pos hG (by omega) (by omega)) (numForests_pos (hG.mono le_top) (by omega) (by omega))
    (fun h => numForests_mul_lt hG h h2 hs) (by rintro rfl; exact ⟨rfl, rfl⟩)

theorem conjecture57 : Conjecture57 := fun _ _ _ _ hG h2 hs =>
  ratio_form (numForests_pos hG (by omega) (by omega)) (numForests_pos (hG.mono le_top) (by omega) (by omega))
    (fun h => numForests_mul_tree_lt hG h h2 hs) (by rintro rfl; exact ⟨rfl, rfl⟩)

end ForestRatio
