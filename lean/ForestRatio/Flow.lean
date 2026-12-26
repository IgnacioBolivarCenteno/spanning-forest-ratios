import ForestRatio.Sizes
import ForestRatio.Rooted
import Mathlib.Algebra.BigOperators.Field

/-!
# The flow between forests with `d + 1` and with `d + 2` components

`phi d K r v` is the flow sent by the forest `K` (with `d + 1` components), for the root `r` and the edge above `v`, to the
forest obtained by removing this edge.  `out_total` and `in_total` are the two constant totals, `join_inj` and
`join_surj` the bijection between (forest `K`, root `r`, vertex `v ≠ r` of the component of `r`) and
(forest `F`, root `r`, vertex `u` in the component of `r`, vertex `v` outside), `K = F + uv`.
-/

set_option linter.unusedSectionVars false

namespace ForestRatio
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Size of a component. -/
def sz (C : Finset V) : ℚ := C.card

lemma sz_nonneg (C : Finset V) : 0 ≤ sz C := Nat.cast_nonneg _

/-- The flow out of the forest `K` for the root `r` and the edge above `v`. -/
noncomputable def phi (d : ℕ) (K : SimpleGraph V) (r v : V) : ℚ :=
  (xi (Fintype.card V) d sz ((comps K).erase (comp K r)) * W (Fintype.card V) K r v
    + eta (Fintype.card V) d sz ((comps K).erase (comp K r))) / (comp K r).card

lemma card_V_pos (r : V) : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨r⟩

lemma phi_nonneg (d : ℕ) (K : SimpleGraph V) (r v : V) : 0 ≤ phi d K r v :=
  div_nonneg (add_nonneg (mul_nonneg (xi_nonneg (card_V_pos r) d fun C _ => sz_nonneg C) (W_nonneg _ _ _ _))
    (eta_nonneg (card_V_pos r) d fun C _ => sz_nonneg C)) (Nat.cast_nonneg _)

lemma card_comp_pos (K : SimpleGraph V) (r : V) : (0 : ℚ) < (comp K r).card := by
  exact_mod_cast card_pos.2 ⟨r, self_mem_comp K r⟩

lemma phi_pos (d : ℕ) {K : SimpleGraph V} {r v : V} (h : K.Reachable r v) (hv : v ≠ r) : 0 < phi d K r v := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 :=
    ⟨Fintype.card V - 1, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨r⟩)).symm⟩
  refine div_pos (add_pos_of_pos_of_nonneg (mul_pos (xi_pos (card_V_pos r) d fun C _ => sz_nonneg C) ?_)
    (eta_nonneg (card_V_pos r) d fun C _ => sz_nonneg C)) (card_comp_pos K r)
  rw [hm]; exact W_pos h hv m

lemma sz_pos {K : SimpleGraph V} {C : Finset V} (hC : C ∈ comps K) : 0 < sz C := by
  obtain ⟨w, rfl⟩ := mem_comps.1 hC
  exact card_comp_pos K w

/-- Every forest with `d + 1` components sends out `Iout`. -/
theorem out_total (d : ℕ) {K : SimpleGraph V} (hK : K.IsAcyclic) (hc : (comps K).card = d + 1) :
    ∑ r, ∑ v ∈ (comp K r).erase r, phi d K r v = Iout (Fintype.card V) d := by
  set n : ℚ := (Fintype.card V : ℚ) with hn
  let g : Finset V → ℚ := fun C => (xi n d sz ((comps K).erase C) * (sz C * (sz C - 1) / 2)
          + eta n d sz ((comps K).erase C) * (sz C - 1)) / sz C
  have h1 : ∀ r, ∑ v ∈ (comp K r).erase r, phi d K r v = g (comp K r) := fun r => by
    have h2 := W_sum (Fintype.card V) K r hK ((card_le_univ _).trans (Nat.le_succ _))
    have h3 : (((comp K r).erase r).card : ℚ) = (comp K r).card - 1 := by
      rw [← card_comp_erase K r]; push_cast; ring
    simp only [phi]
    rw [← sum_div, sum_add_distrib, ← mul_sum, h2, sum_const, nsmul_eq_mul, h3]
    simp only [g, sz, hn]; ring
  rw [sum_congr rfl fun r _ => h1 r, sum_comp_eq K g, ← I_id n d sz (comps K) hc (sum_card_comps K)]
  refine sum_congr rfl fun C hC => ?_
  have := (sz_pos hC).ne'
  exact mul_div_cancel₀ _ this

lemma compl_comp_eq (F : SimpleGraph V) (r : V) :
    univ \ comp F r = ((comps F).erase (comp F r)).biUnion id := by
  ext z
  simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, id]
  constructor
  · intro h
    exact ⟨comp F z, mem_erase.2 ⟨fun h1 => h (mem_comp.2 (comp_eq_iff.1 h1).symm), comp_mem_comps F z⟩,
      self_mem_comp F z⟩
  · rintro ⟨C, hC, hz⟩ h
    obtain ⟨h1, h2⟩ := mem_erase.1 hC
    exact h1 ((eq_comp_of_mem h2 hz).trans (comp_eq_iff.2 (mem_comp.1 h).symm))

lemma comps_disjoint (F : SimpleGraph V) : Set.PairwiseDisjoint (↑(comps F) : Set (Finset V)) id := by
  intro A hA B hB hne
  rw [Function.onFun, Finset.disjoint_left]
  intro w hw hw'
  exact hne ((eq_comp_of_mem hA hw).trans (eq_comp_of_mem hB hw').symm)

/-- A sum over ordered pairs of an antisymmetric function vanishes. -/
lemma sum_antisymm {α : Type*} [DecidableEq α] (S : Finset α) (T : α → α → ℚ) (hT : ∀ a b, T a b = - T b a) :
    ∑ a ∈ S, ∑ b ∈ S.erase a, T a b = 0 := by
  have h : ∑ a ∈ S, ∑ b ∈ S.erase a, T a b = ∑ b ∈ S, ∑ a ∈ S.erase b, T a b :=
    sum_comm' fun a b => by simp only [mem_erase]; tauto
  have h2 : ∑ b ∈ S, ∑ a ∈ S.erase b, T a b = - ∑ b ∈ S, ∑ a ∈ S.erase b, T b a := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun a _ => hT a b
  linarith

/-- What a pair of components `A` (with the root) and `B` of `F` receives, divided by the number of roots. -/
lemma pair_total (d : ℕ) {F : SimpleGraph V} (hF : F.IsAcyclic) (r : V) {B : Finset V}
    (hB : B ∈ (comps F).erase (comp F r)) :
    ∑ v ∈ B, ∑ u ∈ comp F r, phi d (F ⊔ edge u v) r v
      = (xi (Fintype.card V) d sz (((comps F).erase (comp F r)).erase B) * sz (comp F r) ^ 2
        + eta (Fintype.card V) d sz (((comps F).erase (comp F r)).erase B) * (sz (comp F r) * sz B))
        / (sz (comp F r) + sz B) := by
  obtain ⟨h1, h2⟩ := mem_erase.1 hB
  obtain ⟨v₀, rfl⟩ := mem_comps.1 h2
  have hv₀ : ¬ F.Reachable r v₀ := fun h => h1 (comp_eq_iff.2 h).symm
  have hcard : (comp F r).card + (comp F v₀).card ≤ Fintype.card V + 1 := by
    rw [← card_union_of_disjoint (comp_disjoint hv₀)]
    exact (card_le_univ _).trans (Nat.le_succ _)
  have h3 : ∀ v ∈ comp F v₀, ∀ u ∈ comp F r, phi d (F ⊔ edge u v) r v
      = (xi (Fintype.card V) d sz (((comps F).erase (comp F r)).erase (comp F v₀))
          * W (Fintype.card V) (F ⊔ edge u v) r v
        + eta (Fintype.card V) d sz (((comps F).erase (comp F r)).erase (comp F v₀)))
        / (sz (comp F r) + sz (comp F v₀)) := fun v hv u hu => by
    have e1 := comp_eq_iff.2 (mem_comp.1 hv)
    have e2 := comp_eq_iff.2 (mem_comp.1 hu)
    have huv : ¬ F.Reachable u v := fun h => hv₀ (((mem_comp.1 hu).trans h).trans (mem_comp.1 hv).symm)
    have e3 : comp (F ⊔ edge u v) r = comp (F ⊔ edge u v) u :=
      comp_eq_iff.2 ((mem_comp.1 hu).mono le_sup_left)
    have e4 := card_comp_add_left (Reachable.refl u) huv
    rw [phi, e3, comps_add F u v, e4, ← e1, ← e2]
    simp only [sz]; push_cast; rfl
  rw [sum_congr rfl fun v hv => sum_congr rfl (h3 v hv)]
  have h4 := W_in (Fintype.card V) F r v₀ hF hv₀ hcard
  simp only [← sum_div, sum_add_distrib, ← mul_sum, h4, sum_const, nsmul_eq_mul]
  simp only [sz]; ring

/-- Every forest with `d + 2` components receives `Oin`. -/
theorem in_total (d : ℕ) {F : SimpleGraph V} (hF : F.IsAcyclic) (hc : (comps F).card = d + 2) :
    ∑ r, ∑ v ∈ univ \ comp F r, ∑ u ∈ comp F r, phi d (F ⊔ edge u v) r v = Oin (Fintype.card V) d := by
  set n : ℚ := (Fintype.card V : ℚ) with hn
  set X : Finset V → Finset V → ℚ := fun A B => xi n d sz (((comps F).erase A).erase B) with hX
  set Y : Finset V → Finset V → ℚ := fun A B => eta n d sz (((comps F).erase A).erase B) with hY
  have hXs : ∀ A B, X A B = X B A := fun A B => by simp only [hX]; rw [erase_right_comm]
  have hYs : ∀ A B, Y A B = Y B A := fun A B => by simp only [hY]; rw [erase_right_comm]
  let g : Finset V → ℚ := fun A => ∑ B ∈ (comps F).erase A,
          (X A B * sz A ^ 2 + Y A B * (sz A * sz B)) / (sz A + sz B)
  have h1 : ∀ r, ∑ v ∈ univ \ comp F r, ∑ u ∈ comp F r, phi d (F ⊔ edge u v) r v = g (comp F r) := fun r => by
    rw [compl_comp_eq, sum_biUnion ((comps_disjoint F).subset (by
      intro A hA; exact mem_coe.2 (mem_of_mem_erase (mem_coe.1 hA))))]
    exact sum_congr rfl fun B hB => pair_total d hF r hB
  rw [sum_congr rfl fun r _ => h1 r, sum_comp_eq F g, ← O_id n d sz (comps F) hc (sum_card_comps F), ← sub_eq_zero,
    ← sum_sub_distrib]
  rw [← sum_antisymm (comps F) (fun A B => sz A * sz B * (Y A B - X A B) * (sz A - sz B) / (2 * (sz A + sz B)))
    (fun A B => by rw [hXs A B, hYs A B, add_comm (sz A) (sz B)]; ring)]
  refine sum_congr rfl fun A hA => ?_
  simp only [g]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun B hB => ?_
  have hA' := sz_pos hA
  have hB' := sz_pos (mem_of_mem_erase hB)
  have : sz A + sz B ≠ 0 := by positivity
  change sz A * _ - (sz A ^ 2 * X A B + sz A * sz B / 2 * (Y A B - X A B)) = _
  field_simp
  ring

/-! ### The bijection -/

lemma sup_edge_cancel {F F' : SimpleGraph V} {u v : V} (h : F ⊔ edge u v = F' ⊔ edge u v) (hF : ¬ F.Adj u v) :
    F ≤ F' := by
  intro a b hab
  have h1 : (F' ⊔ edge u v).Adj a b := by rw [← h]; exact Or.inl hab
  rw [sup_adj, edge_adj] at h1
  rcases h1 with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
  · exact h1
  · exact absurd hab hF
  · exact absurd hab.symm hF

lemma join_inj {F F' : SimpleGraph V} {r u u' v : V} (h : F ⊔ edge u v = F' ⊔ edge u' v)
    (hu : F.Reachable r u) (hv : ¬ F.Reachable r v) (hu' : F'.Reachable r u') (hv' : ¬ F'.Reachable r v) :
    F = F' ∧ u = u' := by
  have key : ∀ z, F'.Reachable r z → F.Reachable r z := by
    intro z hz
    rw [reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact Reachable.refl r
    | @tail b c hb hbc ih =>
      have hb' : F'.Reachable r b := (reachable_iff_reflTransGen r b).2 hb
      have hc' := hb'.trans hbc.reachable
      have h1 : (F ⊔ edge u v).Adj b c := by rw [h]; exact Or.inl hbc
      rw [sup_adj, edge_adj] at h1
      rcases h1 with h1 | ⟨⟨_, rfl⟩ | ⟨rfl, _⟩, _⟩
      · exact ih.trans h1.reachable
      · exact absurd hc' hv'
      · exact absurd hb' hv'
  have hne : u' ≠ v := by rintro rfl; exact hv' hu'
  have h1 : (F ⊔ edge u v).Adj u' v := by
    rw [h, sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
  rw [sup_adj, edge_adj] at h1
  have h2 : u = u' := by
    rcases h1 with h1 | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩
    · exact absurd ((key u' hu').trans h1.reachable) hv
    · exact h1.symm
    · exact absurd h1 hne
  subst h2
  exact ⟨le_antisymm (sup_edge_cancel h fun h3 => hv (hu.trans h3.reachable))
    (sup_edge_cancel h.symm fun h3 => hv' (hu'.trans h3.reachable)), rfl⟩

lemma join_surj {K : SimpleGraph V} (hK : K.IsAcyclic) {r v : V} (h : K.Reachable r v) (hv : v ≠ r) :
    ∃ F u, F.IsAcyclic ∧ F.Reachable r u ∧ ¬ F.Reachable r v ∧ K = F ⊔ edge u v := by
  obtain ⟨p, hp⟩ := h.symm.exists_isPath
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ u _ hvu q =>
    rw [Walk.cons_isPath_iff] at hp
    have h1 : (K.deleteEdges {s(v, u)}).Reachable u r := by
      rw [reachable_deleteEdges_iff_exists_walk]
      exact ⟨q, fun h2 => hp.2 (q.fst_mem_support_of_mem_edges h2)⟩
    have h2 : ¬ (K.deleteEdges {s(v, u)}).Reachable v u :=
      isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hK hvu)
    refine ⟨K.deleteEdges {s(v, u)}, u, hK.anti (deleteEdges_le _), h1.symm, fun h3 => h2 (h3.symm.trans h1.symm), ?_⟩
    ext a b
    rw [sup_adj, edge_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · intro h3
      by_cases h4 : a = v ∧ b = u ∨ a = u ∧ b = v
      · exact Or.inr ⟨h4.symm, h3.ne⟩
      · exact Or.inl ⟨h3, h4⟩
    · rintro (h3 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact h3.1
      · exact hvu.symm
      · exact hvu

end ForestRatio
