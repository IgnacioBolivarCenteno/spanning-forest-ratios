import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Components, branches at a root, adding an edge

`comp H v` is the vertex set of the component of `v`, `comps H` the set of these vertex sets, `del H r` is `H` without
the edges at `r`, `nb H r` the set of neighbours of `r`.  In a forest the component of `r` is the disjoint union of `{r}`
and of the sets `comp (del H r) y`, `y ∈ nb H r` (the branches at `r`).
-/

set_option linter.unusedSectionVars false

namespace ForestRatio
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Vertex set of the component of `v`. -/
noncomputable def comp (H : SimpleGraph V) (v : V) : Finset V := univ.filter fun z => H.Reachable v z

/-- The set of all components, as vertex sets. -/
noncomputable def comps (H : SimpleGraph V) : Finset (Finset V) := univ.image (comp H)

/-- `H` without the edges at `r`. -/
def del (H : SimpleGraph V) (r : V) : SimpleGraph V := H.deleteEdges {e | r ∈ e}

/-- Neighbours of `r`. -/
noncomputable def nb (H : SimpleGraph V) (r : V) : Finset V := univ.filter fun y => H.Adj r y

variable {H : SimpleGraph V} {r u v y z a b : V}

@[simp] lemma mem_comp : z ∈ comp H v ↔ H.Reachable v z := by simp [comp]

@[simp] lemma mem_nb : y ∈ nb H r ↔ H.Adj r y := by simp [nb]

lemma self_mem_comp (H : SimpleGraph V) (v : V) : v ∈ comp H v := mem_comp.2 (Reachable.refl v)

lemma comp_eq_iff : comp H u = comp H v ↔ H.Reachable u v := by
  constructor
  · intro h
    have := self_mem_comp H v
    rw [← h] at this
    exact mem_comp.1 this
  · intro h
    ext z
    simp only [mem_comp]
    exact ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

lemma comp_mem_comps (H : SimpleGraph V) (v : V) : comp H v ∈ comps H := mem_image_of_mem _ (mem_univ v)

lemma mem_comps {C : Finset V} : C ∈ comps H ↔ ∃ v, comp H v = C := by simp [comps]

lemma eq_comp_of_mem {C : Finset V} (hC : C ∈ comps H) (hv : v ∈ C) : C = comp H v := by
  obtain ⟨w, rfl⟩ := mem_comps.1 hC
  exact comp_eq_iff.2 (mem_comp.1 hv)

lemma del_adj : (del H r).Adj a b ↔ H.Adj a b ∧ a ≠ r ∧ b ≠ r := by
  rw [del, deleteEdges_adj]
  refine and_congr_right fun _ => ?_
  change ¬ (r ∈ s(a, b)) ↔ _
  rw [Sym2.mem_iff, not_or, ne_comm (a := a), ne_comm (a := b)]

lemma del_le (H : SimpleGraph V) (r : V) : del H r ≤ H := deleteEdges_le _

lemma eq_of_reach_del (h : (del H r).Reachable r z) : z = r := by
  rw [reachable_iff_reflTransGen] at h
  rcases h.cases_head with h | ⟨c, h, _⟩
  · exact h.symm
  · exact absurd rfl (del_adj.1 h).2.1

lemma ne_of_reach_del (hy : y ≠ r) (h : (del H r).Reachable y z) : z ≠ r := by
  rintro rfl
  exact hy (eq_of_reach_del h.symm)

/-- Distinct neighbours of `r` lie in distinct branches. -/
lemma branch_unique (hH : H.IsAcyclic) (hy : H.Adj r y) (hz : H.Adj r z) (h : (del H r).Reachable y z) : y = z := by
  by_contra hne
  refine isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hH hy) ?_
  have h1 : (H.deleteEdges {s(r, y)}).Adj r z := by
    rw [deleteEdges_adj]
    refine ⟨hz, fun h2 => hne ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h2
    rcases h2 with ⟨_, h2⟩ | ⟨h2, h3⟩
    · exact h2.symm
    · rw [← h2, h3]
  refine h1.reachable.trans (h.symm.mono fun a b hab => ?_)
  obtain ⟨hab, ha, hb⟩ := del_adj.1 hab
  rw [deleteEdges_adj]
  refine ⟨hab, fun h2 => ?_⟩
  rw [Set.mem_singleton_iff, Sym2.eq_iff] at h2
  rcases h2 with ⟨h2, _⟩ | ⟨_, h2⟩
  · exact ha h2
  · exact hb h2

lemma exists_branch (h : H.Reachable r z) : z = r ∨ ∃ y, H.Adj r y ∧ (del H r).Reachable y z := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ hbc ih =>
    by_cases hc : c = r
    · exact Or.inl hc
    right
    rcases ih with rfl | ⟨y, hy, hyb⟩
    · exact ⟨c, hbc, Reachable.refl c⟩
    · exact ⟨y, hy, hyb.trans (Adj.reachable (del_adj.2 ⟨hbc, ne_of_reach_del hy.ne' hyb, hc⟩))⟩

lemma comp_del_subset (hy : H.Adj r y) : comp (del H r) y ⊆ (comp H r).erase r := fun z hz => by
  rw [mem_comp] at hz
  exact mem_erase.2 ⟨ne_of_reach_del hy.ne' hz, mem_comp.2 (hy.reachable.trans (hz.mono (del_le H r)))⟩

lemma branches_disjoint (hH : H.IsAcyclic) :
    Set.PairwiseDisjoint (↑(nb H r) : Set V) fun y => comp (del H r) y := by
  intro y hy z hz hne
  rw [Function.onFun, Finset.disjoint_left]
  intro w hw hw'
  exact hne (branch_unique hH (mem_nb.1 hy) (mem_nb.1 hz) ((mem_comp.1 hw).trans (mem_comp.1 hw').symm))

lemma comp_erase_eq (H : SimpleGraph V) (r : V) :
    (comp H r).erase r = (nb H r).biUnion fun y => comp (del H r) y := by
  ext z
  rw [mem_biUnion]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_erase.1 h
    rcases exists_branch (mem_comp.1 h2) with h | ⟨y, hy, hyz⟩
    · exact absurd h h1
    · exact ⟨y, mem_nb.2 hy, mem_comp.2 hyz⟩
  · rintro ⟨y, hy, hz⟩
    exact comp_del_subset (mem_nb.1 hy) hz

/-- Sum over the component of `r` without `r`, branch by branch. -/
lemma sum_branches (hH : H.IsAcyclic) (f : V → ℚ) :
    ∑ v ∈ (comp H r).erase r, f v = ∑ y ∈ nb H r, ∑ v ∈ comp (del H r) y, f v := by
  rw [comp_erase_eq, sum_biUnion (branches_disjoint hH)]

lemma del_acyclic (hH : H.IsAcyclic) (r : V) : (del H r).IsAcyclic := hH.anti (del_le H r)

/-! ### Adding an edge -/

lemma reach_add : (H ⊔ edge u v).Reachable a b ↔
    H.Reachable a b ∨ (H.Reachable a u ∧ H.Reachable v b) ∨ (H.Reachable a v ∧ H.Reachable u b) := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl (Reachable.refl a)
    | @tail b c _ hbc ih =>
      rw [sup_adj, edge_adj] at hbc
      rcases hbc with hbc | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h.trans hbc.reachable)
        · exact Or.inr (Or.inl ⟨h1, h2.trans hbc.reachable⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans hbc.reachable⟩)
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h, Reachable.refl _⟩)
        · exact Or.inr (Or.inl ⟨h1, Reachable.refl _⟩)
        · exact Or.inl h1
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨h, Reachable.refl _⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, Reachable.refl _⟩)
  · have h0 : ∀ {x y}, H.Reachable x y → (H ⊔ edge u v).Reachable x y := fun h => h.mono le_sup_left
    have h1 : (H ⊔ edge u v).Reachable u v := by
      by_cases huv : u = v
      · rw [huv]
      · exact Adj.reachable (by rw [sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
    rintro (h | ⟨h2, h3⟩ | ⟨h2, h3⟩)
    · exact h0 h
    · exact (h0 h2).trans (h1.trans (h0 h3))
    · exact (h0 h2).trans (h1.symm.trans (h0 h3))

lemma comp_add_of_not (h1 : ¬ H.Reachable a u) (h2 : ¬ H.Reachable a v) : comp (H ⊔ edge u v) a = comp H a := by
  ext z; simp only [mem_comp, reach_add]; tauto

lemma comp_add_left (h : H.Reachable a u) : comp (H ⊔ edge u v) a = comp H a ∪ comp H v := by
  ext z
  simp only [mem_comp, reach_add, mem_union]
  constructor
  · rintro (h1 | ⟨_, h1⟩ | ⟨_, h1⟩)
    · exact Or.inl h1
    · exact Or.inr h1
    · exact Or.inl (h.trans h1)
  · rintro (h1 | h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h, h1⟩)

lemma comp_disjoint (h : ¬ H.Reachable u v) : Disjoint (comp H u) (comp H v) := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  exact h ((mem_comp.1 hw).trans (mem_comp.1 hw').symm)

lemma card_comp_add_left (h : H.Reachable a u) (huv : ¬ H.Reachable u v) :
    (comp (H ⊔ edge u v) a).card = (comp H a).card + (comp H v).card := by
  rw [comp_add_left h, card_union_of_disjoint (comp_disjoint fun h1 => huv (h.symm.trans h1))]

lemma del_add_ne (hu : u ≠ r) (hv : v ≠ r) : del (H ⊔ edge u v) r = del H r ⊔ edge u v := by
  ext a b
  simp only [del_adj, sup_adj, edge_adj]
  constructor
  · rintro ⟨h | h, h1, h2⟩
    · exact Or.inl ⟨h, h1, h2⟩
    · exact Or.inr h
  · rintro (⟨h, h1, h2⟩ | h)
    · exact ⟨Or.inl h, h1, h2⟩
    · refine ⟨Or.inr h, ?_⟩
      rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact ⟨hu, hv⟩
      · exact ⟨hv, hu⟩

lemma del_add_root (H : SimpleGraph V) (r v : V) : del (H ⊔ edge r v) r = del H r := by
  ext a b
  simp only [del_adj, sup_adj, edge_adj]
  tauto

lemma nb_add_ne (hu : u ≠ r) (hv : v ≠ r) : nb (H ⊔ edge u v) r = nb H r := by
  ext a
  simp only [mem_nb, sup_adj, edge_adj]
  constructor
  · rintro (h | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩)
    · exact h
    · exact absurd h.symm hu
    · exact absurd h.symm hv
  · exact Or.inl

lemma nb_add_root (hv : v ≠ r) : nb (H ⊔ edge r v) r = insert v (nb H r) := by
  ext a
  simp only [mem_nb, sup_adj, edge_adj, mem_insert]
  constructor
  · rintro (h | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩)
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd h.symm hv
  · rintro (rfl | h)
    · exact Or.inr ⟨by simp, hv.symm⟩
    · exact Or.inl h

lemma comp_del_of_not (h : ¬ H.Reachable r v) : comp (del H r) v = comp H v := by
  ext z
  simp only [mem_comp]
  refine ⟨fun h1 => h1.mono (del_le H r), fun h1 => ?_⟩
  rw [reachable_iff_reflTransGen] at h1
  induction h1 with
  | refl => exact Reachable.refl v
  | @tail b c hb hbc ih =>
    have hb' : H.Reachable v b := (reachable_iff_reflTransGen v b).2 hb
    refine ih.trans (Adj.reachable (del_adj.2 ⟨hbc, ?_, ?_⟩))
    · rintro rfl; exact h hb'.symm
    · rintro rfl; exact h (hb'.trans hbc.reachable).symm

/-- The components of `H + uv` other than that of `u` are those of `H` other than those of `u` and `v`. -/
lemma comps_add (H : SimpleGraph V) (u v : V) :
    (comps (H ⊔ edge u v)).erase (comp (H ⊔ edge u v) u) = ((comps H).erase (comp H u)).erase (comp H v) := by
  ext C
  simp only [mem_erase, mem_comps]
  constructor
  · rintro ⟨h1, w, rfl⟩
    have h2 : ¬ (H ⊔ edge u v).Reachable w u := fun h2 => h1 (comp_eq_iff.2 h2)
    rw [reach_add] at h2
    have h3 : ¬ H.Reachable w u := fun h3 => h2 (Or.inl h3)
    have h4 : ¬ H.Reachable w v := fun h4 => h2 (Or.inr (Or.inr ⟨h4, Reachable.refl u⟩))
    rw [comp_add_of_not h3 h4]
    exact ⟨fun h5 => h4 (comp_eq_iff.1 h5), fun h5 => h3 (comp_eq_iff.1 h5), w, rfl⟩
  · rintro ⟨h1, h2, w, rfl⟩
    have h3 : ¬ H.Reachable w u := fun h3 => h2 (comp_eq_iff.2 h3)
    have h4 : ¬ H.Reachable w v := fun h4 => h1 (comp_eq_iff.2 h4)
    refine ⟨fun h5 => ?_, w, comp_add_of_not h3 h4⟩
    rw [← comp_add_of_not h3 h4, comp_eq_iff, reach_add] at h5
    tauto

lemma card_comps_add (h : ¬ H.Reachable u v) : (comps (H ⊔ edge u v)).card + 1 = (comps H).card := by
  have h1 := congrArg card (comps_add H u v)
  have h2 : comp H v ∈ (comps H).erase (comp H u) :=
    mem_erase.2 ⟨fun h3 => h (comp_eq_iff.1 h3).symm, comp_mem_comps H v⟩
  rw [card_erase_of_mem (comp_mem_comps _ u), card_erase_of_mem h2, card_erase_of_mem (comp_mem_comps H u)] at h1
  have h3 : 0 < (comps (H ⊔ edge u v)).card := card_pos.2 ⟨_, comp_mem_comps _ u⟩
  have h4 := card_pos.2 ⟨_, h2⟩
  rw [card_erase_of_mem (comp_mem_comps H u)] at h4
  omega

/-- Summation over vertices, component by component. -/
lemma sum_comp_eq (H : SimpleGraph V) (f : Finset V → ℚ) :
    ∑ r, f (comp H r) = ∑ C ∈ comps H, (C.card : ℚ) * f C := by
  rw [sum_comp f (comp H), comps]
  refine sum_congr rfl fun C hC => ?_
  have : (univ.filter fun a => comp H a = C) = C := by
    ext w
    rw [mem_filter]
    refine ⟨fun h => h.2 ▸ self_mem_comp H w, fun h => ⟨mem_univ w, (eq_comp_of_mem hC h).symm⟩⟩
  rw [this, nsmul_eq_mul]

lemma sum_card_comps (H : SimpleGraph V) : ∑ C ∈ comps H, (C.card : ℚ) = Fintype.card V := by
  have := sum_comp_eq H fun _ => 1
  simp only [mul_one] at this
  rw [← this]; simp

end ForestRatio
