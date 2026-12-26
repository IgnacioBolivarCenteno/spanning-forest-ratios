import ForestRatio.Flow
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
# Double counting with the flow

`good k` is the set of all forests on `V` with `k` components.  `flow_up` compares a set `A` of forests with `d + 2`
components with a set containing all forests above it, `flow_down` a set `B` of forests with `d + 1` components with a set
containing all forests below it.
-/

set_option linter.unusedSectionVars false

namespace ForestRatio
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable instance : Fintype (SimpleGraph V) := Fintype.ofFinite _

/-- All forests on `V` with `k` components. -/
noncomputable def good (V : Type*) [Fintype V] (k : ℕ) : Finset (SimpleGraph V) :=
  univ.filter fun K => K.IsAcyclic ∧ (comps K).card = k

lemma mem_good {K : SimpleGraph V} {k : ℕ} : K ∈ good V k ↔ K.IsAcyclic ∧ (comps K).card = k := by simp [good]

/-- Quadruples (forest `F`, root `r`, vertex `v` not in the component of `r`, vertex `u` in the component of `r`). -/
noncomputable def Lset (A : Finset (SimpleGraph V)) : Finset (Σ _ : SimpleGraph V, Σ _ : V, Σ _ : V, V) :=
  A.sigma fun F => univ.sigma fun r => (univ \ comp F r).sigma fun _ => comp F r

/-- Triples (forest `K`, root `r`, vertex `v ≠ r` in the component of `r`). -/
noncomputable def Rset (B : Finset (SimpleGraph V)) : Finset (Σ _ : SimpleGraph V, Σ _ : V, V) :=
  B.sigma fun K => univ.sigma fun r => (comp K r).erase r

/-- Add the edge `uv`, keep the root and the lower endpoint. -/
def join (x : Σ _ : SimpleGraph V, Σ _ : V, Σ _ : V, V) : Σ _ : SimpleGraph V, Σ _ : V, V :=
  ⟨x.1 ⊔ edge x.2.2.2 x.2.2.1, x.2.1, x.2.2.1⟩

lemma mem_Lset {A : Finset (SimpleGraph V)} {F : SimpleGraph V} {r v u : V} :
    (⟨F, r, v, u⟩ : Σ _ : SimpleGraph V, Σ _ : V, Σ _ : V, V) ∈ Lset A ↔
      F ∈ A ∧ ¬ F.Reachable r v ∧ F.Reachable r u := by
  simp [Lset]

lemma mem_Rset {B : Finset (SimpleGraph V)} {K : SimpleGraph V} {r v : V} :
    (⟨K, r, v⟩ : Σ _ : SimpleGraph V, Σ _ : V, V) ∈ Rset B ↔ K ∈ B ∧ v ≠ r ∧ K.Reachable r v := by
  simp [Rset]

/-- The flow as a function on triples. -/
noncomputable def phi' (d : ℕ) (y : Σ _ : SimpleGraph V, Σ _ : V, V) : ℚ := phi d y.1 y.2.1 y.2.2

lemma join_injOn (A : Finset (SimpleGraph V)) : Set.InjOn (join (V := V)) (Lset A) := by
  rintro ⟨F, r, v, u⟩ hx ⟨F', r', v', u'⟩ hy h
  obtain ⟨_, h1, h2⟩ := mem_Lset.1 (mem_coe.1 hx)
  obtain ⟨_, h3, h4⟩ := mem_Lset.1 (mem_coe.1 hy)
  simp only [join, Sigma.mk.injEq, heq_eq_eq] at h
  obtain ⟨h5, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := join_inj h5 h2 h1 h4 h3
  rfl

lemma sum_Lset (d : ℕ) {A : Finset (SimpleGraph V)} (hA : A ⊆ good V (d + 2)) :
    ∑ x ∈ Lset A, phi' d (join x) = A.card * Oin (Fintype.card V) d := by
  rw [Lset, sum_sigma, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨h1, h2⟩ := mem_good.1 (hA hF)
  rw [← in_total d h1 h2, sum_sigma]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_sigma]
  rfl

lemma sum_Rset (d : ℕ) {B : Finset (SimpleGraph V)} (hB : B ⊆ good V (d + 1)) :
    ∑ y ∈ Rset B, phi' d y = B.card * Iout (Fintype.card V) d := by
  rw [Rset, sum_sigma, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨h1, h2⟩ := mem_good.1 (hB hF)
  rw [← out_total d h1 h2, sum_sigma]
  rfl

lemma join_good {d : ℕ} {F : SimpleGraph V} (hF : F ∈ good V (d + 2)) {u v : V} (h : ¬ F.Reachable u v) :
    F ⊔ edge u v ∈ good V (d + 1) := by
  obtain ⟨h1, h2⟩ := mem_good.1 hF
  have := card_comps_add h
  exact mem_good.2 ⟨h1.sup_edge_of_not_reachable h, by omega⟩

/-- Counting upwards. -/
theorem flow_up (d : ℕ) {A B : Finset (SimpleGraph V)} (hA : A ⊆ good V (d + 2)) (hB : B ⊆ good V (d + 1))
    (hAB : ∀ F ∈ A, ∀ K ∈ good V (d + 1), F ≤ K → K ∈ B) :
    A.card * Oin (Fintype.card V) d ≤ B.card * Iout (Fintype.card V) d := by
  rw [← sum_Lset d hA, ← sum_Rset d hB, ← sum_image (g := join) (f := phi' d) (join_injOn A)]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => phi_nonneg d _ _ _
  intro y hy
  obtain ⟨⟨F, r, v, u⟩, hx, rfl⟩ := mem_image.1 hy
  obtain ⟨h1, h2, h3⟩ := mem_Lset.1 hx
  have huv : ¬ F.Reachable u v := fun h => h2 (h3.trans h)
  refine mem_Rset.2 ⟨hAB F h1 _ (join_good (hA h1) huv) le_sup_left, ?_, ?_⟩
  · exact fun h : v = r => h2 (h ▸ Reachable.refl v)
  · exact reach_add.2 (Or.inr (Or.inl ⟨h3, Reachable.refl v⟩))

lemma Rset_subset (d : ℕ) {A B : Finset (SimpleGraph V)} (hB : B ⊆ good V (d + 1))
    (hAB : ∀ K ∈ B, ∀ F ∈ good V (d + 2), F ≤ K → F ∈ A) : Rset B ⊆ (Lset A).image join := by
  rintro ⟨K, r, v⟩ hy
  obtain ⟨h1, h2, h3⟩ := mem_Rset.1 hy
  obtain ⟨h4, h5⟩ := mem_good.1 (hB h1)
  obtain ⟨F, u, hF, hu, hv, rfl⟩ := join_surj h4 h3 h2
  have huv : ¬ F.Reachable u v := fun h => hv (hu.trans h)
  have := card_comps_add huv
  exact mem_image.2 ⟨⟨F, r, v, u⟩, mem_Lset.2 ⟨hAB _ h1 F (mem_good.2 ⟨hF, by omega⟩) le_sup_left, hv, hu⟩, rfl⟩

/-- Counting downwards. -/
theorem flow_down (d : ℕ) {A B : Finset (SimpleGraph V)} (hA : A ⊆ good V (d + 2)) (hB : B ⊆ good V (d + 1))
    (hAB : ∀ K ∈ B, ∀ F ∈ good V (d + 2), F ≤ K → F ∈ A) :
    B.card * Iout (Fintype.card V) d ≤ A.card * Oin (Fintype.card V) d := by
  rw [← sum_Lset d hA, ← sum_Rset d hB, ← sum_image (g := join) (f := phi' d) (join_injOn A)]
  exact sum_le_sum_of_subset_of_nonneg (Rset_subset d hB hAB) fun y _ _ => phi_nonneg d _ _ _

/-- Counting downwards, strict when some forest of `A` lies under a forest outside `B`. -/
theorem flow_down_lt (d : ℕ) {A B : Finset (SimpleGraph V)} (hA : A ⊆ good V (d + 2)) (hB : B ⊆ good V (d + 1))
    (hAB : ∀ K ∈ B, ∀ F ∈ good V (d + 2), F ≤ K → F ∈ A) {F : SimpleGraph V} {u v : V} (hF : F ∈ A)
    (huv : ¬ F.Reachable u v) (hn : F ⊔ edge u v ∉ B) :
    B.card * Iout (Fintype.card V) d < A.card * Oin (Fintype.card V) d := by
  rw [← sum_Lset d hA, ← sum_Rset d hB, ← sum_image (g := join) (f := phi' d) (join_injOn A)]
  refine sum_lt_sum_of_subset (i := (⟨F ⊔ edge u v, u, v⟩ : Σ _ : SimpleGraph V, Σ _ : V, V))
    (Rset_subset d hB hAB) ?_ ?_ ?_ fun y _ _ => phi_nonneg d _ _ _
  · exact mem_image.2 ⟨⟨F, u, v, u⟩, mem_Lset.2 ⟨hF, huv, Reachable.refl u⟩, rfl⟩
  · exact fun h => hn (mem_Rset.1 h).1
  · exact phi_pos d (reach_add.2 (Or.inr (Or.inl ⟨Reachable.refl u, Reachable.refl v⟩)))
      (fun h : v = u => huv (h ▸ Reachable.refl v))

/-- The two sides together: `F_{s-1} Iout = F_s Oin`. -/
theorem flow_total (V : Type*) [Fintype V] (d : ℕ) :
    ((good V (d + 1)).card : ℚ) * Iout (Fintype.card V) d = (good V (d + 2)).card * Oin (Fintype.card V) d :=
  le_antisymm (flow_down d subset_rfl subset_rfl fun _ _ _ hF _ => hF)
    (flow_up d subset_rfl subset_rfl fun _ _ _ hK _ => hK)

end ForestRatio
