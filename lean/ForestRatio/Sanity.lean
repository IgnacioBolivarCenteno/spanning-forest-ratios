import ForestRatio.Exists
import Mathlib.Tactic.NormNum

/-!
# Numerical sanity checks of the definitions

The numbers of spanning forests of `K_3` and `K_4` with a given number of components, computed from the definition of
`numForests` through the forest without edges and the flow identity: 3, 3, 1 for `K_3` and 16, 15, 6, 1 for `K_4`.
-/

namespace ForestRatio
open SimpleGraph Finset
open scoped Classical

/-- The only forest with as many components as vertices is the graph without edges. -/
lemma numForests_card {V : Type*} [Fintype V] (G : SimpleGraph V) : numForests G (Fintype.card V) = 1 := by
  rw [numForests_eq, card_eq_one]
  refine ⟨⊥, ?_⟩
  ext K
  rw [mem_filter, mem_good, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩
    have h3 := h1.ncard_edgeSet_add_card_connectedComponent
    rw [card_comps, h2, Nat.card_eq_fintype_card] at h3
    have h4 : K.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (by omega)
    exact edgeSet_eq_empty.1 h4
  · rintro rfl
    exact ⟨⟨isAcyclic_bot, card_comps_bot⟩, bot_le⟩

/-- One step of the computation: `F_{s-1}(K_n)` from `F_s(K_n)`. -/
lemma step {n d a b : ℕ} (h : numForests (⊤ : SimpleGraph (Fin n)) (d + 2) = a) (hI : Iout n d ≠ 0)
    (hab : (b : ℚ) * Iout n d = a * Oin n d) : numForests (⊤ : SimpleGraph (Fin n)) (d + 1) = b := by
  have h1 := flow_total (Fin n) d
  rw [numForests_top] at h ⊢
  rw [h, Fintype.card_fin, ← hab] at h1
  exact_mod_cast mul_right_cancel₀ hI h1

lemma K3_3 : numForests (⊤ : SimpleGraph (Fin 3)) 3 = 1 := by
  simpa using numForests_card (⊤ : SimpleGraph (Fin 3))
lemma K3_2 : numForests (⊤ : SimpleGraph (Fin 3)) 2 = 3 :=
  step (d := 1) K3_3 (by norm_num [Iout, Ak, Ck, cOf, bs, gs, hs, Nat.factorial])
    (by norm_num [Iout, Oin, Ak, Ck, cOf, bs, gs, hs, Nat.factorial])
lemma K3_1 : numForests (⊤ : SimpleGraph (Fin 3)) 1 = 3 :=
  step (d := 0) K3_2 (by norm_num [Iout, Ak, Ck, cOf, bs, gs, hs, Nat.factorial])
    (by norm_num [Iout, Oin, Ak, Ck, cOf, bs, gs, hs, Nat.factorial])

lemma K4_4 : numForests (⊤ : SimpleGraph (Fin 4)) 4 = 1 := by
  simpa using numForests_card (⊤ : SimpleGraph (Fin 4))
lemma K4_3 : numForests (⊤ : SimpleGraph (Fin 4)) 3 = 6 :=
  step (d := 2) K4_4 (by norm_num [Iout, Ak, Ck, cOf, bs, gs, hs, Nat.factorial])
    (by norm_num [Iout, Oin, Ak, Ck, cOf, bs, gs, hs, Nat.factorial])
lemma K4_2 : numForests (⊤ : SimpleGraph (Fin 4)) 2 = 15 :=
  step (d := 1) K4_3 (by norm_num [Iout, Ak, Ck, cOf, bs, gs, hs, Nat.factorial])
    (by norm_num [Iout, Oin, Ak, Ck, cOf, bs, gs, hs, Nat.factorial])
lemma K4_1 : numForests (⊤ : SimpleGraph (Fin 4)) 1 = 16 :=
  step (d := 0) K4_2 (by norm_num [Iout, Ak, Ck, cOf, bs, gs, hs, Nat.factorial])
    (by norm_num [Iout, Oin, Ak, Ck, cOf, bs, gs, hs, Nat.factorial])

end ForestRatio
