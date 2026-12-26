import ForestRatio.Poly
import ForestRatio.Comp

/-!
# The weights on one rooted tree

`W fuel H r v` is the weight, in the component of `r` rooted at `r`, of the edge whose lower endpoint is `v`.
The recursion removes the root: the branches at `r` are the components of `del H r` that contain a neighbour of `r`.
`W_sum` is (S') and `W_in` is (D') of the paper.
-/

set_option linter.unusedSectionVars false

namespace ForestRatio
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Size of the branch of `y` at the root `r`. -/
noncomputable def bs' (H : SimpleGraph V) (r y : V) : ℚ := (comp (del H r) y).card

/-- Sum of the sizes of the branches at `r`. -/
noncomputable def Ms (H : SimpleGraph V) (r : V) : ℚ := ∑ y ∈ nb H r, bs' H r y

/-- Generating polynomial of the branches at `r` other than that of `y`. -/
noncomputable def Ps (H : SimpleGraph V) (r y : V) : Polynomial ℚ := gen (bs' H r) ((nb H r).erase y)

/-- Weight of the edge above `v` in the tree of `H` rooted at `r`; `fuel` bounds the depth of the recursion. -/
noncomputable def W : ℕ → SimpleGraph V → V → V → ℚ
  | 0, _, _, _ => 0
  | fuel + 1, H, r, v => ∑ y ∈ nb H r, if v ∈ comp (del H r) y then
      (if v = y then xr (Ms H r) (bs' H r y) (Ps H r y)
        else kap (Ms H r) (Ps H r y) * W fuel (del H r) y v + tau (Ms H r) (bs' H r y) (Ps H r y)) else 0

variable {H : SimpleGraph V} {r v : V}

lemma one_le_bs' (H : SimpleGraph V) (r y : V) : 1 ≤ bs' H r y := by
  rw [bs']; exact_mod_cast card_pos.2 ⟨y, self_mem_comp _ y⟩

lemma card_comp_erase (H : SimpleGraph V) (r : V) : ((comp H r).erase r).card + 1 = (comp H r).card :=
  card_erase_add_one (self_mem_comp H r)

lemma card_comp_eq (hH : H.IsAcyclic) (r : V) : ((comp H r).card : ℚ) = Ms H r + 1 := by
  have h1 := sum_branches (r := r) hH fun _ => 1
  have h2 := card_comp_erase H r
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  rw [← h2, Ms]; push_cast; rw [h1]; rfl

lemma W_nonneg (fuel : ℕ) : ∀ (H : SimpleGraph V) (r v : V), 0 ≤ W fuel H r v := by
  induction fuel with
  | zero => intro H r v; exact le_rfl
  | succ fuel ih =>
    intro H r v
    rw [W]
    refine sum_nonneg fun y hy => ?_
    have hl : ∀ i ∈ (nb H r).erase y, 0 ≤ bs' H r i := fun i _ => zero_le_one.trans (one_le_bs' H r i)
    have hb : 0 < bs' H r y := zero_lt_one.trans_le (one_le_bs' H r y)
    have hs : ∑ i ∈ (nb H r).erase y, bs' H r i + bs' H r y = Ms H r := sum_erase_add _ _ hy
    have hM : 0 < Ms H r := by rw [← hs]; linarith [sum_nonneg hl]
    split_ifs
    · exact xr_nonneg hl hb hM hs
    · exact add_nonneg (mul_nonneg (kap_nonneg hl hM) (ih _ _ _)) (tau_nonneg hl hM hs)
    · exact le_rfl

lemma W_pos (hv : H.Reachable r v) (hvr : v ≠ r) (fuel : ℕ) : 0 < W (fuel + 1) H r v := by
  have hl : ∀ y, ∀ i ∈ (nb H r).erase y, 0 ≤ bs' H r i := fun y i _ => zero_le_one.trans (one_le_bs' H r i)
  have hb : ∀ y, 0 < bs' H r y := fun y => zero_lt_one.trans_le (one_le_bs' H r y)
  have hs : ∀ y ∈ nb H r, ∑ i ∈ (nb H r).erase y, bs' H r i + bs' H r y = Ms H r := fun y hy => sum_erase_add _ _ hy
  have hM : ∀ y ∈ nb H r, 0 < Ms H r := fun y hy => by rw [← hs y hy]; linarith [sum_nonneg (hl y), hb y]
  have key : ∀ y ∈ nb H r, 0 < (if v = y then xr (Ms H r) (bs' H r y) (Ps H r y)
      else kap (Ms H r) (Ps H r y) * W fuel (del H r) y v + tau (Ms H r) (bs' H r y) (Ps H r y)) := fun y hy => by
    split_ifs
    · exact xr_pos (hl y) (hb y) (hM y hy) (hs y hy)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (kap_nonneg (hl y) (hM y hy)) (W_nonneg _ _ _ _))
        (tau_pos (hl y) (hM y hy) (hs y hy))
  rcases exists_branch hv with h | ⟨y, hy, hyv⟩
  · exact absurd h hvr
  rw [W]
  refine sum_pos' (fun z hz => ?_) ⟨y, mem_nb.2 hy, ?_⟩
  · split_ifs with h1 h2
    · have := key z hz; rw [ite_eq_left h2] at this; exact this.le
    · have := key z hz; rw [ite_eq_right h2] at this; exact this.le
    · exact le_rfl
  · rw [ite_eq_left (mem_comp.2 hyv)]; exact key y (mem_nb.2 hy)

/-- (S'): the weights of a tree with `m` vertices sum to `m (m - 1) / 2`. -/
theorem W_sum (fuel : ℕ) : ∀ (H : SimpleGraph V) (r : V), H.IsAcyclic → (comp H r).card ≤ fuel + 1 →
    ∑ v ∈ (comp H r).erase r, W fuel H r v = (comp H r).card * ((comp H r).card - 1) / 2 := by
  induction fuel with
  | zero =>
    intro H r _ hc
    have h1 := card_comp_erase H r
    have h2 : (comp H r).erase r = ∅ := card_eq_zero.1 (by omega)
    have h3 : (comp H r).card = 1 := by rw [← h1, h2]; rfl
    rw [h2, h3]; simp
  | succ fuel ih =>
    intro H r hH hc
    have h1 : ∑ v ∈ (comp H r).erase r, W (fuel + 1) H r v
        = ∑ y ∈ nb H r, (xr (Ms H r) (bs' H r y) (Ps H r y)
          + kap (Ms H r) (Ps H r y) * (bs' H r y * (bs' H r y - 1) / 2)
          + tau (Ms H r) (bs' H r y) (Ps H r y) * (bs' H r y - 1)) := by
      simp only [W]
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      have hy' := mem_nb.1 hy
      rw [sum_ite_mem, inter_eq_right.2 (comp_del_subset hy'),
        ← add_sum_erase _ _ (self_mem_comp (del H r) y), ite_eq_left rfl, add_assoc]
      congr 1
      have h2 : ∀ v ∈ (comp (del H r) y).erase y, (if v = y then xr (Ms H r) (bs' H r y) (Ps H r y)
          else kap (Ms H r) (Ps H r y) * W fuel (del H r) y v + tau (Ms H r) (bs' H r y) (Ps H r y))
          = kap (Ms H r) (Ps H r y) * W fuel (del H r) y v + tau (Ms H r) (bs' H r y) (Ps H r y) :=
        fun v hv => ite_eq_right (ne_of_mem_erase hv)
      have h3 := card_le_card (comp_del_subset hy')
      have h4 := card_comp_erase H r
      have h5 := card_comp_erase (del H r) y
      have h6 : (((comp (del H r) y).erase y).card : ℚ) = bs' H r y - 1 := by
        rw [bs', ← h5]; push_cast; ring
      rw [sum_congr rfl h2, sum_add_distrib, ← mul_sum, ih _ _ (del_acyclic hH r) (by omega), sum_const,
        nsmul_eq_mul, h6]
      simp only [bs']; ring
    rw [h1, card_comp_eq hH]
    by_cases hM : Ms H r = 0
    · have : nb H r = ∅ := by
        by_contra h
        obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 h
        have h2 := single_le_sum (f := bs' H r) (fun i _ => zero_le_one.trans (one_le_bs' H r i)) hy
        have h3 := one_le_bs' H r y
        rw [Ms] at hM
        linarith
      rw [this, hM]; simp
    · have := S_id (bs' H r) (nb H r) hM rfl
      simp only [Ps]; rw [this]; ring

/-- Weight of the new edge when it is attached at the root. -/
lemma W_add_root (hv : ¬ H.Reachable r v) (fuel : ℕ) :
    W (fuel + 1) (H ⊔ edge r v) r v
      = xr (Ms H r + (comp H v).card) (comp H v).card (gen (bs' H r) (nb H r)) := by
  have hvr : v ≠ r := by rintro rfl; exact hv (Reachable.refl v)
  have hvn : v ∉ nb H r := fun h => hv (mem_nb.1 h).reachable
  have hb : ∀ y, bs' (H ⊔ edge r v) r y = bs' H r y := fun y => by rw [bs', bs', del_add_root]
  have hbv : bs' H r v = (comp H v).card := by rw [bs', comp_del_of_not hv]
  have hM : Ms (H ⊔ edge r v) r = Ms H r + (comp H v).card := by
    rw [Ms, nb_add_root hvr, sum_insert hvn, sum_congr rfl fun y _ => hb y, hb, hbv, Ms, add_comm]
  rw [W, nb_add_root hvr, sum_insert hvn, del_add_root, ite_eq_left (self_mem_comp _ v), ite_eq_left rfl, hM, hb, hbv, Ps,
    nb_add_root hvr, erase_insert hvn, gen_congr fun y _ => hb y, sum_eq_zero, add_zero]
  intro y hy
  refine ite_eq_right fun h => hv ?_
  exact (mem_nb.1 hy).reachable.trans ((mem_comp.1 h).mono (del_le H r))

/-- Weight of the new edge when it is attached inside the branch of `y`. -/
lemma W_add_branch (hH : H.IsAcyclic) (hv : ¬ H.Reachable r v) {y u : V} (hy : y ∈ nb H r)
    (hu : u ∈ comp (del H r) y) (fuel : ℕ) :
    W (fuel + 1) (H ⊔ edge u v) r v
      = kap (Ms H r + (comp H v).card) (Ps H r y) * W fuel (del H r ⊔ edge u v) y v
        + tau (Ms H r + (comp H v).card) (bs' H r y + (comp H v).card) (Ps H r y) := by
  have hy' := mem_nb.1 hy
  have hu' := mem_comp.1 hu
  have hvr : v ≠ r := by rintro rfl; exact hv (Reachable.refl v)
  have hur : u ≠ r := ne_of_reach_del hy'.ne' hu'
  have hnv : ∀ z ∈ nb H r, ¬ (del H r).Reachable z v := fun z hz h =>
    hv ((mem_nb.1 hz).reachable.trans (h.mono (del_le H r)))
  have hyv : v ≠ y := by rintro rfl; exact hnv v hy (Reachable.refl v)
  have huv : ¬ (del H r).Reachable u v := fun h => hnv y hy (hu'.trans h)
  have hby : bs' (H ⊔ edge u v) r y = bs' H r y + (comp H v).card := by
    rw [bs', bs', del_add_ne hur hvr, card_comp_add_left hu' huv, comp_del_of_not hv]; push_cast; rfl
  have hbz : ∀ z ∈ (nb H r).erase y, bs' (H ⊔ edge u v) r z = bs' H r z := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hz
    rw [bs', bs', del_add_ne hur hvr, comp_add_of_not _ (hnv z h2)]
    exact fun h3 => h1 (branch_unique hH (mem_nb.1 h2) hy' (h3.trans hu'.symm))
  have hM : Ms (H ⊔ edge u v) r = Ms H r + (comp H v).card := by
    rw [Ms, nb_add_ne hur hvr, ← add_sum_erase _ _ hy, sum_congr rfl hbz, hby, Ms, ← add_sum_erase (nb H r) _ hy]
    ring
  have hP : Ps (H ⊔ edge u v) r y = Ps H r y := by
    rw [Ps, Ps, nb_add_ne hur hvr, gen_congr hbz]
  rw [W, nb_add_ne hur hvr, sum_eq_single_of_mem y hy, del_add_ne hur hvr, ite_eq_left, ite_eq_right hyv, hM, hP, hby]
  · rw [mem_comp, reach_add]
    exact Or.inr (Or.inl ⟨hu', Reachable.refl v⟩)
  · intro z hz hzy
    refine ite_eq_right fun h => ?_
    rw [del_add_ne hur hvr, mem_comp, reach_add] at h
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact hnv z hz h
    · exact hzy (branch_unique hH (mem_nb.1 hz) hy' (h.trans hu'.symm))
    · exact hnv z hz h

/-- (D'): a two-component forest receives `|A| ^ 2`, `A` being the component of the root. -/
theorem W_in (fuel : ℕ) : ∀ (H : SimpleGraph V) (r v₀ : V), H.IsAcyclic → ¬ H.Reachable r v₀ →
    (comp H r).card + (comp H v₀).card ≤ fuel + 1 →
    ∑ v ∈ comp H v₀, ∑ u ∈ comp H r, W fuel (H ⊔ edge u v) r v = ((comp H r).card : ℚ) ^ 2 := by
  induction fuel with
  | zero =>
    intro H r v₀ _ _ hc
    have h1 := card_pos.2 ⟨_, self_mem_comp H r⟩
    have h2 := card_pos.2 ⟨_, self_mem_comp H v₀⟩
    omega
  | succ fuel ih =>
    intro H r v₀ hH hv₀ hc
    have hB : ∀ v ∈ comp H v₀, comp H v = comp H v₀ := fun v hv => (comp_eq_iff.2 (mem_comp.1 hv)).symm
    have hnv : ∀ v ∈ comp H v₀, ¬ H.Reachable r v := fun v hv h => hv₀ (h.trans (mem_comp.1 hv).symm)
    set b : ℚ := ((comp H v₀).card : ℚ) with hb
    have h1 : ∀ v ∈ comp H v₀, ∑ u ∈ comp H r, W (fuel + 1) (H ⊔ edge u v) r v
        = xr (Ms H r + b) b (gen (bs' H r) (nb H r))
          + ∑ y ∈ nb H r, ∑ u ∈ comp (del H r) y, (kap (Ms H r + b) (Ps H r y) * W fuel (del H r ⊔ edge u v) y v
            + tau (Ms H r + b) (bs' H r y + b) (Ps H r y)) := fun v hv => by
      rw [← add_sum_erase _ _ (self_mem_comp H r), W_add_root (hnv v hv), hB v hv, sum_branches hH]
      congr 1
      refine sum_congr rfl fun y hy => sum_congr rfl fun u hu => ?_
      rw [W_add_branch hH (hnv v hv) hy hu, hB v hv]
    have h2 : ∀ y ∈ nb H r, ∑ v ∈ comp H v₀, ∑ u ∈ comp (del H r) y,
        (kap (Ms H r + b) (Ps H r y) * W fuel (del H r ⊔ edge u v) y v
            + tau (Ms H r + b) (bs' H r y + b) (Ps H r y))
        = kap (Ms H r + b) (Ps H r y) * bs' H r y ^ 2
          + tau (Ms H r + b) (bs' H r y + b) (Ps H r y) * (bs' H r y * b) := fun y hy => by
      have hy' := mem_nb.1 hy
      have h3 := card_le_card (comp_del_subset hy')
      have h4 := card_comp_erase H r
      have h5 := ih (del H r) y v₀ (del_acyclic hH r)
        (fun h => hv₀ (hy'.reachable.trans (h.mono (del_le H r)))) (by rw [comp_del_of_not hv₀]; omega)
      rw [comp_del_of_not hv₀] at h5
      simp only [sum_add_distrib, ← mul_sum, h5, sum_const, nsmul_eq_mul]
      simp only [bs', hb]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_comm, sum_congr rfl h2, sum_const, nsmul_eq_mul, card_comp_eq hH r]
    refine D_id (bs' H r) (nb H r) (M := Ms H r + b) (b := b) ?_ rfl
    have h3 : 0 ≤ Ms H r := sum_nonneg fun i _ => zero_le_one.trans (one_le_bs' H r i)
    have h4 : 0 < b := by rw [hb]; exact_mod_cast card_pos.2 ⟨_, self_mem_comp H v₀⟩
    linarith

end ForestRatio
