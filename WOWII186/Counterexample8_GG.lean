import WOWII186.Counterexample13

/-!
# Counterexample `H8` to the Alternative `GG` Reading (`N_G` + `ecc_G`)

To document the complete landscape of all four possible scope readings of WOWII Conjecture 186,
we exhibit the 8-vertex, 11-edge simple connected graph `H8` (`graph6`: `GhaWQS`) with:
- `Ls H8 ≤ 4` (no connected dominating set of size ≤ 3),
- `b H8 ≤ 6` (every 7-vertex induced subgraph contains a triangle or a 5-cycle),
- `C(H8²) = {0, 1, 5}`,
- `|N_{H8}(C(H8²))| = 7` (all vertices except `6`),
- `ecc_{H8}(C(H8²)) = 2` (attained at vertex `6`).

Hence `Ls(H8) + b(H8) ≤ 10 < 11 = |N_G(C(G²))| + 2 · ecc_G(C(G²))`, refuting the `GG` reading
already at `n = 8` (below Graffiti.pc's `n ≤ 10` filter, confirming why `G2G2` is the genuine
Graffiti.pc conjecture).
-/

namespace WOWII186

open SimpleGraph

section Counterexample8GG

/-- Adjacency predicate of the 8-vertex, 11-edge graph `H8` (`graph6`: `GhaWQS`). -/
def H8Adj (u v : Fin 8) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 4) || (a == 0 && b == 5) ||
  (a == 1 && b == 2) || (a == 1 && b == 7) || (a == 2 && b == 3) ||
  (a == 3 && b == 5) || (a == 4 && b == 5) || (a == 4 && b == 6) ||
  (a == 4 && b == 7) || (a == 6 && b == 7)

/-- The 8-vertex, 11-edge simple graph `H8`. -/
def H8 : SimpleGraph (Fin 8) where
  Adj u v := H8Adj u v = true
  symm.symm := by decide
  loopless.irrefl := by decide

instance : DecidableRel H8.Adj := fun u v => inferInstanceAs (Decidable (H8Adj u v = true))

/-- Exact 8×8 pairwise distance table of `H8`. -/
def H8DistTable : Array (Array ℕ) := #[
  #[0, 1, 2, 2, 1, 1, 2, 2],
  #[1, 0, 1, 2, 2, 2, 2, 1],
  #[2, 1, 0, 1, 3, 2, 3, 2],
  #[2, 2, 1, 0, 2, 1, 3, 3],
  #[1, 2, 3, 2, 0, 1, 1, 1],
  #[1, 2, 2, 1, 1, 0, 2, 2],
  #[2, 2, 3, 3, 1, 2, 0, 1],
  #[2, 1, 2, 3, 1, 2, 1, 0]
]

def H8Dist (u v : Fin 8) : ℕ :=
  (H8DistTable.getD u.val #[]).getD v.val 0

def H8SqDist (u v : Fin 8) : ℕ := (H8Dist u v + 1) / 2

lemma H8_connected_and_dist : H8.Connected ∧ ∀ u v : Fin 8, H8.dist u v = H8Dist u v := by
  apply connected_and_dist_eq_of_table H8 H8Dist <;> decide

theorem H8_connected : H8.Connected := H8_connected_and_dist.1

theorem H8_dist_eq (u v : Fin 8) : H8.dist u v = H8Dist u v := H8_connected_and_dist.2 u v

theorem H8_square_edist_eq (u v : Fin 8) : (graphSquare H8).edist u v = (H8SqDist u v : ℕ∞) := by
  rw [graphSquare_edist_eq H8_connected, H8_dist_eq, H8SqDist]

lemma H8_square_eccent_eq (u : Fin 8) :
    (graphSquare H8).eccent u =
      if u ∈ ({0, 1, 5} : Finset (Fin 8)) then (1 : ℕ∞) else (2 : ℕ∞) := by
  apply le_antisymm
  · rw [eccent_le_iff]
    intro v
    rw [H8_square_edist_eq]
    have h : ∀ a b : Fin 8,
        H8SqDist a b ≤ if a ∈ ({0, 1, 5} : Finset (Fin 8)) then 1 else 2 := by decide
    have hab := h u v
    split_ifs at hab ⊢ <;> exact_mod_cast hab
  · have hex : ∀ a : Fin 8, ∃ b : Fin 8,
        (if a ∈ ({0, 1, 5} : Finset (Fin 8)) then 1 else 2) ≤ H8SqDist a b := by decide
    obtain ⟨v, hv⟩ := hex u
    have hle : (graphSquare H8).edist u v ≤ (graphSquare H8).eccent u := edist_le_eccent
    rw [H8_square_edist_eq] at hle
    refine le_trans ?_ hle
    split_ifs at hv ⊢ <;> exact_mod_cast hv

lemma H8_square_radius_eq : (graphSquare H8).radius = (1 : ℕ∞) := by
  apply le_antisymm
  · calc (graphSquare H8).radius ≤ (graphSquare H8).eccent 0 := radius_le_eccent
      _ = 1 := by rw [H8_square_eccent_eq]; decide
  · apply le_iInf
    intro u
    rw [H8_square_eccent_eq]
    split_ifs <;> decide

theorem H8_square_center_eq :
    (graphSquare H8).center = (({0, 1, 5} : Finset (Fin 8)) : Set (Fin 8)) := by
  ext u
  rw [mem_center_iff, H8_square_eccent_eq, H8_square_radius_eq]
  simp only [Finset.mem_coe]
  split_ifs with h <;> simp [h]

theorem H8_openNeighborhood_center_card :
    (openNeighborhood H8 (graphSquare H8).center).card = 7 := by
  classical
  have hset : openNeighborhood H8 (graphSquare H8).center =
      (Finset.univ : Finset (Fin 8)).erase 6 := by
    ext v
    simp only [openNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and,
      H8_square_center_eq, Finset.mem_coe, Finset.mem_erase, and_true]
    revert v
    decide
  rw [hset]
  decide

private lemma h015_nonempty : ({0, 1, 5} : Finset (Fin 8)).Nonempty := by decide

private lemma hcomp015_nonempty :
    (Finset.univ.filter fun v : Fin 8 => v ∉ ({0, 1, 5} : Finset (Fin 8))).Nonempty := by decide

theorem H8_ecc_center : ecc H8 (graphSquare H8).center = 2 := by
  classical
  have hdistTo : ∀ v : Fin 8,
      distToSet H8 v (graphSquare H8).center =
        (({0, 1, 5} : Finset (Fin 8)).image (fun s => H8Dist v s)).min'
          (Finset.Nonempty.image h015_nonempty _) := by
    intro v
    unfold distToSet
    have hS : (graphSquare H8).center.toFinset = ({0, 1, 5} : Finset (Fin 8)) := by
      rw [H8_square_center_eq]; simp
    have hne : (graphSquare H8).center.toFinset.Nonempty := by rw [hS]; exact h015_nonempty
    simp only [hne, ↓reduceDIte]
    have himg : (graphSquare H8).center.toFinset.image (fun s => H8.dist v s) =
        ({0, 1, 5} : Finset (Fin 8)).image (fun s => H8Dist v s) := by
      rw [hS]; ext k; simp only [Finset.mem_image, H8_dist_eq]
    have hmin_eq : ∀ {s₁ s₂ : Finset ℕ} (_ : s₁ = s₂) (h1 : s₁.Nonempty) (h2 : s₂.Nonempty),
        s₁.min' h1 = s₂.min' h2 := by rintro s _ rfl _ _; rfl
    exact hmin_eq himg _ _
  unfold ecc
  have hcomp_eq : (Finset.univ.filter fun v : Fin 8 => v ∉ (graphSquare H8).center) =
      (Finset.univ.filter fun v : Fin 8 => v ∉ ({0, 1, 5} : Finset (Fin 8))) := by
    ext v; simp [H8_square_center_eq]
  have hne : (Finset.univ.filter fun v : Fin 8 => v ∉ (graphSquare H8).center).Nonempty := by
    rw [hcomp_eq]; exact hcomp015_nonempty
  simp only [hne, ↓reduceDIte]
  have himg : ((Finset.univ.filter fun v : Fin 8 => v ∉ (graphSquare H8).center).image
      fun v => distToSet H8 v (graphSquare H8).center) =
      ((Finset.univ.filter fun v : Fin 8 => v ∉ ({0, 1, 5} : Finset (Fin 8))).image
        fun v => (({0, 1, 5} : Finset (Fin 8)).image (fun s => H8Dist v s)).min'
          (Finset.Nonempty.image h015_nonempty _)) := by
    rw [hcomp_eq]; ext k; simp only [Finset.mem_image, hdistTo]
  have hval : (((Finset.univ.filter fun v : Fin 8 => v ∉ ({0, 1, 5} : Finset (Fin 8))).image
      fun v => (({0, 1, 5} : Finset (Fin 8)).image (fun s => H8Dist v s)).min'
        (Finset.Nonempty.image h015_nonempty _)).max'
        (Finset.Nonempty.image hcomp015_nonempty _)) = 2 := by decide
  have hmax_eq : ∀ {s₁ s₂ : Finset ℕ} (_ : s₁ = s₂) (h1 : s₁.Nonempty) (h2 : s₂.Nonempty),
      s₁.max' h1 = s₂.max' h2 := by rintro s _ rfl _ _; rfl
  exact (hmax_eq himg _ _).trans hval

/-- No induced bipartite subgraph of `H8` contains the 5-cycle `0-1-2-3-5-0`. -/
private lemma H8_not_c5_subset {s : Finset (Fin 8)} (hbip : (H8.induce (s : Set (Fin 8))).IsBipartite) :
    ¬ ((0 : Fin 8) ∈ s ∧ 1 ∈ s ∧ 2 ∈ s ∧ 3 ∈ s ∧ 5 ∈ s) := by
  rintro ⟨h0, h1, h2, h3, h5⟩
  obtain ⟨col⟩ := hbip
  have e01 : col ⟨0, h0⟩ ≠ col ⟨1, h1⟩ := col.valid (show H8.Adj 0 1 by decide)
  have e12 : col ⟨1, h1⟩ ≠ col ⟨2, h2⟩ := col.valid (show H8.Adj 1 2 by decide)
  have e23 : col ⟨2, h2⟩ ≠ col ⟨3, h3⟩ := col.valid (show H8.Adj 2 3 by decide)
  have e35 : col ⟨3, h3⟩ ≠ col ⟨5, h5⟩ := col.valid (show H8.Adj 3 5 by decide)
  have e50 : col ⟨5, h5⟩ ≠ col ⟨0, h0⟩ := col.valid (show H8.Adj 5 0 by decide)
  have := (col ⟨0, h0⟩).isLt; have := (col ⟨1, h1⟩).isLt
  have := (col ⟨2, h2⟩).isLt; have := (col ⟨3, h3⟩).isLt
  have := (col ⟨5, h5⟩).isLt
  omega

/-- `b H8 ≤ 6`: deleting any single vertex from `H8` leaves either triangle `{0,4,5}`,
triangle `{4,6,7}`, or the 5-cycle `0-1-2-3-5-0`. -/
theorem H8_b_le : b H8 ≤ 6 := by
  unfold b largestInducedBipartiteSubgraphSize
  norm_cast
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨Coloring.mk
      (fun v => (Finset.notMem_empty v.1 (Finset.mem_coe.mp v.2)).elim)
      (fun {u} _ => (Finset.notMem_empty u.1 (Finset.mem_coe.mp u.2)).elim)⟩
  · rintro n ⟨s, hbip, rfl⟩
    by_contra hgt
    push Not at hgt
    have hcomp : (Finset.univ \ s).card ≤ 1 := by
      have := Finset.card_sdiff (s := s) (t := (Finset.univ : Finset (Fin 8)))
      have hsub : s ⊆ Finset.univ := Finset.subset_univ s
      have hcard_u : (Finset.univ : Finset (Fin 8)).card = 8 := by decide
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      omega
    -- Either s = univ or s = univ.erase x for some x : Fin 8
    have hmiss : ∀ x : Fin 8, ¬ (∀ y : Fin 8, y ≠ x → y ∈ s) := by
      intro x hx
      by_cases hx4 : x = 4
      · subst hx4
        exact H8_not_c5_subset hbip
          ⟨hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 3 (by decide), hx 5 (by decide)⟩
      · by_cases hx05 : x = 0 ∨ x = 5
        · exact not_triangle_subset_of_isBipartite hbip (a := 4) (b := 6) (c := 7)
            (by decide) (by decide) (by decide)
            ⟨hx 4 (by omega), hx 6 (by omega), hx 7 (by omega)⟩
        · exact not_triangle_subset_of_isBipartite hbip (a := 0) (b := 4) (c := 5)
            (by decide) (by decide) (by decide)
            ⟨hx 0 (by omega), hx 4 (by omega), hx 5 (by omega)⟩
    by_cases he : (Finset.univ \ s).Nonempty
    · obtain ⟨x, hx⟩ := he
      have hsub : Finset.univ \ s ⊆ {x} := by
        have h1 : (Finset.univ \ s).card = 1 := by
          have := Finset.card_pos.mpr ⟨x, hx⟩; omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
        have hxy : x = y := by rw [hy] at hx; exact Finset.mem_singleton.mp hx
        rw [hy, hxy]
      refine hmiss x fun y hyx => ?_
      by_contra hys
      have hyin : y ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hys⟩
      exact hyx (Finset.mem_singleton.mp (hsub hyin))
    · refine hmiss 4 fun y _ => ?_
      by_contra hys
      exact he ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hys⟩⟩

/-- `Ls H8 ≤ 4`: any spanning tree with ≥ 5 leaves would have ≤ 3 internal vertices forming
a connected dominating set of `H8`, which does not exist. -/
theorem H8_Ls_le : Ls H8 ≤ 4 := by
  have hno3 : ∀ a b c : Fin 8,
      (a = b ∨ H8.Adj a b) → (b = c ∨ H8.Adj b c) →
      ¬ (∀ v : Fin 8, v = a ∨ v = b ∨ v = c ∨ H8.Adj a v ∨ H8.Adj b v ∨ H8.Adj c v) := by
    decide
  apply Ls_le_of_forall 4
  intro T _ _ hspan htree
  by_contra hgt
  push Not at hgt
  let L : Finset (Fin 8) := T.verts.toFinset.filter fun v => T.degree v = 1
  let I : Finset (Fin 8) := Finset.univ \ L
  have hLsub : L ⊆ Finset.univ := Finset.subset_univ L
  have hIcard : I.card ≤ 3 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hLsub
    have hu : (Finset.univ : Finset (Fin 8)).card = 8 := by decide
    change I.card + L.card = (Finset.univ : Finset (Fin 8)).card at hadd
    change 4 < L.card at hgt
    omega
  have hdeg_pos : ∀ v : Fin 8, 1 ≤ T.degree v := by
    intro v
    have : DecidableRel T.coe.Adj := Classical.decRel _
    rw [subgraph_degree_eq_coe_degree T hspan v]
    have : Nontrivial T.verts := ⟨⟨⟨0, hspan 0⟩, ⟨1, hspan 1⟩, by simp⟩⟩
    exact htree.connected.preconnected.degree_pos_of_nontrivial ⟨v, hspan v⟩
  -- Every vertex in I has T.degree ≥ 2, every vertex outside I has T.degree = 1
  have hI_iff : ∀ v : Fin 8, v ∈ I ↔ 2 ≤ T.degree v := by
    intro v
    simp only [I, L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      Set.mem_toFinset, hspan v]
    have := hdeg_pos v
    omega
  -- Every vertex v ∈ Fin 8 is either in I or T-adjacent to some w ∈ I!
  have hdom : ∀ v : Fin 8, v ∈ I ∨ ∃ w ∈ I, T.Adj w v := by
    intro v
    by_cases hv : v ∈ I
    · exact Or.inl hv
    · right
      have hv1 : T.degree v = 1 := by
        have := hdeg_pos v
        have := (hI_iff v).not.mp hv
        omega
      -- v has a T-neighbor w
      have hne : (T.neighborSet v).toFinset.Nonempty := by
        rw [← Finset.card_pos, Set.toFinset_card, ← Subgraph.degree]; omega
      obtain ⟨w, hw⟩ := hne
      have hvw : T.Adj v w := Set.mem_toFinset.mp hw
      refine ⟨w, ?_, hvw.symm⟩
      rw [hI_iff]
      by_contra hwlt
      have hw1 : T.degree w = 1 := by have := hdeg_pos w; omega
      -- Pick a third vertex z ∉ {v, w} (exists since |Fin 8| = 8 > 2)
      have hexz : ∃ z : Fin 8, z ≠ v ∧ z ≠ w := by
        have hlt : ({v, w} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by
          calc ({v, w} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
            _ < 8 := by omega
            _ = (Finset.univ : Finset (Fin 8)).card := by decide
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨z, by simp [Finset.mem_insert, Finset.mem_singleton] at hz; exact hz⟩
      obtain ⟨z, hzv, hzw⟩ := hexz
      obtain ⟨p⟩ := htree.connected ⟨v, hspan v⟩ ⟨z, hspan z⟩
      obtain ⟨q, hqpath⟩ := p.toPath
      -- First step of simple path q from v to z must go to w (only neighbor of v), then
      -- second step from w must go back to v (only neighbor of w), violating IsPath!
      cases q with
      | nil => exact hzv rfl
      | @cons _ u₁ _ hvu₁ q₁ =>
        have hu1w : u₁.1 = w := by
          have hsub : ({u₁.1, w} : Finset (Fin 8)) ⊆ (T.neighborSet v).toFinset := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Set.mem_toFinset.mpr hvu₁
            · exact Set.mem_toFinset.mpr hvw
          have hcard := Finset.card_le_card hsub
          rw [Set.toFinset_card, ← Subgraph.degree, hv1] at hcard
          by_contra hne'
          rw [Finset.card_pair hne'] at hcard
          omega
        cases q₁ with
        | nil => exact hzw hu1w
        | @cons _ u₂ _ hu12 q₂ =>
          have hu2v : u₂.1 = v := by
            have hwu2 : T.Adj w u₂.1 := hu1w ▸ hu12
            have hsub : ({u₂.1, v} : Finset (Fin 8)) ⊆ (T.neighborSet w).toFinset := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Set.mem_toFinset.mpr hwu2
              · exact Set.mem_toFinset.mpr hvw.symm
            have hcard := Finset.card_le_card hsub
            rw [Set.toFinset_card, ← Subgraph.degree, hw1] at hcard
            by_contra hne'
            rw [Finset.card_pair hne'] at hcard
            omega
          have hnodup := hqpath.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          have hu2eq : u₂ = ⟨v, hspan v⟩ := Subtype.ext hu2v
          exact hnodup.1 (Or.inr (hu2eq ▸ Walk.start_mem_support q₂))
  -- I is nonempty!
  have hIne : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rcases hdom 0 with h0 | ⟨w, hw, _⟩
    · simp [h] at h0
    · simp [h] at hw
  -- Every internal vertex of a simple path in T has two distinct T-neighbors!
  have hinternal : ∀ {a b : T.verts} (q : T.coe.Walk a b), q.IsPath →
      ∀ z ∈ q.support, z ≠ a → z ≠ b →
      ∃ u₁ u₂ : T.verts, u₁ ≠ u₂ ∧ T.Adj z.1 u₁.1 ∧ T.Adj z.1 u₂.1 := by
    intro a b q
    induction q with
    | nil =>
      intro _ z hz hza _
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact absurd hz hza
    | @cons a₁ a₂ b h12 q' ih =>
      intro hpath z hz hza hzb
      have hnd := hpath.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact absurd rfl hza
      · by_cases hza2 : z = a₂
        · subst hza2
          cases q' with
          | nil => exact absurd rfl hzb
          | @cons _ a₃ _ h23 q'' =>
            refine ⟨a₁, a₃, ?_, h12.symm, h23⟩
            intro heq
            subst heq
            exact hnd.1 (List.mem_cons_of_mem _ (Walk.start_mem_support q''))
        · exact ih hpath.of_cons z hz' hza2 hzb
  -- Every pair x, y ∈ I is connected by a path whose vertices all lie in I!
  have hIconn : ∀ x ∈ I, ∀ y ∈ I, ∃ p : T.coe.Walk ⟨x, hspan x⟩ ⟨y, hspan y⟩,
      ∀ z ∈ p.support, z.1 ∈ I := by
    intro x hx y hy
    obtain ⟨p0⟩ := htree.connected ⟨x, hspan x⟩ ⟨y, hspan y⟩
    obtain ⟨p, hp⟩ := p0.toPath
    refine ⟨p, fun z hz => ?_⟩
    by_cases hzx : z = ⟨x, hspan x⟩
    · rwa [hzx]
    · by_cases hzy : z = ⟨y, hspan y⟩
      · rwa [hzy]
      · rw [hI_iff]
        obtain ⟨u₁, u₂, hu12, h1, h2⟩ := hinternal p hp z hz hzx hzy
        have hsub : ({u₁.1, u₂.1} : Finset (Fin 8)) ⊆ (T.neighborSet z.1).toFinset := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Set.mem_toFinset.mpr h1
          · exact Set.mem_toFinset.mpr h2
        have hcard := Finset.card_le_card hsub
        rw [Set.toFinset_card, ← Subgraph.degree, Finset.card_pair (fun h => hu12 (Subtype.ext h))] at hcard
        exact hcard
  -- Since 1 ≤ I.card ≤ 3 and I is connected in H8, write I as {a, b, c} with a-b-c!
  have htriple : ∃ a b c : Fin 8,
      (∀ v ∈ I, v = a ∨ v = b ∨ v = c) ∧ a ∈ I ∧ b ∈ I ∧ c ∈ I ∧
      (a = b ∨ H8.Adj a b) ∧ (b = c ∨ H8.Adj b c) := by
    have h123 : I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by
      have := Finset.card_pos.mpr hIne; omega
    rcases h123 with hc1 | hc2 | hc3
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      refine ⟨a, a, a, fun v hv => Or.inl (by rw [ha] at hv; exact Finset.mem_singleton.mp hv),
        by rw [ha]; simp, by rw [ha]; simp, by rw [ha]; simp, Or.inl rfl, Or.inl rfl⟩
    · obtain ⟨a, b, hab, hIeq⟩ := Finset.card_eq_two.mp hc2
      have haI : a ∈ I := by rw [hIeq]; simp
      have hbI : b ∈ I := by rw [hIeq]; simp
      obtain ⟨p, hpI⟩ := hIconn a haI b hbI
      -- Shortest/first step from a in p stays in I = {a, b}, so must reach b!
      have hadj : H8.Adj a b := by
        cases p with
        | nil => exact absurd rfl hab
        | @cons _ w _ haw _ =>
          have hwI : w.1 ∈ I := hpI w (by simp)
          rw [hIeq, Finset.mem_insert, Finset.mem_singleton] at hwI
          rcases hwI with hwa | hwb
          · exact absurd hwa (T.adj_sub haw).ne.symm
          · rw [← hwb]; exact T.adj_sub haw
      refine ⟨a, b, b, fun v hv => by rw [hIeq, Finset.mem_insert, Finset.mem_singleton] at hv; tauto,
        haI, hbI, hbI, Or.inr hadj, Or.inl rfl⟩
    · obtain ⟨a, b, c, hab, hac, hbc, hIeq⟩ := Finset.card_eq_three.mp hc3
      have haI : a ∈ I := by rw [hIeq]; simp
      have hbI : b ∈ I := by rw [hIeq]; simp
      have hcI : c ∈ I := by rw [hIeq]; simp
      -- Every vertex in I = {a, b, c} has a neighbor in I, and a path between any two stays in I,
      -- so at least two of the three pairs {a,b}, {b,c}, {a,c} are H8-adjacent!
      have hpair : ∀ x y : Fin 8, x ∈ I → y ∈ I → x ≠ y →
          H8.Adj x y ∨ ∃ z ∈ I, z ≠ x ∧ z ≠ y ∧ H8.Adj x z ∧ H8.Adj z y := by
        intro x y hx hy hxy
        obtain ⟨p, hpI⟩ := hIconn x hx y hy
        have hqI : ∀ w ∈ (p.toPath : T.coe.Walk ⟨x, hspan x⟩ ⟨y, hspan y⟩).support, w.1 ∈ I :=
          fun w hw => hpI w (Walk.support_toPath_subset_support p hw)
        have hq := p.toPath.2
        generalize hqeq : (p.toPath : T.coe.Walk ⟨x, hspan x⟩ ⟨y, hspan y⟩) = q at hqI hq
        cases q with
        | nil => exact absurd rfl hxy
        | @cons _ u₁ _ hxu₁ q₁ =>
          cases q₁ with
          | nil => exact Or.inl (T.adj_sub hxu₁)
          | @cons _ u₂ _ hu12 q₂ =>
            have hu1I : u₁.1 ∈ I := hqI u₁ (by simp)
            have hu2I : u₂.1 ∈ I := hqI u₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (Walk.start_mem_support q₂)))
            have hnd := hq.support_nodup
            simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            have hne1 : u₁.1 ≠ x := fun h => hnd.1 (Or.inl (Subtype.ext h.symm))
            have hne2 : u₂.1 ≠ x := fun h =>
              hnd.1 (Or.inr ((Subtype.ext h : u₂ = ⟨x, hspan x⟩) ▸ Walk.start_mem_support q₂))
            have hne12 : u₂.1 ≠ u₁.1 := fun h =>
              hnd.2.1 ((Subtype.ext h : u₂ = u₁) ▸ Walk.start_mem_support q₂)
            by_cases h1y : u₁.1 = y
            · exact Or.inl (h1y ▸ T.adj_sub hxu₁)
            · have hu2y : u₂.1 = y := by
                simp only [hIeq, Finset.mem_insert, Finset.mem_singleton] at hx hy hu1I hu2I
                simp only [Fin.ext_iff] at hx hy hu1I hu2I hne1 hne2 hne12 h1y hxy
                ext
                omega
              exact Or.inr ⟨u₁.1, hu1I, hne1, h1y, T.adj_sub hxu₁, hu2y ▸ T.adj_sub hu12⟩
      rcases hpair a b haI hbI hab with hab' | ⟨z, hzI, hza, hzb, haz, hzb'⟩
      · rcases hpair b c hbI hcI hbc with hbc' | ⟨z, hzI, hzb, hzc, hbz, hzc'⟩
        · exact ⟨a, b, c, fun v hv => by simp only [hIeq, Finset.mem_insert, Finset.mem_singleton] at hv; exact hv,
            haI, hbI, hcI, Or.inr hab', Or.inr hbc'⟩
        · have hza : z = a := by
            simp only [hIeq, Finset.mem_insert, Finset.mem_singleton] at hzI
            rcases hzI with h1 | h1 | h1
            · exact h1
            · exact absurd h1 hzb
            · exact absurd h1 hzc
          exact ⟨b, a, c, fun v hv => by simp only [hIeq, Finset.mem_insert, Finset.mem_singleton] at hv; tauto,
            hbI, haI, hcI, Or.inr (hza ▸ hbz), Or.inr (hza ▸ hzc')⟩
      · have hzc : z = c := by
          simp only [hIeq, Finset.mem_insert, Finset.mem_singleton] at hzI
          rcases hzI with h1 | h1 | h1
          · exact absurd h1 hza
          · exact absurd h1 hzb
          · exact h1
        exact ⟨a, c, b, fun v hv => by simp only [hIeq, Finset.mem_insert, Finset.mem_singleton] at hv; tauto,
          haI, hcI, hbI, Or.inr (hzc ▸ haz), Or.inr (hzc ▸ hzb')⟩
  obtain ⟨a, b, c, hcover, _, _, _, hab, hbc⟩ := htriple
  refine hno3 a b c hab hbc fun v => ?_
  rcases hdom v with hvI | ⟨w, hwI, hwv⟩
  · rcases hcover v hvI with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases hcover w hwI with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (T.adj_sub hwv))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (T.adj_sub hwv)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (T.adj_sub hwv)))))

/-- **Refutation of the `GG` Reading on `H8` (`n = 8`, `m = 11`):**
`Ls(H8) + b(H8) ≤ 10 < 11 = |N_{H8}(C(H8²))| + 2 · ecc_{H8}(C(H8²))`. -/
theorem H8_refutes_wowii_186_GG :
    Ls H8 + b H8 <
      ((openNeighborhood H8 (graphSquare H8).center).card : ℝ) +
        2 * (ecc H8 (graphSquare H8).center : ℝ) := by
  rw [H8_openNeighborhood_center_card, H8_ecc_center]
  have hL := H8_Ls_le
  have hb := H8_b_le
  norm_num at *
  linarith

end Counterexample8GG

end WOWII186
