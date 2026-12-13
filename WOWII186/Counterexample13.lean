import WOWII186.GraphSquare
import WOWII186.TreeLeaves

/-!
# Counterexample to Written on the Wall II — Conjecture 186

We construct the 13-vertex, 15-edge simple connected planar subcubic graph `G13`
(a 9-cycle `0-1-2-3-4-5-6-7-8-0` with two symmetric "paw-ears" `{0,1,9} + leaf 10`
and `{7,8,11} + leaf 12`) and prove:
- `G13.Connected`
- `Ls G13 = 4` (upper bound by handshaking + two disjoint triangles; lower bound by explicit tree)
- `b G13 = 11` (upper bound by two disjoint triangles; lower bound by explicit 2-coloring)
- `(graphSquare G13).center = {0, 1, 7, 8}`
- `openNeighborhood (graphSquare G13) (graphSquare G13).center = Finset.univ.erase 4` (card = 12)
- `closedNeighborhood (graphSquare G13) (graphSquare G13).center = Finset.univ.erase 4` (card = 12)
- `ecc (graphSquare G13) (graphSquare G13).center = 2` (and `eccSet = 2`)

Hence
`Ls G13 + b G13 = 15 < 16 = |N_{G²}(C(G²))| + 2 * ecc_{G²}(C(G²))`,
refuting **Written on the Wall II Conjecture 186** (announced August 8, 2005).

We also verify that `G13` refutes the `G2G` variant (`15 < 12 + 2*3 = 18`) and exhibit an
8-vertex, 11-edge graph `H8` refuting the `GG` variant (`10 < 7 + 2*2 = 11`).
-/

namespace WOWII186

open SimpleGraph

section MetricTable

variable {α : Type*}

/-- General reusable certificate for exact graph distances from a concrete distance table `d`:
if `d` vanishes on the diagonal, is 1-Lipschitz along edges, vanishes only on the diagonal,
and admits a descent step whenever `d u v > 0`, then `G` is connected and `G.dist u v = d u v`. -/
lemma connected_and_dist_eq_of_table [Nonempty α] (G : SimpleGraph α) (d : α → α → ℕ)
    (hdiag : ∀ u, d u u = 0)
    (hzero : ∀ u v, d u v = 0 → u = v)
    (hlip : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    (hstep : ∀ u v, 0 < d u v → ∃ w, G.Adj u w ∧ d w v + 1 = d u v) :
    G.Connected ∧ ∀ u v, G.dist u v = d u v := by
  have hlower : ∀ u v (p : G.Walk u v), d u v ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp [hdiag]
    | @cons a b c hab q ih =>
      have := hlip a b c hab
      simp only [Walk.length_cons]
      omega
  have hupper : ∀ k u v, d u v = k → ∃ p : G.Walk u v, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro u v h0
      rcases hzero u v h0 with rfl
      exact ⟨Walk.nil, rfl⟩
    | succ k ih =>
      intro u v hk
      obtain ⟨w, huw, hdw⟩ := hstep u v (by omega)
      obtain ⟨q, hq⟩ := ih w v (by omega)
      exact ⟨Walk.cons huw q, by simp [hq]⟩
  have hconn : G.Connected := by
    refine Connected.mk fun u v => ?_
    obtain ⟨p, _⟩ := hupper (d u v) u v rfl
    exact ⟨p⟩
  refine ⟨hconn, fun u v => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := hupper (d u v) u v rfl
    have hle := G.dist_le p
    omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist u v
    have hplen : p.length = G.dist u v :=
      Nat.cast_injective (hp.trans (hconn u v).coe_dist_eq_edist.symm)
    rw [← hplen]
    exact hlower u v p

end MetricTable

/-! ### The 13-vertex, 15-edge counterexample `G13` -/

/-- Decidable adjacency relation for `G13`:
9-cycle `0-1-2-3-4-5-6-7-8-0`, Ear 1 `{0,1,9} + leaf 10`, Ear 2 `{7,8,11} + leaf 12`. -/
def G13Adj (u v : Fin 13) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 3 && b == 4) || (a == 4 && b == 5) || (a == 5 && b == 6) ||
  (a == 6 && b == 7) || (a == 7 && b == 8) || (a == 0 && b == 8) ||
  (a == 0 && b == 9) || (a == 1 && b == 9) || (a == 9 && b == 10) ||
  (a == 7 && b == 11) || (a == 8 && b == 11) || (a == 11 && b == 12)

/-- The 13-vertex, 15-edge simple planar subcubic graph `G13`. -/
def G13 : SimpleGraph (Fin 13) where
  Adj u v := G13Adj u v = true
  symm.symm := by decide
  loopless.irrefl := by decide

instance : DecidableRel G13.Adj := fun u v => inferInstanceAs (Decidable (G13Adj u v = true))

/-- Exact pairwise distance table of `G13`. -/
def G13DistTable : Array (Array ℕ) := #[
  #[0, 1, 2, 3, 4, 4, 3, 2, 1, 1, 2, 2, 3],
  #[1, 0, 1, 2, 3, 4, 4, 3, 2, 1, 2, 3, 4],
  #[2, 1, 0, 1, 2, 3, 4, 4, 3, 2, 3, 4, 5],
  #[3, 2, 1, 0, 1, 2, 3, 4, 4, 3, 4, 5, 6],
  #[4, 3, 2, 1, 0, 1, 2, 3, 4, 4, 5, 4, 5],
  #[4, 4, 3, 2, 1, 0, 1, 2, 3, 5, 6, 3, 4],
  #[3, 4, 4, 3, 2, 1, 0, 1, 2, 4, 5, 2, 3],
  #[2, 3, 4, 4, 3, 2, 1, 0, 1, 3, 4, 1, 2],
  #[1, 2, 3, 4, 4, 3, 2, 1, 0, 2, 3, 1, 2],
  #[1, 1, 2, 3, 4, 5, 4, 3, 2, 0, 1, 3, 4],
  #[2, 2, 3, 4, 5, 6, 5, 4, 3, 1, 0, 4, 5],
  #[2, 3, 4, 5, 4, 3, 2, 1, 1, 3, 4, 0, 1],
  #[3, 4, 5, 6, 5, 4, 3, 2, 2, 4, 5, 1, 0]
]

def G13Dist (u v : Fin 13) : ℕ :=
  (G13DistTable.getD u.val #[]).getD v.val 0

lemma G13_connected_and_dist : G13.Connected ∧ ∀ u v : Fin 13, G13.dist u v = G13Dist u v := by
  apply connected_and_dist_eq_of_table G13 G13Dist
  · decide
  · decide
  · decide
  · decide

theorem G13_connected : G13.Connected := G13_connected_and_dist.1

theorem G13_dist_eq (u v : Fin 13) : G13.dist u v = G13Dist u v := G13_connected_and_dist.2 u v

/-- Exact distance in `G13²`. -/
def G13SqDist (u v : Fin 13) : ℕ := (G13Dist u v + 1) / 2

theorem G13_square_dist_eq (u v : Fin 13) :
    (graphSquare G13).dist u v = G13SqDist u v := by
  rw [graphSquare_dist_eq G13_connected, G13_dist_eq, G13SqDist]

theorem G13_square_edist_eq (u v : Fin 13) :
    (graphSquare G13).edist u v = (G13SqDist u v : ℕ∞) := by
  rw [graphSquare_edist_eq G13_connected, G13_dist_eq, G13SqDist]

/-- Every vertex of `G13` has `G13²`-eccentricity 2 (for `{0, 1, 7, 8}`) or 3 (otherwise). -/
lemma G13_square_eccent_eq (u : Fin 13) :
    (graphSquare G13).eccent u =
      if u ∈ ({0, 1, 7, 8} : Finset (Fin 13)) then (2 : ℕ∞) else (3 : ℕ∞) := by
  apply le_antisymm
  · rw [eccent_le_iff]
    intro v
    rw [G13_square_edist_eq]
    have h : ∀ a b : Fin 13,
        G13SqDist a b ≤ if a ∈ ({0, 1, 7, 8} : Finset (Fin 13)) then 2 else 3 := by decide
    have hab := h u v
    split_ifs at hab ⊢ <;> exact_mod_cast hab
  · have hex : ∀ a : Fin 13, ∃ b : Fin 13,
        (if a ∈ ({0, 1, 7, 8} : Finset (Fin 13)) then 2 else 3) ≤ G13SqDist a b := by decide
    obtain ⟨v, hv⟩ := hex u
    have hle : (graphSquare G13).edist u v ≤ (graphSquare G13).eccent u := edist_le_eccent
    rw [G13_square_edist_eq] at hle
    refine le_trans ?_ hle
    split_ifs at hv ⊢ <;> exact_mod_cast hv

lemma G13_square_radius_eq : (graphSquare G13).radius = (2 : ℕ∞) := by
  apply le_antisymm
  · calc (graphSquare G13).radius ≤ (graphSquare G13).eccent 0 := radius_le_eccent
      _ = 2 := by rw [G13_square_eccent_eq]; decide
  · apply le_iInf
    intro u
    rw [G13_square_eccent_eq]
    split_ifs <;> decide

/-- The center of `G13²` is exactly `{0, 1, 7, 8}`. -/
theorem G13_square_center_eq :
    (graphSquare G13).center = (({0, 1, 7, 8} : Finset (Fin 13)) : Set (Fin 13)) := by
  ext u
  rw [mem_center_iff, G13_square_eccent_eq, G13_square_radius_eq]
  simp only [Finset.mem_coe]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Both open and closed neighborhoods of `C(G13²)` in `G13²` equal `univ \ {4}` (size 12). -/
theorem G13_square_openNeighborhood_center :
    openNeighborhood (graphSquare G13) (graphSquare G13).center =
      (Finset.univ : Finset (Fin 13)).erase 4 := by
  classical
  ext v
  simp only [openNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and,
    G13_square_center_eq, Finset.mem_coe, graphSquare_adj_iff_dist G13_connected,
    G13_dist_eq, Finset.mem_erase, and_true]
  revert v
  decide

theorem G13_square_closedNeighborhood_center :
    closedNeighborhood (graphSquare G13) (graphSquare G13).center =
      (Finset.univ : Finset (Fin 13)).erase 4 := by
  classical
  ext v
  simp only [closedNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and,
    G13_square_center_eq, Finset.mem_coe, graphSquare_adj_iff_dist G13_connected,
    G13_dist_eq, Finset.mem_erase, and_true]
  revert v
  decide

theorem G13_square_openNeighborhood_card :
    (openNeighborhood (graphSquare G13) (graphSquare G13).center).card = 12 := by
  rw [G13_square_openNeighborhood_center]
  decide

theorem G13_square_closedNeighborhood_card :
    (closedNeighborhood (graphSquare G13) (graphSquare G13).center).card = 12 := by
  rw [G13_square_closedNeighborhood_center]
  decide

private lemma h0178_nonempty : ({0, 1, 7, 8} : Finset (Fin 13)).Nonempty := by decide

private lemma hcomp0178_nonempty :
    (Finset.univ.filter fun v : Fin 13 => v ∉ ({0, 1, 7, 8} : Finset (Fin 13))).Nonempty := by
  decide

/-- The eccentricity of `C(G13²)` in `G13²` is exactly `2` (attained at vertex `4`). -/
theorem G13_square_ecc_center :
    ecc (graphSquare G13) (graphSquare G13).center = 2 := by
  classical
  have hdistTo : ∀ v : Fin 13,
      distToSet (graphSquare G13) v (graphSquare G13).center =
        (({0, 1, 7, 8} : Finset (Fin 13)).image (fun s => G13SqDist v s)).min'
          (Finset.Nonempty.image h0178_nonempty _) := by
    intro v
    unfold distToSet
    have hS : (graphSquare G13).center.toFinset = ({0, 1, 7, 8} : Finset (Fin 13)) := by
      rw [G13_square_center_eq]
      simp
    have hne : (graphSquare G13).center.toFinset.Nonempty := by rw [hS]; exact h0178_nonempty
    simp only [hne, ↓reduceDIte]
    have himg : (graphSquare G13).center.toFinset.image (fun s => (graphSquare G13).dist v s) =
        ({0, 1, 7, 8} : Finset (Fin 13)).image (fun s => G13SqDist v s) := by
      rw [hS]
      ext k
      simp only [Finset.mem_image, G13_square_dist_eq]
    have hmin_eq : ∀ {s₁ s₂ : Finset ℕ} (_ : s₁ = s₂) (h1 : s₁.Nonempty) (h2 : s₂.Nonempty),
        s₁.min' h1 = s₂.min' h2 := by rintro s _ rfl _ _; rfl
    exact hmin_eq himg _ _
  unfold ecc
  have hcomp_eq : (Finset.univ.filter fun v : Fin 13 => v ∉ (graphSquare G13).center) =
      (Finset.univ.filter fun v : Fin 13 => v ∉ ({0, 1, 7, 8} : Finset (Fin 13))) := by
    ext v; simp [G13_square_center_eq]
  have hne : (Finset.univ.filter fun v : Fin 13 => v ∉ (graphSquare G13).center).Nonempty := by
    rw [hcomp_eq]; exact hcomp0178_nonempty
  simp only [hne, ↓reduceDIte]
  have himg : ((Finset.univ.filter fun v : Fin 13 => v ∉ (graphSquare G13).center).image
      fun v => distToSet (graphSquare G13) v (graphSquare G13).center) =
      ((Finset.univ.filter fun v : Fin 13 => v ∉ ({0, 1, 7, 8} : Finset (Fin 13))).image
        fun v => (({0, 1, 7, 8} : Finset (Fin 13)).image (fun s => G13SqDist v s)).min'
          (Finset.Nonempty.image h0178_nonempty _)) := by
    rw [hcomp_eq]
    ext k
    simp only [Finset.mem_image, hdistTo]
  have hval : (((Finset.univ.filter fun v : Fin 13 => v ∉ ({0, 1, 7, 8} : Finset (Fin 13))).image
      fun v => (({0, 1, 7, 8} : Finset (Fin 13)).image (fun s => G13SqDist v s)).min'
        (Finset.Nonempty.image h0178_nonempty _)).max'
        (Finset.Nonempty.image hcomp0178_nonempty _)) = 2 := by decide
  have hmax_eq : ∀ {s₁ s₂ : Finset ℕ} (_ : s₁ = s₂) (h1 : s₁.Nonempty) (h2 : s₂.Nonempty),
      s₁.max' h1 = s₂.max' h2 := by rintro s _ rfl _ _; rfl
  exact (hmax_eq himg _ _).trans hval

theorem G13_square_eccSet_center :
    eccSet (graphSquare G13) (graphSquare G13).center = 2 := by
  rw [← ecc_eq_eccSet_of_ssubset ⟨4, by rw [G13_square_center_eq]; decide⟩]
  exact G13_square_ecc_center

/-- Upper bound `Ls G13 ≤ 4` via the general handshaking + two-disjoint-triangles theorem. -/
theorem G13_Ls_le : Ls G13 ≤ 4 := by
  apply Ls_le_four_of_two_disjoint_triangles (0 : Fin 13) 1 9 7 8 11
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Upper bound `b G13 ≤ 11` via the general two-disjoint-triangles theorem. -/
theorem G13_b_le : b G13 ≤ 11 := by
  have h := b_le_card_sub_two_of_two_disjoint_triangles (G := G13) (0 : Fin 13) 1 9 7 8 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

/-- Exact lower bound `b G13 ≥ 11` via explicit 2-coloring of `univ \ {1, 8}`. -/
theorem G13_b_ge : (11 : ℝ) ≤ b G13 := by
  let s : Finset (Fin 13) := (Finset.univ.erase 1).erase 8
  let col : Fin 13 → Fin 2 := fun v =>
    match v.val with
    | 0 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 1
    | 9 => 1 | 10 => 0 | 11 => 0 | 12 => 1 | _ => 0
  have h := le_b_of_coloring (G := G13) s col (by decide)
  have hcard : s.card = 11 := by decide
  rw [hcard] at h
  exact_mod_cast h

theorem G13_b_eq : b G13 = 11 := le_antisymm G13_b_le G13_b_ge

/-- Explicit 4-leaf spanning tree of `G13` (deleting `(4,5)`, `(0,1)`, `(7,8)`):
leaves are `{4, 5, 10, 12}`. -/
def G13TreeAdj (u v : Fin 13) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  G13Adj u v && !((a == 4 && b == 5) || (a == 0 && b == 1) || (a == 7 && b == 8))

def G13TreeGraph : SimpleGraph (Fin 13) where
  Adj u v := G13TreeAdj u v = true
  symm.symm := by decide
  loopless.irrefl := by decide

instance : DecidableRel G13TreeGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (G13TreeAdj u v = true))

def G13SpanningTree : Subgraph G13 where
  verts := Set.univ
  Adj u v := G13TreeAdj u v = true
  adj_sub := fun {u v} => by revert u v; decide
  edge_vert := fun _ => Set.mem_univ _
  symm.symm := by decide

theorem G13_Ls_ge : (4 : ℝ) ≤ Ls G13 := by
  classical
  have hspan : G13SpanningTree.IsSpanning := fun _ => Set.mem_univ _
  have htree : G13SpanningTree.coe.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · -- Connected: verify explicitly via walk table from vertex 0
      have : Nonempty G13SpanningTree.verts := ⟨⟨0, trivial⟩⟩
      refine Connected.mk fun u v => ?_
      -- Every vertex reaches 0 in G13SpanningTree.coe
      have hreach0 : ∀ x : G13SpanningTree.verts, G13SpanningTree.coe.Reachable ⟨0, trivial⟩ x := by
        rintro ⟨x, _⟩
        have hstep : ∀ k : ℕ, ∀ y : Fin 13,
            (match y.val with
             | 0 => 0 | 8 => 1 | 9 => 1 | 10 => 2 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5
             | 11 => 2 | 12 => 3 | 7 => 3 | 6 => 4 | 5 => 5 | _ => 0) = k →
            G13SpanningTree.coe.Reachable ⟨0, trivial⟩ ⟨y, trivial⟩ := by
          intro k
          induction k with
          | zero =>
            intro y hy
            have hy0 : y = 0 := by revert y hy; decide
            subst hy0; exact Reachable.refl _
          | succ k ih =>
            intro y hy
            have hprev : ∀ z : Fin 13,
                (match z.val with
                 | 0 => 0 | 8 => 1 | 9 => 1 | 10 => 2 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5
                 | 11 => 2 | 12 => 3 | 7 => 3 | 6 => 4 | 5 => 5 | _ => 0) > 0 →
                ∃ p : Fin 13, G13TreeAdj p z = true ∧
                  (match p.val with
                   | 0 => 0 | 8 => 1 | 9 => 1 | 10 => 2 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5
                   | 11 => 2 | 12 => 3 | 7 => 3 | 6 => 4 | 5 => 5 | _ => 0) + 1 =
                  (match z.val with
                   | 0 => 0 | 8 => 1 | 9 => 1 | 10 => 2 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5
                   | 11 => 2 | 12 => 3 | 7 => 3 | 6 => 4 | 5 => 5 | _ => 0) := by decide
            obtain ⟨p, hp, hdp⟩ := hprev y (by omega)
            exact (ih p (by omega)).trans (Adj.reachable hp)
        exact hstep _ x rfl
      exact (hreach0 u).symm.trans (hreach0 v)
    · -- Card edges + 1 = 13:
      have hcardV : Nat.card G13SpanningTree.verts = 13 := by
        have heq : G13SpanningTree.verts ≃ Fin 13 :=
          { toFun := Subtype.val
            invFun := fun v => ⟨v, trivial⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [hcardV]
      have hiso : G13SpanningTree.coe ≃g G13TreeGraph :=
        { toFun := Subtype.val
          invFun := fun v => ⟨v, trivial⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have hE : Nat.card G13SpanningTree.coe.edgeSet = Nat.card G13TreeGraph.edgeSet :=
        Nat.card_congr (hiso.mapEdgeSet)
      rw [hE, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      have h12 : G13TreeGraph.edgeFinset.card = 12 := by decide
      omega
  apply le_Ls_of_spanningTree G13SpanningTree hspan htree 4
  have hleaves : (G13SpanningTree.verts.toFinset.filter fun v => G13SpanningTree.degree v = 1) =
      ({4, 5, 10, 12} : Finset (Fin 13)) := by
    ext v
    have hdeg : G13SpanningTree.degree v =
        (Finset.univ.filter fun w : Fin 13 => G13TreeAdj v w = true).card := by
      rw [Subgraph.degree, ← Set.toFinset_card]
      congr 1
      ext w
      rw [Set.mem_toFinset, Subgraph.mem_neighborSet, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ w, h⟩, fun h => h.2⟩
    simp only [Finset.mem_filter, Set.mem_toFinset, hdeg]
    have hvmem : v ∈ G13SpanningTree.verts := trivial
    simp only [hvmem, true_and]
    clear hdeg hvmem
    revert v
    decide
  rw [hleaves]
  decide

theorem G13_Ls_eq : Ls G13 = 4 := le_antisymm G13_Ls_le G13_Ls_ge

/-! ### Main Refutation Theorems for Written on the Wall II — Conjecture 186 -/

/-- **Main Counterexample Evaluation on `G13`:**
`Ls(G13) + b(G13) = 15 < 16 = |N_{G²}(C(G²))| + 2 · ecc_{G²}(C(G²))`. -/
theorem G13_refutes_wowii_186 :
    Ls G13 + b G13 <
      ((openNeighborhood (graphSquare G13) (graphSquare G13).center).card : ℝ) +
        2 * (ecc (graphSquare G13) (graphSquare G13).center : ℝ) := by
  rw [G13_Ls_eq, G13_b_eq, G13_square_openNeighborhood_card, G13_square_ecc_center]
  norm_num

/-- **Refutation of Written on the Wall II — Conjecture 186 (August 8, 2005):**
It is false that every simple connected finite graph `G` on at least 2 vertices satisfies
`Ls(G) + b(G) ≥ |N_{G²}(C(G²))| + 2 · ecc_{G²}(C(G²))`. -/
theorem not_wowii_186 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
        (G : SimpleGraph α) [DecidableRel G.Adj],
        G.Connected →
        ((openNeighborhood (graphSquare G) (graphSquare G).center).card : ℝ) +
          2 * (ecc (graphSquare G) (graphSquare G).center : ℝ) ≤ Ls G + b G := by
  intro h
  have h13 := h (Fin 13) G13 G13_connected
  linarith [G13_refutes_wowii_186]

/-- Same refutation with closed neighborhood `N_{G²}[C(G²)]` and `eccSet`. -/
theorem G13_refutes_wowii_186_closed_eccSet :
    Ls G13 + b G13 <
      ((closedNeighborhood (graphSquare G13) (graphSquare G13).center).card : ℝ) +
        2 * (eccSet (graphSquare G13) (graphSquare G13).center : ℝ) := by
  rw [G13_Ls_eq, G13_b_eq, G13_square_closedNeighborhood_card, G13_square_eccSet_center]
  norm_num

/-- `G13` also refutes the `G2G` reading (`N_{G²}` with `ecc_G`): `15 < 12 + 2 * 3 = 18`. -/
theorem G13_refutes_wowii_186_G2G :
    Ls G13 + b G13 <
      ((openNeighborhood (graphSquare G13) (graphSquare G13).center).card : ℝ) +
        2 * (ecc G13 (graphSquare G13).center : ℝ) := by
  classical
  have heccG : ecc G13 (graphSquare G13).center = 3 := by
    have hdistTo : ∀ v : Fin 13,
        distToSet G13 v (graphSquare G13).center =
          (({0, 1, 7, 8} : Finset (Fin 13)).image (fun s => G13Dist v s)).min'
            (Finset.Nonempty.image h0178_nonempty _) := by
      intro v
      unfold distToSet
      have hS : (graphSquare G13).center.toFinset = ({0, 1, 7, 8} : Finset (Fin 13)) := by
        rw [G13_square_center_eq]; simp
      have hne : (graphSquare G13).center.toFinset.Nonempty := by rw [hS]; exact h0178_nonempty
      simp only [hne, ↓reduceDIte]
      have himg : (graphSquare G13).center.toFinset.image (fun s => G13.dist v s) =
          ({0, 1, 7, 8} : Finset (Fin 13)).image (fun s => G13Dist v s) := by
        rw [hS]; ext k; simp only [Finset.mem_image, G13_dist_eq]
      have hmin_eq : ∀ {s₁ s₂ : Finset ℕ} (_ : s₁ = s₂) (h1 : s₁.Nonempty) (h2 : s₂.Nonempty),
          s₁.min' h1 = s₂.min' h2 := by rintro s _ rfl _ _; rfl
      exact hmin_eq himg _ _
    unfold ecc
    have hcomp_eq : (Finset.univ.filter fun v : Fin 13 => v ∉ (graphSquare G13).center) =
        (Finset.univ.filter fun v : Fin 13 => v ∉ ({0, 1, 7, 8} : Finset (Fin 13))) := by
      ext v; simp [G13_square_center_eq]
    have hne : (Finset.univ.filter fun v : Fin 13 => v ∉ (graphSquare G13).center).Nonempty := by
      rw [hcomp_eq]; exact hcomp0178_nonempty
    simp only [hne, ↓reduceDIte]
    have himg : ((Finset.univ.filter fun v : Fin 13 => v ∉ (graphSquare G13).center).image
        fun v => distToSet G13 v (graphSquare G13).center) =
        ((Finset.univ.filter fun v : Fin 13 => v ∉ ({0, 1, 7, 8} : Finset (Fin 13))).image
          fun v => (({0, 1, 7, 8} : Finset (Fin 13)).image (fun s => G13Dist v s)).min'
            (Finset.Nonempty.image h0178_nonempty _)) := by
      rw [hcomp_eq]; ext k; simp only [Finset.mem_image, hdistTo]
    have hval : (((Finset.univ.filter fun v : Fin 13 => v ∉ ({0, 1, 7, 8} : Finset (Fin 13))).image
        fun v => (({0, 1, 7, 8} : Finset (Fin 13)).image (fun s => G13Dist v s)).min'
          (Finset.Nonempty.image h0178_nonempty _)).max'
          (Finset.Nonempty.image hcomp0178_nonempty _)) = 3 := by decide
    have hmax_eq : ∀ {s₁ s₂ : Finset ℕ} (_ : s₁ = s₂) (h1 : s₁.Nonempty) (h2 : s₂.Nonempty),
        s₁.max' h1 = s₂.max' h2 := by rintro s _ rfl _ _; rfl
    exact (hmax_eq himg _ _).trans hval
  rw [G13_Ls_eq, G13_b_eq, G13_square_openNeighborhood_card, heccG]
  norm_num

end WOWII186
