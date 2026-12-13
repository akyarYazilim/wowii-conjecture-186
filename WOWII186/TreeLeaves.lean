import WOWII186.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# General Leaf-Number and Bipartite-Number Upper Bounds

We prove two completely general, brute-force-free structural bounds:
1. **Leaf-counting identity for spanning trees:** For any spanning tree `T` of a connected
   nontrivial finite graph `G`,
   `#{v | T.degree v = 1} = 2 + ∑ v, (T.degree v - 2)`.
   In particular, if `Δ(G) ≤ 3` and every vertex of `G`-degree `3` lies in one of two
   vertex-disjoint triangles `T₁, T₂`, then `Ls G ≤ 4`.
2. **Disjoint-triangle bipartite bound:** Any induced bipartite subgraph omits at least one
   vertex from every triangle. In particular, two vertex-disjoint triangles imply
   `b G ≤ |V(G)| - 2`.
-/

namespace WOWII186

open SimpleGraph

section TreeLeaves

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For a spanning subgraph `T` of `G`, the degree of `v` in `T` equals the degree of
`⟨v, hv⟩` in `T.coe`. -/
lemma subgraph_degree_eq_coe_degree {G : SimpleGraph α} (T : Subgraph G)
    (hspan : T.IsSpanning) (v : α)
    [Fintype (T.neighborSet v)] [Fintype (T.coe.neighborSet ⟨v, hspan v⟩)] :
    T.degree v = T.coe.degree ⟨v, hspan v⟩ := by
  rw [Subgraph.degree, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun w => ⟨⟨w.1, hspan w.1⟩, w.2⟩
      invFun := fun w => ⟨w.1.1, w.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }

/-- For any subgraph `T` of `G`, `T.degree v ≤ G.degree v`. -/
lemma subgraph_degree_le_degree {G : SimpleGraph α} (T : Subgraph G) (v : α)
    [Fintype (T.neighborSet v)] [Fintype (G.neighborSet v)] :
    T.degree v ≤ G.degree v := by
  rw [Subgraph.degree, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_le_of_injective (fun w => ⟨w.1, T.adj_sub w.2⟩) ?_
  intro ⟨_, _⟩ ⟨_, _⟩ h
  dsimp only at h
  exact Subtype.ext (congrArg (Subtype.val : G.neighborSet v → α) h)

/-- If `G.Adj u v` but `¬ T.Adj u v`, then `T.degree u + 1 ≤ G.degree u`. -/
lemma subgraph_degree_add_one_le_of_not_adj {G : SimpleGraph α} (T : Subgraph G) {u v : α}
    [Fintype (T.neighborSet u)] [Fintype (G.neighborSet u)]
    (hG : G.Adj u v) (hT : ¬ T.Adj u v) :
    T.degree u + 1 ≤ G.degree u := by
  rw [Subgraph.degree, ← SimpleGraph.card_neighborSet_eq_degree,
    ← Set.toFinset_card, ← Set.toFinset_card]
  have hsub : (T.neighborSet u).toFinset ⊆ (G.neighborSet u).toFinset.erase v := by
    intro w hw
    rw [Set.mem_toFinset, Subgraph.mem_neighborSet] at hw
    refine Finset.mem_erase.mpr ⟨?_, Set.mem_toFinset.mpr (T.adj_sub hw)⟩
    rintro rfl
    exact hT hw
  have hcard := Finset.card_le_card hsub
  have hvmem : v ∈ (G.neighborSet u).toFinset := Set.mem_toFinset.mpr hG
  have herase := Finset.card_erase_add_one hvmem
  omega

/-- An acyclic spanning subgraph cannot contain all three edges of a triangle. -/
lemma exists_missing_triangle_edge_of_isAcyclic {G : SimpleGraph α} (T : Subgraph G)
    (hspan : T.IsSpanning) (hacyc : T.coe.IsAcyclic)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ¬ T.Adj a b ∨ ¬ T.Adj b c ∨ ¬ T.Adj c a := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3⟩
  let a' : T.verts := ⟨a, hspan a⟩
  let b' : T.verts := ⟨b, hspan b⟩
  let c' : T.verts := ⟨c, hspan c⟩
  have h1' : T.coe.Adj a' b' := h1
  have h2' : T.coe.Adj b' c' := h2
  have h3' : T.coe.Adj c' a' := h3
  have hfree : T.coe.CliqueFree 3 := hacyc.cliqueFree_three
  have hs : T.coe.IsNClique 3 ({a', b', c'} : Finset T.verts) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact h1'
      · exact h3'.symm
      · exact h1'.symm
      · exact absurd rfl hxy
      · exact h2'
      · exact h3'
      · exact h2'.symm
      · exact absurd rfl hxy
    · have hab' : a' ≠ b' := fun heq => hab (congrArg Subtype.val heq)
      have hbc' : b' ≠ c' := fun heq => hbc (congrArg Subtype.val heq)
      have hca' : c' ≠ a' := fun heq => hca (congrArg Subtype.val heq)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc']
      · simp [hab', hca'.symm]
  exact hfree {a', b', c'} hs

/-- Inside a triangle `{a, b, c}` whose vertices have `G`-degree at most 3, an acyclic spanning
subgraph `T` has `(T.degree a - 2) + (T.degree b - 2) + (T.degree c - 2) ≤ 1`. -/
lemma triangle_excess_degree_le_one {G : SimpleGraph α}
    (T : Subgraph G) (hspan : T.IsSpanning) (hacyc : T.coe.IsAcyclic)
    {a b c : α}
    [Fintype (G.neighborSet a)] [Fintype (G.neighborSet b)] [Fintype (G.neighborSet c)]
    [Fintype (T.neighborSet a)] [Fintype (T.neighborSet b)] [Fintype (T.neighborSet c)]
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hda : G.degree a ≤ 3) (hdb : G.degree b ≤ 3) (hdc : G.degree c ≤ 3) :
    (T.degree a - 2) + (T.degree b - 2) + (T.degree c - 2) ≤ 1 := by
  have ha3 : T.degree a ≤ 3 := (subgraph_degree_le_degree T a).trans hda
  have hb3 : T.degree b ≤ 3 := (subgraph_degree_le_degree T b).trans hdb
  have hc3 : T.degree c ≤ 3 := (subgraph_degree_le_degree T c).trans hdc
  rcases exists_missing_triangle_edge_of_isAcyclic T hspan hacyc hab.ne hbc.ne hca.ne with
    h1 | h2 | h3
  · have ha2 : T.degree a + 1 ≤ 3 := (subgraph_degree_add_one_le_of_not_adj T hab h1).trans hda
    have hb2 : T.degree b + 1 ≤ 3 :=
      (subgraph_degree_add_one_le_of_not_adj T hab.symm (fun h => h1 h.symm)).trans hdb
    omega
  · have hb2 : T.degree b + 1 ≤ 3 := (subgraph_degree_add_one_le_of_not_adj T hbc h2).trans hdb
    have hc2 : T.degree c + 1 ≤ 3 :=
      (subgraph_degree_add_one_le_of_not_adj T hbc.symm (fun h => h2 h.symm)).trans hdc
    omega
  · have hc2 : T.degree c + 1 ≤ 3 := (subgraph_degree_add_one_le_of_not_adj T hca h3).trans hdc
    have ha2 : T.degree a + 1 ≤ 3 :=
      (subgraph_degree_add_one_le_of_not_adj T hca.symm (fun h => h3 h.symm)).trans hda
    omega

/-- Fundamental leaf-counting identity for any spanning tree `T` of a nontrivial finite graph:
`#{v | T.degree v = 1} = 2 + ∑ v, (T.degree v - 2)`. -/
theorem spanningTree_leaves_eq [Nontrivial α] {G : SimpleGraph α} (T : Subgraph G)
    [Fintype T.verts] [∀ v, Fintype (T.neighborSet v)]
    (hspan : T.IsSpanning) (htree : T.coe.IsTree) :
    (T.verts.toFinset.filter fun v => T.degree v = 1).card =
      2 + ∑ v : α, (T.degree v - 2) := by
  have : DecidableRel T.coe.Adj := Classical.decRel _
  have hverts : T.verts.toFinset = Finset.univ := by
    ext v
    simp [hspan v]
  rw [hverts]
  -- Convert sum of T.degree v to sum of T.coe.degree over T.verts
  have heq_card : Fintype.card T.verts = Fintype.card α := by
    refine Fintype.card_congr ?_
    exact
      { toFun := Subtype.val
        invFun := fun v => ⟨v, hspan v⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  have hsum_deg : ∑ v : α, T.degree v = 2 * (Fintype.card α - 1) := by
    have h1 : ∑ v : α, T.degree v = ∑ v : T.verts, T.coe.degree v := by
      refine Finset.sum_bij (fun v _ => (⟨v, hspan v⟩ : T.verts)) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun w _ => ⟨w.1, Finset.mem_univ _, Subtype.eta w w.2⟩)
        (fun v _ => subgraph_degree_eq_coe_degree T hspan v)
    have h2e : ∑ v : T.verts, T.coe.degree v = 2 * T.coe.edgeFinset.card := by
      convert T.coe.sum_degrees_eq_twice_card_edges
    rw [h1, h2e]
    have hce := htree.card_edgeFinset
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
    omega
  have hdeg_pos : ∀ v : α, 1 ≤ T.degree v := by
    intro v
    rw [subgraph_degree_eq_coe_degree T hspan v]
    have : Nontrivial T.verts := by
      rw [← Fintype.one_lt_card_iff_nontrivial, heq_card]
      exact Fintype.one_lt_card
    exact htree.connected.preconnected.degree_pos_of_nontrivial ⟨v, hspan v⟩
  have hpt : ∀ v : α, T.degree v + (if T.degree v = 1 then 1 else 0) = 2 + (T.degree v - 2) := by
    intro v
    have hv := hdeg_pos v
    split_ifs <;> omega
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun v _ => hpt v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, hsum_deg] at hsum
  simp only [Nat.cast_id] at hsum
  have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
  omega

/-- General `Ls G ≤ k` wrapper: if every spanning tree has at most `k` leaves, then `Ls G ≤ k`. -/
lemma Ls_le_of_forall {G : SimpleGraph α} [DecidableRel G.Adj] (k : ℕ)
    (h : ∀ (T : Subgraph G) [Fintype T.verts] [∀ v, Fintype (T.neighborSet v)],
      T.IsSpanning → T.coe.IsTree →
      (T.verts.toFinset.filter fun v => T.degree v = 1).card ≤ k) :
    Ls G ≤ (k : ℝ) := by
  unfold Ls
  open scoped Classical in
  apply Real.sSup_le
  · rintro _ ⟨T, ⟨hspan, htree⟩, rfl⟩
    dsimp only
    exact_mod_cast h T hspan htree
  · exact Nat.cast_nonneg k

/-- General `Ls G ≥ k` wrapper: an explicit spanning tree with `k` leaves witnesses `k ≤ Ls G`. -/
lemma le_Ls_of_spanningTree {G : SimpleGraph α} [DecidableRel G.Adj] (T : Subgraph G)
    [Fintype T.verts] [∀ v, Fintype (T.neighborSet v)]
    (hspan : T.IsSpanning) (htree : T.coe.IsTree) (k : ℕ)
    (hk : k ≤ (T.verts.toFinset.filter fun v => T.degree v = 1).card) :
    (k : ℝ) ≤ Ls G := by
  unfold Ls
  open scoped Classical in
  have hbdd : BddAbove (Set.image (fun T' : Subgraph G =>
      ((T'.verts.toFinset.filter fun v => T'.degree v = 1).card : ℝ))
      { T' : Subgraph G | T'.IsSpanning ∧ T'.coe.IsTree }) := by
    refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨T', _, rfl⟩
    dsimp only
    exact_mod_cast (Finset.card_le_univ (T'.verts.toFinset.filter fun v => T'.degree v = 1))
  dsimp only
  have hle := le_csSup hbdd ⟨T, ⟨hspan, htree⟩, rfl⟩
  dsimp only at hle
  have hk' : (k : ℝ) ≤ ((T.verts.toFinset.filter fun v => T.degree v = 1).card : ℝ) := by
    exact_mod_cast hk
  refine le_trans hk' ?_
  convert hle using 3
  ext v
  simp only [Finset.mem_filter, Set.mem_toFinset]
  refine and_congr_right fun _ => ?_
  simp only [Subgraph.degree]
  convert Iff.rfl

/-- **Two-disjoint-triangles leaf bound:** If `Δ(G) ≤ 3` and every vertex of degree `3` lies in
one of two vertex-disjoint triangles `{a₁, b₁, c₁}` and `{a₂, b₂, c₂}`, then `Ls G ≤ 4`. -/
theorem Ls_le_four_of_two_disjoint_triangles [Nontrivial α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (a₁ b₁ c₁ a₂ b₂ c₂ : α)
    (h1ab : G.Adj a₁ b₁) (h1bc : G.Adj b₁ c₁) (h1ca : G.Adj c₁ a₁)
    (h2ab : G.Adj a₂ b₂) (h2bc : G.Adj b₂ c₂) (h2ca : G.Adj c₂ a₂)
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset α) ({a₂, b₂, c₂} : Finset α))
    (hmax : ∀ v : α, G.degree v ≤ 3)
    (hdeg3 : ∀ v : α, G.degree v = 3 →
      v ∈ ({a₁, b₁, c₁} : Finset α) ∪ ({a₂, b₂, c₂} : Finset α)) :
    Ls G ≤ 4 := by
  apply Ls_le_of_forall 4
  intro T _ _ hspan htree
  rw [spanningTree_leaves_eq T hspan htree]
  let S₁ : Finset α := {a₁, b₁, c₁}
  let S₂ : Finset α := {a₂, b₂, c₂}
  have hzero : ∀ v ∈ (Finset.univ : Finset α), v ∉ S₁ ∪ S₂ → T.degree v - 2 = 0 := by
    intro v _ hv
    have hd : G.degree v ≤ 2 := by
      have h3 := hmax v
      by_contra hlt
      have heq : G.degree v = 3 := by omega
      exact hv (hdeg3 v heq)
    have hT := (subgraph_degree_le_degree T v).trans hd
    omega
  have hsum_eq : ∑ v : α, (T.degree v - 2) = ∑ v ∈ S₁ ∪ S₂, (T.degree v - 2) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) hzero
  rw [hsum_eq, Finset.sum_union hdisj]
  have hS1 : ∑ v ∈ S₁, (T.degree v - 2) ≤ 1 := by
    have hne1 : a₁ ∉ ({b₁, c₁} : Finset α) := by simp [h1ab.ne, h1ca.ne.symm]
    have hne2 : b₁ ∉ ({c₁} : Finset α) := by simp [h1bc.ne]
    simp only [S₁, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have h := triangle_excess_degree_le_one T hspan htree.isAcyclic h1ab h1bc h1ca
      (hmax a₁) (hmax b₁) (hmax c₁)
    omega
  have hS2 : ∑ v ∈ S₂, (T.degree v - 2) ≤ 1 := by
    have hne1 : a₂ ∉ ({b₂, c₂} : Finset α) := by simp [h2ab.ne, h2ca.ne.symm]
    have hne2 : b₂ ∉ ({c₂} : Finset α) := by simp [h2bc.ne]
    simp only [S₂, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have h := triangle_excess_degree_le_one T hspan htree.isAcyclic h2ab h2bc h2ca
      (hmax a₂) (hmax b₂) (hmax c₂)
    omega
  dsimp only [S₁, S₂] at hS1 hS2
  omega

/-- No induced bipartite subgraph can contain all three vertices of a triangle. -/
lemma not_triangle_subset_of_isBipartite {G : SimpleGraph α} {s : Finset α}
    (hbip : (G.induce (s : Set α)).IsBipartite)
    {a b c : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ¬ (a ∈ s ∧ b ∈ s ∧ c ∈ s) := by
  rintro ⟨ha, hb, hc⟩
  obtain ⟨col⟩ := hbip
  have h1 : col ⟨a, ha⟩ ≠ col ⟨b, hb⟩ := col.valid hab
  have h2 : col ⟨b, hb⟩ ≠ col ⟨c, hc⟩ := col.valid hbc
  have h3 : col ⟨c, hc⟩ ≠ col ⟨a, ha⟩ := col.valid hca
  have := (col ⟨a, ha⟩).isLt
  have := (col ⟨b, hb⟩).isLt
  have := (col ⟨c, hc⟩).isLt
  omega

/-- **Two-disjoint-triangles bipartite bound:** If `G` contains two vertex-disjoint triangles,
then every induced bipartite subgraph has order at most `|V(G)| - 2`, so `b G ≤ |V(G)| - 2`. -/
theorem b_le_card_sub_two_of_two_disjoint_triangles {G : SimpleGraph α}
    (a₁ b₁ c₁ a₂ b₂ c₂ : α)
    (h1ab : G.Adj a₁ b₁) (h1bc : G.Adj b₁ c₁) (h1ca : G.Adj c₁ a₁)
    (h2ab : G.Adj a₂ b₂) (h2bc : G.Adj b₂ c₂) (h2ca : G.Adj c₂ a₂)
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset α) ({a₂, b₂, c₂} : Finset α)) :
    b G ≤ ((Fintype.card α - 2 : ℕ) : ℝ) := by
  unfold b largestInducedBipartiteSubgraphSize
  norm_cast
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨Coloring.mk
      (fun v => (Finset.notMem_empty v.1 (Finset.mem_coe.mp v.2)).elim)
      (fun {u} _ => (Finset.notMem_empty u.1 (Finset.mem_coe.mp u.2)).elim)⟩
  · rintro n ⟨s, hbip, rfl⟩
    have hnot1 := not_triangle_subset_of_isBipartite hbip h1ab h1bc h1ca
    have hnot2 := not_triangle_subset_of_isBipartite hbip h2ab h2bc h2ca
    have hex1 : ∃ x ∈ ({a₁, b₁, c₁} : Finset α), x ∉ s := by
      by_contra h; push Not at h
      exact hnot1 ⟨h a₁ (by simp), h b₁ (by simp), h c₁ (by simp)⟩
    have hex2 : ∃ y ∈ ({a₂, b₂, c₂} : Finset α), y ∉ s := by
      by_contra h; push Not at h
      exact hnot2 ⟨h a₂ (by simp), h b₂ (by simp), h c₂ (by simp)⟩
    obtain ⟨x, hx1, hxs⟩ := hex1
    obtain ⟨y, hy2, hys⟩ := hex2
    have hxy : x ≠ y := fun heq => Finset.disjoint_left.mp hdisj hx1 (heq ▸ hy2)
    have hsub : s ⊆ (Finset.univ.erase x).erase y := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩⟩
      · rintro rfl; exact hys hv
      · rintro rfl; exact hxs hv
    have hcard := Finset.card_le_card hsub
    have hy_mem : y ∈ (Finset.univ : Finset α).erase x :=
      Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ] at hcard
    exact hcard

/-- Witnessing a lower bound on `b G` from an explicit 2-coloring of an induced subset `s`. -/
lemma le_b_of_coloring {G : SimpleGraph α} (s : Finset α) (col : α → Fin 2)
    (hvalid : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → col u ≠ col v) :
    (s.card : ℝ) ≤ b G := by
  unfold b largestInducedBipartiteSubgraphSize
  norm_cast
  apply le_csSup
  · refine ⟨Fintype.card α, ?_⟩
    rintro n ⟨t, _, rfl⟩
    exact Finset.card_le_univ t
  · refine ⟨s, ⟨Coloring.mk (fun v => col v.1) fun {u v} huv => hvalid u.1 u.2 v.1 v.2 huv⟩, rfl⟩

end TreeLeaves

end WOWII186
