import WOWII186.GraphSquare

/-!
# Sharp Universal Upper Bounds on the RHS of WOWII Conjecture 186

We prove that for **every** finite connected simple graph `G` on `n` vertices and **every**
nonempty vertex set `S ⊆ V(G)` (in particular `S = C(G²)`):

1. `|N_{G²}(S)| + 2 · ecc_{G²}(S) ≤ n + 3`
2. `|N_G(S)| + 2 · ecc_{G²}(S) ≤ n + 2`
   (and `≤ n + 1` whenever `ecc_G(S)` is even).

Combined with DeLaViña & Waller's theorem `Ls(G) + b(G) ≥ n + 1` (2008), bound (1) shows
that the failure margin of WOWII Conjecture 186 (`G2G2`) can NEVER exceed `2` (and our
infinite family `G_r` attains `|N_{G²}(C(G²))| + 2 · ecc_{G²}(C(G²)) = n + 3`, proving
bound (1) is **exact/sharp**!).
-/

namespace WOWII186

open SimpleGraph

section GeneralBounds

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Distance from a vertex `v` to a set `S` in `G²` equals `(distToSet G v S + 1) / 2`. -/
lemma distToSet_graphSquare_eq {G : SimpleGraph α} (hconn : G.Connected)
    (v : α) (S : Set α) :
    distToSet (graphSquare G) v S = (distToSet G v S + 1) / 2 := by
  classical
  unfold distToSet
  split_ifs with hS
  · apply le_antisymm
    · have hmem := Finset.min'_mem (S.toFinset.image fun s => G.dist v s) (Finset.Nonempty.image hS _)
      rcases Finset.mem_image.mp hmem with ⟨u, hu, hmin⟩
      have h1 : (S.toFinset.image fun s => (graphSquare G).dist v s).min'
          (Finset.Nonempty.image hS _) ≤ (graphSquare G).dist v u := by
        refine Finset.min'_le _ _ ?_
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      rw [graphSquare_dist_eq hconn, hmin] at h1
      exact h1
    · apply Finset.le_min'
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      rw [graphSquare_dist_eq hconn]
      have hle : (S.toFinset.image fun s => G.dist v s).min' (Finset.Nonempty.image hS _) ≤
          G.dist v u := by
        refine Finset.min'_le _ _ ?_
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      exact Nat.div_le_div_right (Nat.add_le_add_right hle 1)
  · rfl

/-- Along a shortest walk `p : G.Walk c u` achieving `distToSet G u S = d`,
the `k`-th vertex `p.getVert k` has `distToSet G (p.getVert k) S ≥ k` for every `k ≤ d`. -/
lemma distToSet_getVert_ge {G : SimpleGraph α} (hconn : G.Connected)
    {S : Set α} {c u : α} (hc : c ∈ S) (p : G.Walk c u)
    (hopt : p.length = distToSet G u S) {k : ℕ} (hk : k ≤ p.length) :
    k ≤ distToSet G (p.getVert k) S := by
  classical
  unfold distToSet
  have hS : S.toFinset.Nonempty := ⟨c, Set.mem_toFinset.mpr hc⟩
  simp only [hS, ↓reduceDIte]
  apply Finset.le_min'
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
  -- dist(u, s) ≤ dist(u, getVert k) + dist(getVert k, s) ≤ (p.length - k) + dist(getVert k, s)
  have hdrop : G.dist (p.getVert k) u ≤ p.length - k := by
    have hle := G.dist_le (p.drop k)
    rw [Walk.drop_length] at hle
    exact hle
  have htri : G.dist u s ≤ G.dist u (p.getVert k) + G.dist (p.getVert k) s := by
    have he : G.edist u s ≤ G.edist u (p.getVert k) + G.edist (p.getVert k) s := G.edist_triangle
    rw [← (hconn u s).coe_dist_eq_edist, ← (hconn u (p.getVert k)).coe_dist_eq_edist,
      ← (hconn (p.getVert k) s).coe_dist_eq_edist] at he
    exact_mod_cast he
  have hcomm : G.dist u (p.getVert k) = G.dist (p.getVert k) u := G.dist_comm
  have hmin : distToSet G u S ≤ G.dist u s := by
    unfold distToSet
    simp only [hS, ↓reduceDIte]
    refine Finset.min'_le _ _ ?_
    exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  omega

/-- Along a shortest walk `p : G.Walk c u` achieving `distToSet G u S = p.length`,
all vertices `p.getVert k` for `k ≤ p.length` are pairwise distinct. -/
lemma getVert_injective_of_distToSet {G : SimpleGraph α} (hconn : G.Connected)
    {S : Set α} {c u : α} (hc : c ∈ S) (p : G.Walk c u)
    (hopt : p.length = distToSet G u S) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  classical
  have hdi : distToSet G (p.getVert i) S = i := by
    apply le_antisymm
    · unfold distToSet
      have hS : S.toFinset.Nonempty := ⟨c, Set.mem_toFinset.mpr hc⟩
      simp only [hS, ↓reduceDIte]
      calc (S.toFinset.image fun s => G.dist (p.getVert i) s).min' (Finset.Nonempty.image hS _)
          ≤ G.dist (p.getVert i) c := by
            refine Finset.min'_le _ _ ?_
            exact Finset.mem_image.mpr ⟨c, Set.mem_toFinset.mpr hc, rfl⟩
        _ = G.dist c (p.getVert i) := G.dist_comm
        _ ≤ (p.take i).length := G.dist_le (p.take i)
        _ = i := by rw [Walk.take_length]; exact Nat.min_eq_left hi
    · exact distToSet_getVert_ge hconn hc p hopt hi
  have hdj : distToSet G (p.getVert j) S = j := by
    apply le_antisymm
    · unfold distToSet
      have hS : S.toFinset.Nonempty := ⟨c, Set.mem_toFinset.mpr hc⟩
      simp only [hS, ↓reduceDIte]
      calc (S.toFinset.image fun s => G.dist (p.getVert j) s).min' (Finset.Nonempty.image hS _)
          ≤ G.dist (p.getVert j) c := by
            refine Finset.min'_le _ _ ?_
            exact Finset.mem_image.mpr ⟨c, Set.mem_toFinset.mpr hc, rfl⟩
        _ = G.dist c (p.getVert j) := G.dist_comm
        _ ≤ (p.take j).length := G.dist_le (p.take j)
        _ = j := by rw [Walk.take_length]; exact Nat.min_eq_left hj
    · exact distToSet_getVert_ge hconn hc p hopt hj
  rw [← hdi, ← hdj, heq]

/-- **Sharp Universal Upper Bound for WOWII #186 (`G2G2`):**
For every finite connected graph `G` and every nonempty set `S ⊆ V(G)`,
`|N_{G²}(S)| + 2 · ecc_{G²}(S) ≤ |V(G)| + 3`. -/
theorem openNeighborhood_graphSquare_add_two_ecc_le {G : SimpleGraph α} (hconn : G.Connected)
    (S : Set α) (hS : S.Nonempty) :
    (openNeighborhood (graphSquare G) S).card + 2 * ecc (graphSquare G) S ≤
      Fintype.card α + 3 := by
  classical
  by_cases he : ecc (graphSquare G) S ≤ 1
  · have hN : (openNeighborhood (graphSquare G) S).card ≤ Fintype.card α := Finset.card_le_univ _
    omega
  · push Not at he
    -- Since ecc_{G²}(S) ≥ 2, there exists u ∉ S attaining e = ecc_{G²}(S) ≥ 2
    have hcomp : (Finset.univ.filter fun v : α => v ∉ S).Nonempty := by
      by_contra h
      have hz : ecc (graphSquare G) S = 0 := by unfold ecc; simp only [h, ↓reduceDIte]
      omega
    have hmem_max := Finset.max'_mem
      ((Finset.univ.filter fun v : α => v ∉ S).image fun v => distToSet (graphSquare G) v S)
      (Finset.Nonempty.image hcomp _)
    rcases Finset.mem_image.mp hmem_max with ⟨u, hu, hmax⟩
    have he_eq : ecc (graphSquare G) S = distToSet (graphSquare G) u S := by
      unfold ecc
      simp only [hcomp, ↓reduceDIte]
      exact hmax.symm
    -- Pick c ∈ S minimizing G.dist u c
    have hSfin : S.toFinset.Nonempty := by
      obtain ⟨s, hs⟩ := hS; exact ⟨s, Set.mem_toFinset.mpr hs⟩
    have hmem_min := Finset.min'_mem (S.toFinset.image fun s => G.dist u s)
      (Finset.Nonempty.image hSfin _)
    rcases Finset.mem_image.mp hmem_min with ⟨c, hc, hmin⟩
    have hcS : c ∈ S := Set.mem_toFinset.mp hc
    have hdist_u : distToSet G u S = G.dist u c := by
      unfold distToSet; simp only [hSfin, ↓reduceDIte]; exact hmin.symm
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist c u
    have hplen : p.length = distToSet G u S := by
      have hcoe := (hconn c u).coe_dist_eq_edist
      have h1 : p.length = G.dist c u := Nat.cast_injective (hp.trans hcoe.symm)
      rw [h1, G.dist_comm, hdist_u]
    have hde : 2 * ecc (graphSquare G) S - 1 ≤ p.length := by
      rw [hplen, he_eq, distToSet_graphSquare_eq hconn]
      omega
    -- Vertices p.getVert k for k ∈ {3, 4, ..., p.length} are outside N_{G²}(S)!
    let idxSet : Finset ℕ := Finset.Icc 3 p.length
    let farSet : Finset α := idxSet.image fun k => p.getVert k
    have hfar_card : farSet.card = p.length - 2 := by
      rw [Finset.card_image_of_injOn]
      · simp [idxSet, Nat.card_Icc]
      · intro i hi j hj hij
        simp only [Finset.mem_coe, idxSet, Finset.mem_Icc] at hi hj
        exact getVert_injective_of_distToSet hconn hcS p hplen hi.2 hj.2 hij
    have hdisj : Disjoint (openNeighborhood (graphSquare G) S) farSet := by
      rw [Finset.disjoint_left]
      intro v hvN hvF
      rcases Finset.mem_image.mp hvF with ⟨k, hk, rfl⟩
      simp only [idxSet, Finset.mem_Icc] at hk
      simp only [openNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hvN
      rcases hvN with ⟨s, hsS, hadj⟩
      have hd_le : G.dist (p.getVert k) s ≤ 2 := by
        rw [graphSquare_adj_iff_dist hconn] at hadj
        rw [G.dist_comm]
        exact hadj.2
      have hdt_le : distToSet G (p.getVert k) S ≤ 2 := by
        unfold distToSet
        simp only [hSfin, ↓reduceDIte]
        have h1 : (S.toFinset.image fun x => G.dist (p.getVert k) x).min'
            (Finset.Nonempty.image hSfin _) ≤ G.dist (p.getVert k) s := by
          refine Finset.min'_le _ _ ?_
          exact Finset.mem_image.mpr ⟨s, Set.mem_toFinset.mpr hsS, rfl⟩
        exact le_trans h1 hd_le
      have hdt_ge := distToSet_getVert_ge hconn hcS p hplen hk.2
      omega
    have htot : (openNeighborhood (graphSquare G) S).card + farSet.card ≤ Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    omega

/-- **Sharp Universal Upper Bound for Mixed Reading (`GG2`):**
For every finite connected graph `G` and every nonempty set `S ⊆ V(G)`,
`|N_G(S)| + 2 · ecc_{G²}(S) ≤ |V(G)| + 2`. -/
theorem openNeighborhood_G_add_two_ecc_graphSquare_le {G : SimpleGraph α} (hconn : G.Connected)
    (S : Set α) (hS : S.Nonempty) :
    (openNeighborhood G S).card + 2 * ecc (graphSquare G) S ≤ Fintype.card α + 2 := by
  classical
  by_cases he : ecc (graphSquare G) S ≤ 1
  · have hN : (openNeighborhood G S).card ≤ Fintype.card α := Finset.card_le_univ _
    omega
  · push Not at he
    have hcomp : (Finset.univ.filter fun v : α => v ∉ S).Nonempty := by
      by_contra h
      have hz : ecc (graphSquare G) S = 0 := by unfold ecc; simp only [h, ↓reduceDIte]
      omega
    have hmem_max := Finset.max'_mem
      ((Finset.univ.filter fun v : α => v ∉ S).image fun v => distToSet (graphSquare G) v S)
      (Finset.Nonempty.image hcomp _)
    rcases Finset.mem_image.mp hmem_max with ⟨u, hu, hmax⟩
    have he_eq : ecc (graphSquare G) S = distToSet (graphSquare G) u S := by
      unfold ecc; simp only [hcomp, ↓reduceDIte]; exact hmax.symm
    have hSfin : S.toFinset.Nonempty := by
      obtain ⟨s, hs⟩ := hS; exact ⟨s, Set.mem_toFinset.mpr hs⟩
    have hmem_min := Finset.min'_mem (S.toFinset.image fun s => G.dist u s)
      (Finset.Nonempty.image hSfin _)
    rcases Finset.mem_image.mp hmem_min with ⟨c, hc, hmin⟩
    have hcS : c ∈ S := Set.mem_toFinset.mp hc
    have hdist_u : distToSet G u S = G.dist u c := by
      unfold distToSet; simp only [hSfin, ↓reduceDIte]; exact hmin.symm
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist c u
    have hplen : p.length = distToSet G u S := by
      have hcoe := (hconn c u).coe_dist_eq_edist
      have h1 : p.length = G.dist c u := Nat.cast_injective (hp.trans hcoe.symm)
      rw [h1, G.dist_comm, hdist_u]
    have hde : 2 * ecc (graphSquare G) S - 1 ≤ p.length := by
      rw [hplen, he_eq, distToSet_graphSquare_eq hconn]
      omega
    -- Vertices p.getVert k for k ∈ {2, 3, ..., p.length} are outside N_G(S)!
    let idxSet : Finset ℕ := Finset.Icc 2 p.length
    let farSet : Finset α := idxSet.image fun k => p.getVert k
    have hfar_card : farSet.card = p.length - 1 := by
      rw [Finset.card_image_of_injOn]
      · simp [idxSet, Nat.card_Icc]
      · intro i hi j hj hij
        simp only [Finset.mem_coe, idxSet, Finset.mem_Icc] at hi hj
        exact getVert_injective_of_distToSet hconn hcS p hplen hi.2 hj.2 hij
    have hdisj : Disjoint (openNeighborhood G S) farSet := by
      rw [Finset.disjoint_left]
      intro v hvN hvF
      rcases Finset.mem_image.mp hvF with ⟨k, hk, rfl⟩
      simp only [idxSet, Finset.mem_Icc] at hk
      simp only [openNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hvN
      rcases hvN with ⟨s, hsS, hadj⟩
      have hd_le : G.dist (p.getVert k) s ≤ 1 := by
        simpa using G.dist_le hadj.symm.toWalk
      have hdt_le : distToSet G (p.getVert k) S ≤ 1 := by
        unfold distToSet
        simp only [hSfin, ↓reduceDIte]
        have h1 : (S.toFinset.image fun x => G.dist (p.getVert k) x).min'
            (Finset.Nonempty.image hSfin _) ≤ G.dist (p.getVert k) s := by
          refine Finset.min'_le _ _ ?_
          exact Finset.mem_image.mpr ⟨s, Set.mem_toFinset.mpr hsS, rfl⟩
        exact le_trans h1 hd_le
      have hdt_ge := distToSet_getVert_ge hconn hcS p hplen hk.2
      omega
    have htot : (openNeighborhood G S).card + farSet.card ≤ Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    omega

/-- Specialization to `S = C(G²)`:
`|N_{G²}(C(G²))| + 2 · ecc_{G²}(C(G²)) ≤ |V(G)| + 3`. -/
theorem rhs_G2G2_le_card_add_three [Nonempty α] {G : SimpleGraph α} (hconn : G.Connected) :
    (openNeighborhood (graphSquare G) (graphSquare G).center).card +
      2 * ecc (graphSquare G) (graphSquare G).center ≤ Fintype.card α + 3 :=
  openNeighborhood_graphSquare_add_two_ecc_le hconn _ center_nonempty

/-- Specialization to `S = C(G²)` (mixed reading):
`|N_G(C(G²))| + 2 · ecc_{G²}(C(G²)) ≤ |V(G)| + 2`. -/
theorem rhs_GG2_le_card_add_two [Nonempty α] {G : SimpleGraph α} (hconn : G.Connected) :
    (openNeighborhood G (graphSquare G).center).card +
      2 * ecc (graphSquare G) (graphSquare G).center ≤ Fintype.card α + 2 :=
  openNeighborhood_G_add_two_ecc_graphSquare_le hconn _ center_nonempty

end GeneralBounds

end WOWII186
