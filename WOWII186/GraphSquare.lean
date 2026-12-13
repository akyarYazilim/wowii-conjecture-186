import WOWII186.Defs

/-!
# Metric and Neighborhood Properties of the Second Power Graph `G²`

We establish the exact distance identity for connected graphs:
`(graphSquare G).dist u v = (G.dist u v + 1) / 2`
and basic monotonicity/ceiling lemmas connecting `G`, `graphSquare G`, `ecc`, and `eccSet`.
-/

namespace WOWII186

open SimpleGraph

section GraphSquare

variable {α : Type*}

/-- Two vertices adjacent in `G` are adjacent in `G²`. -/
lemma adj_graphSquare_of_adj {G : SimpleGraph α} {u v : α} (h : G.Adj u v) :
    (graphSquare G).Adj u v :=
  ⟨h.ne, le_trans (edist_le h.toWalk) (by simp)⟩

/-- In a connected graph, adjacency in `G²` is equivalent to `u ≠ v ∧ G.dist u v ≤ 2`. -/
lemma graphSquare_adj_iff_dist {G : SimpleGraph α} (hconn : G.Connected) (u v : α) :
    (graphSquare G).Adj u v ↔ u ≠ v ∧ G.dist u v ≤ 2 := by
  change (u ≠ v ∧ G.edist u v ≤ 2) ↔ u ≠ v ∧ G.dist u v ≤ 2
  have hreach : G.Reachable u v := hconn u v
  rw [← hreach.coe_dist_eq_edist]
  exact and_congr_right fun _ => by exact_mod_cast Iff.rfl

/-- If `G` is connected, then `G²` is connected. -/
lemma graphSquare_connected {G : SimpleGraph α} (hconn : G.Connected) :
    (graphSquare G).Connected := by
  have : Nonempty α := hconn.nonempty
  refine Connected.mk fun u v => ?_
  obtain ⟨p⟩ := hconn u v
  exact ⟨p.map ⟨id, fun h => adj_graphSquare_of_adj h⟩⟩

/-- Any walk of length `k` in `G²` implies `G.edist u v ≤ 2 * k`. -/
lemma edist_le_two_mul_length_of_walk_graphSquare {G : SimpleGraph α} {u v : α}
    (p : (graphSquare G).Walk u v) : G.edist u v ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have h1 : G.edist a b ≤ 2 := hab.2
    calc G.edist a c ≤ G.edist a b + G.edist b c := G.edist_triangle
      _ ≤ 2 + 2 * p.length := add_le_add h1 ih
      _ = 2 * (p.length + 1) := by ring

/-- Any walk `p` of length `L` in `G` produces a walk in `G²` of length `≤ (L + 1) / 2`. -/
lemma graphSquare_edist_le_half_walk {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) : (graphSquare G).edist u v ≤ ((p.length + 1) / 2 : ℕ) := by
  -- Strong induction on walk length
  suffices ∀ n (u v : α) (p : G.Walk u v), p.length ≤ n →
      (graphSquare G).edist u v ≤ ((p.length + 1) / 2 : ℕ) from this p.length u v p le_rfl
  intro n
  induction n with
  | zero =>
    intro u v p hp
    have hlen : p.length = 0 := Nat.le_zero.mp hp
    cases p with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro u v p hp
    cases p with
    | nil => simp
    | @cons _ b _ hab q =>
      cases q with
      | nil =>
        have hsq := adj_graphSquare_of_adj hab
        simpa using (graphSquare G).edist_le hsq.toWalk
      | @cons _ d _ hbd r =>
        by_cases hud : u = d
        · subst hud
          have hr : (graphSquare G).edist u v ≤ ((r.length + 1) / 2 : ℕ) :=
            ih u v r (by simp at hp; omega)
          calc (graphSquare G).edist u v ≤ ((r.length + 1) / 2 : ℕ) := hr
            _ ≤ ((r.length + 1 + 1 + 1) / 2 : ℕ) := by
              exact_mod_cast Nat.div_le_div_right (by omega)
        · have hsq : (graphSquare G).Adj u d :=
            ⟨hud, by simpa using G.edist_le (Walk.cons hab (Walk.cons hbd Walk.nil))⟩
          have hr : (graphSquare G).edist d v ≤ ((r.length + 1) / 2 : ℕ) :=
            ih d v r (by simp at hp; omega)
          calc (graphSquare G).edist u v
              ≤ (graphSquare G).edist u d + (graphSquare G).edist d v :=
                (graphSquare G).edist_triangle
            _ ≤ 1 + ((r.length + 1) / 2 : ℕ) :=
                add_le_add (by simpa using (graphSquare G).edist_le hsq.toWalk) hr
            _ = (((r.length + 1 + 1 + 1) / 2 : ℕ) : ℕ∞) := by
                norm_cast
                omega

/-- Exact distance formula in the second power graph `G²` for any connected graph `G`:
`dist_{G²}(u, v) = (dist_G(u, v) + 1) / 2`. -/
theorem graphSquare_dist_eq {G : SimpleGraph α} (hconn : G.Connected) (u v : α) :
    (graphSquare G).dist u v = (G.dist u v + 1) / 2 := by
  have hsqconn : (graphSquare G).Connected := graphSquare_connected hconn
  have h1 : (graphSquare G).dist u v ≤ (G.dist u v + 1) / 2 := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist u v
    have hplen : p.length = G.dist u v := by
      have hcoe := (hconn u v).coe_dist_eq_edist
      exact Nat.cast_injective (hp.trans hcoe.symm)
    have hed := graphSquare_edist_le_half_walk p
    rw [hplen, ← (hsqconn u v).coe_dist_eq_edist] at hed
    exact_mod_cast hed
  have h2 : G.dist u v ≤ 2 * (graphSquare G).dist u v := by
    obtain ⟨q, hq⟩ := hsqconn.exists_walk_length_eq_edist u v
    have hqlen : q.length = (graphSquare G).dist u v := by
      have hcoe := (hsqconn u v).coe_dist_eq_edist
      exact Nat.cast_injective (hq.trans hcoe.symm)
    have hed := edist_le_two_mul_length_of_walk_graphSquare q
    rw [hqlen, ← (hconn u v).coe_dist_eq_edist] at hed
    exact_mod_cast hed
  omega

/-- Exact `edist` formula in `G²` for a connected graph `G`. -/
theorem graphSquare_edist_eq {G : SimpleGraph α} (hconn : G.Connected) (u v : α) :
    (graphSquare G).edist u v = (((G.dist u v + 1) / 2 : ℕ) : ℕ∞) := by
  rw [← ((graphSquare_connected hconn) u v).coe_dist_eq_edist, graphSquare_dist_eq hconn]

/-- `ecc` and `eccSet` agree whenever `S` is a proper subset of the vertex set. -/
lemma ecc_eq_eccSet_of_ssubset [Fintype α] [DecidableEq α] {H : SimpleGraph α} {S : Set α}
    (hprop : ∃ v : α, v ∉ S) : ecc H S = eccSet H S := by
  classical
  unfold ecc eccSet
  have hcomp : (Finset.univ.filter fun v : α => v ∉ S).Nonempty := by
    obtain ⟨v, hv⟩ := hprop
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have huniv : (Finset.univ.image fun v : α => distToSet H v S).Nonempty := by
    obtain ⟨v, _⟩ := hprop
    exact ⟨distToSet H v S, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  simp only [hcomp, huniv, ↓reduceDIte]
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    refine Finset.le_max' _ _ ?_
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  · apply Finset.max'_le
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    by_cases hv : v ∈ S
    · have hzero : distToSet H v S = 0 := by
        unfold distToSet
        have hS : S.toFinset.Nonempty := ⟨v, Set.mem_toFinset.mpr hv⟩
        simp only [hS, ↓reduceDIte]
        apply Nat.eq_zero_of_le_zero
        calc (S.toFinset.image fun s => H.dist v s).min' (Finset.Nonempty.image hS _)
            ≤ H.dist v v := by
              refine Finset.min'_le _ _ ?_
              exact Finset.mem_image.mpr ⟨v, Set.mem_toFinset.mpr hv, rfl⟩
          _ = 0 := SimpleGraph.dist_self
      rw [hzero]
      exact Nat.zero_le _
    · refine Finset.le_max' _ _ ?_
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩

end GraphSquare

end WOWII186
