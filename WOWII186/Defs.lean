import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions for Written on the Wall II — Conjecture 186

These definitions match the exact `google-deepmind/formal-conjectures` library
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.{SpanningTree,Induced,VertexDistance}`)
and E. DeLaViña's official *Written on the Wall II* definitions (IDs 1, 15, 46, 52, 75;
Conjecture 186, announced August 8, 2005).
-/

namespace WOWII186

open SimpleGraph

section Defs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`
(matching `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree.Ls`). -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- `largestInducedBipartiteSubgraphSize G` is the maximum order of an induced bipartite
subgraph of `G` (matching `FormalConjecturesForMathlib/.../Induced.lean`). -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n }

/-- `b G` is `largestInducedBipartiteSubgraphSize G` cast to `ℝ`. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- The second power graph `G²` (`graphSquare G`): two distinct vertices are adjacent
iff their extended distance in `G` is at most 2
(matching `FormalConjecturesForMathlib/.../VertexDistance.lean`). -/
def graphSquare (G : SimpleGraph α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ G.edist u v ≤ 2
  symm.symm _ _ := fun ⟨hne, hd⟩ => ⟨hne.symm, by rwa [edist_comm]⟩
  loopless.irrefl _ := by simp

/-- The open neighborhood of a set `S` in a graph `H`: vertices adjacent in `H` to at least
one vertex of `S` (matching WOWII Definition 46 and `FormalConjectures`). -/
noncomputable def openNeighborhood (H : SimpleGraph α) (S : Set α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter fun v => ∃ u ∈ S, H.Adj u v

/-- The closed neighborhood `S ∪ N_H(S)` of a set `S` in `H`. -/
noncomputable def closedNeighborhood (H : SimpleGraph α) (S : Set α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter fun v => v ∈ S ∨ ∃ u ∈ S, H.Adj u v

/-- Distance from a vertex `v` to a nonempty vertex set `S` in `H`
(matching `FormalConjecturesForMathlib/.../VertexDistance.lean`). -/
noncomputable def distToSet (H : SimpleGraph α) (v : α) (S : Set α) : ℕ :=
  open scoped Classical in
  if h : S.toFinset.Nonempty then
    (S.toFinset.image (fun s => H.dist v s)).min' (Finset.Nonempty.image h _)
  else 0

/-- Eccentricity of a vertex set `S` in `H`: the maximum of `distToSet H v S` over
`v ∈ V \ S` (matching WOWII Definition 52 and `VertexDistance.ecc`). -/
noncomputable def ecc (H : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let s_comp := Finset.univ.filter (fun v => v ∉ S)
  if h : s_comp.Nonempty then
    (s_comp.image (fun v => distToSet H v S)).max' (Finset.Nonempty.image h _)
  else 0

/-- Alternative set eccentricity `eccSet` taking maximum over all `v ∈ V`
(equals `ecc H S` whenever `S` is a proper subset of `V`). -/
noncomputable def eccSet (H : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let dists := Finset.univ.image (fun v => distToSet H v S)
  if h : dists.Nonempty then dists.max' h else 0

end Defs

end WOWII186
