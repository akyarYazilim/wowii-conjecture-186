# wowii-conjecture-186
Lean-formalized counterexamples to Written on the Wall II Conjecture 186
# A Lean-formalized refutation of WOWII Conjecture 186

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25149570.svg)](https://doi.org/10.5281/zenodo.25149570)

A 13-vertex, 15-edge planar subcubic graph refutes [Written on the Wall II Conjecture 186](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=108), announced on 8 August 2005. Both the neighborhood and set eccentricity are evaluated in the graph square.

## Counterexample

Graph6 encoding: `LhCGGE@o??_K?@`.

Start with the cycle 0–1–2–3–4–5–6–7–8–0 and add (0,9), (1,9), (9,10), (7,11), (8,11), and (11,12).

- Each of the two triangles forces a spanning tree to omit an edge, leaving at most one degree-three vertex per triangle. The leaf count in a subcubic tree is two plus its number of degree-three vertices. Deleting (4,5), (0,1), and (7,8) gives a spanning tree with leaves {4,5,10,12}, so the maximum is 4.
- The two triangles force at least two vertex deletions for bipartiteness. Deleting 1 and 8 leaves a bipartition with parts {0,2,4,6,10,11} and {3,5,7,9,12}. Thus the largest induced bipartite subgraph has order 11.
- Distances in the square are obtained by halving graph distances and rounding up. The square has radius 2 and center {0,1,7,8}. Its center's open neighborhood is every vertex except 4. Vertex 4 is at distance 3 from the center in the original graph and distance 2 in its square, giving set eccentricity 2.

The conjecture fails because **4 + 11 = 15 < 16 = 12 + 2 × 2**.

## Infinite family

For each integer r ≥ 2, attach the same ears at (0,1) and (4r−1,4r) of the cycle on vertices 0 through 4r. The resulting planar subcubic graph has 4r+5 vertices and 4r+7 edges. The two sides of the conjecture are 4r+7 and 4r+8.

The formal development uses Lean 4.36.0 and Mathlib v4.36.0. This research used AI assistance.

## Verify the Lean sources

With Elan installed, run:

```sh
git clone https://github.com/akyarYazilim/wowii-conjecture-186.git
cd wowii-conjecture-186
lake exe cache get
lake build
```

[`WOWII186.lean`](WOWII186.lean) imports the complete formal development. See [the 13-vertex witness](WOWII186/Counterexample13.lean), [the infinite family](WOWII186/InfiniteFamily.lean), and [the universal bounds](WOWII186/GeneralBounds.lean).

## Citation

Akyar, Y. (2026). *A Lean-Formalized Refutation of Written on the Wall II Conjecture 186* (Version 1.0.0) [Computer software]. Zenodo. [10.5281/zenodo.25149570](https://doi.org/10.5281/zenodo.25149570).
