import WOWII186.Defs
import WOWII186.GraphSquare
import WOWII186.TreeLeaves
import WOWII186.GeneralBounds
import WOWII186.Counterexample13
import WOWII186.Counterexample8_GG
import WOWII186.InfiniteFamily

/-!
# Formal Refutation of Written on the Wall II — Conjecture 186

Root module importing the complete Lean 4.36.0 formalization of:
- `WOWII186.Defs`: Official definitions matching E. DeLaViña's *Written on the Wall II*
  (IDs 1, 15, 46, 52, 75) and `google-deepmind/formal-conjectures`.
- `WOWII186.GraphSquare`: Exact metric identity `dist_{G²}(u, v) = (dist_G(u, v) + 1) / 2`.
- `WOWII186.TreeLeaves`: General leaf-counting handshaking identity and two-disjoint-triangles
  bounds `Ls G ≤ 4` and `b G ≤ |V(G)| - 2`.
- `WOWII186.GeneralBounds`: Sharp universal upper bounds
  `|N_{G²}(C(G²))| + 2 · ecc_{G²}(C(G²)) ≤ n + 3` and
  `|N_G(C(G²))| + 2 · ecc_{G²}(C(G²)) ≤ n + 2`.
- `WOWII186.Counterexample13`: Explicit 13-vertex, 15-edge planar subcubic counterexample `G13`
  refuting WOWII Conjecture #186 (open/closed neighborhood, `ecc`/`eccSet`, and `G2G` readings).
- `WOWII186.InfiniteFamily`: Infinite planar subcubic counterexample family `G_family r` (`r ≥ 2`)
  on `4r + 5` vertices with `Ls(G_r) + b(G_r) ≤ 4r + 7 < 4r + 8 = |N_{G_r²}(C(G_r²))| + 2 · ecc_{G_r²}(C(G_r²))`.
-/
