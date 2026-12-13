import WOWII186.Counterexample13

/-!
# Infinite Family of Counterexamples to Written on the Wall II — Conjecture 186

For every integer `r ≥ 2`, let `G_family r` be the simple connected planar subcubic graph
on `n = 4r + 5` vertices and `m = 4r + 7` edges obtained from the odd cycle `C_{4r+1}`
(vertices `0, 1, ..., 4r`) by attaching two symmetric "paw-ears":
- Ear 1 on edge `(0, 1)`: vertex `4r + 1` adjacent to `0`, `1`, and pendant leaf `4r + 2`;
- Ear 2 on edge `(4r - 1, 4r)`: vertex `4r + 3` adjacent to `4r - 1`, `4r`, and pendant leaf `4r + 4`.

(When `r = 2`, `G_family 2` is isomorphic to our 13-vertex, 15-edge counterexample `G13`.)

We prove that for **every** `r ≥ 2`:
1. `G_family r` is connected on `4r + 5 ≥ 13` vertices.
2. `Ls (G_family r) ≤ 4` (by handshaking + two disjoint triangles).
3. `b (G_family r) ≤ 4r + 3` (by two disjoint triangles).
4. `Ls (G_family r) + b (G_family r) ≤ 4r + 7`.
5. `(graphSquare (G_family r)).center = {i | i ≤ 2r - 3 ∨ (2r + 3 ≤ i ∧ i ≤ 4r)}`.
6. The open `G²`-neighborhood of `C(G²)` equals `univ.erase ⟨2r, _⟩` (card `4r + 4`).
7. `ecc (graphSquare (G_family r)) C(G²) = 2` (attained at the antipodal cycle vertex `2r`).
8. Hence `|N_{G²}(C(G²))| + 2 · ecc_{G²}(C(G²)) = 4r + 8 > 4r + 7 ≥ Ls + b`,
   giving an **infinite family of planar subcubic counterexamples** to WOWII Conjecture 186!
-/

namespace WOWII186

open SimpleGraph

section InfiniteFamily

/-- Cycle distance on `C_m` (for `i, j < m`), written branch-free for fast `omega` reasoning. -/
def cycDist (m i j : ℕ) : ℕ :=
  min ((i - j) + (j - i)) (m - ((i - j) + (j - i)))

lemma cycDist_self (m i : ℕ) : cycDist m i i = 0 := by
  simp [cycDist]

lemma cycDist_comm (m i j : ℕ) : cycDist m i j = cycDist m j i := by
  unfold cycDist
  omega

lemma cycDist_eq_zero_iff {m i j : ℕ} (hi : i < m) (hj : j < m) :
    cycDist m i j = 0 ↔ i = j := by
  unfold cycDist
  omega

lemma cycDist_adj_lip {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m)
    (hadj : (a + 1 = b) ∨ (b + 1 = a) ∨ (a = 0 ∧ b + 1 = m) ∨ (b = 0 ∧ a + 1 = m)) :
    cycDist m a c ≤ cycDist m b c + 1 := by
  unfold cycDist
  rcases hadj with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Adjacency predicate on `Fin (4 * r + 5)` for the infinite family `G_family r`. -/
def famAdj (r : ℕ) (u v : Fin (4 * r + 5)) : Bool :=
  let m := 4 * r + 1
  let a := min u.val v.val
  let b := max u.val v.val
  (a < b) && (
    -- Cycle C_m edges
    (b < m && (a + 1 == b || (a == 0 && b + 1 == m))) ||
    -- Ear 1: a1 = m adj to 0, 1, and l1 = m + 1
    (b == m && (a == 0 || a == 1)) ||
    (a == m && b == m + 1) ||
    -- Ear 2: a2 = m + 2 adj to m - 2, m - 1, and l2 = m + 3
    (b == m + 2 && (a == m - 2 || a == m - 1)) ||
    (a == m + 2 && b == m + 3)
  )

/-- The infinite family of planar subcubic graphs `G_family r` on `4r + 5` vertices (`r ≥ 2`). -/
def G_family (r : ℕ) : SimpleGraph (Fin (4 * r + 5)) where
  Adj u v := famAdj r u v = true
  symm.symm u v h := by
    simp only [famAdj, min_comm, max_comm] at h ⊢
    exact h
  loopless.irrefl u h := by
    dsimp only [famAdj] at h
    simp only [min_self, max_self, lt_self_iff_false, decide_false, Bool.false_and,
      Bool.false_eq_true] at h

instance (r : ℕ) : DecidableRel (G_family r).Adj :=
  fun u v => inferInstanceAs (Decidable (famAdj r u v = true))

/-- Closed-form pairwise distance table between the 4 ear vertices `{a1, l1, a2, l2}`
indexed as `0 = 4r+1`, `1 = 4r+2`, `2 = 4r+3`, `3 = 4r+4`. -/
def earDist : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 4
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5
  | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 4 | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 0

/-- Closed-form pairwise distance function on `G_family r` (exact for all `r ≥ 2`). -/
def famDist (r : ℕ) (u v : Fin (4 * r + 5)) : ℕ :=
  let m := 4 * r + 1
  let i := u.val
  let j := v.val
  if i == j then 0
  else if i < m then
    if j < m then cycDist m i j
    else if j == m then min (cycDist m i 0) (cycDist m i 1) + 1
    else if j == m + 1 then min (cycDist m i 0) (cycDist m i 1) + 2
    else if j == m + 2 then min (cycDist m i (4 * r - 1)) (cycDist m i (4 * r)) + 1
    else min (cycDist m i (4 * r - 1)) (cycDist m i (4 * r)) + 2
  else if j < m then
    if i == m then min (cycDist m j 0) (cycDist m j 1) + 1
    else if i == m + 1 then min (cycDist m j 0) (cycDist m j 1) + 2
    else if i == m + 2 then min (cycDist m j (4 * r - 1)) (cycDist m j (4 * r)) + 1
    else min (cycDist m j (4 * r - 1)) (cycDist m j (4 * r)) + 2
  else
    earDist ⟨i - m, by omega⟩ ⟨j - m, by omega⟩

lemma famDist_self (r : ℕ) (u : Fin (4 * r + 5)) : famDist r u u = 0 := by
  simp [famDist]

lemma earDist_comm (a b : Fin 4) : earDist a b = earDist b a := by
  revert a b; decide

lemma famDist_comm (r : ℕ) (u v : Fin (4 * r + 5)) : famDist r u v = famDist r v u := by
  unfold famDist
  by_cases huv : u.val = v.val
  · simp [huv]
  · have hvu : v.val ≠ u.val := fun h => huv h.symm
    simp only [beq_iff_eq, huv, hvu, ↓reduceIte]
    by_cases hu : u.val < 4 * r + 1 <;> by_cases hv : v.val < 4 * r + 1
    · simp only [hu, hv, ↓reduceIte]; exact cycDist_comm _ _ _
    · simp only [hu, hv, ↓reduceIte]
    · simp only [hu, hv, ↓reduceIte]
    · simp only [hu, hv, ↓reduceIte]; exact earDist_comm _ _

/-! ### Fast Region-Evaluation Lemmas for `famDist` -/

lemma famDist_cyc_cyc {r : ℕ} {u v : Fin (4 * r + 5)}
    (hu : u.val < 4 * r + 1) (hv : v.val < 4 * r + 1) :
    famDist r u v = cycDist (4 * r + 1) u.val v.val := by
  unfold famDist
  by_cases h : u.val = v.val
  · simp [h, cycDist_self]
  · simp [h, hu, hv]

lemma famDist_cyc_a1 {r : ℕ} {u v : Fin (4 * r + 5)}
    (hu : u.val < 4 * r + 1) (hv : v.val = 4 * r + 1) :
    famDist r u v = min (cycDist (4 * r + 1) u.val 0) (cycDist (4 * r + 1) u.val 1) + 1 := by
  unfold famDist
  have hne : u.val ≠ 4 * r + 1 := by omega
  simp [hv, hne, hu]

lemma famDist_cyc_l1 {r : ℕ} {u v : Fin (4 * r + 5)}
    (hu : u.val < 4 * r + 1) (hv : v.val = 4 * r + 2) :
    famDist r u v = min (cycDist (4 * r + 1) u.val 0) (cycDist (4 * r + 1) u.val 1) + 2 := by
  unfold famDist
  have hne : u.val ≠ 4 * r + 2 := by omega
  have hlt : ¬ (4 * r + 2 < 4 * r + 1) := by omega
  simp [hv, hne, hu, hlt]

lemma famDist_cyc_a2 {r : ℕ} {u v : Fin (4 * r + 5)}
    (hu : u.val < 4 * r + 1) (hv : v.val = 4 * r + 3) :
    famDist r u v = min (cycDist (4 * r + 1) u.val (4 * r - 1)) (cycDist (4 * r + 1) u.val (4 * r)) + 1 := by
  unfold famDist
  have hne : u.val ≠ 4 * r + 3 := by omega
  have hlt : ¬ (4 * r + 3 < 4 * r + 1) := by omega
  simp [hv, hne, hu, hlt]

lemma famDist_cyc_l2 {r : ℕ} {u v : Fin (4 * r + 5)}
    (hu : u.val < 4 * r + 1) (hv : v.val = 4 * r + 4) :
    famDist r u v = min (cycDist (4 * r + 1) u.val (4 * r - 1)) (cycDist (4 * r + 1) u.val (4 * r)) + 2 := by
  unfold famDist
  have hne : u.val ≠ 4 * r + 4 := by omega
  have hlt : ¬ (4 * r + 4 < 4 * r + 1) := by omega
  simp [hv, hne, hu, hlt]

lemma famDist_ear_ear {r : ℕ} {u v : Fin (4 * r + 5)}
    (hu : 4 * r + 1 ≤ u.val) (hv : 4 * r + 1 ≤ v.val) :
    famDist r u v = earDist ⟨u.val - (4 * r + 1), by omega⟩ ⟨v.val - (4 * r + 1), by omega⟩ := by
  unfold famDist
  have hu' : ¬ (u.val < 4 * r + 1) := by omega
  have hv' : ¬ (v.val < 4 * r + 1) := by omega
  by_cases h : u.val = v.val
  · simp only [beq_iff_eq, h, ↓reduceIte]
    have hdiag : ∀ a : Fin 4, 0 = earDist a a := by decide
    exact hdiag ⟨v.val - (4 * r + 1), by omega⟩
  · simp [h, hu', hv']

lemma famDist_ear_ear_spec {r : ℕ} {u v : Fin (4 * r + 5)} {a b : Fin 4}
    (hu : u.val = 4 * r + 1 + a.val) (hv : v.val = 4 * r + 1 + b.val) :
    famDist r u v = earDist a b := by
  rw [famDist_ear_ear (by omega) (by omega)]
  congr 1 <;> (ext; dsimp only; omega)

lemma famDist_eq_zero_iff (r : ℕ) (u v : Fin (4 * r + 5)) :
    famDist r u v = 0 → u = v := by
  intro h
  by_contra hne
  have hne' : u.val ≠ v.val := fun heq => hne (Fin.ext heq)
  have hu := u.isLt; have hv := v.isLt
  by_cases huc : u.val < 4 * r + 1 <;> by_cases hvc : v.val < 4 * r + 1
  · rw [famDist_cyc_cyc huc hvc] at h
    have := (cycDist_eq_zero_iff huc hvc).mp h
    omega
  · have hcases : v.val = 4 * r + 1 ∨ v.val = 4 * r + 2 ∨ v.val = 4 * r + 3 ∨ v.val = 4 * r + 4 := by omega
    rcases hcases with hv1 | hv2 | hv3 | hv4
    · rw [famDist_cyc_a1 huc hv1] at h; omega
    · rw [famDist_cyc_l1 huc hv2] at h; omega
    · rw [famDist_cyc_a2 huc hv3] at h; omega
    · rw [famDist_cyc_l2 huc hv4] at h; omega
  · rw [famDist_comm] at h
    have hcases : u.val = 4 * r + 1 ∨ u.val = 4 * r + 2 ∨ u.val = 4 * r + 3 ∨ u.val = 4 * r + 4 := by omega
    rcases hcases with hu1 | hu2 | hu3 | hu4
    · rw [famDist_cyc_a1 hvc hu1] at h; omega
    · rw [famDist_cyc_l1 hvc hu2] at h; omega
    · rw [famDist_cyc_a2 hvc hu3] at h; omega
    · rw [famDist_cyc_l2 hvc hu4] at h; omega
  · rw [famDist_ear_ear (by omega) (by omega)] at h
    have hez : ∀ a b : Fin 4, earDist a b = 0 → a = b := by decide
    have := congrArg Fin.val (hez _ _ h)
    dsimp only at this
    omega

lemma famDist_lip (r : ℕ) (hr : 2 ≤ r) (u v w : Fin (4 * r + 5))
    (hadj : (G_family r).Adj u v) :
    famDist r u w ≤ famDist r v w + 1 := by
  have hu := u.isLt; have hv := v.isLt; have hw := w.isLt
  change famAdj r u v = true at hadj
  simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadj
  rcases hadj with ⟨_, ((((⟨hbm, hcyc⟩ | ⟨hbm, ha01⟩) | ⟨ham, hbm1⟩) | ⟨hbm2, ham12⟩) | ⟨ham2, hbm3⟩)⟩
  · -- Type 1: cycle edge
    have huc : u.val < 4 * r + 1 := by omega
    have hvc : v.val < 4 * r + 1 := by omega
    have hc : (u.val + 1 = v.val) ∨ (v.val + 1 = u.val) ∨
        (u.val = 0 ∧ v.val + 1 = 4 * r + 1) ∨ (v.val = 0 ∧ u.val + 1 = 4 * r + 1) := by omega
    by_cases hwc : w.val < 4 * r + 1
    · rw [famDist_cyc_cyc huc hwc, famDist_cyc_cyc hvc hwc]
      exact cycDist_adj_lip huc hvc hwc hc
    · have hcases : w.val = 4 * r + 1 ∨ w.val = 4 * r + 2 ∨ w.val = 4 * r + 3 ∨ w.val = 4 * r + 4 := by omega
      rcases hcases with hw1 | hw2 | hw3 | hw4
      · rw [famDist_cyc_a1 huc hw1, famDist_cyc_a1 hvc hw1]
        have h0 := cycDist_adj_lip huc hvc (c := 0) (by omega) hc
        have h1 := cycDist_adj_lip huc hvc (c := 1) (by omega) hc
        omega
      · rw [famDist_cyc_l1 huc hw2, famDist_cyc_l1 hvc hw2]
        have h0 := cycDist_adj_lip huc hvc (c := 0) (by omega) hc
        have h1 := cycDist_adj_lip huc hvc (c := 1) (by omega) hc
        omega
      · rw [famDist_cyc_a2 huc hw3, famDist_cyc_a2 hvc hw3]
        have h0 := cycDist_adj_lip huc hvc (c := 4 * r - 1) (by omega) hc
        have h1 := cycDist_adj_lip huc hvc (c := 4 * r) (by omega) hc
        omega
      · rw [famDist_cyc_l2 huc hw4, famDist_cyc_l2 hvc hw4]
        have h0 := cycDist_adj_lip huc hvc (c := 4 * r - 1) (by omega) hc
        have h1 := cycDist_adj_lip huc hvc (c := 4 * r) (by omega) hc
        omega
  · -- Type 2: edge between a1 (4r+1) and 0 or 1
    have hor : ((u.val = 0 ∨ u.val = 1) ∧ v.val = 4 * r + 1) ∨
               (u.val = 4 * r + 1 ∧ (v.val = 0 ∨ v.val = 1)) := by omega
    rcases hor with ⟨hu01, hv1⟩ | ⟨hu1, hv01⟩
    · by_cases hwc : w.val < 4 * r + 1
      · rw [famDist_cyc_cyc (by omega) hwc, famDist_comm r v w, famDist_cyc_a1 hwc hv1]
        unfold cycDist; omega
      · have hcases : w.val = 4 * r + 1 ∨ w.val = 4 * r + 2 ∨ w.val = 4 * r + 3 ∨ w.val = 4 * r + 4 := by omega
        rcases hcases with hw1 | hw2 | hw3 | hw4
        · rw [famDist_cyc_a1 (by omega) hw1, famDist_ear_ear_spec (a := 0) (b := 0) (by simp [hv1]) (by simp [hw1])]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_cyc_l1 (by omega) hw2, famDist_ear_ear_spec (a := 0) (b := 1) (by simp [hv1]) (by simp [hw2])]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_cyc_a2 (by omega) hw3, famDist_ear_ear_spec (a := 0) (b := 2) (by simp [hv1]) (by simp [hw3])]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_cyc_l2 (by omega) hw4, famDist_ear_ear_spec (a := 0) (b := 3) (by simp [hv1]) (by simp [hw4])]
          dsimp only [cycDist, earDist]; omega
    · by_cases hwc : w.val < 4 * r + 1
      · rw [famDist_comm r u w, famDist_cyc_a1 hwc hu1, famDist_cyc_cyc (by omega) hwc]
        unfold cycDist; omega
      · have hcases : w.val = 4 * r + 1 ∨ w.val = 4 * r + 2 ∨ w.val = 4 * r + 3 ∨ w.val = 4 * r + 4 := by omega
        rcases hcases with hw1 | hw2 | hw3 | hw4
        · rw [famDist_ear_ear_spec (a := 0) (b := 0) (by simp [hu1]) (by simp [hw1]), famDist_cyc_a1 (by omega) hw1]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_ear_ear_spec (a := 0) (b := 1) (by simp [hu1]) (by simp [hw2]), famDist_cyc_l1 (by omega) hw2]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_ear_ear_spec (a := 0) (b := 2) (by simp [hu1]) (by simp [hw3]), famDist_cyc_a2 (by omega) hw3]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_ear_ear_spec (a := 0) (b := 3) (by simp [hu1]) (by simp [hw4]), famDist_cyc_l2 (by omega) hw4]
          dsimp only [cycDist, earDist]; omega
  · -- Type 3: edge between a1 (4r+1) and l1 (4r+2)
    have hor : (u.val = 4 * r + 1 ∧ v.val = 4 * r + 2) ∨
               (u.val = 4 * r + 2 ∧ v.val = 4 * r + 1) := by omega
    rcases hor with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
    · by_cases hwc : w.val < 4 * r + 1
      · rw [famDist_comm r u w, famDist_cyc_a1 hwc hu1, famDist_comm r v w, famDist_cyc_l1 hwc hv2]
        omega
      · rw [famDist_ear_ear (by omega) (by omega), famDist_ear_ear (by omega) (by omega)]
        have h0 : (⟨u.val - (4 * r + 1), by omega⟩ : Fin 4) = 0 := by ext; dsimp; omega
        have h1 : (⟨v.val - (4 * r + 1), by omega⟩ : Fin 4) = 1 := by ext; dsimp; omega
        rw [h0, h1]
        have hl : ∀ c : Fin 4, earDist 0 c ≤ earDist 1 c + 1 := by decide
        exact hl _
    · by_cases hwc : w.val < 4 * r + 1
      · rw [famDist_comm r u w, famDist_cyc_l1 hwc hu2, famDist_comm r v w, famDist_cyc_a1 hwc hv1]
      · rw [famDist_ear_ear (by omega) (by omega), famDist_ear_ear (by omega) (by omega)]
        have h1 : (⟨u.val - (4 * r + 1), by omega⟩ : Fin 4) = 1 := by ext; dsimp; omega
        have h0 : (⟨v.val - (4 * r + 1), by omega⟩ : Fin 4) = 0 := by ext; dsimp; omega
        rw [h1, h0]
        have hl : ∀ c : Fin 4, earDist 1 c ≤ earDist 0 c + 1 := by decide
        exact hl _
  · -- Type 4: edge between a2 (4r+3) and 4r-1 or 4r
    have hor : ((u.val = 4 * r - 1 ∨ u.val = 4 * r) ∧ v.val = 4 * r + 3) ∨
               (u.val = 4 * r + 3 ∧ (v.val = 4 * r - 1 ∨ v.val = 4 * r)) := by omega
    rcases hor with ⟨huend, hv3⟩ | ⟨hu3, hvend⟩
    · by_cases hwc : w.val < 4 * r + 1
      · rw [famDist_cyc_cyc (by omega) hwc, famDist_comm r v w, famDist_cyc_a2 hwc hv3]
        unfold cycDist; omega
      · have hcases : w.val = 4 * r + 1 ∨ w.val = 4 * r + 2 ∨ w.val = 4 * r + 3 ∨ w.val = 4 * r + 4 := by omega
        rcases hcases with hw1 | hw2 | hw3 | hw4
        · rw [famDist_cyc_a1 (by omega) hw1, famDist_ear_ear_spec (a := 2) (b := 0) (by simp [hv3]) (by simp [hw1])]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_cyc_l1 (by omega) hw2, famDist_ear_ear_spec (a := 2) (b := 1) (by simp [hv3]) (by simp [hw2])]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_cyc_a2 (by omega) hw3, famDist_ear_ear_spec (a := 2) (b := 2) (by simp [hv3]) (by simp [hw3])]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_cyc_l2 (by omega) hw4, famDist_ear_ear_spec (a := 2) (b := 3) (by simp [hv3]) (by simp [hw4])]
          dsimp only [cycDist, earDist]; omega
    · by_cases hwc : w.val < 4 * r + 1
      · rw [famDist_comm r u w, famDist_cyc_a2 hwc hu3, famDist_cyc_cyc (by omega) hwc]
        unfold cycDist; omega
      · have hcases : w.val = 4 * r + 1 ∨ w.val = 4 * r + 2 ∨ w.val = 4 * r + 3 ∨ w.val = 4 * r + 4 := by omega
        rcases hcases with hw1 | hw2 | hw3 | hw4
        · rw [famDist_ear_ear_spec (a := 2) (b := 0) (by simp [hu3]) (by simp [hw1]), famDist_cyc_a1 (by omega) hw1]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_ear_ear_spec (a := 2) (b := 1) (by simp [hu3]) (by simp [hw2]), famDist_cyc_l1 (by omega) hw2]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_ear_ear_spec (a := 2) (b := 2) (by simp [hu3]) (by simp [hw3]), famDist_cyc_a2 (by omega) hw3]
          dsimp only [cycDist, earDist]; omega
        · rw [famDist_ear_ear_spec (a := 2) (b := 3) (by simp [hu3]) (by simp [hw4]), famDist_cyc_l2 (by omega) hw4]
          dsimp only [cycDist, earDist]; omega
  · -- Type 5: edge between a2 (4r+3) and l2 (4r+4)
    have hor : (u.val = 4 * r + 3 ∧ v.val = 4 * r + 4) ∨
               (u.val = 4 * r + 4 ∧ v.val = 4 * r + 3) := by omega
    rcases hor with ⟨hu3, hv4⟩ | ⟨hu4, hv3⟩
    · by_cases hwc : w.val < 4 * r + 1
      · rw [famDist_comm r u w, famDist_cyc_a2 hwc hu3, famDist_comm r v w, famDist_cyc_l2 hwc hv4]
        omega
      · rw [famDist_ear_ear (by omega) (by omega), famDist_ear_ear (by omega) (by omega)]
        have h2 : (⟨u.val - (4 * r + 1), by omega⟩ : Fin 4) = 2 := by ext; dsimp; omega
        have h3 : (⟨v.val - (4 * r + 1), by omega⟩ : Fin 4) = 3 := by ext; dsimp; omega
        rw [h2, h3]
        have hl : ∀ c : Fin 4, earDist 2 c ≤ earDist 3 c + 1 := by decide
        exact hl _
    · by_cases hwc : w.val < 4 * r + 1
      · rw [famDist_comm r u w, famDist_cyc_l2 hwc hu4, famDist_comm r v w, famDist_cyc_a2 hwc hv3]
      · rw [famDist_ear_ear (by omega) (by omega), famDist_ear_ear (by omega) (by omega)]
        have h3 : (⟨u.val - (4 * r + 1), by omega⟩ : Fin 4) = 3 := by ext; dsimp; omega
        have h2 : (⟨v.val - (4 * r + 1), by omega⟩ : Fin 4) = 2 := by ext; dsimp; omega
        rw [h3, h2]
        have hl : ∀ c : Fin 4, earDist 3 c ≤ earDist 2 c + 1 := by decide
        exact hl _

lemma famAdj_of_vals {r : ℕ} (hr : 1 ≤ r) (u v : Fin (4 * r + 5))
    (h : (max u.val v.val < 4 * r + 1 ∧
            (min u.val v.val + 1 = max u.val v.val ∨
             (min u.val v.val = 0 ∧ max u.val v.val + 1 = 4 * r + 1))) ∨
         (max u.val v.val = 4 * r + 1 ∧ (min u.val v.val = 0 ∨ min u.val v.val = 1)) ∨
         (min u.val v.val = 4 * r + 1 ∧ max u.val v.val = 4 * r + 2) ∨
         (max u.val v.val = 4 * r + 3 ∧ (min u.val v.val = 4 * r - 1 ∨ min u.val v.val = 4 * r)) ∨
         (min u.val v.val = 4 * r + 3 ∧ max u.val v.val = 4 * r + 4)) :
    (G_family r).Adj u v := by
  change famAdj r u v = true
  simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rcases h with ⟨_, h2 | ⟨h2, h3⟩⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> omega
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; left; left; left; exact ⟨h1, h2⟩
    · left; left; left; right; exact ⟨h1, h2⟩
    · left; left; right; exact ⟨h1, h2⟩
    · left; right; exact ⟨h1, by omega⟩
    · right; exact ⟨h1, h2⟩

private def nextC (r : ℕ) (i : ℕ) (_hi : i < 4 * r + 1) : Fin (4 * r + 5) :=
  if h : i + 1 < 4 * r + 1 then ⟨i + 1, by omega⟩ else ⟨0, by omega⟩

private def prevC (r : ℕ) (i : ℕ) (_hi : i < 4 * r + 1) : Fin (4 * r + 5) :=
  if h : 0 < i then ⟨i - 1, by omega⟩ else ⟨4 * r, by omega⟩

private lemma nextC_lt (r i : ℕ) (hi : i < 4 * r + 1) : (nextC r i hi).val < 4 * r + 1 := by
  dsimp only [nextC]
  split_ifs with h
  · dsimp only; omega
  · simp

private lemma prevC_lt (r i : ℕ) (hi : i < 4 * r + 1) : (prevC r i hi).val < 4 * r + 1 := by
  dsimp only [prevC]
  split_ifs with h <;> (dsimp only; omega)

private lemma nextC_adj (r : ℕ) (hr : 1 ≤ r) (x : Fin (4 * r + 5)) (hx : x.val < 4 * r + 1) :
    (G_family r).Adj x (nextC r x.val hx) := by
  apply famAdj_of_vals hr; left; dsimp only [nextC]
  split_ifs with h <;> (dsimp only; omega)

private lemma prevC_adj (r : ℕ) (hr : 1 ≤ r) (x : Fin (4 * r + 5)) (hx : x.val < 4 * r + 1) :
    (G_family r).Adj x (prevC r x.val hx) := by
  apply famAdj_of_vals hr; left; dsimp only [prevC]
  split_ifs with h <;> (dsimp only; omega)

lemma famDist_step_cyc_cyc (r : ℕ) (hr : 2 ≤ r) (u v : Fin (4 * r + 5))
    (hui : u.val < 4 * r + 1) (hvi : v.val < 4 * r + 1) (hne : u.val ≠ v.val) :
    ∃ w : Fin (4 * r + 5), (G_family r).Adj u w ∧ famDist r w v + 1 = famDist r u v := by
  by_cases hdir : (u.val < v.val ∧ v.val - u.val ≤ 2 * r) ∨
                  (v.val < u.val ∧ 2 * r < u.val - v.val)
  · refine ⟨nextC r u.val hui, nextC_adj r (by omega) u hui, ?_⟩
    rw [famDist_cyc_cyc (nextC_lt r u.val hui) hvi, famDist_cyc_cyc hui hvi]
    dsimp only [nextC]; split_ifs <;> (dsimp only [cycDist]; omega)
  · refine ⟨prevC r u.val hui, prevC_adj r (by omega) u hui, ?_⟩
    rw [famDist_cyc_cyc (prevC_lt r u.val hui) hvi, famDist_cyc_cyc hui hvi]
    dsimp only [prevC]; split_ifs <;> (dsimp only [cycDist]; omega)

lemma famDist_step_cyc_a1 (r : ℕ) (hr : 2 ≤ r) (u v : Fin (4 * r + 5))
    (hui : u.val < 4 * r + 1) (hv1 : v.val = 4 * r + 1) :
    ∃ w : Fin (4 * r + 5), (G_family r).Adj u w ∧ famDist r w v + 1 = famDist r u v := by
  by_cases hu01 : u.val = 0 ∨ u.val = 1
  · refine ⟨⟨4 * r + 1, by omega⟩, by apply famAdj_of_vals (by omega); right; left; dsimp only; omega, ?_⟩
    rw [famDist_ear_ear_spec (a := 0) (b := 0) (by simp) (by simp [hv1]), famDist_cyc_a1 hui hv1]
    dsimp only [cycDist, earDist]; omega
  · by_cases hdir : u.val ≤ 2 * r + 1
    · refine ⟨prevC r u.val hui, prevC_adj r (by omega) u hui, ?_⟩
      rw [famDist_cyc_a1 (prevC_lt r u.val hui) hv1, famDist_cyc_a1 hui hv1]
      dsimp only [prevC]; split_ifs <;> (dsimp only [cycDist]; omega)
    · refine ⟨nextC r u.val hui, nextC_adj r (by omega) u hui, ?_⟩
      rw [famDist_cyc_a1 (nextC_lt r u.val hui) hv1, famDist_cyc_a1 hui hv1]
      dsimp only [nextC]; split_ifs <;> (dsimp only [cycDist]; omega)

lemma famDist_step_cyc_l1 (r : ℕ) (hr : 2 ≤ r) (u v : Fin (4 * r + 5))
    (hui : u.val < 4 * r + 1) (hv2 : v.val = 4 * r + 2) :
    ∃ w : Fin (4 * r + 5), (G_family r).Adj u w ∧ famDist r w v + 1 = famDist r u v := by
  by_cases hu01 : u.val = 0 ∨ u.val = 1
  · refine ⟨⟨4 * r + 1, by omega⟩, by apply famAdj_of_vals (by omega); right; left; dsimp only; omega, ?_⟩
    rw [famDist_ear_ear_spec (a := 0) (b := 1) (by simp) (by simp [hv2]), famDist_cyc_l1 hui hv2]
    dsimp only [cycDist, earDist]; omega
  · by_cases hdir : u.val ≤ 2 * r + 1
    · refine ⟨prevC r u.val hui, prevC_adj r (by omega) u hui, ?_⟩
      rw [famDist_cyc_l1 (prevC_lt r u.val hui) hv2, famDist_cyc_l1 hui hv2]
      dsimp only [prevC]; split_ifs <;> (dsimp only [cycDist]; omega)
    · refine ⟨nextC r u.val hui, nextC_adj r (by omega) u hui, ?_⟩
      rw [famDist_cyc_l1 (nextC_lt r u.val hui) hv2, famDist_cyc_l1 hui hv2]
      dsimp only [nextC]; split_ifs <;> (dsimp only [cycDist]; omega)

lemma famDist_step_cyc_a2 (r : ℕ) (hr : 2 ≤ r) (u v : Fin (4 * r + 5))
    (hui : u.val < 4 * r + 1) (hv3 : v.val = 4 * r + 3) :
    ∃ w : Fin (4 * r + 5), (G_family r).Adj u w ∧ famDist r w v + 1 = famDist r u v := by
  by_cases huend : u.val = 4 * r - 1 ∨ u.val = 4 * r
  · refine ⟨⟨4 * r + 3, by omega⟩, by apply famAdj_of_vals (by omega); right; right; right; left; dsimp only; omega, ?_⟩
    rw [famDist_ear_ear_spec (a := 2) (b := 2) (by simp) (by simp [hv3]), famDist_cyc_a2 hui hv3]
    dsimp only [cycDist, earDist]; omega
  · by_cases hdir : u.val ≤ 2 * r - 1
    · refine ⟨prevC r u.val hui, prevC_adj r (by omega) u hui, ?_⟩
      rw [famDist_cyc_a2 (prevC_lt r u.val hui) hv3, famDist_cyc_a2 hui hv3]
      dsimp only [prevC]; split_ifs <;> (dsimp only [cycDist]; omega)
    · refine ⟨nextC r u.val hui, nextC_adj r (by omega) u hui, ?_⟩
      rw [famDist_cyc_a2 (nextC_lt r u.val hui) hv3, famDist_cyc_a2 hui hv3]
      dsimp only [nextC]; split_ifs <;> (dsimp only [cycDist]; omega)

lemma famDist_step_cyc_l2 (r : ℕ) (hr : 2 ≤ r) (u v : Fin (4 * r + 5))
    (hui : u.val < 4 * r + 1) (hv4 : v.val = 4 * r + 4) :
    ∃ w : Fin (4 * r + 5), (G_family r).Adj u w ∧ famDist r w v + 1 = famDist r u v := by
  by_cases huend : u.val = 4 * r - 1 ∨ u.val = 4 * r
  · refine ⟨⟨4 * r + 3, by omega⟩, by apply famAdj_of_vals (by omega); right; right; right; left; dsimp only; omega, ?_⟩
    rw [famDist_ear_ear_spec (a := 2) (b := 3) (by simp) (by simp [hv4]), famDist_cyc_l2 hui hv4]
    dsimp only [cycDist, earDist]; omega
  · by_cases hdir : u.val ≤ 2 * r - 1
    · refine ⟨prevC r u.val hui, prevC_adj r (by omega) u hui, ?_⟩
      rw [famDist_cyc_l2 (prevC_lt r u.val hui) hv4, famDist_cyc_l2 hui hv4]
      dsimp only [prevC]; split_ifs <;> (dsimp only [cycDist]; omega)
    · refine ⟨nextC r u.val hui, nextC_adj r (by omega) u hui, ?_⟩
      rw [famDist_cyc_l2 (nextC_lt r u.val hui) hv4, famDist_cyc_l2 hui hv4]
      dsimp only [nextC]; split_ifs <;> (dsimp only [cycDist]; omega)

lemma famDist_step_cyc (r : ℕ) (hr : 2 ≤ r) (u v : Fin (4 * r + 5))
    (hui : u.val < 4 * r + 1) (hne : u.val ≠ v.val) :
    ∃ w : Fin (4 * r + 5), (G_family r).Adj u w ∧ famDist r w v + 1 = famDist r u v := by
  have hv := v.isLt
  by_cases hvi : v.val < 4 * r + 1
  · exact famDist_step_cyc_cyc r hr u v hui hvi hne
  · have hcases : v.val = 4 * r + 1 ∨ v.val = 4 * r + 2 ∨ v.val = 4 * r + 3 ∨ v.val = 4 * r + 4 := by omega
    rcases hcases with hv1 | hv2 | hv3 | hv4
    · exact famDist_step_cyc_a1 r hr u v hui hv1
    · exact famDist_step_cyc_l1 r hr u v hui hv2
    · exact famDist_step_cyc_a2 r hr u v hui hv3
    · exact famDist_step_cyc_l2 r hr u v hui hv4

lemma famDist_step_ear (r : ℕ) (hr : 2 ≤ r) (u v : Fin (4 * r + 5))
    (hui : 4 * r + 1 ≤ u.val) (hne : u.val ≠ v.val) :
    ∃ w : Fin (4 * r + 5), (G_family r).Adj u w ∧ famDist r w v + 1 = famDist r u v := by
  have hu := u.isLt; have hv := v.isLt
  have hucases : u.val = 4 * r + 1 ∨ u.val = 4 * r + 2 ∨ u.val = 4 * r + 3 ∨ u.val = 4 * r + 4 := by omega
  rcases hucases with hu1 | hu2 | hu3 | hu4
  · -- u = a1 (4r+1)
    by_cases hvi : v.val < 4 * r + 1
    · by_cases hgo1 : 1 ≤ v.val ∧ v.val ≤ 2 * r + 1
      · refine ⟨⟨1, by omega⟩, by apply famAdj_of_vals (by omega); right; left; dsimp only; omega, ?_⟩
        rw [famDist_cyc_cyc (by simp; omega) hvi, famDist_comm r u v, famDist_cyc_a1 hvi hu1]
        dsimp only [cycDist]; omega
      · refine ⟨⟨0, by omega⟩, by apply famAdj_of_vals (by omega); right; left; dsimp only; omega, ?_⟩
        rw [famDist_cyc_cyc (by simp) hvi, famDist_comm r u v, famDist_cyc_a1 hvi hu1]
        dsimp only [cycDist]; omega
    · have hvcases : v.val = 4 * r + 2 ∨ v.val = 4 * r + 3 ∨ v.val = 4 * r + 4 := by omega
      rcases hvcases with hv2 | hv3 | hv4
      · refine ⟨⟨4 * r + 2, by omega⟩, by apply famAdj_of_vals (by omega); right; right; left; dsimp only; omega, ?_⟩
        rw [famDist_ear_ear_spec (a := 1) (b := 1) (by simp) (by simp [hv2]),
            famDist_ear_ear_spec (a := 0) (b := 1) (by simp [hu1]) (by simp [hv2])]
        rfl
      · refine ⟨⟨0, by omega⟩, by apply famAdj_of_vals (by omega); right; left; dsimp only; omega, ?_⟩
        rw [famDist_cyc_a2 (by simp) hv3,
            famDist_ear_ear_spec (a := 0) (b := 2) (by simp [hu1]) (by simp [hv3])]
        dsimp only [cycDist, earDist]; omega
      · refine ⟨⟨0, by omega⟩, by apply famAdj_of_vals (by omega); right; left; dsimp only; omega, ?_⟩
        rw [famDist_cyc_l2 (by simp) hv4,
            famDist_ear_ear_spec (a := 0) (b := 3) (by simp [hu1]) (by simp [hv4])]
        dsimp only [cycDist, earDist]; omega
  · -- u = l1 (4r+2): unique neighbor a1 (4r+1)
    refine ⟨⟨4 * r + 1, by omega⟩, by apply famAdj_of_vals (by omega); right; right; left; dsimp only; omega, ?_⟩
    by_cases hvi : v.val < 4 * r + 1
    · rw [famDist_comm r ⟨4 * r + 1, _⟩ v, famDist_cyc_a1 hvi rfl, famDist_comm r u v, famDist_cyc_l1 hvi hu2]
    · rw [famDist_ear_ear (by simp) (by omega), famDist_ear_ear (by omega) (by omega)]
      have h0 : (⟨(⟨4 * r + 1, by omega⟩ : Fin (4 * r + 5)).val - (4 * r + 1), by omega⟩ : Fin 4) = 0 := by
        ext; dsimp; omega
      have h1 : (⟨u.val - (4 * r + 1), by omega⟩ : Fin 4) = 1 := by ext; dsimp; omega
      have hne1 : (⟨v.val - (4 * r + 1), by omega⟩ : Fin 4) ≠ 1 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [h0, h1]
      have hs : ∀ c : Fin 4, c ≠ 1 → earDist 0 c + 1 = earDist 1 c := by decide
      exact hs _ hne1
  · -- u = a2 (4r+3)
    by_cases hvi : v.val < 4 * r + 1
    · by_cases hgo : 2 * r ≤ v.val ∧ v.val ≤ 4 * r - 1
      · refine ⟨⟨4 * r - 1, by omega⟩, by apply famAdj_of_vals (by omega); right; right; right; left; dsimp only; omega, ?_⟩
        rw [famDist_cyc_cyc (by simp) hvi, famDist_comm r u v, famDist_cyc_a2 hvi hu3]
        dsimp only [cycDist]; omega
      · refine ⟨⟨4 * r, by omega⟩, by apply famAdj_of_vals (by omega); right; right; right; left; dsimp only; omega, ?_⟩
        rw [famDist_cyc_cyc (by simp) hvi, famDist_comm r u v, famDist_cyc_a2 hvi hu3]
        dsimp only [cycDist]; omega
    · have hvcases : v.val = 4 * r + 1 ∨ v.val = 4 * r + 2 ∨ v.val = 4 * r + 4 := by omega
      rcases hvcases with hv1 | hv2 | hv4
      · refine ⟨⟨4 * r, by omega⟩, by apply famAdj_of_vals (by omega); right; right; right; left; dsimp only; omega, ?_⟩
        rw [famDist_cyc_a1 (by simp) hv1,
            famDist_ear_ear_spec (a := 2) (b := 0) (by simp [hu3]) (by simp [hv1])]
        dsimp only [cycDist, earDist]; omega
      · refine ⟨⟨4 * r, by omega⟩, by apply famAdj_of_vals (by omega); right; right; right; left; dsimp only; omega, ?_⟩
        rw [famDist_cyc_l1 (by simp) hv2,
            famDist_ear_ear_spec (a := 2) (b := 1) (by simp [hu3]) (by simp [hv2])]
        dsimp only [cycDist, earDist]; omega
      · refine ⟨⟨4 * r + 4, by omega⟩, by apply famAdj_of_vals (by omega); right; right; right; right; dsimp only; omega, ?_⟩
        rw [famDist_ear_ear_spec (a := 3) (b := 3) (by simp) (by simp [hv4]),
            famDist_ear_ear_spec (a := 2) (b := 3) (by simp [hu3]) (by simp [hv4])]
        rfl
  · -- u = l2 (4r+4): unique neighbor a2 (4r+3)
    refine ⟨⟨4 * r + 3, by omega⟩, by apply famAdj_of_vals (by omega); right; right; right; right; dsimp only; omega, ?_⟩
    by_cases hvi : v.val < 4 * r + 1
    · rw [famDist_comm r ⟨4 * r + 3, _⟩ v, famDist_cyc_a2 hvi rfl, famDist_comm r u v, famDist_cyc_l2 hvi hu4]
    · rw [famDist_ear_ear (by simp) (by omega), famDist_ear_ear (by omega) (by omega)]
      have h2 : (⟨(⟨4 * r + 3, by omega⟩ : Fin (4 * r + 5)).val - (4 * r + 1), by omega⟩ : Fin 4) = 2 := by
        ext; dsimp; omega
      have h3 : (⟨u.val - (4 * r + 1), by omega⟩ : Fin 4) = 3 := by ext; dsimp; omega
      have hne3 : (⟨v.val - (4 * r + 1), by omega⟩ : Fin 4) ≠ 3 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [h2, h3]
      have hs : ∀ c : Fin 4, c ≠ 3 → earDist 2 c + 1 = earDist 3 c := by decide
      exact hs _ hne3

lemma famDist_step (r : ℕ) (hr : 2 ≤ r) (u v : Fin (4 * r + 5))
    (hpos : 0 < famDist r u v) :
    ∃ w : Fin (4 * r + 5), (G_family r).Adj u w ∧ famDist r w v + 1 = famDist r u v := by
  have hne : u.val ≠ v.val := by
    intro heq
    have : u = v := Fin.ext heq
    rw [this, famDist_self] at hpos
    omega
  by_cases hui : u.val < 4 * r + 1
  · exact famDist_step_cyc r hr u v hui hne
  · exact famDist_step_ear r hr u v (by omega) hne

lemma G_family_connected_and_dist (r : ℕ) (hr : 2 ≤ r) :
    (G_family r).Connected ∧ ∀ u v : Fin (4 * r + 5), (G_family r).dist u v = famDist r u v :=
  connected_and_dist_eq_of_table (G_family r) (famDist r)
    (famDist_self r) (famDist_eq_zero_iff r) (famDist_lip r hr) (famDist_step r hr)

theorem G_family_connected (r : ℕ) (hr : 2 ≤ r) : (G_family r).Connected :=
  (G_family_connected_and_dist r hr).1

theorem G_family_dist_eq (r : ℕ) (hr : 2 ≤ r) (u v : Fin (4 * r + 5)) :
    (G_family r).dist u v = famDist r u v :=
  (G_family_connected_and_dist r hr).2 u v

/-- Exact degree upper bound for every vertex of `G_family r` (`r ≥ 2`). -/
lemma G_family_neighborFinset_card_le_three (r : ℕ) (hr : 2 ≤ r) (v : Fin (4 * r + 5)) :
    (G_family r).degree v ≤ 3 ∧
    ((G_family r).degree v = 3 →
      v ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4 * r + 1, by omega⟩} : Finset (Fin (4 * r + 5))) ∪
          ({⟨4 * r - 1, by omega⟩, ⟨4 * r, by omega⟩, ⟨4 * r + 3, by omega⟩} : Finset (Fin (4 * r + 5)))) := by
  have hv := v.isLt
  have hnb_sub : ∀ (S : Finset (Fin (4 * r + 5))),
      (∀ w : Fin (4 * r + 5), (G_family r).Adj v w → w ∈ S) →
      (G_family r).degree v ≤ S.card := by
    intro S hS
    change ((G_family r).neighborFinset v).card ≤ S.card
    exact Finset.card_le_card fun w hw => hS w (((G_family r).mem_neighborFinset v w).mp hw)
  by_cases h0 : v.val = 0
  · refine ⟨?_, fun _ => Finset.mem_union_left _ (by simp [Fin.ext_iff, h0])⟩
    have hle := hnb_sub {⟨1, by omega⟩, ⟨4 * r, by omega⟩, ⟨4 * r + 1, by omega⟩} (by
      intro w hw; change famAdj r v w = true at hw
      simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
    exact hle.trans Finset.card_le_three
  · by_cases h1 : v.val = 1
    · refine ⟨?_, fun _ => Finset.mem_union_left _ (by simp [Fin.ext_iff, h1])⟩
      have hle := hnb_sub {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4 * r + 1, by omega⟩} (by
        intro w hw; change famAdj r v w = true at hw
        simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
      exact hle.trans Finset.card_le_three
    · by_cases hm : v.val = 4 * r + 1
      · refine ⟨?_, fun _ => Finset.mem_union_left _ (by simp [Fin.ext_iff, hm])⟩
        have hle := hnb_sub {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4 * r + 2, by omega⟩} (by
          intro w hw; change famAdj r v w = true at hw
          simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
        exact hle.trans Finset.card_le_three
      · by_cases h4r1 : v.val = 4 * r - 1
        · refine ⟨?_, fun _ => Finset.mem_union_right _ (by simp [Fin.ext_iff, h4r1])⟩
          have hle := hnb_sub {⟨4 * r - 2, by omega⟩, ⟨4 * r, by omega⟩, ⟨4 * r + 3, by omega⟩} (by
            intro w hw; change famAdj r v w = true at hw
            simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
          exact hle.trans Finset.card_le_three
        · by_cases h4r : v.val = 4 * r
          · refine ⟨?_, fun _ => Finset.mem_union_right _ (by simp [Fin.ext_iff, h4r])⟩
            have hle := hnb_sub {⟨4 * r - 1, by omega⟩, ⟨0, by omega⟩, ⟨4 * r + 3, by omega⟩} (by
              intro w hw; change famAdj r v w = true at hw
              simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
            exact hle.trans Finset.card_le_three
          · by_cases hm2 : v.val = 4 * r + 3
            · refine ⟨?_, fun _ => Finset.mem_union_right _ (by simp [Fin.ext_iff, hm2])⟩
              have hle := hnb_sub {⟨4 * r - 1, by omega⟩, ⟨4 * r, by omega⟩, ⟨4 * r + 4, by omega⟩} (by
                intro w hw; change famAdj r v w = true at hw
                simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
                simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
              exact hle.trans Finset.card_le_three
            · have hle2 : (G_family r).degree v ≤ 2 := by
                by_cases hcyc : v.val < 4 * r + 1
                · have hle := hnb_sub {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} (by
                    intro w hw; change famAdj r v w = true at hw
                    simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
                    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
                  exact hle.trans Finset.card_le_two
                · by_cases hl1 : v.val = 4 * r + 2
                  · have hle := hnb_sub {⟨4 * r + 1, by omega⟩} (by
                      intro w hw; change famAdj r v w = true at hw
                      simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
                      simp only [Finset.mem_singleton, Fin.ext_iff]; omega)
                    exact hle.trans (by simp)
                  · have hle := hnb_sub {⟨4 * r + 3, by omega⟩} (by
                      intro w hw; change famAdj r v w = true at hw
                      simp only [famAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
                      simp only [Finset.mem_singleton, Fin.ext_iff]; omega)
                    exact hle.trans (by simp)
              exact ⟨by omega, fun h3 => by omega⟩

theorem G_family_Ls_le (r : ℕ) (hr : 2 ≤ r) : Ls (G_family r) ≤ 4 := by
  have : Nontrivial (Fin (4 * r + 5)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  apply Ls_le_four_of_two_disjoint_triangles
    (⟨0, by omega⟩ : Fin (4 * r + 5)) ⟨1, by omega⟩ ⟨4 * r + 1, by omega⟩
    ⟨4 * r - 1, by omega⟩ ⟨4 * r, by omega⟩ ⟨4 * r + 3, by omega⟩
  · apply famAdj_of_vals (by omega); left; simp; omega
  · apply famAdj_of_vals (by omega); right; left; simp
  · apply famAdj_of_vals (by omega); right; left; simp
  · apply famAdj_of_vals (by omega); left; simp; omega
  · apply famAdj_of_vals (by omega); right; right; right; left; simp
  · apply famAdj_of_vals (by omega); right; right; right; left; simp; omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx1 hx2
    omega
  · intro v; exact (G_family_neighborFinset_card_le_three r hr v).1
  · intro v; exact (G_family_neighborFinset_card_le_three r hr v).2

theorem G_family_b_le (r : ℕ) (hr : 2 ≤ r) : b (G_family r) ≤ (4 * r + 3 : ℝ) := by
  have h := b_le_card_sub_two_of_two_disjoint_triangles (G := G_family r)
    (⟨0, by omega⟩ : Fin (4 * r + 5)) ⟨1, by omega⟩ ⟨4 * r + 1, by omega⟩
    ⟨4 * r - 1, by omega⟩ ⟨4 * r, by omega⟩ ⟨4 * r + 3, by omega⟩
    (by apply famAdj_of_vals (by omega); left; simp; omega)
    (by apply famAdj_of_vals (by omega); right; left; simp)
    (by apply famAdj_of_vals (by omega); right; left; simp)
    (by apply famAdj_of_vals (by omega); left; simp; omega)
    (by apply famAdj_of_vals (by omega); right; right; right; left; simp)
    (by apply famAdj_of_vals (by omega); right; right; right; left; simp; omega)
    (by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx1 hx2; omega)
  simpa [Fintype.card_fin] using h

/-- Predicate characterizing `C((G_family r)²)`: cycle vertices `i ≤ 2r - 3` or `2r + 3 ≤ i ≤ 4r`. -/
def isFamCenter (r : ℕ) (u : Fin (4 * r + 5)) : Prop :=
  u.val ≤ 2 * r - 3 ∨ (2 * r + 3 ≤ u.val ∧ u.val ≤ 4 * r)

instance (r : ℕ) (u : Fin (4 * r + 5)) : Decidable (isFamCenter r u) :=
  inferInstanceAs (Decidable (u.val ≤ 2 * r - 3 ∨ (2 * r + 3 ≤ u.val ∧ u.val ≤ 4 * r)))

/-- Exact `G²`-eccentricity of every vertex in `G_family r` (`r ≥ 2`). -/
lemma G_family_square_eccent_eq (r : ℕ) (hr : 2 ≤ r) (u : Fin (4 * r + 5)) :
    (graphSquare (G_family r)).eccent u =
      if isFamCenter r u then (r : ℕ∞) else ((r + 1 : ℕ) : ℕ∞) := by
  have hu := u.isLt
  have hconn := G_family_connected r hr
  split_ifs with hc
  · -- u ∈ C(G²): max distance in G is 2r, so eccent in G² is r!
    have huc : u.val < 4 * r + 1 := by unfold isFamCenter at hc; omega
    apply le_antisymm
    · rw [eccent_le_iff]
      intro v
      rw [graphSquare_edist_eq hconn, G_family_dist_eq r hr]
      have hv := v.isLt
      have hle : famDist r u v ≤ 2 * r := by
        unfold isFamCenter at hc
        by_cases hvc : v.val < 4 * r + 1
        · rw [famDist_cyc_cyc huc hvc]; unfold cycDist; omega
        · have hvcases : v.val = 4 * r + 1 ∨ v.val = 4 * r + 2 ∨ v.val = 4 * r + 3 ∨ v.val = 4 * r + 4 := by omega
          rcases hvcases with hv1 | hv2 | hv3 | hv4
          · rw [famDist_cyc_a1 huc hv1]; unfold cycDist; omega
          · rw [famDist_cyc_l1 huc hv2]; unfold cycDist; omega
          · rw [famDist_cyc_a2 huc hv3]; unfold cycDist; omega
          · rw [famDist_cyc_l2 huc hv4]; unfold cycDist; omega
      exact_mod_cast (show (famDist r u v + 1) / 2 ≤ r by omega)
    · -- Witness v achieving famDist r u v = 2 * r (antipodal cycle vertex!)
      let v : Fin (4 * r + 5) :=
        if h : u.val ≤ 2 * r - 3 then ⟨u.val + 2 * r, by omega⟩
        else ⟨u.val - 2 * r, by omega⟩
      have hvc : v.val < 4 * r + 1 := by dsimp [v]; unfold isFamCenter at hc; split_ifs <;> dsimp only <;> omega
      have hv_dist : famDist r u v = 2 * r := by
        rw [famDist_cyc_cyc huc hvc]
        dsimp [v]; unfold isFamCenter at hc; split_ifs <;> (dsimp only; unfold cycDist; omega)
      have hle : (graphSquare (G_family r)).edist u v ≤ (graphSquare (G_family r)).eccent u :=
        edist_le_eccent
      rw [graphSquare_edist_eq hconn, G_family_dist_eq r hr, hv_dist] at hle
      refine le_trans ?_ hle
      exact_mod_cast (show r ≤ (2 * r + 1) / 2 by omega)
  · -- u ∉ C(G²): max distance in G is 2r+1 or 2r+2, so eccent in G² is r + 1!
    apply le_antisymm
    · rw [eccent_le_iff]
      intro v
      rw [graphSquare_edist_eq hconn, G_family_dist_eq r hr]
      have hv := v.isLt
      have hle : famDist r u v ≤ 2 * r + 2 := by
        by_cases huc : u.val < 4 * r + 1 <;> by_cases hvc : v.val < 4 * r + 1
        · rw [famDist_cyc_cyc huc hvc]; unfold cycDist; omega
        · have hvcases : v.val = 4 * r + 1 ∨ v.val = 4 * r + 2 ∨ v.val = 4 * r + 3 ∨ v.val = 4 * r + 4 := by omega
          rcases hvcases with hv1 | hv2 | hv3 | hv4
          · rw [famDist_cyc_a1 huc hv1]; unfold cycDist; omega
          · rw [famDist_cyc_l1 huc hv2]; unfold cycDist; omega
          · rw [famDist_cyc_a2 huc hv3]; unfold cycDist; omega
          · rw [famDist_cyc_l2 huc hv4]; unfold cycDist; omega
        · rw [famDist_comm]
          have hucases : u.val = 4 * r + 1 ∨ u.val = 4 * r + 2 ∨ u.val = 4 * r + 3 ∨ u.val = 4 * r + 4 := by omega
          rcases hucases with hu1 | hu2 | hu3 | hu4
          · rw [famDist_cyc_a1 hvc hu1]; unfold cycDist; omega
          · rw [famDist_cyc_l1 hvc hu2]; unfold cycDist; omega
          · rw [famDist_cyc_a2 hvc hu3]; unfold cycDist; omega
          · rw [famDist_cyc_l2 hvc hu4]; unfold cycDist; omega
        · rw [famDist_ear_ear (by omega) (by omega)]
          have h5 : ∀ a b : Fin 4, earDist a b ≤ 5 := by decide
          have := h5 ⟨u.val - (4 * r + 1), by omega⟩ ⟨v.val - (4 * r + 1), by omega⟩
          omega
      exact_mod_cast (show (famDist r u v + 1) / 2 ≤ r + 1 by omega)
    · -- Witness v achieving famDist r u v ≥ 2 * r + 1
      unfold isFamCenter at hc
      push Not at hc
      have hle_wit : ∃ v : Fin (4 * r + 5), 2 * r + 1 ≤ famDist r u v := by
        by_cases h1 : u.val ≤ 2 * r
        · refine ⟨⟨4 * r + 4, by omega⟩, ?_⟩
          rw [famDist_cyc_l2 (by omega) rfl]; unfold cycDist; omega
        · by_cases h2 : u.val ≤ 4 * r
          · refine ⟨⟨4 * r + 2, by omega⟩, ?_⟩
            rw [famDist_cyc_l1 (by omega) rfl]; unfold cycDist; omega
          · have hucases : u.val = 4 * r + 1 ∨ u.val = 4 * r + 2 ∨ u.val = 4 * r + 3 ∨ u.val = 4 * r + 4 := by omega
            rcases hucases with hu1 | hu2 | hu3 | hu4
            · refine ⟨⟨2 * r + 1, by omega⟩, ?_⟩
              rw [famDist_comm, famDist_cyc_a1 (by simp; omega) hu1]; dsimp only; unfold cycDist; omega
            · refine ⟨⟨2 * r + 1, by omega⟩, ?_⟩
              rw [famDist_comm, famDist_cyc_l1 (by simp; omega) hu2]; dsimp only; unfold cycDist; omega
            · refine ⟨⟨2 * r - 1, by omega⟩, ?_⟩
              rw [famDist_comm, famDist_cyc_a2 (by simp; omega) hu3]; dsimp only; unfold cycDist; omega
            · refine ⟨⟨2 * r - 1, by omega⟩, ?_⟩
              rw [famDist_comm, famDist_cyc_l2 (by simp; omega) hu4]; dsimp only; unfold cycDist; omega
      obtain ⟨v, hv_ge⟩ := hle_wit
      have hle : (graphSquare (G_family r)).edist u v ≤ (graphSquare (G_family r)).eccent u :=
        edist_le_eccent
      rw [graphSquare_edist_eq hconn, G_family_dist_eq r hr] at hle
      refine le_trans ?_ hle
      exact_mod_cast (show r + 1 ≤ (famDist r u v + 1) / 2 by omega)

lemma G_family_square_radius_eq (r : ℕ) (hr : 2 ≤ r) :
    (graphSquare (G_family r)).radius = (r : ℕ∞) := by
  apply le_antisymm
  · calc (graphSquare (G_family r)).radius
        ≤ (graphSquare (G_family r)).eccent 0 := radius_le_eccent
      _ = r := by
        rw [G_family_square_eccent_eq r hr]
        have h0 : isFamCenter r 0 := Or.inl (by simp)
        simp [h0]
  · apply le_iInf
    intro u
    rw [G_family_square_eccent_eq r hr]
    split_ifs
    · exact le_rfl
    · exact_mod_cast Nat.le_succ r

theorem G_family_square_center_eq (r : ℕ) (hr : 2 ≤ r) :
    (graphSquare (G_family r)).center = {u : Fin (4 * r + 5) | isFamCenter r u} := by
  ext u
  rw [mem_center_iff, G_family_square_eccent_eq r hr, G_family_square_radius_eq r hr]
  simp only [Set.mem_ofPred_eq]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    intro heq
    have : r + 1 = r := Nat.cast_injective heq
    omega

theorem G_family_square_openNeighborhood_center (r : ℕ) (hr : 2 ≤ r) :
    openNeighborhood (graphSquare (G_family r)) (graphSquare (G_family r)).center =
      (Finset.univ : Finset (Fin (4 * r + 5))).erase ⟨2 * r, by omega⟩ := by
  classical
  have hconn := G_family_connected r hr
  ext v
  have hv := v.isLt
  simp only [openNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and,
    G_family_square_center_eq r hr, Set.mem_ofPred_eq, graphSquare_adj_iff_dist hconn,
    G_family_dist_eq r hr, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨u, huC, _, hd⟩ heq
    subst heq
    unfold isFamCenter at huC
    rw [famDist_cyc_cyc (by omega) (by simp; omega)] at hd
    dsimp only at hd
    unfold cycDist at hd
    omega
  · intro hne2r
    have hvalne : v.val ≠ 2 * r := fun h => hne2r (Fin.ext h)
    by_cases hv1 : v.val = 0
    · refine ⟨⟨1, by omega⟩, Or.inl (by dsimp only; omega), by intro h; simp [Fin.ext_iff, hv1] at h, ?_⟩
      rw [famDist_cyc_cyc (by dsimp only; omega) (by omega)]; dsimp only; unfold cycDist; omega
    · by_cases hv2 : v.val ≤ 2 * r - 3
      · refine ⟨⟨v.val - 1, by omega⟩, Or.inl (by dsimp only; omega), by intro h; simp [Fin.ext_iff] at h; omega, ?_⟩
        rw [famDist_cyc_cyc (by dsimp only; omega) (by omega)]; dsimp only; unfold cycDist; omega
      · by_cases hv3 : v.val ≤ 2 * r - 1
        · refine ⟨⟨2 * r - 3, by omega⟩, Or.inl (by dsimp only; omega), by intro h; simp [Fin.ext_iff] at h; omega, ?_⟩
          rw [famDist_cyc_cyc (by dsimp only; omega) (by omega)]; dsimp only; unfold cycDist; omega
        · by_cases hv4 : v.val ≤ 2 * r + 2
          · refine ⟨⟨2 * r + 3, by omega⟩, Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩,
              by intro h; simp [Fin.ext_iff] at h; omega, ?_⟩
            rw [famDist_cyc_cyc (by dsimp only; omega) (by omega)]; dsimp only; unfold cycDist; omega
          · by_cases hv5 : v.val < 4 * r
            · refine ⟨⟨v.val + 1, by omega⟩, Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩,
                by intro h; simp [Fin.ext_iff] at h, ?_⟩
              rw [famDist_cyc_cyc (by dsimp only; omega) (by omega)]; dsimp only; unfold cycDist; omega
            · by_cases hv6 : v.val = 4 * r
              · refine ⟨⟨4 * r - 1, by omega⟩, Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩,
                  by intro h; simp [Fin.ext_iff, hv6] at h; omega, ?_⟩
                rw [famDist_cyc_cyc (by dsimp only; omega) (by omega)]; dsimp only; unfold cycDist; omega
              · have hvcases : v.val = 4 * r + 1 ∨ v.val = 4 * r + 2 ∨ v.val = 4 * r + 3 ∨ v.val = 4 * r + 4 := by omega
                rcases hvcases with ha1 | hl1 | ha2 | hl2
                · refine ⟨⟨0, by omega⟩, Or.inl (by dsimp only; omega), by intro h; simp [Fin.ext_iff, ha1] at h, ?_⟩
                  rw [famDist_cyc_a1 (by dsimp only; omega) ha1]; dsimp only; unfold cycDist; omega
                · refine ⟨⟨0, by omega⟩, Or.inl (by dsimp only; omega), by intro h; simp [Fin.ext_iff, hl1] at h, ?_⟩
                  rw [famDist_cyc_l1 (by dsimp only; omega) hl1]; dsimp only; unfold cycDist; omega
                · refine ⟨⟨4 * r, by omega⟩, Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩,
                    by intro h; simp [Fin.ext_iff, ha2] at h, ?_⟩
                  rw [famDist_cyc_a2 (by dsimp only; omega) ha2]; dsimp only; unfold cycDist; omega
                · refine ⟨⟨4 * r, by omega⟩, Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩,
                    by intro h; simp [Fin.ext_iff, hl2] at h, ?_⟩
                  rw [famDist_cyc_l2 (by dsimp only; omega) hl2]; dsimp only; unfold cycDist; omega

theorem G_family_square_openNeighborhood_card (r : ℕ) (hr : 2 ≤ r) :
    (openNeighborhood (graphSquare (G_family r)) (graphSquare (G_family r)).center).card =
      4 * r + 4 := by
  rw [G_family_square_openNeighborhood_center r hr, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

theorem G_family_square_ecc_center (r : ℕ) (hr : 2 ≤ r) :
    ecc (graphSquare (G_family r)) (graphSquare (G_family r)).center = 2 := by
  classical
  have hconn := G_family_connected r hr
  let top : Fin (4 * r + 5) := ⟨2 * r, by omega⟩
  have htop_not : top ∉ (graphSquare (G_family r)).center := by
    rw [G_family_square_center_eq r hr]
    simp [isFamCenter, top]; omega
  have hSfin : (graphSquare (G_family r)).center.toFinset.Nonempty :=
    ⟨⟨0, by omega⟩, Set.mem_toFinset.mpr (by rw [G_family_square_center_eq r hr]; exact Or.inl (by simp))⟩
  have hdist_top : distToSet (graphSquare (G_family r)) top (graphSquare (G_family r)).center = 2 := by
    unfold distToSet
    simp only [hSfin, ↓reduceDIte]
    apply le_antisymm
    · have hmem : (⟨2 * r - 3, by omega⟩ : Fin (4 * r + 5)) ∈ (graphSquare (G_family r)).center.toFinset := by
        rw [Set.mem_toFinset, G_family_square_center_eq r hr]; exact Or.inl (by simp)
      calc _ ≤ (graphSquare (G_family r)).dist top ⟨2 * r - 3, by omega⟩ := by
            refine Finset.min'_le _ _ ?_
            exact Finset.mem_image.mpr ⟨_, hmem, rfl⟩
        _ = 2 := by
            rw [graphSquare_dist_eq hconn, G_family_dist_eq r hr,
              famDist_cyc_cyc (by simp [top]; omega) (by simp; omega)]
            dsimp [top]; unfold cycDist; omega
    · apply Finset.le_min'
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      have hsC : isFamCenter r s := by
        have := Set.mem_toFinset.mp hs
        rwa [G_family_square_center_eq r hr] at this
      rw [graphSquare_dist_eq hconn, G_family_dist_eq r hr]
      have hge3 : 3 ≤ famDist r top s := by
        unfold isFamCenter at hsC
        rw [famDist_cyc_cyc (by simp [top]; omega) (by omega)]
        dsimp [top]; unfold cycDist; omega
      omega
  unfold ecc
  have hcomp : (Finset.univ.filter fun v : Fin (4 * r + 5) =>
      v ∉ (graphSquare (G_family r)).center).Nonempty :=
    ⟨top, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop_not⟩⟩
  simp only [hcomp, ↓reduceDIte]
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    by_cases hvt : v = top
    · rw [hvt, hdist_top]
    · have hvN : v ∈ openNeighborhood (graphSquare (G_family r)) (graphSquare (G_family r)).center := by
        rw [G_family_square_openNeighborhood_center r hr]
        exact Finset.mem_erase.mpr ⟨hvt, Finset.mem_univ v⟩
      simp only [openNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hvN
      rcases hvN with ⟨s, hsC, hadj⟩
      unfold distToSet
      simp only [hSfin, ↓reduceDIte]
      have h1 : ((graphSquare (G_family r)).center.toFinset.image
          fun x => (graphSquare (G_family r)).dist v x).min' (Finset.Nonempty.image hSfin _) ≤
          (graphSquare (G_family r)).dist v s := by
        refine Finset.min'_le _ _ ?_
        exact Finset.mem_image.mpr ⟨s, Set.mem_toFinset.mpr hsC, rfl⟩
      have h2 : (graphSquare (G_family r)).dist v s ≤ 1 := by
        simpa using (graphSquare (G_family r)).dist_le hadj.symm.toWalk
      omega
  · calc 2 = distToSet (graphSquare (G_family r)) top (graphSquare (G_family r)).center := hdist_top.symm
      _ ≤ _ := by
        refine Finset.le_max' _ _ ?_
        exact Finset.mem_image.mpr ⟨top, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop_not⟩, rfl⟩

/-- **Infinite Family Refutation of Written on the Wall II — Conjecture 186 (August 8, 2005):**
For EVERY integer `r ≥ 2`, `G_family r` is a simple connected graph on `4r + 5` vertices with
`Ls(G_r) + b(G_r) ≤ 4r + 7 < 4r + 8 = |N_{G_r²}(C(G_r²))| + 2 · ecc_{G_r²}(C(G_r²))`. -/
theorem infinite_family_refutes_wowii_186 (r : ℕ) (hr : 2 ≤ r) :
    (G_family r).Connected ∧
    Ls (G_family r) + b (G_family r) <
      ((openNeighborhood (graphSquare (G_family r)) (graphSquare (G_family r)).center).card : ℝ) +
        2 * (ecc (graphSquare (G_family r)) (graphSquare (G_family r)).center : ℝ) := by
  refine ⟨G_family_connected r hr, ?_⟩
  rw [G_family_square_openNeighborhood_card r hr, G_family_square_ecc_center r hr]
  have hLs := G_family_Ls_le r hr
  have hb := G_family_b_le r hr
  push_cast
  linarith

end InfiniteFamily

end WOWII186
