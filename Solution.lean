/-
Copyright 2026 洪浩淼 (Hong Haomiao) / Formalized by Gemini Neon.
Target statement adapted from google-deepmind/formal-conjectures
(Copyright 2026 The Formal Conjectures Authors).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 174 — Rectangular Parallelepipeds ("Bricks") Are Ramsey

Formalized in Lean 4 by **Gemini Neon** (maintained by 洪浩淼 / Hong Haomiao, `@dumbjack`).

## Mathematical Overview

We prove `Erdos174.erdos_174.variants.brick` ([EGMRSS73, Corollaries 21 and 22]): for every
`n : ℕ` and side-length vector `a : Fin n → ℝ` (allowing arbitrary real entries, including `0`),
the vertex set `{x : EuclideanSpace ℝ (Fin n) | ∀ i, x i = 0 ∨ x i = a i}` is Euclidean Ramsey.

We establish the stronger finite-ambient property `IsFinRamsey` by induction on `n`:
1. **Base case (`n = 0`)**: The brick in `ℝ⁰` is a singleton, witnessed in `ℝ⁰` by `{0}`.
2. **Product step (`n → n + 1`)**: Given a finite `k`-Ramsey witness `S₁ ⊆ ℝ^{d₁}` for the
   `n`-dimensional face `a' = a ∘ Fin.castSucc`, set `K = k ^ S₁.card` and consider the
   `K + 1` orthogonal simplex vertices `t j = (a (Fin.last n) / √2) • e_j ∈ ℝ^{K + 1}`.
   Any two distinct `t j₁, t j₂` satisfy `dist (t j₁) (t j₂) ^ 2 = (a (Fin.last n)) ^ 2`.
   In any `k`-coloring `c` of `ℝ^{d₁ + (K + 1)}`, there are `k ^ |S₁| = K` possible colorings of
   the slice `S₁`, so by the pigeonhole principle two distinct slices `j₁ ≠ j₂` receive the exact
   same coloring on `S₁`. Finding a monochromatic copy `p₁` of the `n`-dimensional face inside
   slice `j₁` and lifting each point `(x', x_n)` to `(p₁ x', if x_n = 0 then t j₁ else t j₂)`
   yields a monochromatic congruent copy of the `(n + 1)`-dimensional brick inside the finite
   product `S₁ × {t j}`.
-/

@[expose] public section

namespace Erdos174

/-- A finite set `A ⊆ ℝⁿ` is Ramsey if for every number `k ≥ 1` of colours there is a
dimension `d` such that every colouring of `ℝᵈ` with `k` colours has a monochromatic copy of
`A`. A copy of `A` is the image of a map `p : A → ℝᵈ` that preserves all distances. -/
def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

namespace BrickProof

/-- The vertex set of the rectangular parallelepiped determined by `a : Fin n → ℝ`. -/
def brickSet {n : ℕ} (a : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i = 0 ∨ x i = a i}

/-- Strong finite-ambient Ramsey property: for every `k ≥ 1`, there exist a dimension `d` and a
finite subset `S ⊆ ℝᵈ` such that every `k`-coloring of `ℝᵈ` has a monochromatic copy of `A`
contained in `S`. -/
def IsFinRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))),
    ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
      ∃ p : A → EuclideanSpace ℝ (Fin d),
        (∀ x, p x ∈ S) ∧
        Congruent (fun x : A ↦ (x : EuclideanSpace ℝ (Fin n))) p ∧
        ∃ i, ∀ x, c (p x) = i

lemma brickSet_finite {n : ℕ} (a : Fin n → ℝ) : (brickSet a).Finite := by
  let f : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) :=
    fun b ↦ WithLp.toLp 2 (fun i ↦ if b i then a i else 0)
  refine (Set.finite_range f).subset fun x hx ↦ ?_
  classical
  refine ⟨fun i ↦ decide (x i ≠ 0), ?_⟩
  ext i
  simp only [f]
  rcases hx i with h0 | ha
  · simp [h0]
  · by_cases h0 : x i = 0
    · simp [h0]
    · have ha0 : a i ≠ 0 := by rwa [← ha]
      simp [ha, ha0]

/-- Orthogonal concatenation of `u ∈ ℝ^{d₁}` and `v ∈ ℝ^{d₂}` in `ℝ^{d₁ + d₂}`. -/
noncomputable def combine {d₁ d₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  WithLp.toLp 2 (Fin.addCases u v)

lemma dist_sq_combine {d₁ d₂ : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin d₁)) (v₁ v₂ : EuclideanSpace ℝ (Fin d₂)) :
    dist (combine u₁ v₁) (combine u₂ v₂) ^ 2 = dist u₁ u₂ ^ 2 + dist v₁ v₂ ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [combine, Fin.addCases_left]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [combine, Fin.addCases_right]

/-- The `j`-th vertex `(r / √2) • e_j` of a regular simplex in `ℝ^m` with edge length `|r|`. -/
noncomputable def simplexVert (m : ℕ) (r : ℝ) (j : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ if i = j then r / Real.sqrt 2 else 0)

lemma dist_sq_simplexVert {m : ℕ} (r : ℝ) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    dist (simplexVert m r j₁) (simplexVert m r j₂) ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  have hterm : ∀ i : Fin m,
      dist (simplexVert m r j₁ i) (simplexVert m r j₂ i) ^ 2 =
        (if i = j₁ then (r / Real.sqrt 2) ^ 2 else 0) +
        (if i = j₂ then (r / Real.sqrt 2) ^ 2 else 0) := by
    intro i
    by_cases h1 : i = j₁
    · subst h1
      simp [simplexVert, hne, div_pow]
    · by_cases h2 : i = j₂
      · subst h2
        simp [simplexVert, h1, div_pow]
      · simp [simplexVert, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq2]
  ring

/-- Projection of `x ∈ ℝ^{n+1}` onto its first `n` coordinates. -/
noncomputable def initVec {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x i.castSucc)

lemma dist_sq_succ {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    dist x y ^ 2 = dist (initVec x) (initVec y) ^ 2 + (x (Fin.last n) - y (Fin.last n)) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_castSucc]
  simp [initVec, Real.dist_eq]

lemma brickSet_isFinRamsey : ∀ (n : ℕ) (a : Fin n → ℝ), IsFinRamsey (brickSet a)
  | 0, a => by
    intro k hk
    refine ⟨0, {0}, fun c ↦ ⟨fun _ ↦ 0, ?_, ?_, c 0, fun _ ↦ rfl⟩⟩
    · intro x
      simp
    · intro x y
      have hxy : x = y := by
        ext i
        exact Fin.elim0 i
      subst hxy
      simp
  | n + 1, a => by
    intro k hk
    let a' : Fin n → ℝ := fun i ↦ a i.castSucc
    let r : ℝ := a (Fin.last n)
    obtain ⟨d₁, S₁, hS₁⟩ := brickSet_isFinRamsey n a' k hk
    let K : ℕ := k ^ S₁.card
    let m : ℕ := K + 1
    classical
    let S : Finset (EuclideanSpace ℝ (Fin (d₁ + m))) :=
      S₁.biUnion (fun s ↦ Finset.univ.image (fun j : Fin m ↦ combine s (simplexVert m r j)))
    refine ⟨d₁ + m, S, fun c ↦ ?_⟩
    -- Map each simplex vertex `j : Fin m` to the induced `k`-coloring on the finite slice `S₁`.
    let Φ : Fin m → (↥S₁ → Fin k) := fun j s ↦ c (combine s.1 (simplexVert m r j))
    have hcard : Fintype.card (↥S₁ → Fin k) < Fintype.card (Fin m) := by
      simp [K, m]
    obtain ⟨j₁, j₂, hne, hΦ⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard
    -- Find a monochromatic copy of the `n`-dimensional face inside slice `j₁`.
    let c₁ : EuclideanSpace ℝ (Fin d₁) → Fin k := fun s ↦ c (combine s (simplexVert m r j₁))
    obtain ⟨p₁, hp₁S, hp₁cong, col, hp₁col⟩ := hS₁ c₁
    -- Lift `p₁` across the two identically colored slices `j₁` and `j₂`.
    let proj : brickSet a → brickSet a' := fun x ↦
      ⟨initVec x.1, fun i ↦ by
        simpa [initVec, a'] using x.2 i.castSucc⟩
    let p : brickSet a → EuclideanSpace ℝ (Fin (d₁ + m)) := fun x ↦
      combine (p₁ (proj x)) (if x.1 (Fin.last n) = 0 then simplexVert m r j₁ else simplexVert m r j₂)
    refine ⟨p, ?_, ?_, col, ?_⟩
    · intro x
      simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, p]
      refine ⟨p₁ (proj x), hp₁S (proj x), ?_⟩
      split_ifs
      · exact ⟨j₁, rfl⟩
      · exact ⟨j₂, rfl⟩
    · intro x y
      have hsq : dist (p x) (p y) ^ 2 = dist x.1 y.1 ^ 2 := by
        rw [dist_sq_combine, dist_sq_succ x.1 y.1]
        have hcong : dist (p₁ (proj x)) (p₁ (proj y)) = dist (initVec x.1) (initVec y.1) := by
          have hed := hp₁cong (proj x) (proj y)
          rw [edist_dist, edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg] at hed
          exact hed.symm
        rw [hcong]
        congr 1
        have hx := x.2 (Fin.last n)
        have hy := y.2 (Fin.last n)
        split_ifs with hx0 hy0 hy0
        · simp [hx0, hy0]
        · have hyr : y.1 (Fin.last n) = r := hy.resolve_left hy0
          rw [dist_sq_simplexVert r hne, hx0, hyr]; ring
        · have hxr : x.1 (Fin.last n) = r := hx.resolve_left hx0
          rw [dist_sq_simplexVert r hne.symm, hxr, hy0]; ring
        · have hxr : x.1 (Fin.last n) = r := hx.resolve_left hx0
          have hyr : y.1 (Fin.last n) = r := hy.resolve_left hy0
          rw [dist_self, hxr, hyr]; ring
      have hdist : dist x.1 y.1 = dist (p x) (p y) := by
        have hnonneg1 : 0 ≤ dist (p x) (p y) := dist_nonneg
        have hnonneg2 : 0 ≤ dist x.1 y.1 := dist_nonneg
        nlinarith [sq_nonneg (dist (p x) (p y) - dist x.1 y.1)]
      rw [edist_dist, edist_dist, hdist]
    · intro x
      simp only [p]
      split_ifs
      · exact hp₁col (proj x)
      · have heq := congrFun hΦ ⟨p₁ (proj x), hp₁S (proj x)⟩
        simpa [Φ, c₁] using heq.symm.trans (hp₁col (proj x))

end BrickProof

/--
Sets known to be Ramsey include vertices of $k$-dimensional rectangles [EGMRSS73].

This is the case of the vertices `{x | ∀ i, x i = 0 ∨ x i = a i}` of a rectangular
parallelepiped [EGMRSS73, Cor. 21]; some $a_i$ may be $0$ [EGMRSS73, Cor. 22].
-/
theorem erdos_174.variants.brick {n : ℕ} (a : Fin n → ℝ) :
    IsRamsey {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i = 0 ∨ x i = a i} := by
  refine ⟨BrickProof.brickSet_finite a, fun k hk ↦ ?_⟩
  obtain ⟨d, _, hS⟩ := BrickProof.brickSet_isFinRamsey n a k hk
  refine ⟨d, fun c ↦ ?_⟩
  obtain ⟨p, -, hcong, i, hi⟩ := hS c
  exact ⟨p, hcong, i, hi⟩

end Erdos174
