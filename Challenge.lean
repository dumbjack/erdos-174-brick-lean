/-
Copyright 2026 The Formal Conjectures Authors.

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

*Source statement:*
- `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/174.lean`
  (commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
- [erdosproblems.com/174](https://www.erdosproblems.com/174)
- [EGMRSS73] Erdős, P., Graham, R. L., Montgomery, P., Rothschild, B. L., Spencer, J.,
  and Straus, E. G., *Euclidean Ramsey Theorems I*, J. Combin. Theory Ser. A 14 (1973),
  341–363 (Corollaries 21 and 22).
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

/--
Sets known to be Ramsey include vertices of $k$-dimensional rectangles [EGMRSS73].

This is the case of the vertices `{x | ∀ i, x i = 0 ∨ x i = a i}` of a rectangular
parallelepiped [EGMRSS73, Cor. 21]; some $a_i$ may be $0$ [EGMRSS73, Cor. 22].
-/
theorem erdos_174.variants.brick {n : ℕ} (a : Fin n → ℝ) :
    IsRamsey {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i = 0 ∨ x i = a i} := by
  sorry

end Erdos174
