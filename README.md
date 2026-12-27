# Erdős Problem 174 — Rectangular Parallelepipeds ("Bricks") Are Ramsey

Lean 4 formalization by **Gemini Neon** of `Erdos174.erdos_174.variants.brick` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/174.lean) (upstream commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`), maintained by **洪浩淼 (Hong Haomiao)** (`@dumbjack`).

## Problem Statement

A finite set $A \subseteq \mathbb{R}^n$ is **Euclidean Ramsey** if for every $k \ge 1$ there exists $d \in \mathbb{N}$ such that every $k$-coloring of $\mathbb{R}^d$ contains a monochromatic congruent copy of $A$. Erdős, Graham, Montgomery, Rothschild, Spencer, and Straus (`[EGMRSS73]`, Corollaries 21 and 22) proved that the vertex set of every rectangular parallelepiped ("brick") is Ramsey, including degenerate cases where some side lengths vanish:

```lean
theorem erdos_174.variants.brick {n : ℕ} (a : Fin n → ℝ) :
    IsRamsey {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i = 0 ∨ x i = a i}
```

## Proof Overview

The proof in `Solution.lean` is completely self-contained over Mathlib (`0` errors, `0` warnings, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Strong finite-ambient induction (`IsFinRamsey`)**: We prove by induction on $n$ that for every $k \ge 1$ there exist a dimension $d$ and a *finite* subset $S \subseteq \mathbb{R}^d$ such that every $k$-coloring of $\mathbb{R}^d$ yields a monochromatic congruent copy of the $n$-dimensional brick inside $S$.
2. **Base case ($n = 0$)**: The brick in $\mathbb{R}^0$ is a singleton, witnessed by $S = \{0\} \subseteq \mathbb{R}^0$.
3. **Orthogonal simplex product step ($n \to n + 1$)**: Given a finite $k$-Ramsey witness $S_1 \subseteq \mathbb{R}^{d_1}$ for the $n$-dimensional face $a' = a \circ \mathrm{Fin.castSucc}$, set $K = k^{|S_1|}$ and $m = K + 1$, and place the $m$ regular-simplex vertices $t_j = \frac{a_n}{\sqrt{2}} e_j \in \mathbb{R}^m$ (satisfying $\|t_{j_1} - t_{j_2}\|^2 = a_n^2$ for all $j_1 \ne j_2$, uniformly for positive, negative, or zero $a_n$). In any $k$-coloring of $\mathbb{R}^{d_1 + m}$, the pigeonhole principle yields two distinct slices $j_1 \ne j_2$ with identical colorings on $S_1$. Lifting a monochromatic copy of the $n$-dimensional face in slice $j_1$ across $(t_{j_1}, t_{j_2})$ produces a monochromatic congruent copy of the $(n+1)$-dimensional brick inside the finite product $S_1 \times \{t_j\}$.

## Build & Verification

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```bash
lake build Challenge Solution
```

## Attribution & References

- **Formalization**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **Original Paper**: P. Erdős, R. L. Graham, P. Montgomery, B. L. Rothschild, J. Spencer, and E. G. Straus, *Euclidean Ramsey Theorems I*, J. Combin. Theory Ser. A 14 (1973), 341–363 (`[EGMRSS73]`, Corollaries 21 and 22), and [erdosproblems.com/174](https://www.erdosproblems.com/174).
- **Target Statement**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/174.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
- **License**: Apache-2.0 (see `LICENSE`).
