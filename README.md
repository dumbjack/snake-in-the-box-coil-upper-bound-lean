# Snake-in-the-Box: Zémor's Coil Upper Bound (Lean 4)

A complete, sorry-free Lean 4 formalization — **formalized by Gemini Neon** — of G. Zémor's (1997) upper bound on the length of the longest induced cycle (coil) in the $n$-dimensional hypercube $Q_n$, solving `SnakeInBox.coil_upper_bound` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Wikipedia/SnakeInTheBox.lean`).

## Main Theorem

```lean
theorem SnakeInBox.coil_upper_bound (n : ℕ) (hn : 2 ≤ n) :
    LongestCoilInTheBox n
      ≤ (1 : ℝ) + 2 ^ (n - 1) * (6 * n) / (6 * n + (1 / (6 * √6) * √n) - 7)
```

## Proof Overview

The proof combines Zémor's (1997) heavy-vertex / admissible-pair method with the clean weighting function from Byrnes–Harley–Spinu (2026, Lemma 5), refined to radius-3 heavy segments so that no square-counting step is needed:

1. **Hypercube & Coil Setup (`Solution/Basic.lean`)**: Extracts an indexed `ZMod L` representation (`CoilData`) from any induced cycle `IsCoilInGraphOfLength`, defines the complement $Y = V(Q_n) \setminus S$ and boundary/internal degrees $s(u), \delta(u)$, establishes $\Delta = \sum_{u \in Y} \delta(u) = n \cdot 2^n - (2n - 2) L$, and derives the baseline bound $(n - 1) L \le n \cdot 2^{n-1}$ (which already closes all $2 \le n \le 216$).
2. **Heavy Vertices & Disjoint Radius-3 Segments (`Solution/HeavySegments.lean`)**: Proves that every $K_{1,3}$ star in $Y$ satisfies $\sum_{i=0}^3 \delta(u_i) \ge n$, proves via exhaustive 10-star case analysis that every 7-edge segment along the coil contains a vertex with a heavy neighbor $x \in Y$ ($4 \delta(x) \ge n$) whose translate returns to $S$ within distance $1 \le k \le 3$, and partitions $S$ into $H = \lfloor L / 14 \rfloor$ pairwise vertex-disjoint radius-3 heavy segments.
3. **Admissible Pairs & Weighted Double Counting (`Solution/AdmissiblePairs.lean`)**: Counts ordered admissible pairs $(p, q)$ sharing the same heavy vertex $x_p = x_q$ ($H^2 \le K (J + 16 H)$ by Cauchy–Schwarz with $n K \le 4 \Delta$), constructs a $K_{1,3}$ star in $Y$ from each admissible pair with bounded multiplicities $\ell_3(u), \ell_4(u) \le s(u)$, and applies the integer weights $W_3(u) = 4 \delta(u)$, $W_4(u) = \max(4 \delta(u) - n, 0)$ to prove $3 J \le 4 \Delta$ and hence $3 n H^2 \le 16 \Delta^2 + 192 H \Delta$.
4. **Algebraic Closure (`Solution/Algebra.lean`, `Solution.lean`)**: Solves the quadratic inequality for $\Delta$ when $n \ge 217$ and $L \ge 28$, handles $2 \le n \le 216$ and $L \le 27$ directly, and closes `SnakeInBox.coil_upper_bound` via `Nat.sSup_mem`.

## Verification

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution` (2,238 lines across 5 modules)
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
- **Parity**: `set_option pp.all true` confirms 0 diff between `Challenge` and `Solution` across all 7 shared definitions and `SnakeInBox.coil_upper_bound`

```bash
lake build Challenge Solution
```

## References & Attribution

- **Formalization**: Completed by **Gemini Neon**
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) ([@dumbjack](https://github.com/dumbjack), `281856524+dumbjack@users.noreply.github.com`)
- **Problem Statement**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Wikipedia/SnakeInTheBox.lean`)
- **Original Papers**:
  - G. Zémor, *An upper bound on the size of the snake-in-the-box*, Combinatorica 17 (1997), 287–298.
  - K. M. Byrnes, E. T. Harley, F. Spinu, *Linear Programming Upper Bounds for the Coil-in-the-Box Problem*, arXiv:2610.36461 (2026).

## License

Apache-2.0
