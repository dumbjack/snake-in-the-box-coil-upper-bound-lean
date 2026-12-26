module

public import Mathlib
public import Solution.Basic
import Solution.Algebra

@[expose] public section

namespace SnakeInBox

/--
For $n \geq 2$, an upper bound on the maximal length of the longest coil in a box is given by
$$
1 + 2^{n-1}\frac{6n}{6n + \frac{1}{6\sqrt{6}}n^{\frac 1 2} - 7}
$$
(see [Ze97]). The case $n = 1$ is excluded since the right-hand side is negative there.
-/
theorem coil_upper_bound (n : ℕ) (hn : 2 ≤ n) : LongestCoilInTheBox n
    ≤ (1 : ℝ) + 2 ^ (n - 1) * (6 * n) / (6 * n + (1 / (6 * √6) * √n) - 7) := by
  change ((sSup {k : ℕ | ∃ (S : SimpleGraph.Subgraph (Hypercube n)),
      IsCoilInGraphOfLength (Hypercube n) S k} : ℕ) : ℝ) ≤ zemorBound n
  set S_len : Set ℕ := {k : ℕ | ∃ (S : SimpleGraph.Subgraph (Hypercube n)),
    IsCoilInGraphOfLength (Hypercube n) S k}
  by_cases hne : S_len.Nonempty
  · have hbdd : BddAbove S_len := by
      refine ⟨2 ^ n, ?_⟩
      rintro k ⟨G', hG'⟩
      obtain ⟨D, rfl⟩ := exists_coilData_of_isCoil hG'
      exact D.card_S_le
    have hmem : sSup S_len ∈ S_len := Nat.sSup_mem hne hbdd
    rcases hmem with ⟨G', hG'⟩
    obtain ⟨D, hDL⟩ := exists_coilData_of_isCoil hG'
    rw [← hDL]
    exact coil_len_le_zemorBound D hn
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    simpa using zemorBound_nonneg hn

end SnakeInBox
