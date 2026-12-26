module

public import Mathlib
public import Solution.Basic
public import Solution.AdmissiblePairs

@[expose] public section

namespace SnakeInBox

noncomputable def zemorBound (n : ℕ) : ℝ :=
  (1 : ℝ) + 2 ^ (n - 1) * (6 * n) / (6 * n + (1 / (6 * √6) * √n) - 7)

lemma zemorDenom_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 6 * (n : ℝ) + (1 / (6 * √6) * √(n : ℝ)) - 7 := by
  have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : 0 ≤ 1 / (6 * √6) * √(n : ℝ) := by positivity
  linarith

lemma zemorBound_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ zemorBound n := by
  unfold zemorBound
  have hden := zemorDenom_pos hn
  have hnum : (0 : ℝ) ≤ 2 ^ (n - 1) * (6 * (n : ℝ)) := by positivity
  have hdiv : 0 ≤ 2 ^ (n - 1) * (6 * (n : ℝ)) / (6 * (n : ℝ) + (1 / (6 * √6) * √(n : ℝ)) - 7) :=
    div_nonneg hnum hden.le
  linarith

private lemma coil_bound_small {n : ℕ} (D : CoilData n) (hn : 2 ≤ n) (hn216 : n ≤ 216) :
    (D.L : ℝ) ≤ zemorBound n := by
  unfold zemorBound
  have htriv : (((n - 1) * D.L : ℕ) : ℝ) ≤ ((n * 2 ^ (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast D.trivial_bound hn
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at htriv
  have hden_pos := zemorDenom_pos hn
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_le216 : (n : ℝ) ≤ 216 := by exact_mod_cast hn216
  have h6_pos : (0 : ℝ) < 6 * √6 := by positivity
  have hsqrt_le : √(n : ℝ) ≤ 6 * √6 := by
    have hsq : (n : ℝ) ≤ (6 * √6) ^ 2 := by
      have : (6 * √6) ^ 2 = 216 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6)]
        norm_num
      linarith
    calc √(n : ℝ) ≤ √((6 * √6) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 6 * √6 := Real.sqrt_sq h6_pos.le
  have hfrac_le : 1 / (6 * √6) * √(n : ℝ) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ h6_pos]
    simpa using hsqrt_le
  have hden_le : 6 * (n : ℝ) + (1 / (6 * √6) * √(n : ℝ)) - 7 ≤ 6 * ((n : ℝ) - 1) := by
    linarith
  have hL_le : (D.L : ℝ) ≤ 2 ^ (n - 1) * (6 * (n : ℝ)) / (6 * ((n : ℝ) - 1)) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 6 * ((n : ℝ) - 1))]
    nlinarith
  have hdiv_le : 2 ^ (n - 1) * (6 * (n : ℝ)) / (6 * ((n : ℝ) - 1)) ≤
      2 ^ (n - 1) * (6 * (n : ℝ)) / (6 * (n : ℝ) + (1 / (6 * √6) * √(n : ℝ)) - 7) := by
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  linarith

private lemma coil_bound_short {n : ℕ} (D : CoilData n) (hn217 : 217 ≤ n) (hL27 : D.L ≤ 27) :
    (D.L : ℝ) ≤ zemorBound n := by
  unfold zemorBound
  have hden_pos := zemorDenom_pos (by omega : 2 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge217 : (217 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn217
  have hsqrt_le_n : √(n : ℝ) ≤ (n : ℝ) := by
    calc √(n : ℝ) ≤ √((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
  have h6_ge1 : (1 : ℝ) ≤ 6 * √6 := by
    have : (1 : ℝ) ≤ √6 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hfrac_le : 1 / (6 * √6) * √(n : ℝ) ≤ (n : ℝ) := by
    have h1 : 1 / (6 * √6) ≤ (1 : ℝ) := by
      rw [div_le_one (by positivity)]; exact h6_ge1
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hden_le : 6 * (n : ℝ) + (1 / (6 * √6) * √(n : ℝ)) - 7 ≤ 7 * (n : ℝ) := by linarith
  have hpow : (64 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    have h6 : 6 ≤ n - 1 := by omega
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) h6
  have hdiv_ge : (26 : ℝ) ≤
      2 ^ (n - 1) * (6 * (n : ℝ)) / (6 * (n : ℝ) + (1 / (6 * √6) * √(n : ℝ)) - 7) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hL_r : (D.L : ℝ) ≤ 27 := by exact_mod_cast hL27
  linarith

private lemma coil_bound_large {n : ℕ} (D : CoilData n) (hn217 : 217 ≤ n) (hL28 : 28 ≤ D.L) :
    (D.L : ℝ) ≤ zemorBound n := by
  unfold zemorBound
  have hn2 : 2 ≤ n := by omega
  have hden_pos := zemorDenom_pos hn2
  have hn_ge217 : (217 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn217
  set H : ℕ := D.L / 14
  have hquad_nat := D.delta_quadratic_bound (by omega : 1 ≤ n) hL28
  have hquad : 3 * (n : ℝ) * (H : ℝ) ^ 2 ≤
      16 * (D.Delta : ℝ) ^ 2 + 192 * (H : ℝ) * (D.Delta : ℝ) := by
    exact_mod_cast hquad_nat
  -- Step 1: Extract √(3n) * H ≤ 4 * Δ + 24 * H
  have hsq : (√(3 * (n : ℝ)) * (H : ℝ)) ^ 2 ≤ (4 * (D.Delta : ℝ) + 24 * (H : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ))]
    nlinarith
  have hlin : √(3 * (n : ℝ)) * (H : ℝ) ≤ 4 * (D.Delta : ℝ) + 24 * (H : ℝ) := by
    have hnn : 0 ≤ 4 * (D.Delta : ℝ) + 24 * (H : ℝ) := by positivity
    nlinarith [sq_nonneg (4 * (D.Delta : ℝ) + 24 * (H : ℝ) - √(3 * (n : ℝ)) * (H : ℝ))]
  -- Step 2: Let c = (√(3n)/4 - 6)/14 > 0, get Δ ≥ c * (L - 13)
  set c : ℝ := (√(3 * (n : ℝ)) / 4 - 6) / 14
  have hsqrt3n_gt : (24 : ℝ) < √(3 * (n : ℝ)) := by
    have : (24 : ℝ) ^ 2 < 3 * (n : ℝ) := by linarith
    calc (24 : ℝ) = √((24 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < √(3 * (n : ℝ)) := Real.sqrt_lt_sqrt (by positivity) this
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hH_ge : ((D.L : ℝ) - 13) / 14 ≤ (H : ℝ) := by
    have hmod : D.L % 14 ≤ 13 := Nat.le_of_lt_succ (Nat.mod_lt D.L (by decide))
    have hdiv : 14 * H + D.L % 14 = D.L := Nat.div_add_mod D.L 14
    have hdiv_r : (14 * (H : ℝ) + ((D.L % 14 : ℕ) : ℝ)) = (D.L : ℝ) := by exact_mod_cast hdiv
    have hmod_r : ((D.L % 14 : ℕ) : ℝ) ≤ 13 := by exact_mod_cast hmod
    linarith
  have hDelta_ge : c * ((D.L : ℝ) - 13) ≤ (D.Delta : ℝ) := by
    have h1 : (H : ℝ) * (√(3 * (n : ℝ)) / 4 - 6) ≤ (D.Delta : ℝ) := by linarith
    have h2 : ((D.L : ℝ) - 13) / 14 * (√(3 * (n : ℝ)) / 4 - 6) ≤
        (H : ℝ) * (√(3 * (n : ℝ)) / 4 - 6) :=
      mul_le_mul_of_nonneg_right hH_ge (by linarith)
    have h3 : c * ((D.L : ℝ) - 13) = ((D.L : ℝ) - 13) / 14 * (√(3 * (n : ℝ)) / 4 - 6) := by
      dsimp [c]; ring
    linarith
  -- Step 3: Substitute Δ = 2 * n * 2^(n-1) - (2n - 2) * L
  have hDelta_eq := D.Delta_real hn2
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  rw [hpow] at hDelta_eq
  have hdenom_c_pos : 0 < 2 * (n : ℝ) - 2 + c := by linarith
  have hL_upper : (D.L : ℝ) ≤
      13 * c / (2 * (n : ℝ) - 2 + c) +
      (2 : ℝ) ^ (n - 1) * (2 * (n : ℝ)) / (2 * (n : ℝ) - 2 + c) := by
    rw [← add_div, le_div_iff₀ hdenom_c_pos]
    linarith
  -- Step 4: Show 13 * c / (2n - 2 + c) ≤ 1
  have h13c_le : 13 * c / (2 * (n : ℝ) - 2 + c) ≤ 1 := by
    rw [div_le_one hdenom_c_pos]
    have hsqrt_le : √(3 * (n : ℝ)) ≤ (n : ℝ) := by
      calc √(3 * (n : ℝ)) ≤ √((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq (by positivity)
    dsimp [c]
    linarith
  -- Step 5: Show 6n + (1/(6√6))√n - 7 ≤ 3 * (2n - 2 + c)
  have hden_cmp : 6 * (n : ℝ) + (1 / (6 * √6) * √(n : ℝ)) - 7 ≤ 3 * (2 * (n : ℝ) - 2 + c) := by
    have hsqrt6_pos : (0 : ℝ) < √6 := by positivity
    have h168_pos : (0 : ℝ) < 168 * √6 := by positivity
    have h27sqrt2 : (38 : ℝ) ≤ 27 * √2 := by
      have hsq2 : (38 : ℝ) ^ 2 ≤ (27 * √2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
        norm_num
      calc (38 : ℝ) = √((38 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √((27 * √2) ^ 2) := Real.sqrt_le_sqrt hsq2
        _ = 27 * √2 := Real.sqrt_sq (by positivity)
    have h48sqrt6 : 48 * √6 ≤ 10 * √(n : ℝ) := by
      have hsq6 : (48 * √6) ^ 2 ≤ (10 * √(n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6),
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))]
        linarith
      calc 48 * √6 = √((48 * √6) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √((10 * √(n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq6
        _ = 10 * √(n : ℝ) := Real.sqrt_sq (by positivity)
    have hkey : 48 * √6 ≤ (27 * √2 - 28) * √(n : ℝ) := by
      have : 10 * √(n : ℝ) ≤ (27 * √2 - 28) * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith
    have hmul_eq1 : 168 * √6 * (3 * (√(3 * (n : ℝ)) / 4) / 14) = 27 * √2 * √(n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have h63 : √6 * √3 = 3 * √2 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
        have : (6 : ℝ) * 3 = 3 ^ 2 * 2 := by norm_num
        rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      calc 168 * √6 * (3 * (√3 * √(n : ℝ) / 4) / 14)
          = 9 * (√6 * √3) * √(n : ℝ) := by ring
        _ = 9 * (3 * √2) * √(n : ℝ) := by rw [h63]
        _ = 27 * √2 * √(n : ℝ) := by ring
    have hmul_eq2 : 168 * √6 * (1 / (6 * √6) * √(n : ℝ)) = 28 * √(n : ℝ) := by
      field_simp [hsqrt6_pos.ne']
      ring
    have hscaled : 168 * √6 * (6 * (n : ℝ) + (1 / (6 * √6) * √(n : ℝ)) - 7) ≤
        168 * √6 * (3 * (2 * (n : ℝ) - 2 + c)) := by
      have hLHS : 168 * √6 * (6 * (n : ℝ) + (1 / (6 * √6) * √(n : ℝ)) - 7) =
          168 * √6 * (6 * (n : ℝ) - 7) + 28 * √(n : ℝ) := by
        linarith [hmul_eq2]
      have hRHS : 168 * √6 * (3 * (2 * (n : ℝ) - 2 + c)) =
          168 * √6 * (6 * (n : ℝ) - 6) + 27 * √2 * √(n : ℝ) - 216 * √6 := by
        dsimp [c]
        have h1 : 3 * (2 * (n : ℝ) - 2 + (√(3 * (n : ℝ)) / 4 - 6) / 14) =
            (6 * (n : ℝ) - 6) + 3 * (√(3 * (n : ℝ)) / 4) / 14 - 9 / 7 := by ring
        rw [h1]
        linarith [hmul_eq1]
      rw [hLHS, hRHS]
      linarith
    exact le_of_mul_le_mul_left hscaled h168_pos
  -- Step 6: Combine
  have hmain_div : (2 : ℝ) ^ (n - 1) * (2 * (n : ℝ)) / (2 * (n : ℝ) - 2 + c) ≤
      (2 : ℝ) ^ (n - 1) * (6 * (n : ℝ)) / (6 * (n : ℝ) + (1 / (6 * √6) * √(n : ℝ)) - 7) := by
    have heq : (2 : ℝ) ^ (n - 1) * (2 * (n : ℝ)) / (2 * (n : ℝ) - 2 + c) =
        (2 : ℝ) ^ (n - 1) * (6 * (n : ℝ)) / (3 * (2 * (n : ℝ) - 2 + c)) := by
      have hne : 2 * (n : ℝ) - 2 + c ≠ 0 := hdenom_c_pos.ne'
      field_simp [hne]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_cmp
  linarith

/-- Every coil in `Hypercube n` (`n ≥ 2`) has length at most Zémor's upper bound. -/
theorem coil_len_le_zemorBound {n : ℕ} (D : CoilData n) (hn : 2 ≤ n) :
    (D.L : ℝ) ≤ zemorBound n := by
  by_cases hn216 : n ≤ 216
  · exact coil_bound_small D hn hn216
  · by_cases hL27 : D.L ≤ 27
    · exact coil_bound_short D (by omega) hL27
    · exact coil_bound_large D (by omega) (by omega)

end SnakeInBox
