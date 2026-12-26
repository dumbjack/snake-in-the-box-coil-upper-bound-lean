module

public import Mathlib
public import Solution.Basic

@[expose] public section

namespace SnakeInBox

open SimpleGraph symmDiff Finset

namespace CoilData

variable {n : ℕ} (D : CoilData n)

/-! ### Zémor Lemma 3.1: 3-leaf star in Y has total complement degree ≥ n -/

lemma star_delta_sum_ge {u₀ : Finset (Fin n)} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    n ≤ D.δ u₀ + D.δ (flip u₀ a) + D.δ (flip u₀ b) + D.δ (flip u₀ c) := by
  have hcoord : ∀ j : Fin n,
      1 ≤ (if flip u₀ j ∈ D.Y then 1 else 0) +
          (if flip (flip u₀ a) j ∈ D.Y then 1 else 0) +
          (if flip (flip u₀ b) j ∈ D.Y then 1 else 0) +
          (if flip (flip u₀ c) j ∈ D.Y then 1 else 0) := by
    intro j
    by_cases h0 : flip u₀ j ∈ D.Y
    · simp only [h0, ↓reduceIte]; omega
    · have h0S : flip u₀ j ∈ D.S := by rwa [D.mem_Y_iff, not_not] at h0
      obtain ⟨i, hi⟩ := (D.mem_S_iff _).mp h0S
      by_cases h1 : flip (flip u₀ a) j ∈ D.Y
      · simp only [h1, ↓reduceIte]; omega
      · by_cases h2 : flip (flip u₀ b) j ∈ D.Y
        · simp only [h2, ↓reduceIte]; omega
        · by_cases h3 : flip (flip u₀ c) j ∈ D.Y
          · simp only [h3, ↓reduceIte]; omega
          · exfalso
            have h1S : flip (D.v i) a ∈ D.S := by
              rw [hi, flip_comm]; rwa [D.mem_Y_iff, not_not] at h1
            have h2S : flip (D.v i) b ∈ D.S := by
              rw [hi, flip_comm]; rwa [D.mem_Y_iff, not_not] at h2
            have h3S : flip (D.v i) c ∈ D.S := by
              rw [hi, flip_comm]; rwa [D.mem_Y_iff, not_not] at h3
            rw [D.flip_mem_S_iff] at h1S h2S h3S
            rcases h1S with rfl | rfl <;> rcases h2S with rfl | rfl <;> rcases h3S with rfl | rfl <;>
              first | exact hab rfl | exact hac rfl | exact hbc rfl
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hcoord j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Finset.sum_add_distrib] at hsum
  simpa only [δ, Finset.card_filter] using hsum

lemma exists_heavy_of_star {u₀ : Finset (Fin n)} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    n ≤ 4 * D.δ u₀ ∨ n ≤ 4 * D.δ (flip u₀ a) ∨
    n ≤ 4 * D.δ (flip u₀ b) ∨ n ≤ 4 * D.δ (flip u₀ c) := by
  have h := D.star_delta_sum_ge (u₀ := u₀) hab hac hbc
  by_contra hnot
  push Not at hnot
  omega

/-! ### Helper identities for consecutive vertices along the coil -/

lemma v_add_two (i : ZMod D.L) : D.v (i + 2) = flip (flip (D.v i) (D.c i)) (D.c (i + 1)) := by
  calc D.v (i + 2) = D.v ((i + 1) + 1) := by ring_nf
    _ = flip (D.v (i + 1)) (D.c (i + 1)) := D.hc (i + 1)
    _ = flip (flip (D.v i) (D.c i)) (D.c (i + 1)) := by rw [D.hc i]

lemma v_add_three (i : ZMod D.L) :
    D.v (i + 3) = flip (flip (flip (D.v i) (D.c i)) (D.c (i + 1))) (D.c (i + 2)) := by
  calc D.v (i + 3) = D.v ((i + 2) + 1) := by ring_nf
    _ = flip (D.v (i + 2)) (D.c (i + 2)) := D.hc (i + 2)
    _ = _ := by rw [D.v_add_two i]

lemma v_add_eight_ne (hL9 : 9 ≤ D.L) (t : ZMod D.L) : D.v (t + 8) ≠ D.v t := by
  intro h
  have h1 : t + 8 = t := D.v_inj h
  have h2 : (8 : ZMod D.L) = 0 := by
    have := congrArg (· - t) h1; simpa using this
  have h3 : D.L ≤ 8 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 8 D.L).mp h2)
  omega

lemma v_add_eight_eq (t : ZMod D.L) :
    D.v (t + 8) =
      ((((((((D.v t ∆ {D.c t}) ∆ {D.c (t + 1)}) ∆ {D.c (t + 2)}) ∆ {D.c (t + 3)})
        ∆ {D.c (t + 4)}) ∆ {D.c (t + 5)}) ∆ {D.c (t + 6)}) ∆ {D.c (t + 7)}) := by
  have step : ∀ k : ZMod D.L, D.v (k + 1) = D.v k ∆ {D.c k} := fun k => D.hc k
  have h1 : D.v (t + 1) = D.v t ∆ {D.c t} := step t
  have h2 : D.v (t + 2) = D.v (t + 1) ∆ {D.c (t + 1)} := by
    have := step (t + 1); ring_nf at this ⊢; exact this
  have h3 : D.v (t + 3) = D.v (t + 2) ∆ {D.c (t + 2)} := by
    have := step (t + 2); ring_nf at this ⊢; exact this
  have h4 : D.v (t + 4) = D.v (t + 3) ∆ {D.c (t + 3)} := by
    have := step (t + 3); ring_nf at this ⊢; exact this
  have h5 : D.v (t + 5) = D.v (t + 4) ∆ {D.c (t + 4)} := by
    have := step (t + 4); ring_nf at this ⊢; exact this
  have h6 : D.v (t + 6) = D.v (t + 5) ∆ {D.c (t + 5)} := by
    have := step (t + 5); ring_nf at this ⊢; exact this
  have h7 : D.v (t + 7) = D.v (t + 6) ∆ {D.c (t + 6)} := by
    have := step (t + 6); ring_nf at this ⊢; exact this
  have h8 : D.v (t + 8) = D.v (t + 7) ∆ {D.c (t + 7)} := by
    have := step (t + 7); ring_nf at this ⊢; exact this
  rw [h8, h7, h6, h5, h4, h3, h2, h1]

private lemma flip_cancel_pairs4 (x : Finset (Fin n)) (a b c d : Fin n) :
    flip (flip (flip (flip (flip (flip (flip (flip x a) b) c) a) d) c) b) d = x := by
  rw [flip_comm _ c a, flip_comm _ b a, flip_flip]
  rw [flip_comm _ d c, flip_flip]
  rw [flip_comm _ b d, flip_flip, flip_flip]

private lemma flip_cancel_pairs4_shift (x : Finset (Fin n)) (a b c d : Fin n) :
    flip (flip (flip (flip (flip (flip (flip (flip x a) b) c) d) a) b) c) d = x := by
  rw [flip_comm _ d a, flip_comm _ c a, flip_comm _ b a, flip_flip]
  rw [flip_comm _ d b, flip_comm _ c b, flip_flip]
  rw [flip_comm _ d c, flip_flip, flip_flip]

private lemma flip_cancel_pairs4_cross (x : Finset (Fin n)) (a b c d : Fin n) :
    flip (flip (flip (flip (flip (flip (flip (flip x a) b) c) d) b) a) d) c = x := by
  rw [flip_comm _ d b, flip_comm _ c b, flip_flip]
  rw [flip_comm _ d a, flip_comm _ c a, flip_flip]
  rw [flip_flip, flip_flip]

/-! ### Good anchor in a 7-edge segment (Zémor Lemma 3.2 with radius 3) -/

def HasHeavyAnchor (i : ZMod D.L) : Prop :=
  ∃ ν : Fin n, flip (D.v i) ν ∈ D.Y ∧ n ≤ 4 * D.δ (flip (D.v i) ν) ∧
    ∃ k : ℤ, 1 ≤ |k| ∧ |k| ≤ 3 ∧ flip (D.v (i + (k : ZMod D.L))) ν ∈ D.S

private lemma zmod_add_sub_nat (t : ZMod D.L) (idx k : ℕ) (hk : k ≤ idx) :
    t + ((idx - k : ℕ) : ZMod D.L) = (t + (idx : ZMod D.L)) - (k : ZMod D.L) := by
  have h : ((idx - k : ℕ) : ZMod D.L) + (k : ZMod D.L) = (idx : ZMod D.L) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hk]
  rw [← h]; ring

private lemma heavy_of_forward_star (hL5 : 5 ≤ D.L) (t : ZMod D.L) (idx : ℕ)
    (hidx1 : 2 ≤ idx) (hidx2 : idx ≤ 5)
    (h1 : D.c (t + (idx + 2 : ℕ)) ≠ D.c (t + (idx - 2 : ℕ)))
    (h2 : D.c (t + (idx + 2 : ℕ)) ≠ D.c (t + (idx - 1 : ℕ)))
    (h3 : D.c (t + (idx : ℕ)) ≠ D.c (t + (idx + 3 : ℕ))) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 8 ∧ D.HasHeavyAnchor (t + (r : ZMod D.L)) := by
  set p : ZMod D.L := t + (idx : ZMod D.L)
  have hp_m2 : t + ((idx - 2 : ℕ) : ZMod D.L) = p - 2 := by
    simpa [p] using D.zmod_add_sub_nat t idx 2 (by omega)
  have hp_m1 : t + ((idx - 1 : ℕ) : ZMod D.L) = p - 1 := by
    simpa [p] using D.zmod_add_sub_nat t idx 1 (by omega)
  have hp_p2 : t + ((idx + 2 : ℕ) : ZMod D.L) = p + 2 := by push_cast; ring
  have hp_p3 : t + ((idx + 3 : ℕ) : ZMod D.L) = p + 3 := by push_cast; ring
  rw [hp_p2, hp_m2] at h1
  rw [hp_p2, hp_m1] at h2
  rw [hp_p3] at h3
  set a := D.c (p - 1)
  set b := D.c p
  set c := D.c (p + 1)
  set d := D.c (p + 2)
  have hab : a ≠ b := by
    have := D.c_ne_next (p - 1); rwa [sub_add_cancel] at this
  have hbc : b ≠ c := D.c_ne_next p
  have hac : a ≠ c := by
    have := D.c_ne_next2 hL5 (p - 1)
    have heq : p - 1 + 2 = p + 1 := by ring
    rwa [heq] at this
  have hbd : b ≠ d := D.c_ne_next2 hL5 p
  have hcd : c ≠ d := by
    have := D.c_ne_next (p + 1)
    have heq : p + 1 + 1 = p + 2 := by ring
    rwa [heq] at this
  set u₀ := flip (D.v p) d
  have hu1_eq : flip u₀ a = flip (D.v (p - 1)) d := by
    rw [show u₀ = flip (D.v p) d from rfl, flip_comm, ← D.v_sub_one p]
  have hu2_eq : flip u₀ b = flip (D.v (p + 1)) d := by
    rw [show u₀ = flip (D.v p) d from rfl, flip_comm, ← D.hc p]
  have hu3_eq : flip u₀ c = flip (D.v (p + 3)) b := by
    rw [show u₀ = flip (D.v p) d from rfl, D.v_add_three p]
    change flip (flip (D.v p) d) c = flip (flip (flip (flip (D.v p) b) c) d) b
    rw [flip_comm _ d b, flip_comm _ c b, flip_flip]
    rw [flip_comm _ c d]
  have hu0Y : u₀ ∈ D.Y := (D.flip_mem_Y_iff p d).mpr ⟨h2, hbd.symm⟩
  have hu1Y : flip u₀ a ∈ D.Y := by
    rw [hu1_eq, D.flip_mem_Y_iff]
    have hpm : p - 1 - 1 = p - 2 := by ring
    rw [hpm]
    exact ⟨h1, h2⟩
  have hu2Y : flip u₀ b ∈ D.Y := by
    rw [hu2_eq, D.flip_mem_Y_iff]
    have hpp : p + 1 - 1 = p := by ring
    rw [hpp]
    exact ⟨hbd.symm, hcd.symm⟩
  have hu3Y : flip u₀ c ∈ D.Y := by
    rw [hu3_eq, D.flip_mem_Y_iff]
    have hpp : p + 3 - 1 = p + 2 := by ring
    rw [hpp]
    exact ⟨hbd, h3⟩
  rcases D.exists_heavy_of_star (u₀ := u₀) hab hac hbc with hh0 | hh1 | hh2 | hh3
  · refine ⟨idx, by omega, by omega, d, hu0Y, hh0, 2, by norm_num, by norm_num, ?_⟩
    rw [D.flip_mem_S_iff]; right; simp [d, p]
  · refine ⟨idx - 1, by omega, by omega, d, ?_, ?_, 3, by norm_num, by norm_num, ?_⟩
    · rwa [hp_m1, ← hu1_eq]
    · rwa [hp_m1, ← hu1_eq]
    · rw [hp_m1, D.flip_mem_S_iff]; right
      have : p - 1 + (3 : ℤ) = p + 2 := by push_cast; ring
      rw [this]
  · refine ⟨idx + 1, by omega, by omega, d, ?_, ?_, 1, by norm_num, by norm_num, ?_⟩
    · have hpp : t + ((idx + 1 : ℕ) : ZMod D.L) = p + 1 := by push_cast; ring
      rwa [hpp, ← hu2_eq]
    · have hpp : t + ((idx + 1 : ℕ) : ZMod D.L) = p + 1 := by push_cast; ring
      rwa [hpp, ← hu2_eq]
    · rw [D.flip_mem_S_iff]; right
      have : t + ((idx + 1 : ℕ) : ZMod D.L) + (1 : ℤ) = p + 2 := by push_cast; ring
      rw [this]
  · refine ⟨idx + 3, by omega, by omega, b, ?_, ?_, -2, by norm_num, by norm_num, ?_⟩
    · rwa [hp_p3, ← hu3_eq]
    · rwa [hp_p3, ← hu3_eq]
    · rw [hp_p3, D.flip_mem_S_iff]; left
      have : p + 3 + ((-2 : ℤ) : ZMod D.L) - 1 = p := by push_cast; ring
      rw [this]

private lemma heavy_of_backward_star (hL5 : 5 ≤ D.L) (t : ZMod D.L) (idx : ℕ)
    (hidx1 : 4 ≤ idx) (hidx2 : idx ≤ 7)
    (h1 : D.c (t + (idx - 3 : ℕ)) ≠ D.c (t + (idx + 1 : ℕ)))
    (h2 : D.c (t + (idx - 3 : ℕ)) ≠ D.c (t + (idx : ℕ)))
    (h3 : D.c (t + (idx - 1 : ℕ)) ≠ D.c (t + (idx - 4 : ℕ))) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 8 ∧ D.HasHeavyAnchor (t + (r : ZMod D.L)) := by
  set p : ZMod D.L := t + (idx : ZMod D.L)
  have hp_m4 : t + ((idx - 4 : ℕ) : ZMod D.L) = p - 4 := by
    simpa [p] using D.zmod_add_sub_nat t idx 4 (by omega)
  have hp_m3 : t + ((idx - 3 : ℕ) : ZMod D.L) = p - 3 := by
    simpa [p] using D.zmod_add_sub_nat t idx 3 (by omega)
  have hp_m1 : t + ((idx - 1 : ℕ) : ZMod D.L) = p - 1 := by
    simpa [p] using D.zmod_add_sub_nat t idx 1 (by omega)
  have hp_p1 : t + ((idx + 1 : ℕ) : ZMod D.L) = p + 1 := by push_cast; ring
  rw [hp_m3, hp_p1] at h1
  rw [hp_m3] at h2
  rw [hp_m1, hp_m4] at h3
  set a := D.c p
  set b := D.c (p - 1)
  set c := D.c (p - 2)
  set d := D.c (p - 3)
  have hab : a ≠ b := by
    have := D.c_ne_next (p - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  have hbc : b ≠ c := by
    have := D.c_ne_next (p - 2)
    have heq : p - 2 + 1 = p - 1 := by ring
    rw [heq] at this; exact this.symm
  have hac : a ≠ c := by
    have := D.c_ne_next2 hL5 (p - 2)
    have heq : p - 2 + 2 = p := by ring
    rw [heq] at this; exact this.symm
  have hbd : b ≠ d := by
    have := D.c_ne_next2 hL5 (p - 3)
    have heq : p - 3 + 2 = p - 1 := by ring
    rw [heq] at this; exact this.symm
  have hcd : c ≠ d := by
    have := D.c_ne_next (p - 3)
    have heq : p - 3 + 1 = p - 2 := by ring
    rw [heq] at this; exact this.symm
  set u₀ := flip (D.v p) d
  have hu1_eq : flip u₀ a = flip (D.v (p + 1)) d := by
    rw [show u₀ = flip (D.v p) d from rfl, flip_comm, ← D.hc p]
  have hu2_eq : flip u₀ b = flip (D.v (p - 1)) d := by
    rw [show u₀ = flip (D.v p) d from rfl, flip_comm, ← D.v_sub_one p]
  have hu3_eq : flip u₀ c = flip (D.v (p - 3)) b := by
    have hvp : D.v p = D.v ((p - 3) + 3) := by ring_nf
    rw [show u₀ = flip (D.v p) d from rfl, hvp, D.v_add_three (p - 3)]
    have e1 : p - 3 + 1 = p - 2 := by ring
    have e2 : p - 3 + 2 = p - 1 := by ring
    rw [e1, e2]
    change flip (flip (flip (flip (flip (D.v (p - 3)) d) c) b) d) c = flip (D.v (p - 3)) b
    rw [flip_comm _ b d, flip_comm _ c d, flip_flip]
    rw [flip_comm _ b c, flip_flip]
  have hu0Y : u₀ ∈ D.Y := (D.flip_mem_Y_iff p d).mpr ⟨hbd.symm, h2⟩
  have hu1Y : flip u₀ a ∈ D.Y := by
    rw [hu1_eq, D.flip_mem_Y_iff]
    have hpp : p + 1 - 1 = p := by ring
    rw [hpp]
    exact ⟨h2, h1⟩
  have hu2Y : flip u₀ b ∈ D.Y := by
    rw [hu2_eq, D.flip_mem_Y_iff]
    have hpm : p - 1 - 1 = p - 2 := by ring
    rw [hpm]
    exact ⟨hcd.symm, hbd.symm⟩
  have hu3Y : flip u₀ c ∈ D.Y := by
    rw [hu3_eq, D.flip_mem_Y_iff]
    have hpm : p - 3 - 1 = p - 4 := by ring
    rw [hpm]
    exact ⟨h3, hbd⟩
  rcases D.exists_heavy_of_star (u₀ := u₀) hab hac hbc with hh0 | hh1 | hh2 | hh3
  · refine ⟨idx, by omega, by omega, d, hu0Y, hh0, -2, by norm_num, by norm_num, ?_⟩
    rw [D.flip_mem_S_iff]; left
    have : p + ((-2 : ℤ) : ZMod D.L) - 1 = p - 3 := by push_cast; ring
    rw [this]
  · refine ⟨idx + 1, by omega, by omega, d, ?_, ?_, -3, by norm_num, by norm_num, ?_⟩
    · rwa [hp_p1, ← hu1_eq]
    · rwa [hp_p1, ← hu1_eq]
    · rw [hp_p1, D.flip_mem_S_iff]; left
      have : p + 1 + ((-3 : ℤ) : ZMod D.L) - 1 = p - 3 := by push_cast; ring
      rw [this]
  · refine ⟨idx - 1, by omega, by omega, d, ?_, ?_, -1, by norm_num, by norm_num, ?_⟩
    · rwa [hp_m1, ← hu2_eq]
    · rwa [hp_m1, ← hu2_eq]
    · rw [hp_m1, D.flip_mem_S_iff]; left
      have : p - 1 + ((-1 : ℤ) : ZMod D.L) - 1 = p - 3 := by push_cast; ring
      rw [this]
  · refine ⟨idx - 3, by omega, by omega, b, ?_, ?_, 2, by norm_num, by norm_num, ?_⟩
    · rwa [hp_m3, ← hu3_eq]
    · rwa [hp_m3, ← hu3_eq]
    · rw [hp_m3, D.flip_mem_S_iff]; right
      have : p - 3 + (2 : ℤ) = p - 1 := by push_cast; ring
      rw [this]

private lemma heavy_of_special_star (hL5 : 5 ≤ D.L) (t : ZMod D.L) (idx : ℕ)
    (hidx1 : 2 ≤ idx) (hidx2 : idx ≤ 3)
    (heq : D.c (t + (idx : ℕ)) = D.c (t + (idx + 3 : ℕ)))
    (h1 : D.c (t + (idx + 2 : ℕ)) ≠ D.c (t + (idx - 2 : ℕ)))
    (h2 : D.c (t + (idx + 2 : ℕ)) ≠ D.c (t + (idx - 1 : ℕ)))
    (h3 : D.c (t + (idx + 1 : ℕ)) ≠ D.c (t + (idx + 4 : ℕ)))
    (h4 : D.c (t + (idx + 1 : ℕ)) ≠ D.c (t + (idx + 5 : ℕ)))
    (h5 : D.c (t + (idx - 1 : ℕ)) ≠ D.c (t + (idx + 4 : ℕ)))
    (h6 : D.c (t + (idx : ℕ)) ≠ D.c (t + (idx + 4 : ℕ))) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 8 ∧ D.HasHeavyAnchor (t + (r : ZMod D.L)) := by
  set p : ZMod D.L := t + (idx : ZMod D.L)
  have hp_m2 : t + ((idx - 2 : ℕ) : ZMod D.L) = p - 2 := by
    simpa [p] using D.zmod_add_sub_nat t idx 2 (by omega)
  have hp_m1 : t + ((idx - 1 : ℕ) : ZMod D.L) = p - 1 := by
    simpa [p] using D.zmod_add_sub_nat t idx 1 (by omega)
  have hp_p1 : t + ((idx + 1 : ℕ) : ZMod D.L) = p + 1 := by push_cast; ring
  have hp_p2 : t + ((idx + 2 : ℕ) : ZMod D.L) = p + 2 := by push_cast; ring
  have hp_p3 : t + ((idx + 3 : ℕ) : ZMod D.L) = p + 3 := by push_cast; ring
  have hp_p4 : t + ((idx + 4 : ℕ) : ZMod D.L) = p + 4 := by push_cast; ring
  have hp_p5 : t + ((idx + 5 : ℕ) : ZMod D.L) = p + 5 := by push_cast; ring
  rw [hp_p3] at heq
  rw [hp_p2, hp_m2] at h1
  rw [hp_p2, hp_m1] at h2
  rw [hp_p1, hp_p4] at h3
  rw [hp_p1, hp_p5] at h4
  rw [hp_m1, hp_p4] at h5
  rw [hp_p4] at h6
  set a := D.c (p - 1)
  set b := D.c p
  set c := D.c (p + 1)
  set d := D.c (p + 2)
  set e := D.c (p + 4)
  have hab : a ≠ b := by
    have := D.c_ne_next (p - 1); rwa [sub_add_cancel] at this
  have hbd : b ≠ d := D.c_ne_next2 hL5 p
  have hcd : c ≠ d := by
    have := D.c_ne_next (p + 1)
    have hq : p + 1 + 1 = p + 2 := by ring
    rwa [hq] at this
  set u₀ := flip (D.v p) d
  have hu1_eq : flip u₀ a = flip (D.v (p - 1)) d := by
    rw [show u₀ = flip (D.v p) d from rfl, flip_comm, ← D.v_sub_one p]
  have hu2_eq : flip u₀ b = flip (D.v (p + 1)) d := by
    rw [show u₀ = flip (D.v p) d from rfl, flip_comm, ← D.hc p]
  have hu3_eq : flip u₀ e = flip (D.v (p + 5)) c := by
    have hv5 : D.v (p + 5) =
        flip (flip (flip (flip (flip (D.v p) b) c) d) (D.c (p + 3))) e := by
      have s1 : D.v (p + 1) = flip (D.v p) b := D.hc p
      have s2 : D.v (p + 2) = flip (D.v (p + 1)) c := by
        have := D.hc (p + 1)
        have hq : p + 1 + 1 = p + 2 := by ring
        rw [hq] at this; exact this
      have s3 : D.v (p + 3) = flip (D.v (p + 2)) d := by
        have := D.hc (p + 2)
        have hq : p + 2 + 1 = p + 3 := by ring
        rw [hq] at this; exact this
      have s4 : D.v (p + 4) = flip (D.v (p + 3)) (D.c (p + 3)) := by
        have := D.hc (p + 3)
        have hq : p + 3 + 1 = p + 4 := by ring
        rw [hq] at this; exact this
      have s5 : D.v (p + 5) = flip (D.v (p + 4)) e := by
        have := D.hc (p + 4)
        have hq : p + 4 + 1 = p + 5 := by ring
        rw [hq] at this; exact this
      rw [s5, s4, s3, s2, s1]
    rw [show u₀ = flip (D.v p) d from rfl, hv5, ← heq]
    rw [flip_comm _ d b, flip_comm _ c b, flip_flip]
    rw [flip_comm _ e c, flip_comm _ d c, flip_flip]
  have hu0Y : u₀ ∈ D.Y := (D.flip_mem_Y_iff p d).mpr ⟨h2, hbd.symm⟩
  have hu1Y : flip u₀ a ∈ D.Y := by
    rw [hu1_eq, D.flip_mem_Y_iff]
    have hpm : p - 1 - 1 = p - 2 := by ring
    rw [hpm]
    exact ⟨h1, h2⟩
  have hu2Y : flip u₀ b ∈ D.Y := by
    rw [hu2_eq, D.flip_mem_Y_iff]
    have hpp : p + 1 - 1 = p := by ring
    rw [hpp]
    exact ⟨hbd.symm, hcd.symm⟩
  have hu3Y : flip u₀ e ∈ D.Y := by
    rw [hu3_eq, D.flip_mem_Y_iff]
    have hpp : p + 5 - 1 = p + 4 := by ring
    rw [hpp]
    exact ⟨h3, h4⟩
  rcases D.exists_heavy_of_star (u₀ := u₀) hab h5 h6 with hh0 | hh1 | hh2 | hh3
  · refine ⟨idx, by omega, by omega, d, hu0Y, hh0, 2, by norm_num, by norm_num, ?_⟩
    rw [D.flip_mem_S_iff]; right; simp [d, p]
  · refine ⟨idx - 1, by omega, by omega, d, ?_, ?_, 3, by norm_num, by norm_num, ?_⟩
    · rwa [hp_m1, ← hu1_eq]
    · rwa [hp_m1, ← hu1_eq]
    · rw [hp_m1, D.flip_mem_S_iff]; right
      have : p - 1 + (3 : ℤ) = p + 2 := by push_cast; ring
      rw [this]
  · refine ⟨idx + 1, by omega, by omega, d, ?_, ?_, 1, by norm_num, by norm_num, ?_⟩
    · rwa [hp_p1, ← hu2_eq]
    · rwa [hp_p1, ← hu2_eq]
    · rw [hp_p1, D.flip_mem_S_iff]; right
      have : p + 1 + (1 : ℤ) = p + 2 := by push_cast; ring
      rw [this]
  · refine ⟨idx + 5, by omega, by omega, c, ?_, ?_, -3, by norm_num, by norm_num, ?_⟩
    · rwa [hp_p5, ← hu3_eq]
    · rwa [hp_p5, ← hu3_eq]
    · rw [hp_p5, D.flip_mem_S_iff]; left
      have : p + 5 + ((-3 : ℤ) : ZMod D.L) - 1 = p + 1 := by push_cast; ring
      rw [this]

/-- Zémor Lemma 3.2 (radius-3 refinement): for `L ≥ 9`, every 7-edge segment `v(t+1)..v(t+8)`
contains a vertex with a good heavy anchor of radius ≤ 3. -/
lemma exists_heavy_in_seven_edges (hL9 : 9 ≤ D.L) (t : ZMod D.L) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 8 ∧ D.HasHeavyAnchor (t + (r : ZMod D.L)) := by
  have hL5 : 5 ≤ D.L := by omega
  have hL7 : 7 ≤ D.L := by omega
  by_cases hF2 : D.c (t + (4 : ℕ)) ≠ D.c (t + (0 : ℕ)) ∧
      D.c (t + (4 : ℕ)) ≠ D.c (t + (1 : ℕ)) ∧ D.c (t + (2 : ℕ)) ≠ D.c (t + (5 : ℕ))
  · exact D.heavy_of_forward_star hL5 t 2 (by omega) (by omega) hF2.1 hF2.2.1 hF2.2.2
  by_cases hF3 : D.c (t + (5 : ℕ)) ≠ D.c (t + (1 : ℕ)) ∧
      D.c (t + (5 : ℕ)) ≠ D.c (t + (2 : ℕ)) ∧ D.c (t + (3 : ℕ)) ≠ D.c (t + (6 : ℕ))
  · exact D.heavy_of_forward_star hL5 t 3 (by omega) (by omega) hF3.1 hF3.2.1 hF3.2.2
  by_cases hF4 : D.c (t + (6 : ℕ)) ≠ D.c (t + (2 : ℕ)) ∧
      D.c (t + (6 : ℕ)) ≠ D.c (t + (3 : ℕ)) ∧ D.c (t + (4 : ℕ)) ≠ D.c (t + (7 : ℕ))
  · exact D.heavy_of_forward_star hL5 t 4 (by omega) (by omega) hF4.1 hF4.2.1 hF4.2.2
  by_cases hF5 : D.c (t + (7 : ℕ)) ≠ D.c (t + (3 : ℕ)) ∧
      D.c (t + (7 : ℕ)) ≠ D.c (t + (4 : ℕ)) ∧ D.c (t + (5 : ℕ)) ≠ D.c (t + (8 : ℕ))
  · exact D.heavy_of_forward_star hL5 t 5 (by omega) (by omega) hF5.1 hF5.2.1 hF5.2.2
  by_cases hB4 : D.c (t + (1 : ℕ)) ≠ D.c (t + (5 : ℕ)) ∧
      D.c (t + (1 : ℕ)) ≠ D.c (t + (4 : ℕ)) ∧ D.c (t + (3 : ℕ)) ≠ D.c (t + (0 : ℕ))
  · exact D.heavy_of_backward_star hL5 t 4 (by omega) (by omega) hB4.1 hB4.2.1 hB4.2.2
  by_cases hB5 : D.c (t + (2 : ℕ)) ≠ D.c (t + (6 : ℕ)) ∧
      D.c (t + (2 : ℕ)) ≠ D.c (t + (5 : ℕ)) ∧ D.c (t + (4 : ℕ)) ≠ D.c (t + (1 : ℕ))
  · exact D.heavy_of_backward_star hL5 t 5 (by omega) (by omega) hB5.1 hB5.2.1 hB5.2.2
  by_cases hB6 : D.c (t + (3 : ℕ)) ≠ D.c (t + (7 : ℕ)) ∧
      D.c (t + (3 : ℕ)) ≠ D.c (t + (6 : ℕ)) ∧ D.c (t + (5 : ℕ)) ≠ D.c (t + (2 : ℕ))
  · exact D.heavy_of_backward_star hL5 t 6 (by omega) (by omega) hB6.1 hB6.2.1 hB6.2.2
  by_cases hB7 : D.c (t + (4 : ℕ)) ≠ D.c (t + (8 : ℕ)) ∧
      D.c (t + (4 : ℕ)) ≠ D.c (t + (7 : ℕ)) ∧ D.c (t + (6 : ℕ)) ≠ D.c (t + (3 : ℕ))
  · exact D.heavy_of_backward_star hL5 t 7 (by omega) (by omega) hB7.1 hB7.2.1 hB7.2.2
  by_cases hS2 : D.c (t + (2 : ℕ)) = D.c (t + (5 : ℕ)) ∧
      D.c (t + (4 : ℕ)) ≠ D.c (t + (0 : ℕ)) ∧ D.c (t + (4 : ℕ)) ≠ D.c (t + (1 : ℕ)) ∧
      D.c (t + (3 : ℕ)) ≠ D.c (t + (6 : ℕ)) ∧ D.c (t + (3 : ℕ)) ≠ D.c (t + (7 : ℕ)) ∧
      D.c (t + (1 : ℕ)) ≠ D.c (t + (6 : ℕ)) ∧ D.c (t + (2 : ℕ)) ≠ D.c (t + (6 : ℕ))
  · exact D.heavy_of_special_star hL5 t 2 (by omega) (by omega)
      hS2.1 hS2.2.1 hS2.2.2.1 hS2.2.2.2.1 hS2.2.2.2.2.1 hS2.2.2.2.2.2.1 hS2.2.2.2.2.2.2
  by_cases hS3 : D.c (t + (3 : ℕ)) = D.c (t + (6 : ℕ)) ∧
      D.c (t + (5 : ℕ)) ≠ D.c (t + (1 : ℕ)) ∧ D.c (t + (5 : ℕ)) ≠ D.c (t + (2 : ℕ)) ∧
      D.c (t + (4 : ℕ)) ≠ D.c (t + (7 : ℕ)) ∧ D.c (t + (4 : ℕ)) ≠ D.c (t + (8 : ℕ)) ∧
      D.c (t + (2 : ℕ)) ≠ D.c (t + (7 : ℕ)) ∧ D.c (t + (3 : ℕ)) ≠ D.c (t + (7 : ℕ))
  · exact D.heavy_of_special_star hL5 t 3 (by omega) (by omega)
      hS3.1 hS3.2.1 hS3.2.2.1 hS3.2.2.2.1 hS3.2.2.2.2.1 hS3.2.2.2.2.2.1 hS3.2.2.2.2.2.2
  exfalso
  set c0 := D.c t
  set c1 := D.c (t + 1)
  set c2 := D.c (t + 2)
  set c3 := D.c (t + 3)
  set c4 := D.c (t + 4)
  set c5 := D.c (t + 5)
  set c6 := D.c (t + 6)
  set c7 := D.c (t + 7)
  set c8 := D.c (t + 8)
  have ne_step : ∀ k : ZMod D.L, D.c k ≠ D.c (k + 1) := D.c_ne_next
  have ne01 : c0 ≠ c1 := ne_step t
  have ne12 : c1 ≠ c2 := by have := ne_step (t + 1); rwa [show t + 1 + 1 = t + 2 by ring] at this
  have ne23 : c2 ≠ c3 := by have := ne_step (t + 2); rwa [show t + 2 + 1 = t + 3 by ring] at this
  have ne34 : c3 ≠ c4 := by have := ne_step (t + 3); rwa [show t + 3 + 1 = t + 4 by ring] at this
  have ne45 : c4 ≠ c5 := by have := ne_step (t + 4); rwa [show t + 4 + 1 = t + 5 by ring] at this
  have ne56 : c5 ≠ c6 := by have := ne_step (t + 5); rwa [show t + 5 + 1 = t + 6 by ring] at this
  have ne67 : c6 ≠ c7 := by have := ne_step (t + 6); rwa [show t + 6 + 1 = t + 7 by ring] at this
  have ne78 : c7 ≠ c8 := by have := ne_step (t + 7); rwa [show t + 7 + 1 = t + 8 by ring] at this
  have ne02 : c0 ≠ c2 := D.c_ne_next2 hL5 t
  have ne13 : c1 ≠ c3 := by
    have := D.c_ne_next2 hL5 (t + 1); rwa [show t + 1 + 2 = t + 3 by ring] at this
  have ne24 : c2 ≠ c4 := by
    have := D.c_ne_next2 hL5 (t + 2); rwa [show t + 2 + 2 = t + 4 by ring] at this
  have ne35 : c3 ≠ c5 := by
    have := D.c_ne_next2 hL5 (t + 3); rwa [show t + 3 + 2 = t + 5 by ring] at this
  have ne46 : c4 ≠ c6 := by
    have := D.c_ne_next2 hL5 (t + 4); rwa [show t + 4 + 2 = t + 6 by ring] at this
  have ne57 : c5 ≠ c7 := by
    have := D.c_ne_next2 hL5 (t + 5); rwa [show t + 5 + 2 = t + 7 by ring] at this
  have ne68 : c6 ≠ c8 := by
    have := D.c_ne_next2 hL5 (t + 6); rwa [show t + 6 + 2 = t + 8 by ring] at this
  have nr0 : c0 = c3 → c1 ≠ c4 := fun h1 h2 => D.not_two_repeat_three hL7 t h1 h2
  have nr1 : c1 = c4 → c2 ≠ c5 := fun h1 h2 => by
    have := D.not_two_repeat_three hL7 (t + 1)
    rw [show t + 1 + 3 = t + 4 by ring, show t + 1 + 1 = t + 2 by ring,
        show t + 1 + 4 = t + 5 by ring] at this
    exact this h1 h2
  have nr2 : c2 = c5 → c3 ≠ c6 := fun h1 h2 => by
    have := D.not_two_repeat_three hL7 (t + 2)
    rw [show t + 2 + 3 = t + 5 by ring, show t + 2 + 1 = t + 3 by ring,
        show t + 2 + 4 = t + 6 by ring] at this
    exact this h1 h2
  have nr3 : c3 = c6 → c4 ≠ c7 := fun h1 h2 => by
    have := D.not_two_repeat_three hL7 (t + 3)
    rw [show t + 3 + 3 = t + 6 by ring, show t + 3 + 1 = t + 4 by ring,
        show t + 3 + 4 = t + 7 by ring] at this
    exact this h1 h2
  have nr4 : c4 = c7 → c5 ≠ c8 := fun h1 h2 => by
    have := D.not_two_repeat_three hL7 (t + 4)
    rw [show t + 4 + 3 = t + 7 by ring, show t + 4 + 1 = t + 5 by ring,
        show t + 4 + 4 = t + 8 by ring] at this
    exact this h1 h2
  have no8a : ¬(c0 = c3 ∧ c2 = c5 ∧ c1 = c6 ∧ c4 = c7) := by
    rintro ⟨e1, e2, e3, e4⟩
    have hv := D.v_add_eight_eq t
    change D.v (t + 8) = flip (flip (flip (flip (flip (flip (flip (flip (D.v t) c0) c1) c2) c3) c4) c5) c6) c7 at hv
    rw [← e1, ← e2, ← e3, ← e4, flip_cancel_pairs4] at hv
    exact D.v_add_eight_ne hL9 t hv
  have no8b : ¬(c0 = c4 ∧ c1 = c5 ∧ c2 = c6 ∧ c3 = c7) := by
    rintro ⟨e1, e2, e3, e4⟩
    have hv := D.v_add_eight_eq t
    change D.v (t + 8) = flip (flip (flip (flip (flip (flip (flip (flip (D.v t) c0) c1) c2) c3) c4) c5) c6) c7 at hv
    rw [← e1, ← e2, ← e3, ← e4, flip_cancel_pairs4_shift] at hv
    exact D.v_add_eight_ne hL9 t hv
  have no8c : ¬(c0 = c5 ∧ c1 = c4 ∧ c2 = c7 ∧ c3 = c6) := by
    rintro ⟨e1, e2, e3, e4⟩
    have hv := D.v_add_eight_eq t
    change D.v (t + 8) = flip (flip (flip (flip (flip (flip (flip (flip (D.v t) c0) c1) c2) c3) c4) c5) c6) c7 at hv
    rw [← e1, ← e2, ← e3, ← e4, flip_cancel_pairs4_cross] at hv
    exact D.v_add_eight_ne hL9 t hv
  have no8d : ¬(c1 = c4 ∧ c3 = c6 ∧ c2 = c7 ∧ c5 = c8) := by
    rintro ⟨e1, e2, e3, e4⟩
    have hv := D.v_add_eight_eq (t + 1)
    rw [show t + 1 + 1 = t + 2 by ring, show t + 1 + 2 = t + 3 by ring,
        show t + 1 + 3 = t + 4 by ring, show t + 1 + 4 = t + 5 by ring,
        show t + 1 + 5 = t + 6 by ring, show t + 1 + 6 = t + 7 by ring,
        show t + 1 + 7 = t + 8 by ring] at hv
    change D.v (t + 1 + 8) = flip (flip (flip (flip (flip (flip (flip (flip (D.v (t + 1)) c1) c2) c3) c4) c5) c6) c7) c8 at hv
    rw [← e1, ← e2, ← e3, ← e4, flip_cancel_pairs4] at hv
    exact D.v_add_eight_ne hL9 (t + 1) hv
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at hF2 hF3 hF4 hF5 hB4 hB5 hB6 hB7 hS2 hS3
  change ¬(c4 ≠ c0 ∧ c4 ≠ c1 ∧ c2 ≠ c5) at hF2
  change ¬(c5 ≠ c1 ∧ c5 ≠ c2 ∧ c3 ≠ c6) at hF3
  change ¬(c6 ≠ c2 ∧ c6 ≠ c3 ∧ c4 ≠ c7) at hF4
  change ¬(c7 ≠ c3 ∧ c7 ≠ c4 ∧ c5 ≠ c8) at hF5
  change ¬(c1 ≠ c5 ∧ c1 ≠ c4 ∧ c3 ≠ c0) at hB4
  change ¬(c2 ≠ c6 ∧ c2 ≠ c5 ∧ c4 ≠ c1) at hB5
  change ¬(c3 ≠ c7 ∧ c3 ≠ c6 ∧ c5 ≠ c2) at hB6
  change ¬(c4 ≠ c8 ∧ c4 ≠ c7 ∧ c6 ≠ c3) at hB7
  change ¬(c2 = c5 ∧ c4 ≠ c0 ∧ c4 ≠ c1 ∧ c3 ≠ c6 ∧ c3 ≠ c7 ∧ c1 ≠ c6 ∧ c2 ≠ c6) at hS2
  change ¬(c3 = c6 ∧ c5 ≠ c1 ∧ c5 ≠ c2 ∧ c4 ≠ c7 ∧ c4 ≠ c8 ∧ c2 ≠ c7 ∧ c3 ≠ c7) at hS3
  grind

/-! ### Block partition into `H = L / 14` pairwise vertex-disjoint heavy segments -/

structure HeavySeg (D : CoilData n) where
  o : ZMod D.L
  ν : Fin n
  hxY : flip (D.v o) ν ∈ D.Y
  hheavy : n ≤ 4 * D.δ (flip (D.v o) ν)
  sgn : ℤ
  hsgn : sgn = 1 ∨ sgn = -1
  k : ℕ
  hk1 : 1 ≤ k
  hk3 : k ≤ 3
  hX_S : flip (D.v (o + (sgn * (k : ℤ) : ZMod D.L))) ν ∈ D.S
  hmin : ∀ m : ℕ, 1 ≤ m → m < k → flip (D.v (o + (sgn * (m : ℤ) : ZMod D.L))) ν ∈ D.Y

def HeavySeg.x {D : CoilData n} (σ : HeavySeg D) : Finset (Fin n) :=
  flip (D.v σ.o) σ.ν

lemma exists_heavySeg_of_anchor {i : ZMod D.L} (h : D.HasHeavyAnchor i) :
    ∃ σ : HeavySeg D, σ.o = i := by
  rcases h with ⟨ν, hxY, hheavy, k0, hk0_1, hk0_3, hk0_S⟩
  have hcase : (∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ flip (D.v (i + (m : ZMod D.L))) ν ∈ D.S) ∨
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ flip (D.v (i + ((- (m : ℤ)) : ZMod D.L))) ν ∈ D.S) := by
    by_cases hpos : 0 < k0
    · left
      have hle : k0 ≤ 3 := by
        have := abs_of_pos hpos; omega
      refine ⟨k0.toNat, by omega, by omega, ?_⟩
      have : ((k0.toNat : ℕ) : ZMod D.L) = (k0 : ZMod D.L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rwa [this]
    · right
      have hneg : k0 < 0 := by
        by_contra hc
        have : k0 = 0 := by omega
        subst this; simp at hk0_1
      have hge : -3 ≤ k0 := by
        have := abs_of_neg hneg; omega
      refine ⟨(-k0).toNat, by omega, by omega, ?_⟩
      have h1 : (((-k0).toNat : ℕ) : ℤ) = -k0 := Int.toNat_of_nonneg (by omega)
      have h2 : ((-(((-k0).toNat : ℕ) : ℤ)) : ZMod D.L) = (k0 : ZMod D.L) := by
        rw [h1]; simp
      rwa [h2]
  rcases hcase with ⟨m0, hm0_1, hm0_3, hm0_S⟩ | ⟨m0, hm0_1, hm0_3, hm0_S⟩
  · by_cases h1 : flip (D.v (i + (1 : ZMod D.L))) ν ∈ D.S
    · refine ⟨⟨i, ν, hxY, hheavy, 1, Or.inl rfl, 1, by omega, by omega, ?_, ?_⟩, rfl⟩
      · simpa using h1
      · intro m hm1 hm2; omega
    · by_cases h2 : flip (D.v (i + (2 : ZMod D.L))) ν ∈ D.S
      · refine ⟨⟨i, ν, hxY, hheavy, 1, Or.inl rfl, 2, by omega, by omega, ?_, ?_⟩, rfl⟩
        · simpa using h2
        · intro m hm1 hm2
          have hm : m = 1 := by omega
          subst hm; rw [D.mem_Y_iff]; simpa using h1
      · have hm3 : m0 = 3 := by
          interval_cases m0
          · exact absurd hm0_S (by simpa using h1)
          · exact absurd hm0_S (by simpa using h2)
          · rfl
        subst hm3
        refine ⟨⟨i, ν, hxY, hheavy, 1, Or.inl rfl, 3, by omega, by omega, ?_, ?_⟩, rfl⟩
        · simpa using hm0_S
        · intro m hm1 hm2
          rw [D.mem_Y_iff]
          interval_cases m
          · simpa using h1
          · simpa using h2
  · by_cases h1 : flip (D.v (i + ((-1 : ℤ) : ZMod D.L))) ν ∈ D.S
    · refine ⟨⟨i, ν, hxY, hheavy, -1, Or.inr rfl, 1, by omega, by omega, ?_, ?_⟩, rfl⟩
      · simpa using h1
      · intro m hm1 hm2; omega
    · by_cases h2 : flip (D.v (i + ((-2 : ℤ) : ZMod D.L))) ν ∈ D.S
      · refine ⟨⟨i, ν, hxY, hheavy, -1, Or.inr rfl, 2, by omega, by omega, ?_, ?_⟩, rfl⟩
        · simpa using h2
        · intro m hm1 hm2
          have hm : m = 1 := by omega
          subst hm; rw [D.mem_Y_iff]; simpa using h1
      · have hm3 : m0 = 3 := by
          interval_cases m0
          · exact absurd hm0_S (by simpa using h1)
          · exact absurd hm0_S (by simpa using h2)
          · rfl
        subst hm3
        refine ⟨⟨i, ν, hxY, hheavy, -1, Or.inr rfl, 3, by omega, by omega, ?_, ?_⟩, rfl⟩
        · simpa using hm0_S
        · intro m hm1 hm2
          rw [D.mem_Y_iff]
          interval_cases m
          · simpa using h1
          · simpa using h2

/-- Block partition: for `L ≥ 14`, there is a family `seg : Fin (L / 14) → HeavySeg D`
whose centers lie in `[14 * p + 3, 14 * p + 10]`, so their radius-3 segments
`[o_p - 3, o_p + 3]` are pairwise vertex-disjoint! -/
lemma exists_disjoint_heavySegs (hL14 : 14 ≤ D.L) :
    ∃ (seg : Fin (D.L / 14) → HeavySeg D) (pos : Fin (D.L / 14) → ℕ),
      (∀ p, 14 * p.val + 3 ≤ pos p ∧ pos p ≤ 14 * p.val + 10) ∧
      (∀ p, (seg p).o = (pos p : ZMod D.L)) := by
  have hL9 : 9 ≤ D.L := by omega
  have hblock : ∀ p : Fin (D.L / 14),
      ∃ (r : ℕ) (σ : HeavySeg D), 1 ≤ r ∧ r ≤ 8 ∧ σ.o = ((14 * p.val + 2 + r : ℕ) : ZMod D.L) := by
    intro p
    obtain ⟨r, hr1, hr8, hanc⟩ := D.exists_heavy_in_seven_edges hL9 ((14 * p.val + 2 : ℕ) : ZMod D.L)
    obtain ⟨σ, hσ⟩ := D.exists_heavySeg_of_anchor hanc
    refine ⟨r, σ, hr1, hr8, ?_⟩
    rw [hσ]; push_cast; ring
  choose r seg hr1 hr8 ho using hblock
  refine ⟨seg, fun p => 14 * p.val + 2 + r p, ?_, ho⟩
  intro p
  dsimp only
  have := hr1 p
  have := hr8 p
  omega

end CoilData

end SnakeInBox
