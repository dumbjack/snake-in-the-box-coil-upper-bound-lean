module

public import Mathlib
public import Solution.Basic
public import Solution.HeavySegments

@[expose] public section

namespace SnakeInBox

namespace CoilData

open Finset

variable {n : ℕ} (D : CoilData n)

/-! ### Segment disjointness and fiber injectivity -/

private lemma seg_disjoint {H : ℕ} (hH : 14 * H ≤ D.L)
    (seg : Fin H → HeavySeg D) (pos : Fin H → ℕ)
    (hpos : ∀ p, 14 * p.val + 3 ≤ pos p ∧ pos p ≤ 14 * p.val + 10)
    (ho : ∀ p, (seg p).o = (pos p : ZMod D.L))
    {p q : Fin H} {a b : ℤ} (ha1 : -3 ≤ a) (ha2 : a ≤ 3) (hb1 : -3 ≤ b) (hb2 : b ≤ 3)
    (heq : (seg p).o + (a : ZMod D.L) = (seg q).o + (b : ZMod D.L)) :
    p = q ∧ a = b := by
  have hp := hpos p
  have hq := hpos q
  have hpa_nn : 0 ≤ (pos p : ℤ) + a := by omega
  have hqb_nn : 0 ≤ (pos q : ℤ) + b := by omega
  set np : ℕ := ((pos p : ℤ) + a).toNat
  set nq : ℕ := ((pos q : ℤ) + b).toNat
  have hnp_eq : (np : ℤ) = (pos p : ℤ) + a := Int.toNat_of_nonneg hpa_nn
  have hnq_eq : (nq : ℤ) = (pos q : ℤ) + b := Int.toNat_of_nonneg hqb_nn
  have hnp_lt : np < D.L := by
    have hpH : p.val + 1 ≤ H := p.isLt
    omega
  have hnq_lt : nq < D.L := by
    have hqH : q.val + 1 ≤ H := q.isLt
    omega
  have hcast_p : (np : ZMod D.L) = (seg p).o + (a : ZMod D.L) := by
    rw [ho p]
    have : ((np : ℤ) : ZMod D.L) = (((pos p : ℤ) + a : ℤ) : ZMod D.L) := by rw [hnp_eq]
    simpa using this
  have hcast_q : (nq : ZMod D.L) = (seg q).o + (b : ZMod D.L) := by
    rw [ho q]
    have : ((nq : ℤ) : ZMod D.L) = (((pos q : ℤ) + b : ℤ) : ZMod D.L) := by rw [hnq_eq]
    simpa using this
  have hmod : (np : ZMod D.L) = (nq : ZMod D.L) := by rw [hcast_p, hcast_q, heq]
  have hval := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt hnp_lt, ZMod.val_natCast_of_lt hnq_lt] at hval
  have hval_int : (pos p : ℤ) + a = (pos q : ℤ) + b := by omega
  have hpq : p = q := Fin.ext (by omega)
  exact ⟨hpq, by rw [hpq] at hval_int; omega⟩

private lemma nu_inj_on_fiber {H : ℕ} (hH : 14 * H ≤ D.L)
    (seg : Fin H → HeavySeg D) (pos : Fin H → ℕ)
    (hpos : ∀ p, 14 * p.val + 3 ≤ pos p ∧ pos p ≤ 14 * p.val + 10)
    (ho : ∀ p, (seg p).o = (pos p : ZMod D.L))
    {p q : Fin H} (hx : (seg p).x = (seg q).x) (hν : (seg p).ν = (seg q).ν) :
    p = q := by
  have hv : D.v (seg p).o = D.v (seg q).o := by
    have h1 : flip (seg p).x (seg p).ν = D.v (seg p).o := by simp [HeavySeg.x, flip_flip]
    have h2 : flip (seg q).x (seg q).ν = D.v (seg q).o := by simp [HeavySeg.x, flip_flip]
    rw [← h1, ← h2, hx, hν]
  have ho_eq : (seg p).o = (seg q).o := D.v_inj hv
  have := D.seg_disjoint hH seg pos hpos ho (a := 0) (b := 0)
    (by omega) (by omega) (by omega) (by omega) (by simpa using ho_eq)
  exact this.1

/-! ### Admissible pairs and their count -/

private def Admissible {H : ℕ} (seg : Fin H → HeavySeg D) (p q : Fin H) : Prop :=
  (seg p).x = (seg q).x ∧ p ≠ q ∧
  (∀ m : ℤ, -4 ≤ m → m ≤ 4 →
    flip (D.v ((seg p).o + (m : ZMod D.L))) (seg q).ν ∈ D.Y) ∧
  (∀ m : ℕ, m ≤ (seg q).k →
    flip (D.v ((seg q).o + ((seg q).sgn * (m : ℤ) : ZMod D.L))) (seg p).ν ∈ D.Y)

open Classical in
private lemma card_admissible_lower {H : ℕ} (hH : 14 * H ≤ D.L)
    (seg : Fin H → HeavySeg D) (pos : Fin H → ℕ)
    (hpos : ∀ p, 14 * p.val + 3 ≤ pos p ∧ pos p ≤ 14 * p.val + 10)
    (ho : ∀ p, (seg p).o = (pos p : ZMod D.L)) :
    let X : Finset (Finset (Fin n)) := Finset.univ.image (fun p => (seg p).x)
    let A : Finset (Fin H × Fin H) :=
      Finset.univ.filter (fun pq => D.Admissible seg pq.1 pq.2)
    H ^ 2 ≤ X.card * (A.card + 16 * H) := by
  intro X A
  set sameX : Finset (Fin H × Fin H) :=
    Finset.univ.filter (fun pq => (seg pq.1).x = (seg pq.2).x)
  -- Step 1: Cauchy-Schwarz on fiber sizes gives H^2 ≤ X.card * sameX.card
  have hsum_h : ∑ x ∈ X, (Finset.univ.filter (fun p : Fin H => (seg p).x = x)).card = H := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin H => (seg p).x)
      (s := (Finset.univ : Finset (Fin H))) (t := X)
      (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p))
    simpa [Fintype.card_fin] using h1.symm
  have hsum_sq : ∑ x ∈ X, (Finset.univ.filter (fun p : Fin H => (seg p).x = x)).card ^ 2 =
      sameX.card := by
    have hfib : ∀ x ∈ X,
        (Finset.univ.filter (fun p : Fin H => (seg p).x = x)).card ^ 2 =
        (sameX.filter (fun pq => (seg pq.1).x = x)).card := by
      intro x _
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨p, q⟩
      simp only [sameX, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hp, hq⟩; exact ⟨hp.trans hq.symm, hp⟩
      · rintro ⟨hpq, hp⟩; exact ⟨hp, hpq.symm.trans hp⟩
    rw [Finset.sum_congr rfl hfib]
    have h2 := Finset.card_eq_sum_card_fiberwise (f := fun pq : Fin H × Fin H => (seg pq.1).x)
      (s := sameX) (t := X)
      (fun pq _ => Finset.mem_image_of_mem _ (Finset.mem_univ pq.1))
    exact h2.symm
  have hcs : H ^ 2 ≤ X.card * sameX.card := by
    have h := sq_sum_le_card_mul_sum_sq (s := X)
      (f := fun x => ((Finset.univ.filter (fun p : Fin H => (seg p).x = x)).card : ℤ))
    have h1 : (∑ x ∈ X, ((Finset.univ.filter (fun p : Fin H => (seg p).x = x)).card : ℤ)) = (H : ℤ) := by
      exact_mod_cast hsum_h
    have h2 : (∑ x ∈ X, ((Finset.univ.filter (fun p : Fin H => (seg p).x = x)).card : ℤ) ^ 2) =
        (sameX.card : ℤ) := by
      exact_mod_cast hsum_sq
    rw [h1, h2] at h
    exact_mod_cast h
  -- Step 2: Bound sameX.card ≤ A.card + 16 * H
  set B1 : Finset (Fin H × Fin H) := sameX.filter (fun pq => pq.1 = pq.2)
  set B2 : Finset (Fin H × Fin H) :=
    sameX.filter (fun pq =>
      ¬ (∀ m : ℤ, -4 ≤ m → m ≤ 4 →
        flip (D.v ((seg pq.1).o + (m : ZMod D.L))) (seg pq.2).ν ∈ D.Y))
  set B3 : Finset (Fin H × Fin H) :=
    sameX.filter (fun pq =>
      ¬ (∀ m : ℕ, m ≤ (seg pq.2).k →
        flip (D.v ((seg pq.2).o + ((seg pq.2).sgn * (m : ℤ) : ZMod D.L))) (seg pq.1).ν ∈ D.Y))
  have hsub : sameX ⊆ A ∪ B1 ∪ B2 ∪ B3 := by
    intro pq hpq
    simp only [Finset.mem_union]
    by_cases h1 : pq.1 = pq.2
    · left; left; right; exact Finset.mem_filter.mpr ⟨hpq, h1⟩
    by_cases h2 : ∀ m : ℤ, -4 ≤ m → m ≤ 4 →
        flip (D.v ((seg pq.1).o + (m : ZMod D.L))) (seg pq.2).ν ∈ D.Y
    · by_cases h3 : ∀ m : ℕ, m ≤ (seg pq.2).k →
          flip (D.v ((seg pq.2).o + ((seg pq.2).sgn * (m : ℤ) : ZMod D.L))) (seg pq.1).ν ∈ D.Y
      · left; left; left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpq).2, h1, h2, h3⟩
      · right; exact Finset.mem_filter.mpr ⟨hpq, h3⟩
    · left; right; exact Finset.mem_filter.mpr ⟨hpq, h2⟩
  -- Bound B1.card ≤ H
  have hB1 : B1.card ≤ H := by
    have hsub1 : B1 ⊆ Finset.univ.image (fun p : Fin H => (p, p)) := by
      intro pq hpq
      rcases Finset.mem_filter.mp hpq with ⟨_, heq⟩
      exact Finset.mem_image.mpr ⟨pq.1, Finset.mem_univ _, Prod.ext rfl heq⟩
    calc B1.card ≤ (Finset.univ.image (fun p : Fin H => (p, p))).card := Finset.card_le_card hsub1
      _ ≤ (Finset.univ : Finset (Fin H)).card := Finset.card_image_le
      _ = H := by simp
  -- Bound B2.card ≤ 10 * H
  have hB2 : B2.card ≤ 10 * H := by
    have hfib2 : B2.card = ∑ p : Fin H, (B2.filter (fun pq => pq.1 = p)).card := by
      exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := B2)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hfib2]
    have hper : ∀ p : Fin H, (B2.filter (fun pq => pq.1 = p)).card ≤ 10 := by
      intro p
      let T : Finset (Fin n) :=
        (Finset.range 10).image (fun j : ℕ => D.c ((seg p).o + (((j : ℤ) - 5 : ℤ) : ZMod D.L)))
      have hcardT : T.card ≤ 10 := (Finset.card_image_le).trans_eq (Finset.card_range 10)
      have hle : (B2.filter (fun pq => pq.1 = p)).card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun pq => (seg pq.2).ν) ?_ ?_
        · intro pq hpq
          simp only [Finset.mem_coe] at hpq ⊢
          rcases Finset.mem_filter.mp hpq with ⟨hpqB2, hp1⟩
          rcases Finset.mem_filter.mp hpqB2 with ⟨_, hnot⟩
          push Not at hnot
          rcases hnot with ⟨m, hm1, hm2, hnotY⟩
          rw [hp1, D.mem_Y_iff, not_not, D.flip_mem_S_iff] at hnotY
          rcases hnotY with hL | hR
          · refine Finset.mem_image.mpr ⟨(m + 4).toNat, Finset.mem_range.mpr (by omega), ?_⟩
            have hm_eq : (((m + 4).toNat : ℕ) : ℤ) - 5 = m - 1 := by
              rw [Int.toNat_of_nonneg (by omega)]; omega
            rw [hm_eq, hL]; congr 1; push_cast; ring
          · refine Finset.mem_image.mpr ⟨(m + 5).toNat, Finset.mem_range.mpr (by omega), ?_⟩
            have hm_eq : (((m + 5).toNat : ℕ) : ℤ) - 5 = m := by
              rw [Int.toNat_of_nonneg (by omega)]; omega
            rw [hm_eq]; exact hR.symm
        · intro pq1 hpq1 pq2 hpq2 hν
          simp only [Finset.mem_coe] at hpq1 hpq2
          dsimp only at hν
          rcases Finset.mem_filter.mp hpq1 with ⟨h1B, h1p⟩
          rcases Finset.mem_filter.mp hpq2 with ⟨h2B, h2p⟩
          have hx1 : (seg pq1.1).x = (seg pq1.2).x :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp h1B).1).2
          have hx2 : (seg pq2.1).x = (seg pq2.2).x :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2B).1).2
          rw [h1p] at hx1; rw [h2p] at hx2
          have hqeq : pq1.2 = pq2.2 :=
            D.nu_inj_on_fiber hH seg pos hpos ho (hx1.symm.trans hx2) hν
          exact Prod.ext (h1p.trans h2p.symm) hqeq
      exact hle.trans hcardT
    calc ∑ p : Fin H, (B2.filter (fun pq => pq.1 = p)).card
        ≤ ∑ _p : Fin H, 10 := Finset.sum_le_sum fun p _ => hper p
      _ = 10 * H := by simp [mul_comm]
  -- Bound B3.card ≤ 5 * H
  have hB3 : B3.card ≤ 5 * H := by
    have hfib3 : B3.card = ∑ q : Fin H, (B3.filter (fun pq => pq.2 = q)).card := by
      exact Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := B3)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hfib3]
    have hper : ∀ q : Fin H, (B3.filter (fun pq => pq.2 = q)).card ≤ 5 := by
      intro q
      let shift : ℤ := if (seg q).sgn = 1 then -1 else -4
      let T : Finset (Fin n) :=
        (Finset.range 5).image (fun j : ℕ => D.c ((seg q).o + (((j : ℤ) + shift : ℤ) : ZMod D.L)))
      have hcardT : T.card ≤ 5 := (Finset.card_image_le).trans_eq (Finset.card_range 5)
      have hle : (B3.filter (fun pq => pq.2 = q)).card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun pq => (seg pq.1).ν) ?_ ?_
        · intro pq hpq
          simp only [Finset.mem_coe] at hpq ⊢
          rcases Finset.mem_filter.mp hpq with ⟨hpqB3, hq2⟩
          rcases Finset.mem_filter.mp hpqB3 with ⟨_, hnot⟩
          push Not at hnot
          rcases hnot with ⟨m, hmk, hnotY⟩
          rw [hq2, D.mem_Y_iff, not_not, D.flip_mem_S_iff] at hnotY
          have hm3 : m ≤ 3 := hmk.trans (seg pq.2).hk3
          rcases (seg q).hsgn with hsgn | hsgn
          · have hsh : shift = -1 := by simp [shift, hsgn]
            rw [hsgn] at hnotY
            rcases hnotY with hL | hR
            · refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
              rw [hsh, hL]; congr 1; push_cast; ring
            · refine Finset.mem_image.mpr ⟨m + 1, Finset.mem_range.mpr (by omega), ?_⟩
              rw [hsh, hR]; congr 1; push_cast; ring
          · have hsh : shift = -4 := by simp [shift, hsgn]
            rw [hsgn] at hnotY
            rcases hnotY with hL | hR
            · refine Finset.mem_image.mpr ⟨3 - m, Finset.mem_range.mpr (by omega), ?_⟩
              rw [hsh, hL]; congr 1
              have hsub : ((3 - m : ℕ) : ℤ) = 3 - (m : ℤ) := by omega
              rw [hsub]; push_cast; ring
            · refine Finset.mem_image.mpr ⟨4 - m, Finset.mem_range.mpr (by omega), ?_⟩
              rw [hsh, hR]; congr 1
              have hsub : ((4 - m : ℕ) : ℤ) = 4 - (m : ℤ) := by omega
              rw [hsub]; push_cast; ring
        · intro pq1 hpq1 pq2 hpq2 hν
          simp only [Finset.mem_coe] at hpq1 hpq2
          dsimp only at hν
          rcases Finset.mem_filter.mp hpq1 with ⟨h1B, h1q⟩
          rcases Finset.mem_filter.mp hpq2 with ⟨h2B, h2q⟩
          have hx1 : (seg pq1.1).x = (seg pq1.2).x :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp h1B).1).2
          have hx2 : (seg pq2.1).x = (seg pq2.2).x :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2B).1).2
          rw [h1q] at hx1; rw [h2q] at hx2
          have hpeq : pq1.1 = pq2.1 :=
            D.nu_inj_on_fiber hH seg pos hpos ho (hx1.trans hx2.symm) hν
          exact Prod.ext hpeq (h1q.trans h2q.symm)
      exact hle.trans hcardT
    calc ∑ q : Fin H, (B3.filter (fun pq => pq.2 = q)).card
        ≤ ∑ _q : Fin H, 5 := Finset.sum_le_sum fun q _ => hper q
      _ = 5 * H := by simp [mul_comm]
  have hsame : sameX.card ≤ A.card + 16 * H := by
    have h1 : sameX.card ≤ (A ∪ B1 ∪ B2 ∪ B3).card := Finset.card_le_card hsub
    have h2 : (A ∪ B1 ∪ B2 ∪ B3).card ≤ A.card + B1.card + B2.card + B3.card := by
      have := Finset.card_union_le (A ∪ B1 ∪ B2) B3
      have := Finset.card_union_le (A ∪ B1) B2
      have := Finset.card_union_le A B1
      omega
    omega
  exact hcs.trans (Nat.mul_le_mul_left X.card hsame)

/-! ### Four-output star from each admissible pair -/

private lemma step_edge (i : ZMod D.L) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) (m : ℕ) :
    ∃ e : Fin n,
      D.v (i + ((sgn * ((m + 1 : ℕ) : ℤ)) : ZMod D.L)) =
        flip (D.v (i + ((sgn * (m : ℤ)) : ZMod D.L))) e ∧
      e = if sgn = 1 then D.c (i + (m : ZMod D.L))
          else D.c (i - (m : ZMod D.L) - 1) := by
  rcases hsgn with rfl | rfl
  · refine ⟨D.c (i + (m : ZMod D.L)), ?_, by simp⟩
    have h := D.hc (i + (m : ZMod D.L))
    have hq : i + (m : ZMod D.L) + 1 = i + (((1 : ℤ) * ((m + 1 : ℕ) : ℤ)) : ZMod D.L) := by
      push_cast; ring
    rw [hq] at h
    simpa using h
  · refine ⟨D.c (i - (m : ZMod D.L) - 1), ?_, by simp⟩
    have h := D.v_sub_one (i - (m : ZMod D.L))
    have hq1 : i + (((-1 : ℤ) * ((m + 1 : ℕ) : ℤ)) : ZMod D.L) = i - (m : ZMod D.L) - 1 := by
      push_cast; ring
    have hq2 : i + (((-1 : ℤ) * (m : ℤ)) : ZMod D.L) = i - (m : ZMod D.L) := by
      push_cast; ring
    rw [hq1, hq2]
    exact h

private lemma step_edge_ne_next (i : ZMod D.L) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) (m : ℕ) :
    (if sgn = 1 then D.c (i + (m : ZMod D.L)) else D.c (i - (m : ZMod D.L) - 1)) ≠
    (if sgn = 1 then D.c (i + ((m + 1 : ℕ) : ZMod D.L))
     else D.c (i - ((m + 1 : ℕ) : ZMod D.L) - 1)) := by
  rcases hsgn with rfl | rfl
  · simp only [↓reduceIte]
    have h := D.c_ne_next (i + (m : ZMod D.L))
    have hq : i + (m : ZMod D.L) + 1 = i + ((m + 1 : ℕ) : ZMod D.L) := by push_cast; ring
    rwa [hq] at h
  · simp only [Int.reduceNeg, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    have h := (D.c_ne_next (i - ((m + 1 : ℕ) : ZMod D.L) - 1)).symm
    have hq : i - ((m + 1 : ℕ) : ZMod D.L) - 1 + 1 = i - (m : ZMod D.L) - 1 := by push_cast; ring
    rwa [hq] at h

private lemma y_ne_z_at_kq {H : ℕ} (seg : Fin H → HeavySeg D) {p q : Fin H}
    (hadm : D.Admissible seg p q) {t : ℤ} (ht1 : -3 ≤ t) (ht2 : t ≤ 3)
    (heq : flip (D.v ((seg q).o + ((seg q).sgn * ((seg q).k : ℤ) : ZMod D.L))) (seg p).ν =
           flip (D.v ((seg p).o + (t : ZMod D.L))) (seg q).ν) : False := by
  have hflip := congrArg (fun z => flip (flip z (seg p).ν) (seg q).ν) heq
  have hS : flip (D.v ((seg p).o + (t : ZMod D.L))) (seg p).ν ∈ D.S := by
    have hLHS : flip (flip (flip (D.v ((seg q).o + ((seg q).sgn * ((seg q).k : ℤ) : ZMod D.L)))
        (seg p).ν) (seg p).ν) (seg q).ν =
        flip (D.v ((seg q).o + ((seg q).sgn * ((seg q).k : ℤ) : ZMod D.L))) (seg q).ν := by
      rw [flip_flip]
    have hRHS : flip (flip (flip (D.v ((seg p).o + (t : ZMod D.L)))
        (seg q).ν) (seg p).ν) (seg q).ν =
        flip (D.v ((seg p).o + (t : ZMod D.L))) (seg p).ν := by
      rw [flip_comm _ (seg p).ν (seg q).ν, flip_flip]
    rw [hLHS, hRHS] at hflip
    rw [← hflip]
    exact (seg q).hX_S
  rw [D.flip_mem_S_iff] at hS
  rcases hS with hL | hR
  · have h1 : flip (D.v ((seg p).o + (t : ZMod D.L))) (seg p).ν =
        D.v ((seg p).o + ((t - 1 : ℤ) : ZMod D.L)) := by
      rw [hL, ← D.v_sub_one]; congr 1; push_cast; ring
    have hz : flip (D.v ((seg p).o + ((t - 1 : ℤ) : ZMod D.L))) (seg q).ν ∈ D.S := by
      rw [← h1, flip_comm, ← heq, flip_flip]
      exact (D.mem_S_iff _).mpr ⟨_, rfl⟩
    have hY := hadm.2.2.1 (t - 1) (by omega) (by omega)
    rw [D.mem_Y_iff] at hY
    exact hY hz
  · have h1 : flip (D.v ((seg p).o + (t : ZMod D.L))) (seg p).ν =
        D.v ((seg p).o + ((t + 1 : ℤ) : ZMod D.L)) := by
      rw [hR, ← D.hc]; congr 1; push_cast; ring
    have hz : flip (D.v ((seg p).o + ((t + 1 : ℤ) : ZMod D.L))) (seg q).ν ∈ D.S := by
      rw [← h1, flip_comm, ← heq, flip_flip]
      exact (D.mem_S_iff _).mpr ⟨_, rfl⟩
    have hY := hadm.2.2.1 (t + 1) (by omega) (by omega)
    rw [D.mem_Y_iff] at hY
    exact hY hz

private lemma admissible_star {H : ℕ} (seg : Fin H → HeavySeg D) {p q : Fin H}
    (hadm : D.Admissible seg p q) :
    ∃ (t : ℤ) (m : ℕ) (a b c : Fin n),
      -2 ≤ t ∧ t ≤ 2 ∧ 1 ≤ m ∧ m ≤ (seg q).k ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      let u₀ := flip (D.v ((seg p).o + (t : ZMod D.L))) (seg q).ν
      flip u₀ a = flip (D.v ((seg p).o + ((t - 1 : ℤ) : ZMod D.L))) (seg q).ν ∧
      flip u₀ b = flip (D.v ((seg p).o + ((t + 1 : ℤ) : ZMod D.L))) (seg q).ν ∧
      flip u₀ c = flip (D.v ((seg q).o + ((seg q).sgn * (m : ℤ) : ZMod D.L))) (seg p).ν := by
  set op := (seg p).o
  set oq := (seg q).o
  set νp := (seg p).ν
  set νq := (seg q).ν
  set sgn := (seg q).sgn
  set kq := (seg q).k
  have hsgn := (seg q).hsgn
  have hk1 := (seg q).hk1
  have hk3 := (seg q).hk3
  -- Base identity: y_0 = z(0)
  have hy0 : flip (D.v (oq + ((sgn * (0 : ℤ)) : ZMod D.L))) νp = flip (D.v op) νq := by
    have hx : flip (D.v op) νp = flip (D.v oq) νq := hadm.1
    have h1 := congrArg (fun z => flip (flip z νp) νq) hx
    have hL : flip (flip (flip (D.v op) νp) νp) νq = flip (D.v op) νq := by rw [flip_flip]
    have hR : flip (flip (flip (D.v oq) νq) νp) νq = flip (D.v oq) νp := by
      rw [flip_comm _ νp νq, flip_flip]
    rw [hL, hR] at h1
    simpa using h1.symm
  -- Step 0 edge e0
  obtain ⟨e0, he0_v, he0_def⟩ := D.step_edge oq sgn hsgn 0
  have hy1 : flip (D.v (oq + ((sgn * (1 : ℤ)) : ZMod D.L))) νp = flip (flip (D.v op) νq) e0 := by
    have h1 : flip (D.v (oq + ((sgn * ((0 + 1 : ℕ) : ℤ)) : ZMod D.L))) νp =
        flip (flip (D.v (oq + ((sgn * (0 : ℤ)) : ZMod D.L))) νp) e0 := by
      rw [he0_v, flip_comm]; simp
    rw [hy0] at h1
    simpa using h1
  have hcp_ne : D.c (op - 1) ≠ D.c op := by
    have := D.c_ne_next (op - 1); rwa [sub_add_cancel] at this
  by_cases h0L : e0 = D.c (op - 1)
  · -- Branch: y_1 = z(-1)
    have hy1_z : flip (D.v (oq + ((sgn * (1 : ℤ)) : ZMod D.L))) νp =
        flip (D.v (op + ((-1 : ℤ) : ZMod D.L))) νq := by
      rw [hy1, h0L, flip_comm, ← D.v_sub_one]; congr 2; push_cast; ring
    have hk2 : 2 ≤ kq := by
      by_contra hc
      have hk_eq : (seg q).k = 1 := by omega
      exact D.y_ne_z_at_kq seg hadm (t := -1) (by omega) (by omega) (by rw [hk_eq]; simpa using hy1_z)
    -- Step 1 edge e1
    obtain ⟨e1, he1_v, he1_def⟩ := D.step_edge oq sgn hsgn 1
    have he01 : e0 ≠ e1 := by
      rw [he0_def, he1_def]; exact D.step_edge_ne_next oq sgn hsgn 0
    have hy2 : flip (D.v (oq + ((sgn * (2 : ℤ)) : ZMod D.L))) νp =
        flip (flip (D.v (op + ((-1 : ℤ) : ZMod D.L))) νq) e1 := by
      have h1 : flip (D.v (oq + ((sgn * ((1 + 1 : ℕ) : ℤ)) : ZMod D.L))) νp =
          flip (flip (D.v (oq + ((sgn * (1 : ℤ)) : ZMod D.L))) νp) e1 := by
        rw [he1_v, flip_comm]; simp
      rw [hy1_z] at h1
      simpa using h1
    by_cases h1L : e1 = D.c (op - 2)
    · -- Branch: y_2 = z(-2)
      have hy2_z : flip (D.v (oq + ((sgn * (2 : ℤ)) : ZMod D.L))) νp =
          flip (D.v (op + ((-2 : ℤ) : ZMod D.L))) νq := by
        rw [hy2, h1L, flip_comm]
        have hv : flip (D.v (op + ((-1 : ℤ) : ZMod D.L))) (D.c (op - 2)) =
            D.v (op + ((-2 : ℤ) : ZMod D.L)) := by
          have := D.v_sub_one (op - 1)
          have hq1 : op - 1 - 1 = op - 2 := by ring
          have hq2 : op + ((-1 : ℤ) : ZMod D.L) = op - 1 := by push_cast; ring
          have hq3 : op + ((-2 : ℤ) : ZMod D.L) = op - 2 := by push_cast; ring
          rw [hq1] at this; rw [hq2, hq3]; exact this.symm
        rw [hv]
      have hk3_eq : (seg q).k = 3 := by
        by_contra hc
        have hk_eq : (seg q).k = 2 := by omega
        exact D.y_ne_z_at_kq seg hadm (t := -2) (by omega) (by omega) (by rw [hk_eq]; simpa using hy2_z)
      -- Step 2 edge e2
      obtain ⟨e2, he2_v, he2_def⟩ := D.step_edge oq sgn hsgn 2
      have he12 : e1 ≠ e2 := by
        rw [he1_def, he2_def]; exact D.step_edge_ne_next oq sgn hsgn 1
      have hy3 : flip (D.v (oq + ((sgn * (3 : ℤ)) : ZMod D.L))) νp =
          flip (flip (D.v (op + ((-2 : ℤ) : ZMod D.L))) νq) e2 := by
        have h1 : flip (D.v (oq + ((sgn * ((2 + 1 : ℕ) : ℤ)) : ZMod D.L))) νp =
            flip (flip (D.v (oq + ((sgn * (2 : ℤ)) : ZMod D.L))) νp) e2 := by
          rw [he2_v, flip_comm]; simp
        rw [hy2_z] at h1
        simpa using h1
      have he2_ne : e2 ≠ D.c (op - 3) := by
        intro h2L
        have hy3_z : flip (D.v (oq + ((sgn * (3 : ℤ)) : ZMod D.L))) νp =
            flip (D.v (op + ((-3 : ℤ) : ZMod D.L))) νq := by
          rw [hy3, h2L, flip_comm]
          have hv : flip (D.v (op + ((-2 : ℤ) : ZMod D.L))) (D.c (op - 3)) =
              D.v (op + ((-3 : ℤ) : ZMod D.L)) := by
            have := D.v_sub_one (op - 2)
            have hq1 : op - 2 - 1 = op - 3 := by ring
            have hq2 : op + ((-2 : ℤ) : ZMod D.L) = op - 2 := by push_cast; ring
            have hq3 : op + ((-3 : ℤ) : ZMod D.L) = op - 3 := by push_cast; ring
            rw [hq1] at this; rw [hq2, hq3]; exact this.symm
          rw [hv]
        exact D.y_ne_z_at_kq seg hadm (t := -3) (by omega) (by omega)
          (by rw [hk3_eq]; simpa using hy3_z)
      have hne_ab : D.c (op - 3) ≠ D.c (op - 2) := by
        have := D.c_ne_next (op - 3)
        have hq : op - 3 + 1 = op - 2 := by ring
        rwa [hq] at this
      refine ⟨-2, 3, D.c (op - 3), D.c (op - 2), e2, by omega, by omega, by omega, by omega,
        hne_ab, he2_ne.symm, by rw [← h1L]; exact he12, ?_, ?_, ?_⟩
      · rw [flip_comm]
        have := D.v_sub_one (op - 2)
        have hq1 : op - 2 - 1 = op - 3 := by ring
        have hq2 : op + ((-2 : ℤ) : ZMod D.L) = op - 2 := by push_cast; ring
        have hq3 : op + ((-2 - 1 : ℤ) : ZMod D.L) = op - 3 := by push_cast; ring
        rw [hq1] at this; rw [hq2, hq3, ← this]
      · rw [flip_comm]
        have := D.hc (op - 2)
        have hq1 : op - 2 + 1 = op - 1 := by ring
        have hq2 : op + ((-2 : ℤ) : ZMod D.L) = op - 2 := by push_cast; ring
        have hq3 : op + ((-2 + 1 : ℤ) : ZMod D.L) = op - 1 := by push_cast; ring
        rw [hq1] at this; rw [hq2, hq3, ← this]
      · exact hy3.symm
    · -- Star at t = -1, m = 2
      have hne_ab : D.c (op - 2) ≠ D.c (op - 1) := by
        have := D.c_ne_next (op - 2)
        have hq : op - 2 + 1 = op - 1 := by ring
        rwa [hq] at this
      refine ⟨-1, 2, D.c (op - 2), D.c (op - 1), e1, by omega, by omega, by omega, by omega,
        hne_ab, Ne.symm h1L, by rw [← h0L]; exact he01, ?_, ?_, ?_⟩
      · rw [flip_comm]
        have := D.v_sub_one (op - 1)
        have hq1 : op - 1 - 1 = op - 2 := by ring
        have hq2 : op + ((-1 : ℤ) : ZMod D.L) = op - 1 := by push_cast; ring
        have hq3 : op + ((-1 - 1 : ℤ) : ZMod D.L) = op - 2 := by push_cast; ring
        rw [hq1] at this; rw [hq2, hq3, ← this]
      · rw [flip_comm]
        have := D.hc (op - 1)
        have hq1 : op - 1 + 1 = op := by ring
        have hq2 : op + ((-1 : ℤ) : ZMod D.L) = op - 1 := by push_cast; ring
        have hq3 : op + ((-1 + 1 : ℤ) : ZMod D.L) = op := by push_cast; ring
        rw [hq1] at this; rw [hq2, hq3, ← this]
      · exact hy2.symm
  · by_cases h0R : e0 = D.c op
    · -- Branch: y_1 = z(+1)
      have hy1_z : flip (D.v (oq + ((sgn * (1 : ℤ)) : ZMod D.L))) νp =
          flip (D.v (op + ((1 : ℤ) : ZMod D.L))) νq := by
        rw [hy1, h0R, flip_comm, ← D.hc]; congr 2; push_cast; ring
      have hk2 : 2 ≤ kq := by
        by_contra hc
        have hk_eq : (seg q).k = 1 := by omega
        exact D.y_ne_z_at_kq seg hadm (t := 1) (by omega) (by omega) (by rw [hk_eq]; simpa using hy1_z)
      obtain ⟨e1, he1_v, he1_def⟩ := D.step_edge oq sgn hsgn 1
      have he01 : e0 ≠ e1 := by
        rw [he0_def, he1_def]; exact D.step_edge_ne_next oq sgn hsgn 0
      have hy2 : flip (D.v (oq + ((sgn * (2 : ℤ)) : ZMod D.L))) νp =
          flip (flip (D.v (op + ((1 : ℤ) : ZMod D.L))) νq) e1 := by
        have h1 : flip (D.v (oq + ((sgn * ((1 + 1 : ℕ) : ℤ)) : ZMod D.L))) νp =
            flip (flip (D.v (oq + ((sgn * (1 : ℤ)) : ZMod D.L))) νp) e1 := by
          rw [he1_v, flip_comm]; simp
        rw [hy1_z] at h1
        simpa using h1
      by_cases h1R : e1 = D.c (op + 1)
      · -- Branch: y_2 = z(+2)
        have hy2_z : flip (D.v (oq + ((sgn * (2 : ℤ)) : ZMod D.L))) νp =
            flip (D.v (op + ((2 : ℤ) : ZMod D.L))) νq := by
          rw [hy2, h1R, flip_comm]
          have hv : flip (D.v (op + ((1 : ℤ) : ZMod D.L))) (D.c (op + 1)) =
              D.v (op + ((2 : ℤ) : ZMod D.L)) := by
            have := D.hc (op + 1)
            have hq1 : op + 1 + 1 = op + 2 := by ring
            have hq2 : op + ((1 : ℤ) : ZMod D.L) = op + 1 := by push_cast; ring
            have hq3 : op + ((2 : ℤ) : ZMod D.L) = op + 2 := by push_cast; ring
            rw [hq1] at this; rw [hq2, hq3]; exact this.symm
          rw [hv]
        have hk3_eq : (seg q).k = 3 := by
          by_contra hc
          have hk_eq : (seg q).k = 2 := by omega
          exact D.y_ne_z_at_kq seg hadm (t := 2) (by omega) (by omega) (by rw [hk_eq]; simpa using hy2_z)
        obtain ⟨e2, he2_v, he2_def⟩ := D.step_edge oq sgn hsgn 2
        have he12 : e1 ≠ e2 := by
          rw [he1_def, he2_def]; exact D.step_edge_ne_next oq sgn hsgn 1
        have hy3 : flip (D.v (oq + ((sgn * (3 : ℤ)) : ZMod D.L))) νp =
            flip (flip (D.v (op + ((2 : ℤ) : ZMod D.L))) νq) e2 := by
          have h1 : flip (D.v (oq + ((sgn * ((2 + 1 : ℕ) : ℤ)) : ZMod D.L))) νp =
              flip (flip (D.v (oq + ((sgn * (2 : ℤ)) : ZMod D.L))) νp) e2 := by
            rw [he2_v, flip_comm]; simp
          rw [hy2_z] at h1
          simpa using h1
        have he2_ne : e2 ≠ D.c (op + 2) := by
          intro h2R
          have hy3_z : flip (D.v (oq + ((sgn * (3 : ℤ)) : ZMod D.L))) νp =
              flip (D.v (op + ((3 : ℤ) : ZMod D.L))) νq := by
            rw [hy3, h2R, flip_comm]
            have hv : flip (D.v (op + ((2 : ℤ) : ZMod D.L))) (D.c (op + 2)) =
                D.v (op + ((3 : ℤ) : ZMod D.L)) := by
              have := D.hc (op + 2)
              have hq1 : op + 2 + 1 = op + 3 := by ring
              have hq2 : op + ((2 : ℤ) : ZMod D.L) = op + 2 := by push_cast; ring
              have hq3 : op + ((3 : ℤ) : ZMod D.L) = op + 3 := by push_cast; ring
              rw [hq1] at this; rw [hq2, hq3]; exact this.symm
            rw [hv]
          exact D.y_ne_z_at_kq seg hadm (t := 3) (by omega) (by omega)
            (by rw [hk3_eq]; simpa using hy3_z)
        have hne_ab : D.c (op + 1) ≠ D.c (op + 2) := by
          have := D.c_ne_next (op + 1)
          have hq : op + 1 + 1 = op + 2 := by ring
          rwa [hq] at this
        refine ⟨2, 3, D.c (op + 1), D.c (op + 2), e2, by omega, by omega, by omega, by omega,
          hne_ab, by rw [← h1R]; exact he12, he2_ne.symm, ?_, ?_, ?_⟩
        · rw [flip_comm]
          have := D.v_sub_one (op + 2)
          have hq1 : op + 2 - 1 = op + 1 := by ring
          have hq2 : op + ((2 : ℤ) : ZMod D.L) = op + 2 := by push_cast; ring
          have hq3 : op + ((2 - 1 : ℤ) : ZMod D.L) = op + 1 := by push_cast; ring
          rw [hq1] at this; rw [hq2, hq3, ← this]
        · rw [flip_comm]
          have := D.hc (op + 2)
          have hq1 : op + 2 + 1 = op + 3 := by ring
          have hq2 : op + ((2 : ℤ) : ZMod D.L) = op + 2 := by push_cast; ring
          have hq3 : op + ((2 + 1 : ℤ) : ZMod D.L) = op + 3 := by push_cast; ring
          rw [hq1] at this; rw [hq2, hq3, ← this]
        · exact hy3.symm
      · -- Star at t = +1, m = 2
        have hne_ab : D.c op ≠ D.c (op + 1) := D.c_ne_next op
        refine ⟨1, 2, D.c op, D.c (op + 1), e1, by omega, by omega, by omega, by omega,
          hne_ab, by rw [← h0R]; exact he01, Ne.symm h1R, ?_, ?_, ?_⟩
        · rw [flip_comm]
          have := D.v_sub_one (op + 1)
          have hq1 : op + 1 - 1 = op := by ring
          have hq2 : op + ((1 : ℤ) : ZMod D.L) = op + 1 := by push_cast; ring
          have hq3 : op + ((1 - 1 : ℤ) : ZMod D.L) = op := by push_cast; ring
          rw [hq1] at this; rw [hq2, hq3, ← this]
        · rw [flip_comm]
          have := D.hc (op + 1)
          have hq1 : op + 1 + 1 = op + 2 := by ring
          have hq2 : op + ((1 : ℤ) : ZMod D.L) = op + 1 := by push_cast; ring
          have hq3 : op + ((1 + 1 : ℤ) : ZMod D.L) = op + 2 := by push_cast; ring
          rw [hq1] at this; rw [hq2, hq3, ← this]
        · exact hy2.symm
    · -- Star at t = 0, m = 1
      refine ⟨0, 1, D.c (op - 1), D.c op, e0, by omega, by omega, by omega, hk1,
        hcp_ne, Ne.symm h0L, Ne.symm h0R, ?_, ?_, ?_⟩
      · rw [flip_comm]
        have := D.v_sub_one op
        have hq1 : op + ((0 : ℤ) : ZMod D.L) = op := by simp
        have hq2 : op + ((0 - 1 : ℤ) : ZMod D.L) = op - 1 := by push_cast; ring
        rw [hq1, hq2, ← this]
      · rw [flip_comm]
        have := D.hc op
        have hq1 : op + ((0 : ℤ) : ZMod D.L) = op := by simp
        have hq2 : op + ((0 + 1 : ℤ) : ZMod D.L) = op + 1 := by push_cast; ring
        rw [hq1, hq2, ← this]
      · simpa using hy1.symm

/-! ### Weighted double-counting: `3 * J ≤ 4 * Δ` -/

private lemma weight_pointwise (m d n : ℕ) (hmd : m + d = n) :
    m * (4 * d) + m * (4 * d - n) ≤ 4 * n * d := by
  by_cases h4 : 4 * d ≤ n
  · have hsub : 4 * d - n = 0 := Nat.sub_eq_zero_of_le h4
    rw [hsub, mul_zero, add_zero]
    have hmn : m ≤ n := by omega
    calc m * (4 * d) ≤ n * (4 * d) := Nat.mul_le_mul_right _ hmn
      _ = 4 * n * d := by ring
  · have hsub : ((4 * d - n : ℕ) : ℤ) = 4 * (d : ℤ) - (n : ℤ) := by
      rw [Nat.cast_sub (by omega : n ≤ 4 * d)]
      push_cast; rfl
    have hgoal : ((m * (4 * d) + m * (4 * d - n) : ℕ) : ℤ) ≤ ((4 * n * d : ℕ) : ℤ) := by
      push_cast
      rw [hsub]
      have hmd_z : (m : ℤ) + (d : ℤ) = (n : ℤ) := by exact_mod_cast hmd
      nlinarith [sq_nonneg (2 * (m : ℤ) - 3 * (d : ℤ))]
    exact_mod_cast hgoal

open Classical in
private lemma card_admissible_upper (hn : 1 ≤ n) {H : ℕ} (hH : 14 * H ≤ D.L)
    (seg : Fin H → HeavySeg D) (pos : Fin H → ℕ)
    (hpos : ∀ p, 14 * p.val + 3 ≤ pos p ∧ pos p ≤ 14 * p.val + 10)
    (ho : ∀ p, (seg p).o = (pos p : ZMod D.L)) :
    let A : Finset (Fin H × Fin H) :=
      Finset.univ.filter (fun pq => D.Admissible seg pq.1 pq.2)
    3 * A.card ≤ 4 * D.Delta := by
  intro A
  -- Extract star data (t, m, a, b, c) for each admissible pair
  have hstar_all : ∀ pq : Fin H × Fin H, pq ∈ A →
      ∃ (t : ℤ) (m : ℕ) (a b c : Fin n),
        -2 ≤ t ∧ t ≤ 2 ∧ 1 ≤ m ∧ m ≤ (seg pq.2).k ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        let u₀ := flip (D.v ((seg pq.1).o + (t : ZMod D.L))) (seg pq.2).ν
        flip u₀ a = flip (D.v ((seg pq.1).o + ((t - 1 : ℤ) : ZMod D.L))) (seg pq.2).ν ∧
        flip u₀ b = flip (D.v ((seg pq.1).o + ((t + 1 : ℤ) : ZMod D.L))) (seg pq.2).ν ∧
        flip u₀ c = flip (D.v ((seg pq.2).o + ((seg pq.2).sgn * (m : ℤ) : ZMod D.L))) (seg pq.1).ν :=
    fun pq hpq => D.admissible_star seg (Finset.mem_filter.mp hpq).2
  -- Define total functions returning the 4 vertices for each pq ∈ A
  let tOf : (pq : Fin H × Fin H) → pq ∈ A → ℤ := fun pq hpq => (hstar_all pq hpq).choose
  let mOf : (pq : Fin H × Fin H) → pq ∈ A → ℕ :=
    fun pq hpq => (hstar_all pq hpq).choose_spec.choose
  let u0 : (pq : Fin H × Fin H) → pq ∈ A → Finset (Fin n) :=
    fun pq hpq => flip (D.v ((seg pq.1).o + (tOf pq hpq : ZMod D.L))) (seg pq.2).ν
  let u1 : (pq : Fin H × Fin H) → pq ∈ A → Finset (Fin n) :=
    fun pq hpq => flip (D.v ((seg pq.1).o + ((tOf pq hpq - 1 : ℤ) : ZMod D.L))) (seg pq.2).ν
  let u2 : (pq : Fin H × Fin H) → pq ∈ A → Finset (Fin n) :=
    fun pq hpq => flip (D.v ((seg pq.1).o + ((tOf pq hpq + 1 : ℤ) : ZMod D.L))) (seg pq.2).ν
  let u3 : (pq : Fin H × Fin H) → pq ∈ A → Finset (Fin n) :=
    fun pq hpq => flip (D.v ((seg pq.2).o + ((seg pq.2).sgn * (mOf pq hpq : ℤ) : ZMod D.L))) (seg pq.1).ν
  let W3 : Finset (Fin n) → ℕ := fun u => 4 * D.δ u
  let W4 : Finset (Fin n) → ℕ := fun u => 4 * D.δ u - n
  -- Per-pair lower bound: 3 * n ≤ W3 u0 + W3 u1 + W3 u2 + W4 u3
  have hpair_ge : ∀ (pq : Fin H × Fin H) (hpq : pq ∈ A),
      3 * n ≤ W3 (u0 pq hpq) + W3 (u1 pq hpq) + W3 (u2 pq hpq) + W4 (u3 pq hpq) := by
    intro pq hpq
    have hsp := (hstar_all pq hpq).choose_spec.choose_spec
    rcases hsp with ⟨a, b, c, _, _, _, _, hab, hac, hbc, ha, hb, hc⟩
    have hsum := D.star_delta_sum_ge (u₀ := u0 pq hpq) hab hac hbc
    dsimp only [W3, W4, u0, u1, u2, u3, tOf, mOf] at hsum ⊢
    rw [ha, hb, hc] at hsum
    omega
  -- Pairwise distinctness of u0, u1, u2 and membership in Y
  have hpair_mem : ∀ (pq : Fin H × Fin H) (hpq : pq ∈ A),
      u0 pq hpq ∈ D.Y ∧ u1 pq hpq ∈ D.Y ∧ u2 pq hpq ∈ D.Y ∧ u3 pq hpq ∈ D.Y ∧
      u0 pq hpq ≠ u1 pq hpq ∧ u0 pq hpq ≠ u2 pq hpq ∧ u1 pq hpq ≠ u2 pq hpq := by
    intro pq hpq
    have hadm := (Finset.mem_filter.mp hpq).2
    have hsp := (hstar_all pq hpq).choose_spec.choose_spec
    rcases hsp with ⟨a, b, c, ht1, ht2, hm1, hmk, hab, _, _, ha, hb, _⟩
    dsimp only [u0, u1, u2, u3, tOf, mOf]
    refine ⟨hadm.2.2.1 _ (by omega) (by omega),
            hadm.2.2.1 _ (by omega) (by omega),
            hadm.2.2.1 _ (by omega) (by omega),
            hadm.2.2.2 _ hmk, ?_, ?_, ?_⟩
    · rw [← ha]; exact (flip_ne _ _).symm
    · rw [← hb]; exact (flip_ne _ _).symm
    · rw [← ha, ← hb]; exact fun h => hab (flip_inj_right _ h)
  -- Sum over A.attach
  have hsum_lower : 3 * n * A.card ≤
      ∑ x ∈ A.attach, (W3 (u0 x.1 x.2) + W3 (u1 x.1 x.2) + W3 (u2 x.1 x.2) + W4 (u3 x.1 x.2)) := by
    calc 3 * n * A.card = ∑ _x ∈ A.attach, (3 * n) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x _ => hpair_ge x.1 x.2
  -- Rewrite sum over A.attach as sum over u ∈ D.Y
  let l3 (u : Finset (Fin n)) : ℕ :=
    (A.attach.filter (fun x => u = u0 x.1 x.2 ∨ u = u1 x.1 x.2 ∨ u = u2 x.1 x.2)).card
  let l4 (u : Finset (Fin n)) : ℕ :=
    (A.attach.filter (fun x => u = u3 x.1 x.2)).card
  have hsum_eq :
      ∑ x ∈ A.attach, (W3 (u0 x.1 x.2) + W3 (u1 x.1 x.2) + W3 (u2 x.1 x.2) + W4 (u3 x.1 x.2)) =
      ∑ u ∈ D.Y, (l3 u * W3 u + l4 u * W4 u) := by
    have h3 : ∑ x ∈ A.attach, (W3 (u0 x.1 x.2) + W3 (u1 x.1 x.2) + W3 (u2 x.1 x.2)) =
        ∑ u ∈ D.Y, l3 u * W3 u := by
      have hterm : ∀ x ∈ A.attach,
          W3 (u0 x.1 x.2) + W3 (u1 x.1 x.2) + W3 (u2 x.1 x.2) =
          ∑ u ∈ D.Y, if (u = u0 x.1 x.2 ∨ u = u1 x.1 x.2 ∨ u = u2 x.1 x.2) then W3 u else 0 := by
        intro x _
        obtain ⟨hu0Y, hu1Y, hu2Y, _, h01, h02, h12⟩ := hpair_mem x.1 x.2
        have hS : (D.Y.filter (fun u => u = u0 x.1 x.2 ∨ u = u1 x.1 x.2 ∨ u = u2 x.1 x.2)) =
            {u0 x.1 x.2, u1 x.1 x.2, u2 x.1 x.2} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact And.right
          · rintro (rfl | rfl | rfl)
            · exact ⟨hu0Y, Or.inl rfl⟩
            · exact ⟨hu1Y, Or.inr (Or.inl rfl)⟩
            · exact ⟨hu2Y, Or.inr (Or.inr rfl)⟩
        rw [← Finset.sum_filter, hS, Finset.sum_insert (by simp [h01, h02]),
          Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have h4 : ∑ x ∈ A.attach, W4 (u3 x.1 x.2) = ∑ u ∈ D.Y, l4 u * W4 u := by
      have hterm : ∀ x ∈ A.attach,
          W4 (u3 x.1 x.2) = ∑ u ∈ D.Y, if u = u3 x.1 x.2 then W4 u else 0 := by
        intro x _
        obtain ⟨_, _, _, hu3Y, _, _, _⟩ := hpair_mem x.1 x.2
        rw [Finset.sum_ite_eq']
        simp [hu3Y]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_add_distrib, h3, h4, ← Finset.sum_add_distrib]
  -- Multiplicity bounds: l3 u ≤ D.s u and l4 u ≤ D.s u
  have hl3_le : ∀ u ∈ D.Y, l3 u ≤ D.s u := by
    intro u _
    rw [s]
    refine Finset.card_le_card_of_injOn (fun x => (seg x.1.2).ν) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe] at hx ⊢
      have hcond := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hcond with rfl | rfl | rfl <;>
        exact (D.mem_S_iff _).mpr ⟨_, by dsimp [u0, u1, u2]; rw [flip_flip]⟩
    · intro x1 hx1 x2 hx2 hν
      simp only [Finset.mem_coe] at hx1 hx2
      dsimp only at hν
      have hc1 := (Finset.mem_filter.mp hx1).2
      have hc2 := (Finset.mem_filter.mp hx2).2
      have hsp1 := (hstar_all x1.1 x1.2).choose_spec.choose_spec
      have hsp2 := (hstar_all x2.1 x2.2).choose_spec.choose_spec
      rcases hsp1 with ⟨_, _, _, ht1a, ht1b, _, _, _, _, _, _, _, _⟩
      rcases hsp2 with ⟨_, _, _, ht2a, ht2b, _, _, _, _, _, _, _, _⟩
      have hr1 : ∃ r1 : ℤ, -3 ≤ r1 ∧ r1 ≤ 3 ∧
          flip u (seg x1.1.2).ν = D.v ((seg x1.1.1).o + (r1 : ZMod D.L)) := by
        dsimp only [u0, u1, u2, tOf] at hc1
        rcases hc1 with h | h | h
        · exact ⟨(hstar_all x1.1 x1.2).choose, by omega, by omega, by rw [h]; simp [flip_flip]⟩
        · exact ⟨(hstar_all x1.1 x1.2).choose - 1, by omega, by omega, by rw [h]; simp [flip_flip]⟩
        · exact ⟨(hstar_all x1.1 x1.2).choose + 1, by omega, by omega, by rw [h]; simp [flip_flip]⟩
      have hr2 : ∃ r2 : ℤ, -3 ≤ r2 ∧ r2 ≤ 3 ∧
          flip u (seg x2.1.2).ν = D.v ((seg x2.1.1).o + (r2 : ZMod D.L)) := by
        dsimp only [u0, u1, u2, tOf] at hc2
        rcases hc2 with h | h | h
        · exact ⟨(hstar_all x2.1 x2.2).choose, by omega, by omega, by rw [h]; simp [flip_flip]⟩
        · exact ⟨(hstar_all x2.1 x2.2).choose - 1, by omega, by omega, by rw [h]; simp [flip_flip]⟩
        · exact ⟨(hstar_all x2.1 x2.2).choose + 1, by omega, by omega, by rw [h]; simp [flip_flip]⟩
      rcases hr1 with ⟨r1, hr1a, hr1b, hfe1⟩
      rcases hr2 with ⟨r2, hr2a, hr2b, hfe2⟩
      have hv_eq : D.v ((seg x1.1.1).o + (r1 : ZMod D.L)) =
          D.v ((seg x2.1.1).o + (r2 : ZMod D.L)) := by
        rw [← hfe1, ← hfe2, hν]
      have hp_eq : x1.1.1 = x2.1.1 :=
        (D.seg_disjoint hH seg pos hpos ho hr1a hr1b hr2a hr2b (D.v_inj hv_eq)).1
      have hx1_eq : (seg x1.1.1).x = (seg x1.1.2).x := (Finset.mem_filter.mp x1.2).2.1
      have hx2_eq : (seg x2.1.1).x = (seg x2.1.2).x := (Finset.mem_filter.mp x2.2).2.1
      have hq_eq : x1.1.2 = x2.1.2 :=
        D.nu_inj_on_fiber hH seg pos hpos ho (by rw [← hx1_eq, hp_eq, hx2_eq]) hν
      exact Subtype.ext (Prod.ext hp_eq hq_eq)
  have hl4_le : ∀ u ∈ D.Y, l4 u ≤ D.s u := by
    intro u _
    rw [s]
    refine Finset.card_le_card_of_injOn (fun x => (seg x.1.1).ν) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe] at hx ⊢
      have hcond := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcond]
      exact (D.mem_S_iff _).mpr ⟨_, by dsimp [u3]; rw [flip_flip]⟩
    · intro x1 hx1 x2 hx2 hν
      simp only [Finset.mem_coe] at hx1 hx2
      dsimp only at hν
      have hc1 := (Finset.mem_filter.mp hx1).2
      have hc2 := (Finset.mem_filter.mp hx2).2
      have hsp1 := (hstar_all x1.1 x1.2).choose_spec.choose_spec
      have hsp2 := (hstar_all x2.1 x2.2).choose_spec.choose_spec
      rcases hsp1 with ⟨_, _, _, _, _, _, hmk1, _, _, _, _, _, _⟩
      rcases hsp2 with ⟨_, _, _, _, _, _, hmk2, _, _, _, _, _, _⟩
      dsimp only [u3, mOf] at hc1 hc2
      have hsgn_bound : ∀ {s : ℤ} {m : ℕ}, (s = 1 ∨ s = -1) → m ≤ 3 → -3 ≤ s * (m : ℤ) ∧ s * (m : ℤ) ≤ 3 := by
        intro s m hs hm; rcases hs with rfl | rfl <;> omega
      obtain ⟨hr1a, hr1b⟩ := hsgn_bound (seg x1.1.2).hsgn (hmk1.trans (seg x1.1.2).hk3)
      obtain ⟨hr2a, hr2b⟩ := hsgn_bound (seg x2.1.2).hsgn (hmk2.trans (seg x2.1.2).hk3)
      have hv_eq :
          D.v ((seg x1.1.2).o + (((seg x1.1.2).sgn * ((hstar_all x1.1 x1.2).choose_spec.choose : ℤ) : ℤ) : ZMod D.L)) =
          D.v ((seg x2.1.2).o + (((seg x2.1.2).sgn * ((hstar_all x2.1 x2.2).choose_spec.choose : ℤ) : ℤ) : ZMod D.L)) := by
        have h1 : flip u (seg x1.1.1).ν =
            D.v ((seg x1.1.2).o + (((seg x1.1.2).sgn * ((hstar_all x1.1 x1.2).choose_spec.choose : ℤ) : ℤ) : ZMod D.L)) := by
          rw [hc1]; simp [flip_flip]
        have h2 : flip u (seg x2.1.1).ν =
            D.v ((seg x2.1.2).o + (((seg x2.1.2).sgn * ((hstar_all x2.1 x2.2).choose_spec.choose : ℤ) : ℤ) : ZMod D.L)) := by
          rw [hc2]; simp [flip_flip]
        rw [← h1, ← h2, hν]
      have hq_eq : x1.1.2 = x2.1.2 :=
        (D.seg_disjoint hH seg pos hpos ho hr1a hr1b hr2a hr2b (D.v_inj hv_eq)).1
      have hx1_eq : (seg x1.1.1).x = (seg x1.1.2).x := (Finset.mem_filter.mp x1.2).2.1
      have hx2_eq : (seg x2.1.1).x = (seg x2.1.2).x := (Finset.mem_filter.mp x2.2).2.1
      have hp_eq : x1.1.1 = x2.1.1 :=
        D.nu_inj_on_fiber hH seg pos hpos ho (by rw [hx1_eq, hq_eq, ← hx2_eq]) hν
      exact Subtype.ext (Prod.ext hp_eq hq_eq)
  -- Combine into 3 * n * A.card ≤ 4 * n * D.Delta
  have htotal : 3 * n * A.card ≤ 4 * n * D.Delta := by
    calc 3 * n * A.card
        ≤ ∑ u ∈ D.Y, (l3 u * W3 u + l4 u * W4 u) := by rw [← hsum_eq]; exact hsum_lower
      _ ≤ ∑ u ∈ D.Y, (D.s u * W3 u + D.s u * W4 u) := by
          refine Finset.sum_le_sum fun u hu => Nat.add_le_add
            (Nat.mul_le_mul_right _ (hl3_le u hu)) (Nat.mul_le_mul_right _ (hl4_le u hu))
      _ ≤ ∑ u ∈ D.Y, 4 * n * D.δ u := by
          refine Finset.sum_le_sum fun u _ =>
            weight_pointwise (D.s u) (D.δ u) n (D.s_add_delta u)
      _ = 4 * n * D.Delta := by rw [← Finset.mul_sum, Delta]
  have h1 : n * (3 * A.card) ≤ n * (4 * D.Delta) := by linarith
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

/-! ### Main quadratic inequality relating `Delta` and `H = L / 14` -/

/-- For any coil of length `L ≥ 28` in `Q_n` (`n ≥ 1`), with `H = L / 14`,
    `3 * n * H ^ 2 ≤ 16 * Δ ^ 2 + 192 * H * Δ`. -/
lemma delta_quadratic_bound (hn : 1 ≤ n) (hL28 : 28 ≤ D.L) :
    3 * n * (D.L / 14) ^ 2 ≤ 16 * D.Delta ^ 2 + 192 * (D.L / 14) * D.Delta := by
  classical
  set H := D.L / 14
  have hH : 14 * H ≤ D.L := Nat.mul_div_le D.L 14
  obtain ⟨seg, pos, hpos, ho⟩ := D.exists_disjoint_heavySegs (by omega : 14 ≤ D.L)
  set X : Finset (Finset (Fin n)) := Finset.univ.image (fun p => (seg p).x)
  set A : Finset (Fin H × Fin H) :=
    Finset.univ.filter (fun pq => D.Admissible seg pq.1 pq.2)
  have hK : n * X.card ≤ 4 * D.Delta := by
    have hsubY : X ⊆ D.Y := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      exact (seg p).hxY
    calc n * X.card = ∑ _x ∈ X, n := by simp [mul_comm]
      _ ≤ ∑ x ∈ X, 4 * D.δ x := by
          refine Finset.sum_le_sum fun x hx => ?_
          rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
          exact (seg p).hheavy
      _ = 4 * ∑ x ∈ X, D.δ x := by rw [← Finset.mul_sum]
      _ ≤ 4 * D.Delta := Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset hsubY)
  have hlow : H ^ 2 ≤ X.card * (A.card + 16 * H) :=
    D.card_admissible_lower hH seg pos hpos ho
  have hup : 3 * A.card ≤ 4 * D.Delta :=
    D.card_admissible_upper hn hH seg pos hpos ho
  calc 3 * n * H ^ 2
      ≤ 3 * n * (X.card * (A.card + 16 * H)) := Nat.mul_le_mul_left _ hlow
    _ = (n * X.card) * (3 * A.card + 48 * H) := by ring
    _ ≤ (4 * D.Delta) * (4 * D.Delta + 48 * H) :=
        Nat.mul_le_mul hK (by omega)
    _ = 16 * D.Delta ^ 2 + 192 * H * D.Delta := by ring

end CoilData

end SnakeInBox
