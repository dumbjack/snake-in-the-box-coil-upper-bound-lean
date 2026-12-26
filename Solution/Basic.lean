module

public import Mathlib

@[expose] public section

universe u

namespace SnakeInBox

open SimpleGraph symmDiff Finset

/--
A graph on the power set of `Fin n`, where two sets are adjacent if they differ by a single element.
-/
def Hypercube (n : ℕ) : SimpleGraph (Finset (Fin n)) := fromRel fun a b => (a ∆ b).card = 1

/--
A subgraph `G'` is a 'snake' of length `k` in graph `G` if it is an induced path of length `k`.
-/
def IsSnakeInGraphOfLength {V : Type u} [DecidableEq V] (G : SimpleGraph V) (G' : Subgraph G)
    (k : ℕ) : Prop :=
  G'.IsInduced ∧ ∃ u v : V, ∃ (P : G.Walk u v), P.IsPath ∧ G' = P.toSubgraph ∧ P.length = k

/--
The length of the longest induced path (or 'snake') in a graph `G`.
-/
noncomputable def LongestSnakeInGraph {V : Type u} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ (S : Subgraph G), IsSnakeInGraphOfLength G S k}

/--
The length of the longest snake for the `Hypercube n` graph.
-/
noncomputable def LongestSnakeInTheBox (n : ℕ) : ℕ := LongestSnakeInGraph <| Hypercube n

/--
A subgraph `G'` is a 'coil' of length `k` in graph `G` if it is an induced cycle of length `k`.
-/
def IsCoilInGraphOfLength {V : Type u} [DecidableEq V] (G : SimpleGraph V) (G' : Subgraph G)
    (k : ℕ) : Prop :=
  G'.IsInduced ∧ ∃ u : V, ∃ (P : G.Walk u u), P.IsCycle ∧ G' = P.toSubgraph ∧ P.length = k

/--
The length of the longest induced cycle (or 'coil') in a graph `G`.
-/
noncomputable def LongestCoilInGraph {V : Type u} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ (S : Subgraph G), IsCoilInGraphOfLength G S k}

/--
The length of the longest coil for the `Hypercube n` graph.
-/
noncomputable def LongestCoilInTheBox (n : ℕ) : ℕ := LongestCoilInGraph <| Hypercube n

/-! ### Hypercube flip arithmetic -/

def flip {n : ℕ} (x : Finset (Fin n)) (c : Fin n) : Finset (Fin n) := x ∆ {c}

lemma flip_flip {n : ℕ} (x : Finset (Fin n)) (c : Fin n) : flip (flip x c) c = x := by
  simp [flip]

lemma flip_comm {n : ℕ} (x : Finset (Fin n)) (a b : Fin n) :
    flip (flip x a) b = flip (flip x b) a := by
  simp only [flip, symmDiff_assoc]
  rw [symmDiff_comm ({a} : Finset (Fin n)) {b}]

lemma symmDiff_flip_self {n : ℕ} (x : Finset (Fin n)) (c : Fin n) :
    x ∆ flip x c = {c} := by
  simp [flip]

lemma flip_ne {n : ℕ} (x : Finset (Fin n)) (c : Fin n) : flip x c ≠ x := by
  intro h
  have h1 : x ∆ flip x c = ⊥ := by rw [h, symmDiff_self]
  rw [symmDiff_flip_self] at h1
  exact Finset.singleton_ne_empty c h1

lemma flip_inj_right {n : ℕ} (x : Finset (Fin n)) : Function.Injective (flip x) := by
  intro a b h
  have h1 : x ∆ flip x a = x ∆ flip x b := congrArg (x ∆ ·) h
  rw [symmDiff_flip_self, symmDiff_flip_self] at h1
  exact Finset.singleton_injective h1

lemma flip_inj_left {n : ℕ} (c : Fin n) :
    Function.Injective (fun x : Finset (Fin n) => flip x c) := by
  intro x y h
  have h1 := congrArg (fun z => flip z c) h
  simpa [flip_flip] using h1

lemma hypercube_adj_iff {n : ℕ} {a b : Finset (Fin n)} :
    (Hypercube n).Adj a b ↔ ∃ c : Fin n, b = flip a c := by
  simp only [Hypercube, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
      refine ⟨c, ?_⟩
      have : a ∆ (a ∆ b) = a ∆ {c} := congrArg (a ∆ ·) hc
      simpa [flip, symmDiff_assoc] using this
    · rw [symmDiff_comm] at h
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
      refine ⟨c, ?_⟩
      have : a ∆ (a ∆ b) = a ∆ {c} := congrArg (a ∆ ·) hc
      simpa [flip, symmDiff_assoc] using this
  · rintro ⟨c, rfl⟩
    refine ⟨(flip_ne a c).symm, Or.inl ?_⟩
    rw [symmDiff_flip_self, Finset.card_singleton]

lemma adj_flip {n : ℕ} (x : Finset (Fin n)) (c : Fin n) :
    (Hypercube n).Adj x (flip x c) :=
  hypercube_adj_iff.mpr ⟨c, rfl⟩

/-! ### Induced cycle representation -/

structure CoilData (n : ℕ) where
  L : ℕ
  hL3 : 3 ≤ L
  v : ZMod L → Finset (Fin n)
  v_inj : Function.Injective v
  v_induced : ∀ i j : ZMod L, (Hypercube n).Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1
  c : ZMod L → Fin n
  hc : ∀ i : ZMod L, v (i + 1) = flip (v i) (c i)

namespace CoilData

variable {n : ℕ} (D : CoilData n)

instance : NeZero D.L := ⟨by have := D.hL3; omega⟩

lemma v_sub_one (i : ZMod D.L) : D.v (i - 1) = flip (D.v i) (D.c (i - 1)) := by
  have h := D.hc (i - 1)
  rw [sub_add_cancel] at h
  rw [h, flip_flip]

def S : Finset (Finset (Fin n)) := Finset.univ.image D.v

def Y : Finset (Finset (Fin n)) := Finset.univ \ D.S

lemma card_S : D.S.card = D.L := by
  rw [S, Finset.card_image_of_injective _ D.v_inj, Finset.card_univ, ZMod.card]

lemma card_Y : D.Y.card = 2 ^ n - D.L := by
  rw [Y, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin, D.card_S]

lemma card_S_le : D.L ≤ 2 ^ n := by
  have h : D.S.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  simpa [D.card_S, Fintype.card_finset, Fintype.card_fin] using h

lemma mem_S_iff (x : Finset (Fin n)) : x ∈ D.S ↔ ∃ i : ZMod D.L, D.v i = x := by
  simp [S]

lemma mem_Y_iff (x : Finset (Fin n)) : x ∈ D.Y ↔ x ∉ D.S := by
  simp [Y]

lemma flip_mem_S_iff (i : ZMod D.L) (d : Fin n) :
    flip (D.v i) d ∈ D.S ↔ d = D.c (i - 1) ∨ d = D.c i := by
  rw [mem_S_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hadj : (Hypercube n).Adj (D.v i) (D.v j) := by
      rw [hj]; exact adj_flip _ _
    rcases (D.v_induced i j).mp hadj with rfl | rfl
    · right
      rw [D.hc i] at hj
      exact (flip_inj_right (D.v i) hj).symm
    · left
      rw [D.v_sub_one i] at hj
      exact (flip_inj_right (D.v i) hj).symm
  · rintro (rfl | rfl)
    · exact ⟨i - 1, D.v_sub_one i⟩
    · exact ⟨i + 1, D.hc i⟩

lemma flip_mem_Y_iff (i : ZMod D.L) (d : Fin n) :
    flip (D.v i) d ∈ D.Y ↔ d ≠ D.c (i - 1) ∧ d ≠ D.c i := by
  rw [mem_Y_iff, flip_mem_S_iff, not_or]

lemma c_ne_next (i : ZMod D.L) : D.c i ≠ D.c (i + 1) := by
  intro h
  have h1 : D.v (i + 2) = D.v i := by
    calc D.v (i + 2) = D.v ((i + 1) + 1) := by ring_nf
      _ = flip (D.v (i + 1)) (D.c (i + 1)) := D.hc (i + 1)
      _ = flip (flip (D.v i) (D.c i)) (D.c i) := by rw [D.hc i, ← h]
      _ = D.v i := flip_flip _ _
  have h2 : i + 2 = i := D.v_inj h1
  have h3 : (2 : ZMod D.L) = 0 := by
    have := congrArg (· - i) h2
    simpa using this
  have h4 : D.L ∣ 2 := (ZMod.natCast_eq_zero_iff 2 D.L).mp h3
  have h5 : D.L ≤ 2 := Nat.le_of_dvd (by decide) h4
  have := D.hL3
  omega

lemma c_ne_next2 (hL5 : 5 ≤ D.L) (i : ZMod D.L) : D.c i ≠ D.c (i + 2) := by
  intro h
  have h1 : D.v (i + 3) = flip (D.v i) (D.c (i + 1)) := by
    calc D.v (i + 3) = D.v ((i + 2) + 1) := by ring_nf
      _ = flip (D.v (i + 2)) (D.c (i + 2)) := D.hc (i + 2)
      _ = flip (D.v ((i + 1) + 1)) (D.c i) := by rw [← h]; ring_nf
      _ = flip (flip (flip (D.v i) (D.c i)) (D.c (i + 1))) (D.c i) := by rw [D.hc (i + 1), D.hc i]
      _ = flip (flip (flip (D.v i) (D.c i)) (D.c i)) (D.c (i + 1)) := flip_comm _ _ _
      _ = flip (D.v i) (D.c (i + 1)) := by rw [flip_flip]
  have hadj : (Hypercube n).Adj (D.v i) (D.v (i + 3)) := by
    rw [h1]; exact adj_flip _ _
  rcases (D.v_induced i (i + 3)).mp hadj with h2 | h2
  · have h3 : (2 : ZMod D.L) = 0 := by
      have := congrArg (· - i - 1) h2
      ring_nf at this ⊢; exact this
    have h4 : D.L ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 D.L).mp h3)
    omega
  · have h3 : (4 : ZMod D.L) = 0 := by
      have := congrArg (· - i + 1) h2
      ring_nf at this ⊢; exact this
    have h4 : D.L ≤ 4 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 4 D.L).mp h3)
    omega

lemma not_two_repeat_three (hL7 : 7 ≤ D.L) (i : ZMod D.L)
    (h1 : D.c i = D.c (i + 3)) (h2 : D.c (i + 1) = D.c (i + 4)) : False := by
  have hv5 : D.v (i + 5) = flip (D.v i) (D.c (i + 2)) := by
    have s1 : D.v (i + 1) = flip (D.v i) (D.c i) := D.hc i
    have s2 : D.v (i + 2) = flip (D.v (i + 1)) (D.c (i + 1)) := by
      have := D.hc (i + 1); ring_nf at this ⊢; exact this
    have s3 : D.v (i + 3) = flip (D.v (i + 2)) (D.c (i + 2)) := by
      have := D.hc (i + 2); ring_nf at this ⊢; exact this
    have s4 : D.v (i + 4) = flip (D.v (i + 3)) (D.c (i + 3)) := by
      have := D.hc (i + 3); ring_nf at this ⊢; exact this
    have s5 : D.v (i + 5) = flip (D.v (i + 4)) (D.c (i + 4)) := by
      have := D.hc (i + 4); ring_nf at this ⊢; exact this
    rw [s5, s4, s3, s2, s1, ← h1, ← h2]
    rw [flip_comm _ (D.c (i + 2)) (D.c i), flip_comm _ (D.c (i + 1)) (D.c i), flip_flip]
    rw [flip_comm _ (D.c (i + 2)) (D.c (i + 1)), flip_flip]
  have hadj : (Hypercube n).Adj (D.v i) (D.v (i + 5)) := by
    rw [hv5]; exact adj_flip _ _
  rcases (D.v_induced i (i + 5)).mp hadj with ha | ha
  · have h3 : (4 : ZMod D.L) = 0 := by
      have := congrArg (· - i - 1) ha; ring_nf at this ⊢; exact this
    have h4 : D.L ≤ 4 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 4 D.L).mp h3)
    omega
  · have h3 : (6 : ZMod D.L) = 0 := by
      have := congrArg (· - i + 1) ha; ring_nf at this ⊢; exact this
    have h4 : D.L ≤ 6 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 6 D.L).mp h3)
    omega

/-! ### Degree counts in S and Y -/

def s (u : Finset (Fin n)) : ℕ := (Finset.univ.filter fun a : Fin n => flip u a ∈ D.S).card

def δ (u : Finset (Fin n)) : ℕ := (Finset.univ.filter fun a : Fin n => flip u a ∈ D.Y).card

lemma s_add_delta (u : Finset (Fin n)) : D.s u + D.δ u = n := by
  have hpart : (Finset.univ.filter fun a : Fin n => flip u a ∈ D.S).card +
      (Finset.univ.filter fun a : Fin n => flip u a ∉ D.S).card = (Finset.univ : Finset (Fin n)).card :=
    Finset.card_filter_add_card_filter_not (fun a : Fin n => flip u a ∈ D.S)
  simpa [s, δ, mem_Y_iff] using hpart

lemma s_v (i : ZMod D.L) : D.s (D.v i) = 2 := by
  have hset : (Finset.univ.filter fun a : Fin n => flip (D.v i) a ∈ D.S) =
      {D.c (i - 1), D.c i} := by
    ext a
    simp [D.flip_mem_S_iff]
  rw [s, hset, Finset.card_pair]
  have hne := D.c_ne_next (i - 1)
  rwa [sub_add_cancel] at hne

lemma delta_v (hn : 2 ≤ n) (i : ZMod D.L) : D.δ (D.v i) = n - 2 := by
  have := D.s_add_delta (D.v i)
  rw [D.s_v i] at this
  omega

lemma sum_Y_s (hn : 2 ≤ n) : ∑ u ∈ D.Y, D.s u = (n - 2) * D.L := by
  have hLHS : ∑ u ∈ D.Y, D.s u =
      ((D.Y ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => flip p.1 p.2 ∈ D.S).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [s, Finset.card_filter]
  have hRHS : (n - 2) * D.L =
      ((D.S ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => flip p.1 p.2 ∈ D.Y).card := by
    rw [Finset.card_filter, Finset.sum_product]
    have h1 : ∀ u ∈ D.S, ∑ a : Fin n, (if flip u a ∈ D.Y then (1 : ℕ) else 0) = n - 2 := by
      intro u hu
      obtain ⟨i, rfl⟩ := (D.mem_S_iff u).mp hu
      have hd := D.delta_v hn i
      rw [δ, Finset.card_filter] at hd
      exact hd
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, D.card_S, mul_comm]
  rw [hLHS, hRHS]
  refine Finset.card_bij (fun p _ => (flip p.1 p.2, p.2)) ?_ ?_ ?_
  · rintro ⟨u, a⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    exact ⟨hp.2, by simpa [flip_flip] using hp.1⟩
  · rintro ⟨u₁, a₁⟩ _ ⟨u₂, a₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hu, rfl⟩
    exact Prod.ext (flip_inj_left a₁ hu) rfl
  · rintro ⟨v, a⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    refine ⟨(flip v a, a), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨hp.2, by simpa [flip_flip] using hp.1⟩
    · simp [flip_flip]

def Delta : ℕ := ∑ u ∈ D.Y, D.δ u

lemma sum_Y_s_add_Delta : (∑ u ∈ D.Y, D.s u) + D.Delta = n * (2 ^ n - D.L) := by
  rw [Delta, ← Finset.sum_add_distrib]
  have h1 : ∑ u ∈ D.Y, (D.s u + D.δ u) = ∑ _u ∈ D.Y, n :=
    Finset.sum_congr rfl fun u _ => D.s_add_delta u
  rw [h1, Finset.sum_const, smul_eq_mul, D.card_Y, mul_comm]

lemma Delta_real (hn : 2 ≤ n) :
    (D.Delta : ℝ) = (n : ℝ) * (2 : ℝ) ^ n - (2 * (n : ℝ) - 2) * (D.L : ℝ) := by
  have h1 := D.sum_Y_s_add_Delta
  rw [D.sum_Y_s hn] at h1
  have hL : D.L ≤ 2 ^ n := D.card_S_le
  have h1r : (((n - 2) * D.L + D.Delta : ℕ) : ℝ) = ((n * (2 ^ n - D.L) : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast [Nat.cast_sub hn, Nat.cast_sub hL] at h1r
  linarith

lemma trivial_bound (hn : 2 ≤ n) : (n - 1) * D.L ≤ n * 2 ^ (n - 1) := by
  have hΔ : (0 : ℝ) ≤ D.Delta := Nat.cast_nonneg _
  rw [D.Delta_real hn] at hΔ
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  rw [hpow] at hΔ
  have h2 : (((n - 1) * D.L : ℕ) : ℝ) ≤ ((n * 2 ^ (n - 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    linarith
  exact_mod_cast h2

end CoilData

/-! ### Extracting `CoilData` from `IsCoilInGraphOfLength` -/

lemma walk_mem_edges_iff_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (e : Sym2 V) :
    e ∈ P.edges → ∃ k < P.length, e = s(P.getVert k, P.getVert (k + 1)) := by
  induction P with
  | nil => simp
  | cons hadj P' ih =>
    intro he
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := ih he'
      exact ⟨k + 1, by simp [hk], by simp⟩

lemma exists_coilData_of_isCoil {n L : ℕ} {G' : Subgraph (Hypercube n)}
    (h : IsCoilInGraphOfLength (Hypercube n) G' L) : ∃ D : CoilData n, D.L = L := by
  rcases h with ⟨hInd, u, P, hCyc, rfl, rfl⟩
  have hL3 : 3 ≤ P.length := hCyc.three_le_length
  have : NeZero P.length := ⟨by omega⟩
  have : Fact (1 < P.length) := ⟨by omega⟩
  let v : ZMod P.length → Finset (Fin n) := fun i => P.getVert i.val
  have hv_zero : v 0 = u := by
    simp [v, ZMod.val_zero]
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hi : i.val < P.length := i.val_lt
    have hj : j.val < P.length := j.val_lt
    have hnodup : P.support.tail.Nodup := hCyc.support_nodup
    have hlen : P.support.length = P.length + 1 := P.length_support
    have hval : i.val = j.val := by
      by_contra hne
      have hget : ∀ k : ℕ, (hk : k ≤ P.length) → P.support[k]'(by omega) = P.getVert k :=
        fun k hk => (P.getVert_eq_support_getElem hk).symm
      have htail_get : ∀ k : ℕ, (hk : k < P.length) →
          P.support.tail[k]'(by simp [hlen]; omega) = P.getVert (k + 1) := by
        intro k hk
        rw [List.getElem_tail]
        exact hget (k + 1) (by omega)
      have hlast : P.getVert P.length = P.getVert 0 := by
        rw [P.getVert_length, P.getVert_zero]
      let f : ℕ → ℕ := fun k => if k = 0 then P.length - 1 else k - 1
      have hf_lt : ∀ k, k < P.length → f k < P.support.tail.length := by
        intro k hk; simp only [f, List.length_tail, hlen]; split_ifs <;> omega
      have hf_eq : ∀ k (hk : k < P.length), P.support.tail[f k]'(hf_lt k hk) = P.getVert k := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0
          simp only [f, ↓reduceIte]
          rw [htail_get (P.length - 1) (by omega)]
          have : P.length - 1 + 1 = P.length := by omega
          rw [this, hlast]
        · simp only [f, hk0, ↓reduceIte]
          rw [htail_get (k - 1) (by omega)]
          have : k - 1 + 1 = k := by omega
          rw [this]
      have heq_tail : P.support.tail[f i.val]'(hf_lt i.val hi) =
          P.support.tail[f j.val]'(hf_lt j.val hj) := by
        rw [hf_eq i.val hi, hf_eq j.val hj]
        exact hij
      have hfeq : f i.val = f j.val :=
        (List.Nodup.getElem_inj_iff hnodup).mp heq_tail
      simp only [f] at hfeq
      split_ifs at hfeq <;> omega
    exact (ZMod.val_injective P.length) hval
  have hv_adj_succ : ∀ i : ZMod P.length, (Hypercube n).Adj (v i) (v (i + 1)) := by
    intro i
    have hi : i.val < P.length := i.val_lt
    by_cases hlast : i.val + 1 = P.length
    · have h0 : i + 1 = 0 := by
        apply ZMod.val_injective P.length
        rw [ZMod.val_add, ZMod.val_one, ZMod.val_zero, hlast, Nat.mod_self]
      rw [h0, hv_zero]
      have h1 := P.adj_getVert_succ hi
      rwa [hlast, P.getVert_length] at h1
    · have hval : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
      simpa [v, hval] using P.adj_getVert_succ hi
  have hv_induced : ∀ i j : ZMod P.length,
      (Hypercube n).Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1 := by
    intro i j
    constructor
    · intro hadj
      have hvi : v i ∈ P.toSubgraph.verts :=
        P.mem_verts_toSubgraph.mpr (P.getVert_mem_support i.val)
      have hvj : v j ∈ P.toSubgraph.verts :=
        P.mem_verts_toSubgraph.mpr (P.getVert_mem_support j.val)
      have hGadj : P.toSubgraph.Adj (v i) (v j) := hInd hvi hvj hadj
      obtain ⟨k, hk_eq, hk_len⟩ := P.toSubgraph_adj_iff.mp hGadj
      let k' : ZMod P.length := (k : ZMod P.length)
      have hk'val : k'.val = k := ZMod.val_natCast_of_lt hk_len
      have hvk : P.getVert k = v k' := by simp [v, hk'val]
      have hvk1 : P.getVert (k + 1) = v (k' + 1) := by
        by_cases hlast : k + 1 = P.length
        · have h0 : k' + 1 = 0 := by
            apply ZMod.val_injective P.length
            rw [ZMod.val_add, hk'val, ZMod.val_one, ZMod.val_zero, hlast, Nat.mod_self]
          rw [h0, hv_zero, hlast, P.getVert_length]
        · have hval : (k' + 1).val = k + 1 := by
            rw [ZMod.val_add, hk'val, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
          simp [v, hval]
      rw [hvk, hvk1, Sym2.eq_iff] at hk_eq
      rcases hk_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi' : k' = i := hv_inj h1
        have hj' : k' + 1 = j := hv_inj h2
        left; rw [← hj', hi']
      · have hj' : k' = j := hv_inj h1
        have hi' : k' + 1 = i := hv_inj h2
        right; rw [← hj', ← hi']; ring
    · rintro (rfl | rfl)
      · exact hv_adj_succ i
      · exact (hv_adj_succ (i - 1)).symm |> fun h => by rwa [sub_add_cancel] at h
  choose c hc using fun i => hypercube_adj_iff.mp (hv_adj_succ i)
  exact ⟨{ L := P.length, hL3 := hL3, v := v, v_inj := hv_inj, v_induced := hv_induced, c := c, hc := hc }, rfl⟩

end SnakeInBox
