/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FacilityReallocation.Basic
public import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

@[expose] public section

namespace FacilityReallocation

private lemma median_idx_lt {n : ℕ} (hn : 0 < n) : (n - 1) / 2 < n :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hn Nat.one_pos)

lemma card_le_lowerMedian {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    (n + 1) / 2 ≤ (Finset.univ.filter fun i : Fin n => a i ≤ lowerMedian hn a).card := by
  let idx : Fin n := ⟨(n - 1) / 2, median_idx_lt hn⟩
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n => k.val ≤ (n - 1) / 2
  have hS_card : S.card = (n + 1) / 2 := by
    have hcard : S.card = (Finset.range ((n - 1) / 2 + 1)).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_range]; omega
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm
        simp only [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
    rw [hcard, Finset.card_range]
    omega
  have hsub : S.map (Tuple.sort a).toEmbedding ⊆
      Finset.univ.filter fun i : Fin n => a i ≤ lowerMedian hn a := by
    intro i hi
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    obtain ⟨k, hk, rfl⟩ := hi
    have hkle : k ≤ idx := (Finset.mem_filter.mp hk).2
    exact Tuple.monotone_sort a hkle
  calc
    (n + 1) / 2 = S.card := hS_card.symm
    _ = (S.map (Tuple.sort a).toEmbedding).card := (Finset.card_map _).symm
    _ ≤ (Finset.univ.filter fun i : Fin n => a i ≤ lowerMedian hn a).card :=
      Finset.card_le_card hsub

lemma card_ge_lowerMedian {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    n + 1 - (n + 1) / 2 ≤ (Finset.univ.filter fun i : Fin n => lowerMedian hn a ≤ a i).card := by
  let idx : Fin n := ⟨(n - 1) / 2, median_idx_lt hn⟩
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n => (n - 1) / 2 ≤ k.val
  have hS_card : S.card = n + 1 - (n + 1) / 2 := by
    have hcompl : (Finset.univ.filter fun k : Fin n => k.val < (n - 1) / 2).card + S.card = n := by
      have hdisj : Disjoint (Finset.univ.filter fun k : Fin n => k.val < (n - 1) / 2) S := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        omega
      have hunion : (Finset.univ.filter fun k : Fin n => k.val < (n - 1) / 2) ∪ S = Finset.univ := by
        ext k
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hlt_card : (Finset.univ.filter fun k : Fin n => k.val < (n - 1) / 2).card = (n - 1) / 2 := by
      have hfin : (Finset.univ.filter fun k : Fin n => k.val < (n - 1) / 2) =
          (Finset.range ((n - 1) / 2)).attach.map
            ⟨fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) (median_idx_lt hn)⟩,
             fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k.val, hk, Fin.eta k k.isLt⟩
        · rintro ⟨m, hm, rfl⟩; exact hm
      rw [hfin, Finset.card_map, Finset.card_attach, Finset.card_range]
    omega
  have hsub : S.map (Tuple.sort a).toEmbedding ⊆
      Finset.univ.filter fun i : Fin n => lowerMedian hn a ≤ a i := by
    intro i hi
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    obtain ⟨k, hk, rfl⟩ := hi
    have hle : idx ≤ k := (Finset.mem_filter.mp hk).2
    exact Tuple.monotone_sort a hle
  calc
    n + 1 - (n + 1) / 2 = S.card := hS_card.symm
    _ = (S.map (Tuple.sort a).toEmbedding).card := (Finset.card_map _).symm
    _ ≤ (Finset.univ.filter fun i : Fin n => lowerMedian hn a ≤ a i).card :=
      Finset.card_le_card hsub

lemma card_lt_lowerMedian {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    (Finset.univ.filter fun i : Fin n => a i < lowerMedian hn a).card + 1 ≤ (n + 1) / 2 := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => a i < lowerMedian hn a)
      (Finset.univ.filter fun i : Fin n => lowerMedian hn a ≤ a i) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    linarith
  have hunion : (Finset.univ.filter fun i : Fin n => a i < lowerMedian hn a) ∪
      (Finset.univ.filter fun i : Fin n => lowerMedian hn a ≤ a i) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge _ _
  have hsum : (Finset.univ.filter fun i : Fin n => a i < lowerMedian hn a).card +
      (Finset.univ.filter fun i : Fin n => lowerMedian hn a ≤ a i).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hge := card_ge_lowerMedian hn a
  omega

lemma card_gt_lowerMedian {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    (Finset.univ.filter fun i : Fin n => lowerMedian hn a < a i).card ≤ n - (n + 1) / 2 := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => a i ≤ lowerMedian hn a)
      (Finset.univ.filter fun i : Fin n => lowerMedian hn a < a i) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    linarith
  have hunion : (Finset.univ.filter fun i : Fin n => a i ≤ lowerMedian hn a) ∪
      (Finset.univ.filter fun i : Fin n => lowerMedian hn a < a i) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt _ _
  have hsum : (Finset.univ.filter fun i : Fin n => a i ≤ lowerMedian hn a).card +
      (Finset.univ.filter fun i : Fin n => lowerMedian hn a < a i).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hle := card_le_lowerMedian hn a
  omega

lemma lowerMedian_single_strategyProof {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (i : Fin n) (b : ℝ) :
    |a i - lowerMedian hn a| ≤ |a i - lowerMedian hn (Function.update a i b)| := by
  set m := lowerMedian hn a
  set a' := Function.update a i b
  set m' := lowerMedian hn a'
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · by_cases hai : a i ≤ m
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · exfalso
      push Not at hai
      have hsub : (Finset.univ.filter fun j : Fin n => a j ≤ m) ⊆
          (Finset.univ.filter fun j : Fin n => a' j < m') := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hji : j ≠ i := fun h => by subst h; linarith
        simp only [a', Function.update_of_ne hji]
        linarith
      have hc1 := card_le_lowerMedian hn a
      have hc2 := card_lt_lowerMedian hn a'
      have hc3 := Finset.card_le_card hsub
      dsimp only [m, m'] at hc3
      omega
  · rw [heq]
  · by_cases hai : m ≤ a i
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · exfalso
      push Not at hai
      have hsub : (Finset.univ.filter fun j : Fin n => m ≤ a j) ⊆
          (Finset.univ.filter fun j : Fin n => m' < a' j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hji : j ≠ i := fun h => by subst h; linarith
        simp only [a', Function.update_of_ne hji]
        linarith
      have hc1 := card_ge_lowerMedian hn a
      have hc2 := card_gt_lowerMedian hn a'
      have hc3 := Finset.card_le_card hsub
      dsimp only [m, m'] at hc3
      omega

lemma lowerMedianMech_isStrategyProof (n : ℕ) (hn : 0 < n) (T : ℕ) :
    IsStrategyProof (lowerMedianMech n hn T) := by
  intro x i u
  refine Finset.sum_le_sum fun t _ => ?_
  have hupd : (fun j : Fin n => Function.update x i u j t) =
      Function.update (fun j : Fin n => x j t) i (u t) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp only [lowerMedianMech, hupd]
  exact lowerMedian_single_strategyProof hn (fun j => x j t) i (u t)

lemma lowerMedian_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    lowerMedian hn (fun _ : Fin n => c) = c := rfl

lemma lowerMedian_service_bounds {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (v : ℝ) :
    (((n + 1) / 2 : ℕ) : ℝ) * |lowerMedian hn a - v| ≤ ∑ i : Fin n, |v - a i| ∧
    ∑ i : Fin n, |lowerMedian hn a - a i| ≤
      ∑ i : Fin n, |v - a i| + ((n : ℝ) - 2 * (((n + 1) / 2 : ℕ) : ℝ)) * |lowerMedian hn a - v| := by
  set m := lowerMedian hn a
  set h : ℕ := (n + 1) / 2
  set r := |m - v|
  have hr : 0 ≤ r := abs_nonneg _
  suffices hgen : ∀ S : Finset (Fin n),
      h ≤ S.card →
      (∀ i ∈ S, |v - a i| = |m - a i| + r) →
      (h : ℝ) * r ≤ ∑ i : Fin n, |v - a i| ∧
      ∑ i : Fin n, |m - a i| ≤ ∑ i : Fin n, |v - a i| + ((n : ℝ) - 2 * (h : ℝ)) * r by
    by_cases hvm : v ≤ m
    · refine hgen (Finset.univ.filter fun i : Fin n => m ≤ a i) ?_ ?_
      · have hge := card_ge_lowerMedian hn a; dsimp only [m, h]; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hr_eq : r = m - v := abs_of_nonneg (by linarith)
        rw [hr_eq, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
    · push Not at hvm
      refine hgen (Finset.univ.filter fun i : Fin n => a i ≤ m) (card_le_lowerMedian hn a) ?_
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hr_eq : r = v - m := by dsimp [r]; rw [abs_of_neg (by linarith)]; ring
      rw [hr_eq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
  intro S hS hEq
  constructor
  · have h1 : (S.card : ℝ) * r ≤ ∑ i ∈ S, |v - a i| := by
      calc
        (S.card : ℝ) * r = ∑ _i ∈ S, r := by simp
        _ ≤ ∑ i ∈ S, |v - a i| := Finset.sum_le_sum fun i hi => by
          rw [hEq i hi]; linarith [abs_nonneg (m - a i)]
    have h2 : (h : ℝ) * r ≤ (S.card : ℝ) * r :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hr
    have h3 : ∑ i ∈ S, |v - a i| ≤ ∑ i : Fin n, |v - a i| :=
      Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _
    linarith
  · have hsplit : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = ∑ i ∈ S, f i + ∑ i ∈ Sᶜ, f i := fun f =>
      (Finset.sum_add_sum_compl S f).symm
    have hdiff_in : ∑ i ∈ S, (|m - a i| - |v - a i|) = -(S.card : ℝ) * r := by
      have : ∀ i ∈ S, |m - a i| - |v - a i| = -r := fun i hi => by linarith [hEq i hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    have hdiff_out : ∑ i ∈ Sᶜ, (|m - a i| - |v - a i|) ≤ ((Sᶜ).card : ℝ) * r := by
      calc
        ∑ i ∈ Sᶜ, (|m - a i| - |v - a i|) ≤ ∑ _i ∈ Sᶜ, r := by
          refine Finset.sum_le_sum fun i _ => ?_
          have htri : |m - a i| ≤ |m - v| + |v - a i| := by
            have := abs_add_le (m - v) (v - a i)
            simpa [sub_add_sub_cancel] using this
          linarith
        _ = ((Sᶜ).card : ℝ) * r := by simp
    have hcard_compl : ((Sᶜ).card : ℝ) = (n : ℝ) - (S.card : ℝ) := by
      have hc : S.card + (Sᶜ).card = n := by simp [Fintype.card_fin]
      have : (S.card : ℝ) + ((Sᶜ).card : ℝ) = (n : ℝ) := by exact_mod_cast hc
      linarith
    have hle_diff : ∑ i : Fin n, |m - a i| - ∑ i : Fin n, |v - a i| ≤
        ((n : ℝ) - 2 * (S.card : ℝ)) * r := by
      rw [← Finset.sum_sub_distrib, hsplit, hdiff_in]
      nlinarith [hdiff_out, hcard_compl]
    have hScard_real : (h : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hS
    have hcoef : ((n : ℝ) - 2 * (S.card : ℝ)) * r ≤ ((n : ℝ) - 2 * (h : ℝ)) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr
    linarith

lemma prevPos_diff_sum_le {T : ℕ} (s : ℝ) (m v : Fin T → ℝ) :
    ∑ t : Fin T, |prevPos s v t - prevPos s m t| ≤ ∑ t : Fin T, |v t - m t| := by
  induction T with
  | zero => simp
  | succ T' =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : |prevPos s v 0 - prevPos s m 0| = 0 := by simp [prevPos]
    rw [h0, zero_add]
    have htail : ∑ i : Fin T', |prevPos s v i.succ - prevPos s m i.succ| =
        ∑ i : Fin T', |v i.castSucc - m i.castSucc| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs1 : prevPos s v i.succ = v i.castSucc := prevPos_succ s v i.val i.succ.isLt
      have hs2 : prevPos s m i.succ = m i.castSucc := prevPos_succ s m i.val i.succ.isLt
      rw [hs1, hs2]
    rw [htail]
    linarith [abs_nonneg (v (Fin.last T') - m (Fin.last T'))]

lemma lowerMedian_socialCost_le {n T : ℕ} (hn : 0 < n) (s : ℝ)
    (x : Fin n → Fin T → ℝ) (v : Fin T → ℝ) :
    socialCost s x ((lowerMedianMech n hn T).eval x) ≤ optRatio n * socialCost s x v := by
  set m : Fin T → ℝ := (lowerMedianMech n hn T).eval x
  set h : ℕ := (n + 1) / 2
  set Rsum : ℝ := ∑ t : Fin T, |m t - v t|
  have hh_pos : (0 : ℝ) < (h : ℝ) := by
    have : 0 < h := by omega
    exact Nat.cast_pos.mpr this
  have hmove : ∑ t : Fin T, |m t - prevPos s m t| ≤
      ∑ t : Fin T, |v t - prevPos s v t| + 2 * Rsum := by
    have hstep : ∀ t : Fin T,
        |m t - prevPos s m t| ≤
          |v t - prevPos s v t| + |m t - v t| + |prevPos s v t - prevPos s m t| := by
      intro t
      have h1 := abs_add_le (m t - v t) (v t - prevPos s m t)
      have h2 := abs_add_le (v t - prevPos s v t) (prevPos s v t - prevPos s m t)
      rw [sub_add_sub_cancel] at h1 h2
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => hstep t
    simp only [Finset.sum_add_distrib] at hsum
    have hprev := prevPos_diff_sum_le s m v
    have hsym : ∑ t : Fin T, |v t - m t| = Rsum :=
      Finset.sum_congr rfl fun t _ => abs_sub_comm _ _
    linarith
  have hserv1 : (h : ℝ) * Rsum ≤ ∑ t : Fin T, ∑ i : Fin n, |v t - x i t| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    exact (lowerMedian_service_bounds hn (fun i => x i t) (v t)).1
  have hserv2 : ∑ t : Fin T, ∑ i : Fin n, |m t - x i t| ≤
      ∑ t : Fin T, ∑ i : Fin n, |v t - x i t| + ((n : ℝ) - 2 * (h : ℝ)) * Rsum := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ =>
      (lowerMedian_service_bounds hn (fun i => x i t) (v t)).2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have hcost_m : socialCost s x m =
      ∑ t : Fin T, |m t - prevPos s m t| + ∑ t : Fin T, ∑ i : Fin n, |m t - x i t| := by
    unfold socialCost; rw [Finset.sum_add_distrib]
  have hcost_v : socialCost s x v =
      ∑ t : Fin T, |v t - prevPos s v t| + ∑ t : Fin T, ∑ i : Fin n, |v t - x i t| := by
    unfold socialCost; rw [Finset.sum_add_distrib]
  have hserv_le_cost : ∑ t : Fin T, ∑ i : Fin n, |v t - x i t| ≤ socialCost s x v := by
    rw [hcost_v]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun t : Fin T => |v t - prevPos s v t|) (fun t _ => abs_nonneg _)]
  have hRsum_le : Rsum ≤ socialCost s x v / (h : ℝ) := by
    rw [le_div_iff₀ hh_pos]
    linarith
  have hcoef_nonneg : (0 : ℝ) ≤ (n : ℝ) + 2 - 2 * (h : ℝ) := by
    have : 2 * h ≤ n + 2 := by omega
    have : (2 : ℝ) * (h : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hstep_final : socialCost s x m ≤
      socialCost s x v + ((n : ℝ) + 2 - 2 * (h : ℝ)) * (socialCost s x v / (h : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hRsum_le hcoef_nonneg
    linarith
  have hratio : socialCost s x v + ((n : ℝ) + 2 - 2 * (h : ℝ)) * (socialCost s x v / (h : ℝ)) =
      optRatio n * socialCost s x v := by
    have hh_def : h = (n + 1) / 2 := rfl
    rw [optRatio_eq_ceil_formula hn, ← hh_def]
    have hh_ne : (h : ℝ) ≠ 0 := ne_of_gt hh_pos
    field_simp
    ring
  linarith

/-- `C2`: The stagewise lower-median mechanism is strategy-proof, has ratio `≤ R_n`,
    and incurs zero cost on zero-optimum inputs. -/
theorem lowerMedian_attains_ratio {n T : ℕ} (hn : 0 < n) (_hT : 0 < T) (s : ℝ) :
    IsStrategyProof (lowerMedianMech n hn T) ∧
    compRatio s (lowerMedianMech n hn T) ≤ ENNReal.ofReal (optRatio n) ∧
    (∀ x, optCost s x = 0 → socialCost s x ((lowerMedianMech n hn T).eval x) = 0) := by
  refine ⟨lowerMedianMech_isStrategyProof n hn T, ?_, ?_⟩
  · refine compRatio_le_of_bound (le_of_lt (optRatio_pos hn)) fun x _ => ?_
    obtain ⟨v, hv⟩ := optCost_attained s x
    rw [← hv]
    exact lowerMedian_socialCost_le hn s x v
  · intro x hx
    have hall : ∀ i t, x i t = s := (optCost_eq_zero_iff s x).mp hx
    have heval : (lowerMedianMech n hn T).eval x = fun _ => s := by
      funext t
      have hrow : (fun i : Fin n => x i t) = fun _ => s := funext fun i => hall i t
      simp [lowerMedianMech, hrow, lowerMedian_const]
    rw [heval]
    unfold socialCost
    refine Finset.sum_eq_zero fun t _ => ?_
    have hp : prevPos s (fun _ => s) t = s := by unfold prevPos; split_ifs <;> rfl
    rw [hp, sub_self, abs_zero, zero_add]
    exact Finset.sum_eq_zero fun i _ => by rw [hall i t, sub_self, abs_zero]

end FacilityReallocation
