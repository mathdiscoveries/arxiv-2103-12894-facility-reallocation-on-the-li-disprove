/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FacilityReallocation.EvenTree
public import FacilityReallocation.MedianAttainment

set_option autoImplicit false

@[expose] public section

namespace FacilityReallocation

lemma familyCompRatio_lower_bound (n : ℕ) (hn : 0 < n)
    (M : (T : ℕ) → 0 < T → ℝ → OnlineMechanism n T)
    (hsp : ∀ T hT s, IsStrategyProof (M T hT s)) :
    ENNReal.ofReal (optRatio n) ≤ familyCompRatio M := by
  by_cases hodd : Odd n
  · have h2 : ENNReal.ofReal (optRatio n) ≤ compRatio 0 (M 2 (by omega) 0) :=
      odd_competitive_ratio_lower_bound hodd le_rfl 0 (M 2 (by omega) 0) (hsp 2 (by omega) 0)
    exact le_trans h2 (le_iSup_of_le 2 (le_iSup_of_le (by omega) (le_iSup_of_le (0 : ℝ) le_rfl)))
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, hk_eq⟩ := heven
    have h2k : n = 2 * k := by omega
    subst h2k
    have hk : 0 < k := by omega
    by_contra hlt
    push Not at hlt
    have hne : familyCompRatio M ≠ ⊤ := ne_top_of_lt hlt
    set R : ℝ := (familyCompRatio M).toReal
    have hR_lt : R < optRatio (2 * k) := ENNReal.toReal_lt_of_lt_ofReal hlt
    have hR_nonneg : 0 ≤ R := ENNReal.toReal_nonneg
    have hε_pos : 0 < optRatio (2 * k) - R := sub_pos.mpr hR_lt
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (8 / ((k : ℝ) * (optRatio (2 * k) - R)))
    set m : ℕ := max m₀ 1
    have hm_pos : 0 < m := by omega
    have hm_gt : 8 / ((k : ℝ) * (optRatio (2 * k) - R)) < (m : ℝ) := by
      have hle : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      linarith
    set T : ℕ := m * m + 1
    have hT2 : 2 ≤ T := by dsimp [T]; nlinarith
    have hT_pos : 0 < T := by omega
    have hsqrt : Real.sqrt ((T : ℝ) - 1) = (m : ℝ) := by
      have hsub : (T : ℝ) - 1 = (m : ℝ) * (m : ℝ) := by
        dsimp [T]; push_cast; ring
      rw [hsub, Real.sqrt_mul_self (Nat.cast_nonneg m)]
    have hterm_lt : 8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1)) < optRatio (2 * k) - R := by
      rw [hsqrt]
      have hkm : 0 < (k : ℝ) * (m : ℝ) := mul_pos hk_pos (Nat.cast_pos.mpr hm_pos)
      rw [div_lt_iff₀ hkm]
      have h1 := (div_lt_iff₀ (mul_pos hk_pos hε_pos)).mp hm_gt
      nlinarith
    have hsum_lt : R + 8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1)) < optRatio (2 * k) := by linarith
    have hcomp_le : compRatio 0 (M T hT_pos 0) ≤ familyCompRatio M :=
      le_iSup_of_le T (le_iSup_of_le hT_pos (le_iSup_of_le (0 : ℝ) le_rfl))
    have hlb := even_finite_horizon_lower_bound hk hT2 0 (M T hT_pos 0) (hsp T hT_pos 0)
    have h1 : ENNReal.ofReal (optRatio (2 * k)) ≤
        familyCompRatio M + ENNReal.ofReal (8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1))) :=
      le_trans hlb (add_le_add hcomp_le le_rfl)
    have h2 : familyCompRatio M + ENNReal.ofReal (8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1))) =
        ENNReal.ofReal (R + 8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1))) := by
      rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_add hR_nonneg (by positivity)]
    rw [h2] at h1
    have h3 : optRatio (2 * k) ≤ R + 8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1)) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    linarith

/-- `C6`: Main optimality theorem resolving De Keijzer–Wojtczak's conjecture:
    the stagewise lower-median mechanism attains the exact optimal worst-case
    competitive ratio `R_n` among all deterministic online individually strategy-proof
    mechanism families. -/
theorem optimal_competitive_ratio (n : ℕ) (hn : 0 < n) :
    (∀ T (hT : 0 < T), IsStrategyProof (lowerMedianMech n hn T)) ∧
    (∀ T (hT : 0 < T) s x, optCost s x = 0 → socialCost s x ((lowerMedianMech n hn T).eval x) = 0) ∧
    familyCompRatio (fun T _ _ => lowerMedianMech n hn T) = ENNReal.ofReal (optRatio n) ∧
    (∀ (M : (T : ℕ) → 0 < T → ℝ → OnlineMechanism n T),
      (∀ T hT s, IsStrategyProof (M T hT s)) →
      ENNReal.ofReal (optRatio n) ≤ familyCompRatio M) := by
  refine ⟨fun T _ => lowerMedianMech_isStrategyProof n hn T,
    fun T hT s x hx => (lowerMedian_attains_ratio hn hT s).2.2 x hx, ?_,
    familyCompRatio_lower_bound n hn⟩
  refine le_antisymm ?_ ?_
  · unfold familyCompRatio
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun s => ?_
    exact (lowerMedian_attains_ratio hn hT s).2.1
  · exact familyCompRatio_lower_bound n hn (fun T _ _ => lowerMedianMech n hn T)
      (fun T _ _ => lowerMedianMech_isStrategyProof n hn T)

end FacilityReallocation
