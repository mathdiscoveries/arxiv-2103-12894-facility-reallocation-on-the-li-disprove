/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FacilityReallocation
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

@[expose] public section

namespace FacilityReallocation.Sanity

/-! ## Helper mechanisms and calibration witnesses -/

/-- Constant-output online mechanism returning `c` at every stage. -/
def constMech (n T : ℕ) (c : ℝ) : OnlineMechanism n T where
  eval _ _ := c
  causal _ _ _ _ := rfl

/-- Non-strategy-proof online mechanism returning `2 * x 0 t` (incentivizes under-reporting). -/
def doubleFirstMech (n T : ℕ) (hn : 0 < n) : OnlineMechanism n T where
  eval x t := 2 * x ⟨0, hn⟩ t
  causal _ _ _ h := by rw [h ⟨0, hn⟩ _ le_rfl]

/-- Three-point median `median(0, a, b)` used for the `n = 2, T = 2` strict-improvement witness. -/
def phantomZeroMedian (a b : ℝ) : ℝ :=
  max (min a b) (min 0 (max a b))

/-- Stagewise `median(0, x_0^t, x_1^t)` mechanism for `n = 2` agents. -/
def phantomZeroMech (T : ℕ) : OnlineMechanism 2 T where
  eval x t := phantomZeroMedian (x 0 t) (x 1 t)
  causal _ _ _ h := by rw [h 0 _ le_rfl, h 1 _ le_rfl]

private lemma phantomZeroMedian_symm (a b : ℝ) : phantomZeroMedian a b = phantomZeroMedian b a := by
  unfold phantomZeroMedian
  rw [min_comm a b, max_comm a b]

private lemma phantomZeroMedian_sp_first (a b a' : ℝ) :
    |a - phantomZeroMedian a b| ≤ |a - phantomZeroMedian a' b| := by
  unfold phantomZeroMedian
  rcases le_total 0 b with h0b | hb0
  · -- `0 ≤ b`: `phantomZeroMedian x b = max 0 (min x b)` clamped to `[0, b]`
    have hcl : ∀ x : ℝ, max (min x b) (min 0 (max x b)) = max 0 (min x b) := by
      intro x
      rcases le_total x 0 with hx0 | h0x
      · have h1 : min x b = x := min_eq_left (le_trans hx0 h0b)
        have h2 : max x b = b := max_eq_right (le_trans hx0 h0b)
        rw [h1, h2, min_eq_left h0b, max_eq_right hx0, max_eq_left hx0]
      · rcases le_total x b with hxb | hbx
        · rw [min_eq_left hxb, max_eq_right hxb, min_eq_left h0b, max_eq_left h0x, max_eq_right h0x]
        · rw [min_eq_right hbx, max_eq_left hbx, min_eq_left (le_trans h0b hbx),
            max_eq_left h0b, max_eq_right h0b]
    rw [hcl a, hcl a']
    have hmem : 0 ≤ max 0 (min a' b) ∧ max 0 (min a' b) ≤ b :=
      ⟨le_max_left _ _, max_le h0b (min_le_right _ _)⟩
    rcases le_total a 0 with ha0 | h0a
    · rw [min_eq_left (le_trans ha0 h0b), max_eq_left ha0]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rcases le_total a b with hab | hba
      · rw [min_eq_left hab, max_eq_right h0a, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_right hba, max_eq_right h0b]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
  · -- `b ≤ 0`: `phantomZeroMedian x b = min 0 (max x b)` clamped to `[b, 0]`
    have hcl : ∀ x : ℝ, max (min x b) (min 0 (max x b)) = min 0 (max x b) := by
      intro x
      rcases le_total 0 x with h0x | hx0
      · have h1 : min x b = b := min_eq_right (le_trans hb0 h0x)
        have h2 : max x b = x := max_eq_left (le_trans hb0 h0x)
        rw [h1, h2, min_eq_left h0x, max_eq_right hb0]
      · rcases le_total b x with hbx | hxb
        · rw [min_eq_right hbx, max_eq_left hbx, min_eq_right hx0, max_eq_right hbx]
        · rw [min_eq_left hxb, max_eq_right hxb, min_eq_right hb0, max_eq_right hxb]
    rw [hcl a, hcl a']
    have hmem : b ≤ min 0 (max a' b) ∧ min 0 (max a' b) ≤ 0 :=
      ⟨le_min hb0 (le_max_right _ _), min_le_left _ _⟩
    rcases le_total 0 a with h0a | ha0
    · rw [max_eq_left (le_trans hb0 h0a), min_eq_left h0a]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rcases le_total b a with hba | hab
      · rw [max_eq_left hba, min_eq_right ha0, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_right hab, min_eq_right hb0]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith

lemma phantomZeroMech_isStrategyProof (T : ℕ) : IsStrategyProof (phantomZeroMech T) := by
  intro x i u
  refine Finset.sum_le_sum fun t _ => ?_
  fin_cases i
  · simp only [phantomZeroMech, Fin.zero_eta, Fin.isValue, Function.update_self]
    have h1 : Function.update x 0 u 1 = x 1 := Function.update_of_ne (by decide) u x
    rw [h1]
    exact phantomZeroMedian_sp_first (x 0 t) (x 1 t) (u t)
  · simp only [phantomZeroMech, Fin.mk_one, Fin.isValue, Function.update_self]
    have h0 : Function.update x 1 u 0 = x 0 := Function.update_of_ne (by decide) u x
    rw [h0, phantomZeroMedian_symm (x 0 t) (x 1 t), phantomZeroMedian_symm (x 0 t) (u t)]
    exact phantomZeroMedian_sp_first (x 1 t) (x 0 t) (u t)

private lemma phantomZeroMedian_bounds (a b v : ℝ) :
    |phantomZeroMedian a b - a| + |phantomZeroMedian a b - b| = |a - b| ∧
    2 * |phantomZeroMedian a b| ≤ |a| + |b| ∧
    |phantomZeroMedian a b - v| ≤ |v - a| + |v - b| := by
  unfold phantomZeroMedian
  set m := max (min a b) (min 0 (max a b))
  have hlo : min a b ≤ m := le_max_left _ _
  have hhi : m ≤ max a b := max_le (min_le_max) (le_trans (min_le_right _ _) le_rfl)
  have hserv : |m - a| + |m - b| = |a - b| := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at hlo
      rw [max_eq_right hab] at hhi
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right hba] at hlo
      rw [max_eq_left hba] at hhi
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
  have habs_le : 2 * |m| ≤ |a| + |b| := by
    rcases le_total a b with hab | hba
    · rcases le_total 0 a with h0a | ha0
      · have hm : m = a := by
          dsimp [m]; rw [min_eq_left hab, max_eq_right hab, min_eq_left (le_trans h0a hab),
            max_eq_left h0a]
        rw [hm, abs_of_nonneg h0a, abs_of_nonneg (le_trans h0a hab)]
        linarith
      · rcases le_total 0 b with h0b | hb0
        · have hm : m = 0 := by
            dsimp [m]; rw [min_eq_left hab, max_eq_right hab, min_eq_left h0b, max_eq_right ha0]
          rw [hm, abs_zero]
          linarith [abs_nonneg a, abs_nonneg b]
        · have hm : m = b := by
            dsimp [m]; rw [min_eq_left hab, max_eq_right hab, min_eq_right hb0, max_eq_right hab]
          rw [hm, abs_of_nonpos hb0, abs_of_nonpos ha0]
          linarith
    · rcases le_total 0 b with h0b | hb0
      · have hm : m = b := by
          dsimp [m]; rw [min_eq_right hba, max_eq_left hba, min_eq_left (le_trans h0b hba),
            max_eq_left h0b]
        rw [hm, abs_of_nonneg h0b, abs_of_nonneg (le_trans h0b hba)]
        linarith
      · rcases le_total 0 a with h0a | ha0
        · have hm : m = 0 := by
            dsimp [m]; rw [min_eq_right hba, max_eq_left hba, min_eq_left h0a, max_eq_right hb0]
          rw [hm, abs_zero]
          linarith [abs_nonneg a, abs_nonneg b]
        · have hm : m = a := by
            dsimp [m]; rw [min_eq_right hba, max_eq_left hba, min_eq_right ha0, max_eq_right hba]
          rw [hm, abs_of_nonpos ha0, abs_of_nonpos hb0]
          linarith
  have hdist : |m - v| ≤ |v - a| + |v - b| := by
    have h1 : m - v ≤ max (a - v) (b - v) := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab] at hhi; exact le_trans (sub_le_sub_right hhi v) (le_max_right _ _)
      · rw [max_eq_left hba] at hhi; exact le_trans (sub_le_sub_right hhi v) (le_max_left _ _)
    have h2 : v - m ≤ max (v - a) (v - b) := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab] at hlo; exact le_trans (sub_le_sub_left hlo v) (le_max_left _ _)
      · rw [min_eq_right hba] at hlo; exact le_trans (sub_le_sub_left hlo v) (le_max_right _ _)
    have h3 : max (a - v) (b - v) ≤ |v - a| + |v - b| :=
      max_le (by linarith [neg_le_abs (v - a), abs_nonneg (v - b)])
        (by linarith [neg_le_abs (v - b), abs_nonneg (v - a)])
    have h4 : max (v - a) (v - b) ≤ |v - a| + |v - b| :=
      max_le (by linarith [le_abs_self (v - a), abs_nonneg (v - b)])
        (by linarith [le_abs_self (v - b), abs_nonneg (v - a)])
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  exact ⟨hserv, habs_le, hdist⟩

lemma phantomZeroMech_compRatio_lt :
    compRatio 0 (phantomZeroMech 2) < ENNReal.ofReal (optRatio 2) := by
  have hle : compRatio 0 (phantomZeroMech 2) ≤ ENNReal.ofReal (5 / 2 : ℝ) := by
    refine compRatio_le_of_bound (by norm_num) fun x _ => ?_
    obtain ⟨v, hv⟩ := optCost_attained 0 x
    rw [← hv]
    set m0 := phantomZeroMedian (x 0 0) (x 1 0)
    set m1 := phantomZeroMedian (x 0 1) (x 1 1)
    have hb0 := phantomZeroMedian_bounds (x 0 0) (x 1 0) (v 0)
    have hb1 := phantomZeroMedian_bounds (x 0 1) (x 1 1) (v 1)
    have hcostM : socialCost 0 x ((phantomZeroMech 2).eval x) =
        |m0| + |x 0 0 - x 1 0| + |m1 - m0| + |x 0 1 - x 1 1| := by
      unfold socialCost
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hp0 : prevPos 0 ((phantomZeroMech 2).eval x) 0 = 0 := by simp [prevPos]
      have hp1 : prevPos 0 ((phantomZeroMech 2).eval x) 1 = m0 := by simp [prevPos, phantomZeroMech, m0]
      rw [hp0, hp1, sub_zero]
      have he0 : (phantomZeroMech 2).eval x 0 = m0 := rfl
      have he1 : (phantomZeroMech 2).eval x 1 = m1 := rfl
      rw [he0, he1]
      linarith [hb0.1, hb1.1]
    have hcostV : socialCost 0 x v =
        |v 0| + |v 0 - x 0 0| + |v 0 - x 1 0| + |v 1 - v 0| + |v 1 - x 0 1| + |v 1 - x 1 1| := by
      unfold socialCost
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hp0 : prevPos 0 v 0 = 0 := by simp [prevPos]
      have hp1 : prevPos 0 v 1 = v 0 := by simp [prevPos]
      simp only [hp0, hp1, sub_zero]
      ring
    have hab0 : |x 0 0 - x 1 0| ≤ |v 0 - x 0 0| + |v 0 - x 1 0| := by
      have := abs_add_le (x 0 0 - v 0) (v 0 - x 1 0)
      rw [sub_add_sub_cancel, abs_sub_comm (x 0 0) (v 0)] at this
      exact this
    have hab1 : |x 0 1 - x 1 1| ≤ |v 1 - x 0 1| + |v 1 - x 1 1| := by
      have := abs_add_le (x 0 1 - v 1) (v 1 - x 1 1)
      rw [sub_add_sub_cancel, abs_sub_comm (x 0 1) (v 1)] at this
      exact this
    have hm0_le : 2 * |m0| ≤ 2 * |v 0| + |v 0 - x 0 0| + |v 0 - x 1 0| := by
      have h1 : |x 0 0| ≤ |v 0| + |v 0 - x 0 0| := by
        have := abs_add_le (v 0) (x 0 0 - v 0)
        rw [add_sub_cancel, abs_sub_comm (x 0 0) (v 0)] at this; exact this
      have h2 : |x 1 0| ≤ |v 0| + |v 0 - x 1 0| := by
        have := abs_add_le (v 0) (x 1 0 - v 0)
        rw [add_sub_cancel, abs_sub_comm (x 1 0) (v 0)] at this; exact this
      linarith [hb0.2.1]
    have hm1m0 : |m1 - m0| ≤ |m1 - v 1| + |v 1 - v 0| + |m0 - v 0| := by
      have h1 := abs_add_le (m1 - v 1) (v 1 - v 0)
      have h2 := abs_add_le (m1 - v 0) (v 0 - m0)
      rw [sub_add_sub_cancel] at h1 h2
      rw [abs_sub_comm (v 0) m0] at h2
      linarith
    rw [hcostM, hcostV]
    linarith [hb0.2.2, hb1.2.2, abs_nonneg (v 0), abs_nonneg (v 1 - v 0),
      abs_nonneg (v 1 - x 0 1), abs_nonneg (v 1 - x 1 1)]
  have hopt2 : optRatio 2 = 3 := by
    unfold optRatio
    have hnot : ¬ Odd 2 := by decide
    simp only [hnot, ↓reduceIte]; norm_num
  rw [hopt2]
  exact lt_of_le_of_lt hle (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num))

/-! ## Hypothesis-satisfiability witnesses for all 6 compared theorems -/

theorem witness_optCost_attained :
    ∃ (n : ℕ) (T : ℕ) (_ : ℝ) (_ : Fin n → Fin T → ℝ), True :=
  ⟨1, 1, 0, fun _ _ => 0, trivial⟩

theorem witness_lowerMedian_attains_ratio :
    ∃ (n : ℕ) (T : ℕ) (_ : 0 < n) (_ : 0 < T) (_ : ℝ), True :=
  ⟨1, 1, by decide, by decide, 0, trivial⟩

theorem witness_odd_competitive_ratio_lower_bound :
    ∃ (n : ℕ) (T : ℕ) (_ : Odd n) (_ : 2 ≤ T) (_ : ℝ)
      (M : OnlineMechanism n T) (_ : IsStrategyProof M), True :=
  ⟨1, 2, by decide, le_rfl, 0, constMech 1 2 0, fun _ _ _ => by simp [constMech], trivial⟩

theorem witness_even_finite_horizon_lower_bound :
    ∃ (k : ℕ) (T : ℕ) (_ : 0 < k) (_ : 2 ≤ T) (_ : ℝ)
      (M : OnlineMechanism (2 * k) T) (_ : IsStrategyProof M), True :=
  ⟨1, 2, by decide, le_rfl, 0, constMech 2 2 0, fun _ _ _ => by simp [constMech], trivial⟩

theorem witness_optimal_competitive_ratio :
    ∃ (n : ℕ) (_ : 0 < n), True :=
  ⟨1, by decide, trivial⟩

/-- Witness that the hypotheses of `prefix_stays_at_start_of_strict_improvement` are jointly
    satisfiable (`n = 2`, `T = 2`, `s = 0`, `M = phantomZeroMech 2`, `m = 1`, `u = 0`). -/
theorem witness_prefix_stays_at_start_of_strict_improvement :
    ∃ (n : ℕ) (T : ℕ) (_ : 0 < n) (_ : 2 ≤ T) (s : ℝ)
      (M : OnlineMechanism n T) (_ : IsStrategyProof M)
      (_ : compRatio s M < ENNReal.ofReal (optRatio n))
      (m : ℕ) (_ : m < T) (x : Fin n → Fin T → ℝ)
      (_ : ∀ u : Fin T, u.val < m →
        (Finset.univ.filter fun i : Fin n => x i u ≠ s).card ≤ (n + 1) / 2)
      (u : Fin T) (_ : u.val < m), True := by
  let x : Fin 2 → Fin 2 → ℝ := fun i _ => if i = 0 then 1 else 0
  have hx : ∀ u : Fin 2, u.val < 1 →
      (Finset.univ.filter fun i : Fin 2 => x i u ≠ 0).card ≤ (2 + 1) / 2 := by
    intro u _
    have hfilt : (Finset.univ.filter fun i : Fin 2 => x i u ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp [x]
    rw [hfilt, Finset.card_singleton]
  exact ⟨2, 2, by decide, le_rfl, 0, phantomZeroMech 2, phantomZeroMech_isStrategyProof 2,
    phantomZeroMech_compRatio_lt, 1, by decide, x, hx, 0, by decide, trivial⟩

/-! ## Affirmative & standalone negative calibrations for all 10 domain definitions -/

/-- `OnlineMechanism` affirmative: there exists an `OnlineMechanism 1 1` evaluating to `0` at `0`. -/
lemma sanity_onlineMechanism_pos :
    ∃ M : OnlineMechanism 1 1, M.eval (fun _ _ => 5) 0 = 0 :=
  ⟨constMech 1 1 0, rfl⟩

/-- `OnlineMechanism` negative: not every `OnlineMechanism 1 1` evaluates to `0` at `0`. -/
lemma sanity_onlineMechanism_neg :
    ¬ (∀ M : OnlineMechanism 1 1, M.eval (fun _ _ => 5) 0 = 0) := by
  intro hall
  have h := hall (constMech 1 1 1)
  simp [constMech] at h

/-- `IsStrategyProof` affirmative: every constant mechanism is strategy-proof. -/
lemma sanity_isStrategyProof_pos : IsStrategyProof (constMech 1 1 0) := by
  intro x i u; simp [constMech]

/-- `IsStrategyProof` negative: `doubleFirstMech 1 1` is NOT strategy-proof. -/
lemma sanity_isStrategyProof_neg : ¬ IsStrategyProof (doubleFirstMech 1 1 (by decide)) := by
  intro hsp
  have h := hsp (fun _ _ => 1) 0 (fun _ => 1 / 2)
  simp only [doubleFirstMech, Fin.sum_univ_one, Fin.isValue] at h
  norm_num at h

/-- `prevPos` affirmative: at stage `0`, `prevPos s v 0 = s`, and at stage `1`, `prevPos s v 1 = v 0`. -/
lemma sanity_prevPos_pos :
    prevPos (3 : ℝ) (fun t : Fin 2 => if t = 0 then 7 else 9) 0 = 3 ∧
    prevPos (3 : ℝ) (fun t : Fin 2 => if t = 0 then 7 else 9) 1 = 7 := by
  simp [prevPos]

/-- `prevPos` negative: `prevPos` at stage `1` does not equal the start `s` when `v 0 ≠ s`. -/
lemma sanity_prevPos_neg :
    prevPos (3 : ℝ) (fun t : Fin 2 => if t = 0 then 7 else 9) 1 ≠ 3 := by
  simp [prevPos]

/-- `socialCost` affirmative: on `1` agent at `1` for `1` stage from `s = 0`, path `v ≡ 1` costs `1`. -/
lemma sanity_socialCost_pos :
    socialCost (0 : ℝ) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) (fun _ => 1) = 1 := by
  simp [socialCost, prevPos]

/-- `socialCost` negative: on `1` agent at `1` for `1` stage from `s = 0`, path `v ≡ 2` does not cost `1`. -/
lemma sanity_socialCost_neg :
    socialCost (0 : ℝ) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) (fun _ => 2) ≠ 1 := by
  simp [socialCost, prevPos]; norm_num

/-- `optCost` affirmative: all-start reports have `optCost = 0`. -/
lemma sanity_optCost_pos :
    optCost (2 : ℝ) (fun (_ : Fin 2) (_ : Fin 2) => (2 : ℝ)) = 0 :=
  (optCost_eq_zero_iff 2 _).mpr fun _ _ => rfl

/-- `optCost` negative: a nonzero-deviation report does not have `optCost = 0`. -/
lemma sanity_optCost_neg :
    optCost (0 : ℝ) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) ≠ 0 := by
  have hpos : 0 < optCost (0 : ℝ) (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) :=
    (optCost_pos_iff 0 _).mpr ⟨0, 0, by norm_num⟩
  linarith

private lemma optRatio_one : optRatio 1 = 2 := by
  unfold optRatio
  have hodd : Odd (1 : ℕ) := ⟨0, rfl⟩
  simp only [hodd, ↓reduceIte]; norm_num

private lemma optRatio_two : optRatio 2 = 3 := by
  unfold optRatio
  have hnot : ¬ Odd (2 : ℕ) := by decide
  simp only [hnot, ↓reduceIte]; norm_num

private lemma optRatio_three : optRatio 3 = 3 / 2 := by
  unfold optRatio
  have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
  simp only [hodd, ↓reduceIte]; norm_num

/-- `compRatio` affirmative: for `n = 1, T = 2, s = 0`, `lowerMedianMech` has ratio `≤ 2`. -/
lemma sanity_compRatio_pos :
    compRatio (0 : ℝ) (lowerMedianMech 1 (by decide) 2) ≤ ENNReal.ofReal 2 := by
  have h := (lowerMedian_attains_ratio (n := 1) (T := 2) (by decide) (by decide) 0).2.1
  rwa [optRatio_one] at h

/-- `compRatio` negative: for `n = 1, T = 2, s = 0`, no strategy-proof mechanism has ratio `< 2`. -/
lemma sanity_compRatio_neg :
    ¬ (compRatio (0 : ℝ) (lowerMedianMech 1 (by decide) 2) < ENNReal.ofReal 2) := by
  have h := odd_competitive_ratio_lower_bound (n := 1) (T := 2) (by decide) le_rfl 0
    (lowerMedianMech 1 (by decide) 2) (lowerMedianMech_isStrategyProof 1 (by decide) 2)
  rw [optRatio_one] at h
  exact not_lt_of_ge h

/-- `familyCompRatio` affirmative: for `n = 1`, `lowerMedianMech` family achieves `familyCompRatio = 2`. -/
lemma sanity_familyCompRatio_pos :
    familyCompRatio (fun T _ _ => lowerMedianMech 1 (by decide) T) = ENNReal.ofReal 2 := by
  have h := (optimal_competitive_ratio 1 (by decide)).2.2.1
  rwa [optRatio_one] at h

/-- `familyCompRatio` negative: for `n = 2`, `lowerMedianMech` family does NOT have ratio `2`. -/
lemma sanity_familyCompRatio_neg :
    familyCompRatio (fun T _ _ => lowerMedianMech 2 (by decide) T) ≠ ENNReal.ofReal 2 := by
  have h := (optimal_competitive_ratio 2 (by decide)).2.2.1
  rw [h, optRatio_two]
  intro heq
  have h32 : (3 : ℝ) = 2 := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp heq
  norm_num at h32

/-- `optRatio` affirmative: `optRatio 1 = 2`, `optRatio 2 = 3`, `optRatio 3 = 3 / 2`. -/
lemma sanity_optRatio_pos : optRatio 1 = 2 ∧ optRatio 2 = 3 ∧ optRatio 3 = 3 / 2 :=
  ⟨optRatio_one, optRatio_two, optRatio_three⟩

/-- `optRatio` negative: `optRatio 2 ≠ (2 + 3) / (2 + 1)` (even vs odd formula distinction). -/
lemma sanity_optRatio_neg : optRatio 2 ≠ ((2 : ℝ) + 3) / ((2 : ℝ) + 1) := by
  rw [optRatio_two]; norm_num

/-- `lowerMedian` affirmative: on `(10, 2)` for `n = 2`, the lower median is `2` (the `1`-st smallest). -/
lemma sanity_lowerMedian_pos :
    lowerMedian (n := 2) (by decide) (fun i : Fin 2 => if i = 0 then 10 else 2) = 2 := by
  set a : Fin 2 → ℝ := fun i => if i = 0 then 10 else 2
  have h2 := card_ge_lowerMedian (by decide : 0 < 2) a
  have hmem : lowerMedian (by decide : 0 < 2) a = 10 ∨ lowerMedian (by decide : 0 < 2) a = 2 := by
    unfold lowerMedian
    by_cases h0 : Tuple.sort a ⟨(2 - 1) / 2, by decide⟩ = 0
    · left; rw [h0]; simp [a]
    · right; simp only [a, h0, ↓reduceIte]
  rcases hmem with h10 | h2eq
  · exfalso
    rw [h10] at h2
    have hfilt : (Finset.univ.filter fun i : Fin 2 => (10 : ℝ) ≤ a i) = {0} := by
      ext i; fin_cases i
      · simp [a]
      · simp [a]; norm_num
    rw [hfilt, Finset.card_singleton] at h2
    omega
  · exact h2eq

/-- `lowerMedian` negative: on `(10, 2)`, `lowerMedian` is NOT the upper median `10`. -/
lemma sanity_lowerMedian_neg :
    lowerMedian (n := 2) (by decide) (fun i : Fin 2 => if i = 0 then 10 else 2) ≠ 10 := by
  rw [sanity_lowerMedian_pos]; norm_num

/-- `lowerMedianMech` affirmative: at stage `0` on reports `(10, 2)`, returns `2`. -/
lemma sanity_lowerMedianMech_pos :
    (lowerMedianMech 2 (by decide) 1).eval (fun i _ => if i = 0 then 10 else 2) 0 = 2 :=
  sanity_lowerMedian_pos

/-- `lowerMedianMech` negative: at stage `0` on reports `(10, 2)`, does not return `10`. -/
lemma sanity_lowerMedianMech_neg :
    (lowerMedianMech 2 (by decide) 1).eval (fun i _ => if i = 0 then 10 else 2) 0 ≠ 10 :=
  sanity_lowerMedian_neg

end FacilityReallocation.Sanity
