/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FacilityReallocation.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace FacilityReallocation

lemma prevPos_zero {T : ℕ} (s : ℝ) (v : Fin T → ℝ) (t : Fin T) (ht : t.val = 0) :
    prevPos s v t = s := by
  simp [prevPos, ht]

lemma prevPos_succ {T : ℕ} (s : ℝ) (v : Fin T → ℝ) (k : ℕ) (hk : k + 1 < T) :
    prevPos s v ⟨k + 1, hk⟩ = v ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [prevPos]

lemma socialCost_nonneg {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) (v : Fin T → ℝ) :
    0 ≤ socialCost s x v := by
  unfold socialCost
  refine Finset.sum_nonneg fun t _ => add_nonneg (abs_nonneg _) ?_
  exact Finset.sum_nonneg fun i _ => abs_nonneg _

lemma movement_prefix_bound {T : ℕ} (s : ℝ) (v : Fin T → ℝ) :
    ∀ (k : ℕ) (hk : k < T),
      |v ⟨k, hk⟩ - s| ≤ ∑ t ∈ Finset.univ.filter (fun u : Fin T => u.val ≤ k),
        |v t - prevPos s v t| := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hmem : (⟨0, hk⟩ : Fin T) ∈ Finset.univ.filter (fun u : Fin T => u.val ≤ 0) := by
      simp
    have hle := Finset.single_le_sum (f := fun t : Fin T => |v t - prevPos s v t|)
      (fun t _ => abs_nonneg _) hmem
    simpa [prevPos] using hle
  | succ k ih =>
    intro hk
    have hk' : k < T := Nat.lt_of_succ_lt hk
    have hsub : Finset.univ.filter (fun u : Fin T => u.val ≤ k + 1) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun u : Fin T => u.val ≤ k)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k + 1, hk⟩ : Fin T) ∉ Finset.univ.filter (fun u : Fin T => u.val ≤ k) := by
      simp
    rw [hsub, Finset.sum_insert hnotmem, prevPos_succ]
    have htri : |v ⟨k + 1, hk⟩ - s| ≤ |v ⟨k + 1, hk⟩ - v ⟨k, hk'⟩| + |v ⟨k, hk'⟩ - s| := by
      have := abs_add_le (v ⟨k + 1, hk⟩ - v ⟨k, hk'⟩) (v ⟨k, hk'⟩ - s)
      simpa [sub_add_sub_cancel] using this
    linarith [ih hk']

lemma abs_sub_start_le_socialCost {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ)
    (v : Fin T → ℝ) (t : Fin T) :
    |v t - s| ≤ socialCost s x v := by
  have h1 := movement_prefix_bound s v t.val t.isLt
  have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val ≤ t.val), |v u - prevPos s v u| ≤
      ∑ u : Fin T, |v u - prevPos s v u| :=
    Finset.sum_le_univ_sum_of_nonneg fun u => abs_nonneg _
  have h3 : ∑ u : Fin T, |v u - prevPos s v u| ≤ socialCost s x v := by
    unfold socialCost
    refine Finset.sum_le_sum fun u _ => ?_
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin n => |v u - x i u|)
      (fun i _ => abs_nonneg _)]
  have h4 : (⟨t.val, t.isLt⟩ : Fin T) = t := Fin.eta t t.isLt
  rw [h4] at h1
  linarith

lemma abs_report_sub_start_le_socialCost {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ)
    (v : Fin T → ℝ) (i : Fin n) (t : Fin T) :
    |x i t - s| ≤ 2 * socialCost s x v := by
  have h1 : |v t - s| ≤ socialCost s x v := abs_sub_start_le_socialCost s x v t
  have h2 : |v t - x i t| ≤ socialCost s x v := by
    unfold socialCost
    have hstage : |v t - x i t| ≤ |v t - prevPos s v t| + ∑ j : Fin n, |v t - x j t| := by
      have hterm : |v t - x i t| ≤ ∑ j : Fin n, |v t - x j t| :=
        Finset.single_le_sum (f := fun j : Fin n => |v t - x j t|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [abs_nonneg (v t - prevPos s v t)]
    exact le_trans hstage (Finset.single_le_sum
      (f := fun u : Fin T => |v u - prevPos s v u| + ∑ j : Fin n, |v u - x j u|)
      (fun u _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _))
      (Finset.mem_univ t))
  have htri : |x i t - s| ≤ |v t - x i t| + |v t - s| := by
    have := abs_add_le (x i t - v t) (v t - s)
    rw [sub_add_sub_cancel, abs_sub_comm (x i t) (v t)] at this
    exact this
  linarith

lemma continuous_prevPos {T : ℕ} (s : ℝ) (t : Fin T) :
    Continuous (fun v : Fin T → ℝ => prevPos s v t) := by
  unfold prevPos
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

lemma continuous_socialCost {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) :
    Continuous (socialCost s x) := by
  unfold socialCost
  refine continuous_finsetSum _ fun t _ => Continuous.add ?_ ?_
  · exact ((continuous_apply t).sub (continuous_prevPos s t)).abs
  · exact continuous_finsetSum _ fun i _ => ((continuous_apply t).sub continuous_const).abs

/-- `C1`: The offline optimal cost `optCost s x` is attained by a path `v : Fin T → ℝ`. -/
theorem optCost_attained {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) :
    ∃ v : Fin T → ℝ, socialCost s x v = optCost s x := by
  let M₀ : ℝ := socialCost s x (fun _ => s)
  have hM₀ : 0 ≤ M₀ := socialCost_nonneg s x (fun _ => s)
  let K : Set (Fin T → ℝ) := Set.univ.pi (fun _ : Fin T => Set.Icc (s - M₀) (s + M₀))
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hconst_mem : (fun _ : Fin T => s) ∈ K := fun t _ => ⟨by linarith, by linarith⟩
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    hK_compact.exists_isMinOn ⟨fun _ => s, hconst_mem⟩ (continuous_socialCost s x).continuousOn
  have hv₀_le : ∀ v : Fin T → ℝ, socialCost s x v₀ ≤ socialCost s x v := by
    intro v
    by_cases hv : v ∈ K
    · exact hv₀_min hv
    · simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall] at hv
      obtain ⟨t, ht⟩ := hv
      have hgt : M₀ < |v t - s| := by
        rw [not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · rw [abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          linarith
      have hcost : M₀ < socialCost s x v := lt_of_lt_of_le hgt (abs_sub_start_le_socialCost s x v t)
      have hv₀_le_M₀ : socialCost s x v₀ ≤ M₀ := hv₀_min hconst_mem
      linarith
  refine ⟨v₀, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨socialCost s x v₀, ⟨v₀, rfl⟩⟩ ?_
    rintro _ ⟨v, rfl⟩
    exact hv₀_le v
  · exact csInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact socialCost_nonneg s x v⟩ ⟨v₀, rfl⟩

lemma optCost_le {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) (v : Fin T → ℝ) :
    optCost s x ≤ socialCost s x v :=
  csInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact socialCost_nonneg s x w⟩ ⟨v, rfl⟩

lemma optCost_nonneg {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) :
    0 ≤ optCost s x := by
  obtain ⟨v, hv⟩ := optCost_attained s x
  rw [← hv]
  exact socialCost_nonneg s x v

lemma optCost_pos_iff {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) :
    0 < optCost s x ↔ ∃ (i : Fin n) (t : Fin T), x i t ≠ s := by
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have hzero : socialCost s x (fun _ => s) = 0 := by
      unfold socialCost
      refine Finset.sum_eq_zero fun t _ => ?_
      have hp : prevPos s (fun _ => s) t = s := by unfold prevPos; split_ifs <;> rfl
      rw [hp, sub_self, abs_zero, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hall i t, sub_self, abs_zero]
    linarith [optCost_le s x (fun _ => s)]
  · rintro ⟨i, t, hne⟩
    obtain ⟨v, hv⟩ := optCost_attained s x
    rw [← hv]
    have h1 := abs_report_sub_start_le_socialCost s x v i t
    have hpos : 0 < |x i t - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith

lemma optCost_eq_zero_iff {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) :
    optCost s x = 0 ↔ ∀ (i : Fin n) (t : Fin T), x i t = s := by
  have hnonneg := optCost_nonneg s x
  constructor
  · intro h0 i t
    by_contra hne
    have hpos : 0 < optCost s x := (optCost_pos_iff s x).mpr ⟨i, t, hne⟩
    linarith
  · intro hall
    by_contra hne
    have hpos : 0 < optCost s x := lt_of_le_of_ne hnonneg (Ne.symm hne)
    obtain ⟨i, t, hne'⟩ := (optCost_pos_iff s x).mp hpos
    exact hne' (hall i t)

lemma optRatio_pos {n : ℕ} (hn : 0 < n) : 0 < optRatio n := by
  unfold optRatio
  split_ifs <;> positivity

lemma optRatio_eq_ceil_formula {n : ℕ} (hn : 0 < n) :
    optRatio n = (((n : ℝ) - (((n + 1) / 2 : ℕ) : ℝ) + 2) / (((n + 1) / 2 : ℕ) : ℝ)) := by
  unfold optRatio
  by_cases hodd : Odd n
  · simp only [hodd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hodd
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv]
    push_cast
    field_simp
    ring
  · simp only [hodd, ↓reduceIte]
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, rfl⟩ := heven
    have hk : 0 < k := by omega
    have hdiv : (k + k + 1) / 2 = k := by omega
    rw [hdiv]
    push_cast
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring

lemma optRatio_ge_one {n : ℕ} (hn : 0 < n) : 1 ≤ optRatio n := by
  unfold optRatio
  split_ifs with h
  · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_le_div hpos]
    linarith
  · have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [one_le_div hpos]
    linarith

lemma compRatio_le_of_bound {n T : ℕ} {s R : ℝ} (_hR : 0 ≤ R) {M : OnlineMechanism n T}
    (hb : ∀ x, 0 < optCost s x → socialCost s x (M.eval x) ≤ R * optCost s x) :
    compRatio s M ≤ ENNReal.ofReal R := by
  unfold compRatio
  refine iSup_le fun x => iSup_le fun hx => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  exact (div_le_iff₀ hx).mpr (hb x hx)

lemma socialCost_le_of_compRatio_le {n T : ℕ} {s R : ℝ} {M : OnlineMechanism n T}
    (hR : compRatio s M ≤ ENNReal.ofReal R) (hR0 : 0 ≤ R)
    (x : Fin n → Fin T → ℝ) (hx : 0 < optCost s x) (v : Fin T → ℝ) :
    socialCost s x (M.eval x) ≤ R * socialCost s x v := by
  have h1 : ENNReal.ofReal (socialCost s x (M.eval x) / optCost s x) ≤ ENNReal.ofReal R := by
    refine le_trans ?_ hR
    exact le_iSup₂_of_le x hx le_rfl
  have h2 : socialCost s x (M.eval x) / optCost s x ≤ R :=
    (ENNReal.ofReal_le_ofReal_iff hR0).mp h1
  have h3 : socialCost s x (M.eval x) ≤ R * optCost s x := (div_le_iff₀ hx).mp h2
  exact le_trans h3 (mul_le_mul_of_nonneg_left (optCost_le s x v) hR0)

lemma one_le_compRatio {n T : ℕ} (hn : 0 < n) (hT : 0 < T) (s : ℝ) (M : OnlineMechanism n T) :
    (1 : ENNReal) ≤ compRatio s M := by
  let x : Fin n → Fin T → ℝ := fun _ _ => s + 1
  have hx : 0 < optCost s x := (optCost_pos_iff s x).mpr
    ⟨⟨0, hn⟩, ⟨0, hT⟩, by simp [x]⟩
  have hge : 1 ≤ socialCost s x (M.eval x) / optCost s x := by
    rw [one_le_div hx]
    exact optCost_le s x (M.eval x)
  have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (socialCost s x (M.eval x) / optCost s x) :=
    ENNReal.ofReal_le_ofReal hge
  rw [ENNReal.ofReal_one] at h1
  exact le_trans h1 (le_iSup₂_of_le x hx le_rfl)

lemma exists_real_bound_of_compRatio_lt {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {s B : ℝ} {M : OnlineMechanism n T} (hlt : compRatio s M < ENNReal.ofReal B) :
    ∃ R : ℝ, 1 ≤ R ∧ R < B ∧ compRatio s M = ENNReal.ofReal R := by
  have hne : compRatio s M ≠ ⊤ := ne_top_of_lt hlt
  refine ⟨(compRatio s M).toReal, ?_, ?_, ?_⟩
  · have h1 := one_le_compRatio hn hT s M
    have := ENNReal.toReal_mono hne h1
    simpa using this
  · exact ENNReal.toReal_lt_of_lt_ofReal hlt
  · exact (ENNReal.ofReal_toReal hne).symm

/-- Translate an online mechanism by `-s` so that starting point `s` becomes `0`. -/
def shiftMech {n T : ℕ} (s : ℝ) (M : OnlineMechanism n T) : OnlineMechanism n T where
  eval x t := M.eval (fun i u => x i u + s) t - s
  causal x x' t h := by
    have h' : ∀ i (u : Fin T), u ≤ t → x i u + s = x' i u + s := fun i u hu =>
      congrArg (· + s) (h i u hu)
    rw [M.causal _ _ t h']

lemma shiftMech_isStrategyProof {n T : ℕ} (s : ℝ) {M : OnlineMechanism n T}
    (hsp : IsStrategyProof M) : IsStrategyProof (shiftMech s M) := by
  intro x i u
  have hupd : (fun j t => Function.update x i u j t + s) =
      Function.update (fun j t => x j t + s) i (fun t => u t + s) := by
    funext j t
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have h := hsp (fun j t => x j t + s) i (fun t => u t + s)
  rw [← hupd] at h
  have h1 : ∀ t : Fin T,
      |x i t - (shiftMech s M).eval x t| =
      |x i t + s - M.eval (fun j u => x j u + s) t| := by
    intro t; simp only [shiftMech]; congr 1; ring
  have h2 : ∀ t : Fin T,
      |x i t - (shiftMech s M).eval (Function.update x i u) t| =
      |x i t + s - M.eval (fun j u_1 => Function.update x i u j u_1 + s) t| := by
    intro t; simp only [shiftMech]; congr 1; ring
  simp_rw [h1, h2]
  exact h

lemma prevPos_shift {T : ℕ} (s : ℝ) (v : Fin T → ℝ) (t : Fin T) :
    prevPos s (fun u => v u + s) t = prevPos 0 v t + s := by
  unfold prevPos
  split_ifs <;> ring

lemma socialCost_shift {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) (v : Fin T → ℝ) :
    socialCost s (fun i u => x i u + s) (fun u => v u + s) = socialCost 0 x v := by
  unfold socialCost
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [prevPos_shift]
  congr 1
  · ring_nf
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf

lemma optCost_shift {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) :
    optCost s (fun i u => x i u + s) = optCost 0 x := by
  unfold optCost
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun u => v u - s, ?_⟩
    have hv : (fun u => (v u - s) + s) = v := by funext u; ring
    rw [← socialCost_shift s x (fun u => v u - s), hv]
  · rintro ⟨v, rfl⟩
    exact ⟨fun u => v u + s, socialCost_shift s x v⟩

lemma compRatio_shiftMech {n T : ℕ} (s : ℝ) (M : OnlineMechanism n T) :
    compRatio 0 (shiftMech s M) = compRatio s M := by
  unfold compRatio
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x => iSup_le fun hx => ?_
    let x' : Fin n → Fin T → ℝ := fun i u => x i u + s
    have hx' : 0 < optCost s x' := by rwa [optCost_shift]
    have hcost : socialCost 0 x ((shiftMech s M).eval x) = socialCost s x' (M.eval x') := by
      have hv : (fun u => (shiftMech s M).eval x u + s) = M.eval x' := by
        funext u; simp [shiftMech, x']
      rw [← socialCost_shift s x ((shiftMech s M).eval x), hv]
    rw [hcost, ← optCost_shift s x]
    exact le_iSup₂_of_le x' hx' le_rfl
  · refine iSup_le fun x' => iSup_le fun hx' => ?_
    let x : Fin n → Fin T → ℝ := fun i u => x' i u - s
    have hxx : (fun i u => x i u + s) = x' := by funext i u; simp [x]
    have hx : 0 < optCost 0 x := by
      have := optCost_shift s x
      rw [hxx] at this
      linarith
    have hcost : socialCost s x' (M.eval x') = socialCost 0 x ((shiftMech s M).eval x) := by
      have hv : (fun u => (shiftMech s M).eval x u + s) = M.eval x' := by
        funext u; simp [shiftMech, hxx]
      rw [← socialCost_shift s x ((shiftMech s M).eval x), hv, hxx]
    have hopt : optCost s x' = optCost 0 x := by
      have := optCost_shift s x; rwa [hxx] at this
    rw [hcost, hopt]
    exact le_iSup₂_of_le x hx le_rfl

end FacilityReallocation
