/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FacilityReallocation.Basic

set_option autoImplicit false

@[expose] public section

namespace FacilityReallocation

lemma prefix_strategyProof {n T : ℕ} {M : OnlineMechanism n T} (hsp : IsStrategyProof M)
    (m : ℕ) (x : Fin n → Fin T → ℝ) (i : Fin n) (u : Fin T → ℝ) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m), |x i t - M.eval x t| ≤
    ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m),
      |x i t - M.eval (Function.update x i u) t| := by
  let yDev : Fin T → ℝ := M.eval (Function.update x i u)
  let x' : Fin n → Fin T → ℝ := fun j t => if j = i ∧ m ≤ t.val then yDev t else x j t
  have hupd : Function.update x' i u = Function.update x i u := by
    funext j t
    by_cases hji : j = i
    · subst hji; simp
    · simp [x', hji]
  have heval_lt : ∀ t : Fin T, t.val < m → M.eval x' t = M.eval x t := by
    intro t ht
    refine M.causal x' x t fun j s hst => ?_
    have hs : ¬ m ≤ s.val := by
      have : s.val ≤ t.val := hst
      omega
    simp [x', hs]
  have hfull := hsp x' i u
  rw [hupd] at hfull
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T => t.val < m)
      (fun t => |x' i t - M.eval x' t|),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T => t.val < m)
      (fun t => |x' i t - M.eval (Function.update x i u) t|)] at hfull
  have hlhs_lt :
      ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m), |x' i t - M.eval x' t| =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m), |x i t - M.eval x t| := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t.val < m := (Finset.mem_filter.mp ht).2
    have hnm : ¬ m ≤ t.val := by omega
    rw [heval_lt t htm]
    simp [x', hnm]
  have hrhs_lt :
      ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m),
        |x' i t - M.eval (Function.update x i u) t| =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < m),
        |x i t - M.eval (Function.update x i u) t| := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t.val < m := (Finset.mem_filter.mp ht).2
    have hnm : ¬ m ≤ t.val := by omega
    simp [x', hnm]
  have hrhs_ge :
      ∑ t ∈ Finset.univ.filter (fun t : Fin T => ¬ t.val < m),
        |x' i t - M.eval (Function.update x i u) t| = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hge : m ≤ t.val := Nat.le_of_not_lt (Finset.mem_filter.mp ht).2
    simp [x', yDev, hge]
  have hlhs_ge :
      0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin T => ¬ t.val < m), |x' i t - M.eval x' t| :=
    Finset.sum_nonneg fun t _ => abs_nonneg _
  rw [hlhs_lt, hrhs_lt, hrhs_ge] at hfull
  linarith

lemma stage_strategyProof {n T : ℕ} {M : OnlineMechanism n T} (hsp : IsStrategyProof M)
    (x : Fin n → Fin T → ℝ) (i : Fin n) (t : Fin T) (b : ℝ) :
    |x i t - M.eval x t| ≤
    |x i t - M.eval (Function.update x i (Function.update (x i) t b)) t| := by
  let u : Fin T → ℝ := Function.update (x i) t b
  have hpre := prefix_strategyProof hsp (t.val + 1) x i u
  have hsplit : Finset.univ.filter (fun s : Fin T => s.val < t.val + 1) =
      insert t (Finset.univ.filter (fun s : Fin T => s.val < t.val)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : t ∉ Finset.univ.filter (fun s : Fin T => s.val < t.val) := by simp
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem] at hpre
  have hpast :
      ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), |x i s - M.eval x s| =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val),
        |x i s - M.eval (Function.update x i u) s| := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hst : s.val < t.val := (Finset.mem_filter.mp hs).2
    have hEq : M.eval x s = M.eval (Function.update x i u) s := by
      refine M.causal x (Function.update x i u) s fun j r hrs => ?_
      by_cases hji : j = i
      · subst hji
        have hrt : r ≠ t := by
          intro h
          have : t.val ≤ s.val := by rw [← h]; exact hrs
          omega
        simp [u, hrt]
      · simp [hji]
    rw [hEq]
  linarith

lemma update_stage_update_stage {n T : ℕ} (x : Fin n → Fin T → ℝ) (i : Fin n) (t : Fin T)
    (a b : ℝ) :
    Function.update (Function.update x i (Function.update (x i) t a)) i
      (Function.update (Function.update x i (Function.update (x i) t a) i) t b) =
    Function.update x i (Function.update (x i) t b) := by
  funext j s
  by_cases hji : j = i
  · subst hji
    by_cases hst : s = t
    · subst hst; simp
    · simp
  · simp [hji]

lemma update_stage_self {n T : ℕ} (x : Fin n → Fin T → ℝ) (i : Fin n) (t : Fin T) :
    Function.update x i (Function.update (x i) t (x i t)) = x := by
  funext j s
  by_cases hji : j = i
  · subst hji
    by_cases hst : s = t
    · subst hst; simp
    · simp
  · simp [hji]

lemma uncompromising_single {n T : ℕ} {M : OnlineMechanism n T} (hsp : IsStrategyProof M)
    (x : Fin n → Fin T → ℝ) (i : Fin n) (t : Fin T) :
    M.eval (Function.update x i (Function.update (x i) t (M.eval x t))) t = M.eval x t := by
  set z := M.eval x t
  set x' := Function.update x i (Function.update (x i) t z)
  have hback : Function.update x' i (Function.update (x' i) t (x i t)) = x := by
    dsimp [x']
    rw [update_stage_update_stage, update_stage_self]
  have hsp' := stage_strategyProof hsp x' i t (x i t)
  rw [hback] at hsp'
  have hx' : x' i t = z := by simp [x']
  rw [hx', sub_self, abs_zero] at hsp'
  have h0 : |z - M.eval x' t| = 0 := le_antisymm hsp' (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]

lemma uncompromising_finset {n T : ℕ} {M : OnlineMechanism n T} (hsp : IsStrategyProof M)
    (x : Fin n → Fin T → ℝ) (t : Fin T) (S : Finset (Fin n)) :
    M.eval (fun j u => if j ∈ S ∧ u = t then M.eval x t else x j u) t = M.eval x t := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>
    let xS : Fin n → Fin T → ℝ := fun j u => if j ∈ S ∧ u = t then M.eval x t else x j u
    have hstep : (fun j u => if j ∈ insert a S ∧ u = t then M.eval x t else x j u) =
        Function.update xS a (Function.update (xS a) t (M.eval xS t)) := by
      funext j u
      rw [ih]
      by_cases hja : j = a
      · subst hja
        by_cases hut : u = t
        · subst hut; simp
        · simp [xS, hut]
      · simp [xS, hja]
    rw [hstep, uncompromising_single hsp xS a t, ih]

lemma monotone_single {n T : ℕ} {M : OnlineMechanism n T} (hsp : IsStrategyProof M)
    (x : Fin n → Fin T → ℝ) (i : Fin n) (t : Fin T) (b : ℝ) (hab : x i t ≤ b) :
    M.eval x t ≤ M.eval (Function.update x i (Function.update (x i) t b)) t := by
  by_cases heq : x i t = b
  · rw [← heq, update_stage_self]
  have hlt : x i t < b := lt_of_le_of_ne hab heq
  set a := x i t
  set x' := Function.update x i (Function.update (x i) t b)
  set u := M.eval x t
  set v := M.eval x' t
  by_contra hvu
  push Not at hvu
  have h1 : |a - u| ≤ |a - v| := stage_strategyProof hsp x i t b
  have hback : Function.update x' i (Function.update (x' i) t a) = x := by
    dsimp [x', a]
    rw [update_stage_update_stage, update_stage_self]
  have h2 : |b - v| ≤ |b - u| := by
    have hsp' := stage_strategyProof hsp x' i t a
    rw [hback] at hsp'
    have hx' : x' i t = b := by simp [x']
    rwa [hx'] at hsp'
  have hsq1 : (a - u) ^ 2 ≤ (a - v) ^ 2 := by nlinarith [sq_abs (a - u), sq_abs (a - v), abs_nonneg (a - u), abs_nonneg (a - v)]
  have hsq2 : (b - v) ^ 2 ≤ (b - u) ^ 2 := by nlinarith [sq_abs (b - v), sq_abs (b - u), abs_nonneg (b - v), abs_nonneg (b - u)]
  have hf1 : (u - v) * (u + v - 2 * a) ≤ 0 := by linarith
  have hf2 : (u - v) * (2 * b - (u + v)) ≤ 0 := by linarith
  have hpos : 0 < u - v := by linarith
  have ha_ge : u + v ≤ 2 * a := by nlinarith
  have hb_le : 2 * b ≤ u + v := by nlinarith
  linarith

end FacilityReallocation
