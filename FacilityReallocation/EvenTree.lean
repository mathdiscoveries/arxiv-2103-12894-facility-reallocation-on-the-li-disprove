/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FacilityReallocation.PrefixZero
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

@[expose] public section

namespace FacilityReallocation

/-- Reference stage for `2 * k` agents: first `k` agents at `0`, remaining `k` agents at `1`. -/
def refStage (k : ℕ) (i : Fin (2 * k)) : ℝ :=
  if i.val < k then 0 else 1

/-- Adaptive test/reset prefix profile after replacing the first `m` stages according to `ω`. -/
noncomputable def prefixProfile {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) : ℕ → Fin (2 * k) → Fin T → ℝ
  | 0 => fun i u => if u.val < L then refStage k i else 1
  | m + 1 =>
    if hm : m < L then
      let xPrev := prefixProfile hT M ω m
      let tFin : Fin T := ⟨m, by omega⟩
      let z := M.eval xPrev tFin
      if ω ⟨m, hm⟩ then
        fun i u => if u = tFin then (if i.val < k then z else 1) else xPrev i u
      else
        fun i u => if u = tFin then 1 else xPrev i u
    else prefixProfile hT M ω m

/-- Full branch input determined by test/reset choices `ω : Fin L → Bool` (final stage `L` is reset). -/
noncomputable def branchProfile {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) : Fin (2 * k) → Fin T → ℝ :=
  prefixProfile hT M ω L

/-- Counterfactual reference-stage output `z_t(ω)` at stage `t < L`. -/
noncomputable def branchZ {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) (t : Fin L) : ℝ :=
  M.eval (prefixProfile hT M ω t.val) ⟨t.val, by omega⟩

/-- Distance `d_t(ω) = |z_t(ω) - 1|` from the counterfactual output to `1`. -/
noncomputable def branchD {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) (t : Fin L) : ℝ :=
  |branchZ hT M ω t - 1|

/-- Actual facility path `y(ω) = M(branchProfile ω)` along branch `ω`. -/
noncomputable def branchY {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) : Fin T → ℝ :=
  M.eval (branchProfile hT M ω)

/-- Whether stage `u : Fin T` is a reset stage (either `u.val = L` or `ω u = false`). -/
def isResetStage {L T : ℕ} (ω : Fin L → Bool) (u : Fin T) : Bool :=
  if h : u.val < L then !(ω ⟨u.val, h⟩) else true

/-- Whether stage `t : Fin L` is the right endpoint of a maximal consecutive run of tests. -/
def isRunEnd {L : ℕ} (ω : Fin L → Bool) (t : Fin L) : Bool :=
  ω t && if h : t.val + 1 < L then !(ω ⟨t.val + 1, h⟩) else true

/-- Test-stage distance sum `A(ω) = ∑_{t ∈ I} d_t(ω)`. -/
noncomputable def branchA {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) : ℝ :=
  ∑ t : Fin L, if ω t then branchD hT M ω t else 0

/-- Reset-stage distance sum `B(ω) = ∑_{u ∉ I} |y^u(ω) - 1|` (including final stage `L`). -/
noncomputable def branchB {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) : ℝ :=
  ∑ u : Fin T, if isResetStage ω u then |branchY hT M ω u - 1| else 0

/-- Adjacent-test sum `J(ω) = ∑_{t < L-1, t,t+1 ∈ I} d_t(ω)`. -/
noncomputable def branchJ {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) : ℝ :=
  ∑ t : Fin L, if h : t.val + 1 < L then
    (if ω t && ω ⟨t.val + 1, h⟩ then branchD hT M ω t else 0)
  else 0

lemma prefixProfile_ge {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) :
    ∀ (m : ℕ) (i : Fin (2 * k)) (u : Fin T), m ≤ u.val →
      prefixProfile hT M ω m i u = if u.val < L then refStage k i else 1 := by
  intro m
  induction m with
  | zero =>
    intro i u _
    rfl
  | succ m ih =>
    intro i u hmu
    simp only [prefixProfile]
    by_cases hm : m < L
    · simp only [hm, ↓reduceDIte]
      have hne : u ≠ ⟨m, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      cases hω : ω ⟨m, hm⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, hne]
        exact ih i u (by omega)
      · simp only [↓reduceIte, hne]
        exact ih i u (by omega)
    · simp only [hm, ↓reduceDIte]
      exact ih i u (by omega)

lemma prefixProfile_lt_eq {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) :
    ∀ (m₁ m₂ : ℕ), m₁ ≤ m₂ → ∀ (i : Fin (2 * k)) (u : Fin T), u.val < m₁ →
      prefixProfile hT M ω m₂ i u = prefixProfile hT M ω m₁ i u := by
  intro m₁ m₂ hle
  induction hle with
  | refl => intro _ _ _; rfl
  | @step m hle ih =>
    intro i u hu
    simp only [prefixProfile]
    by_cases hm : m < L
    · simp only [hm, ↓reduceDIte]
      have hne : u ≠ ⟨m, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; have hle' : m₁ ≤ m := hle; omega
      cases hω : ω ⟨m, hm⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, hne]; exact ih i u hu
      · simp only [↓reduceIte, hne]; exact ih i u hu
    · simp only [hm, ↓reduceDIte]
      exact ih i u hu

lemma prefixProfile_stage_eq {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) (t : Fin L) (i : Fin (2 * k)) :
    branchProfile hT M ω i ⟨t.val, by omega⟩ =
      if ω t then (if i.val < k then branchZ hT M ω t else 1) else 1 := by
  unfold branchProfile
  have h1 := prefixProfile_lt_eq hT M ω (t.val + 1) L (by omega) i ⟨t.val, by omega⟩ (by dsimp; omega)
  rw [h1]
  simp only [prefixProfile, t.isLt, ↓reduceDIte, branchZ, Fin.eta]
  cases hω : ω t
  · simp
  · simp

lemma branchProfile_last {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω : Fin L → Bool) (i : Fin (2 * k)) :
    branchProfile hT M ω i ⟨L, by omega⟩ = 1 := by
  unfold branchProfile
  have h := prefixProfile_ge hT M ω L i ⟨L, by omega⟩ le_rfl
  simpa using h

lemma prefixProfile_congr_of_lt {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω₁ ω₂ : Fin L → Bool) :
    ∀ (m : ℕ), (∀ s : Fin L, s.val < m → ω₁ s = ω₂ s) →
      prefixProfile hT M ω₁ m = prefixProfile hT M ω₂ m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hEq
    have hprev : prefixProfile hT M ω₁ m = prefixProfile hT M ω₂ m :=
      ih fun s hs => hEq s (by omega)
    simp only [prefixProfile]
    by_cases hm : m < L
    · have hωm : ω₁ ⟨m, hm⟩ = ω₂ ⟨m, hm⟩ := hEq ⟨m, hm⟩ (by simp)
      simp only [hm, ↓reduceDIte, hprev, hωm]
    · simp only [hm, ↓reduceDIte, hprev]

lemma branchZ_congr_of_lt {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω₁ ω₂ : Fin L → Bool) (t : Fin L) (h : ∀ s : Fin L, s.val < t.val → ω₁ s = ω₂ s) :
    branchZ hT M ω₁ t = branchZ hT M ω₂ t := by
  unfold branchZ
  rw [prefixProfile_congr_of_lt hT M ω₁ ω₂ t.val h]

lemma branchD_congr_of_lt {k L T : ℕ} (hT : L + 1 = T) (M : OnlineMechanism (2 * k) T)
    (ω₁ ω₂ : Fin L → Bool) (t : Fin L) (h : ∀ s : Fin L, s.val < t.val → ω₁ s = ω₂ s) :
    branchD hT M ω₁ t = branchD hT M ω₂ t := by
  unfold branchD
  rw [branchZ_congr_of_lt hT M ω₁ ω₂ t h]

lemma branchY_test_eq_branchZ {k L T : ℕ} (hT : L + 1 = T) {M : OnlineMechanism (2 * k) T}
    (hsp : IsStrategyProof M) (ω : Fin L → Bool) (t : Fin L) (ht : ω t = true) :
    branchY hT M ω ⟨t.val, by omega⟩ = branchZ hT M ω t := by
  unfold branchY branchProfile
  let tFin : Fin T := ⟨t.val, by omega⟩
  have hcausal : M.eval (prefixProfile hT M ω L) tFin =
      M.eval (prefixProfile hT M ω (t.val + 1)) tFin := by
    refine M.causal _ _ tFin fun i u hu => ?_
    exact prefixProfile_lt_eq hT M ω (t.val + 1) L (by omega) i u (by
      have : u.val ≤ t.val := hu; omega)
  rw [hcausal]
  let S : Finset (Fin (2 * k)) := Finset.univ.filter fun i : Fin (2 * k) => i.val < k
  have hnext : prefixProfile hT M ω (t.val + 1) =
      fun i u => if i ∈ S ∧ u = tFin then branchZ hT M ω t else prefixProfile hT M ω t.val i u := by
    funext i u
    simp only [prefixProfile, t.isLt, ↓reduceDIte, Fin.eta, ht, ↓reduceIte, S, Finset.mem_filter,
      Finset.mem_univ, true_and, tFin]
    by_cases hut : u = ⟨t.val, by omega⟩
    · subst hut
      by_cases hik : i.val < k
      · simp [hik, branchZ]
      · have href := prefixProfile_ge hT M ω t.val i ⟨t.val, by omega⟩ le_rfl
        simp [hik, t.isLt, refStage, href]
    · simp [hut]
  rw [hnext]
  exact uncompromising_finset hsp (prefixProfile hT M ω t.val) tFin S

/-- Partial stage-replacement profile setting the first `r` agents at stage `m` to `b`. -/
def partialStageReplace {k T : ℕ} (x : Fin (2 * k) → Fin T → ℝ) (tFin : Fin T) (b : ℝ)
    (r : ℕ) : Fin (2 * k) → Fin T → ℝ :=
  fun i u => if u = tFin ∧ i.val < r then b else x i u

lemma single_agent_future_bound {k L T : ℕ} (hT : L + 1 = T) {M : OnlineMechanism (2 * k) T}
    (hsp : IsStrategyProof M) (x : Fin (2 * k) → Fin T → ℝ) (m : ℕ) (hm : m < L)
    (b : ℝ) (r : ℕ) (hr : r < k)
    (hfut : ∀ u : Fin T, m < u.val → u.val < L → x ⟨r, by omega⟩ u = 0) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin T => m < u.val ∧ u.val < L),
        |M.eval (partialStageReplace x ⟨m, by omega⟩ b (r + 1)) u| -
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => m < u.val ∧ u.val < L),
        |M.eval (partialStageReplace x ⟨m, by omega⟩ b r) u| ≤
      |M.eval (partialStageReplace x ⟨m, by omega⟩ b r) ⟨m, by omega⟩ -
        M.eval (partialStageReplace x ⟨m, by omega⟩ b (r + 1)) ⟨m, by omega⟩| := by
  let tFin : Fin T := ⟨m, by omega⟩
  let xr := partialStageReplace x tFin b r
  let xr1 := partialStageReplace x tFin b (r + 1)
  change ∑ u ∈ Finset.univ.filter (fun u : Fin T => m < u.val ∧ u.val < L), |M.eval xr1 u| -
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => m < u.val ∧ u.val < L), |M.eval xr u| ≤
      |M.eval xr tFin - M.eval xr1 tFin|
  let ir : Fin (2 * k) := ⟨r, by omega⟩
  have hupd : Function.update xr1 ir (xr ir) = xr := by
    funext j u
    by_cases hj : j = ir
    · subst hj; simp
    · simp only [Function.update_of_ne hj, xr1, xr, partialStageReplace]
      have hne : j.val ≠ r := fun h => hj (Fin.ext h)
      have hiff : j.val < r + 1 ↔ j.val < r := by omega
      simp [hiff]
  have hpre := prefix_strategyProof hsp L xr1 ir (xr ir)
  rw [hupd] at hpre
  have hsplit : ∀ f : Fin T → ℝ,
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < L), f u =
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < m), f u + f tFin +
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => m < u.val ∧ u.val < L), f u := by
    intro f
    have hdisj1 : Disjoint (Finset.univ.filter fun u : Fin T => u.val < m)
        (Finset.univ.filter fun u : Fin T => m < u.val ∧ u.val < L) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hnotmem : tFin ∉ (Finset.univ.filter fun u : Fin T => u.val < m) ∪
        (Finset.univ.filter fun u : Fin T => m < u.val ∧ u.val < L) := by
      simp [tFin]
    have hunion : (Finset.univ.filter fun u : Fin T => u.val < L) =
        insert tFin ((Finset.univ.filter fun u : Fin T => u.val < m) ∪
          (Finset.univ.filter fun u : Fin T => m < u.val ∧ u.val < L)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union,
        Fin.ext_iff, tFin]
      omega
    rw [hunion, Finset.sum_insert hnotmem, Finset.sum_union hdisj1]
    ring
  rw [hsplit, hsplit] at hpre
  have hpast :
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < m), |xr1 ir u - M.eval xr1 u| =
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < m), |xr1 ir u - M.eval xr u| := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u.val < m := (Finset.mem_filter.mp hu).2
    have hEq : M.eval xr1 u = M.eval xr u := by
      refine M.causal xr1 xr u fun j v hvu => ?_
      have hne : v ≠ tFin := fun h => by
        subst h; have : m ≤ u.val := hvu; omega
      simp [xr1, xr, partialStageReplace, hne]
    rw [hEq]
  have hxr1_t : xr1 ir tFin = b := by simp [xr1, partialStageReplace, ir]
  have hfut1 :
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => m < u.val ∧ u.val < L), |xr1 ir u - M.eval xr1 u| =
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => m < u.val ∧ u.val < L), |M.eval xr1 u| := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have ⟨hmu, huL⟩ := (Finset.mem_filter.mp hu).2
    have hne : u ≠ tFin := fun h => by
      have := congrArg Fin.val h; simp [tFin] at this; omega
    have h0 : xr1 ir u = 0 := by simp [xr1, partialStageReplace, hne, ir, hfut u hmu huL]
    rw [h0, zero_sub, abs_neg]
  have hfut2 :
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => m < u.val ∧ u.val < L), |xr1 ir u - M.eval xr u| =
      ∑ u ∈ Finset.univ.filter (fun u : Fin T => m < u.val ∧ u.val < L), |M.eval xr u| := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have ⟨hmu, huL⟩ := (Finset.mem_filter.mp hu).2
    have hne : u ≠ tFin := fun h => by
      have := congrArg Fin.val h; simp [tFin] at this; omega
    have h0 : xr1 ir u = 0 := by simp [xr1, partialStageReplace, hne, ir, hfut u hmu huL]
    rw [h0, zero_sub, abs_neg]
  rw [hpast, hxr1_t, hfut1, hfut2] at hpre
  have htri : |b - M.eval xr tFin| ≤ |b - M.eval xr1 tFin| + |M.eval xr tFin - M.eval xr1 tFin| := by
    have := abs_add_le (b - M.eval xr1 tFin) (M.eval xr1 tFin - M.eval xr tFin)
    rw [sub_add_sub_cancel, abs_sub_comm (M.eval xr1 tFin) (M.eval xr tFin)] at this
    exact this
  linarith

lemma sum_fin_telescope (n : ℕ) (G : ℕ → ℝ) :
    ∑ t : Fin n, (G (t.val + 1) - G t.val) = G n - G 0 := by
  induction n with
  | zero => simp
  | succ n' ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith [ih]

lemma key_inequality_branch {k L T : ℕ} (hk : 0 < k) (hT : L + 1 = T) (hT2 : 2 ≤ T)
    {M : OnlineMechanism (2 * k) T} (hsp : IsStrategyProof M)
    {R : ℝ} (hR0 : 0 ≤ R) (hRlt : R < optRatio (2 * k)) (hRM : compRatio 0 M ≤ ENNReal.ofReal R)
    (ω : Fin L → Bool) :
    (L : ℝ) ≤ 2 * (∑ t : Fin L, branchD hT M ω t) - branchA hT M ω + branchB hT M ω := by
  let G : ℕ → ℝ := fun m =>
    ∑ u ∈ Finset.univ.filter (fun u : Fin T => m ≤ u.val ∧ u.val < L),
      |M.eval (prefixProfile hT M ω m) u|
  have hG0 : G 0 = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have huL : u.val < L := (Finset.mem_filter.mp hu).2.2
    have hpre : ∀ v : Fin T, v.val ≤ u.val →
        (Finset.univ.filter fun i : Fin (2 * k) => prefixProfile hT M ω 0 i v ≠ 0).card ≤
        (2 * k + 1) / 2 := by
      intro v hv
      have hvL : v.val < L := by omega
      have hsub : (Finset.univ.filter fun i : Fin (2 * k) => prefixProfile hT M ω 0 i v ≠ 0) ⊆
          (Finset.univ.filter fun i : Fin (2 * k) => ¬ i.val < k) := by
        intro i hi
        simp only [prefixProfile, hvL, ↓reduceIte, refStage, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi ⊢
        by_contra hlt
        simp [hlt] at hi
      have hcard : (Finset.univ.filter fun i : Fin (2 * k) => ¬ i.val < k).card = k := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * k) => i.val < k)
            (Finset.univ.filter fun i : Fin (2 * k) => ¬ i.val < k) :=
          Finset.disjoint_left.mpr fun i h1 h2 =>
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k) ∪
            (Finset.univ.filter fun i : Fin (2 * k) => ¬ i.val < k) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; exact em _
        have htot : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k).card +
            (Finset.univ.filter fun i : Fin (2 * k) => ¬ i.val < k).card = 2 * k := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have hlt_card : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k).card = k := by
          have hfin : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k) =
              (Finset.range k).attach.map
                ⟨fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (by omega)⟩,
                 fun _ _ hab => Subtype.ext (congrArg Fin.val hab)⟩ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi; exact ⟨i.val, hi, Fin.eta i i.isLt⟩
            · rintro ⟨m, hm, rfl⟩; exact hm
          rw [hfin, Finset.card_map, Finset.card_attach, Finset.card_range]
        omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    have hzero := prefix_zero_at_zero (by omega : 0 < 2 * k) hT2 hsp hR0 hRlt hRM u.val
      (by omega) (prefixProfile hT M ω 0) hpre
    have hzero' : M.eval (prefixProfile hT M ω 0) u = 0 := by simpa [Fin.eta] using hzero
    rw [hzero', abs_zero]
  have hGL : G L = 0 := by
    have hempty : (Finset.univ.filter fun u : Fin T => L ≤ u.val ∧ u.val < L) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    simp [G, hempty]
  have hstep : ∀ t : Fin L,
      G (t.val + 1) ≤ G t.val - |branchZ hT M ω t| +
        if ω t then 0 else |branchY hT M ω ⟨t.val, by omega⟩ - branchZ hT M ω t| := by
    intro t
    let xPrev := prefixProfile hT M ω t.val
    let tFin : Fin T := ⟨t.val, by omega⟩
    have hG_split : G t.val = |branchZ hT M ω t| +
        ∑ u ∈ Finset.univ.filter (fun u : Fin T => t.val < u.val ∧ u.val < L),
          |M.eval xPrev u| := by
      have hset : (Finset.univ.filter fun u : Fin T => t.val ≤ u.val ∧ u.val < L) =
          insert tFin (Finset.univ.filter fun u : Fin T => t.val < u.val ∧ u.val < L) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          tFin]
        omega
      have hnotmem : tFin ∉ Finset.univ.filter (fun u : Fin T => t.val < u.val ∧ u.val < L) := by
        simp [tFin]
      simp only [G, hset, Finset.sum_insert hnotmem, branchZ, xPrev, tFin]
    have hG_next_eq : G (t.val + 1) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin T => t.val < u.val ∧ u.val < L),
          |M.eval (prefixProfile hT M ω (t.val + 1)) u| := by
      have hset : (Finset.univ.filter fun u : Fin T => t.val + 1 ≤ u.val ∧ u.val < L) =
          (Finset.univ.filter fun u : Fin T => t.val < u.val ∧ u.val < L) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp only [G, hset]
    have hfut : ∀ (r : ℕ) (hr : r < k) (u : Fin T), t.val < u.val → u.val < L →
        xPrev ⟨r, by omega⟩ u = 0 := by
      intro r hr u htu huL
      have h := prefixProfile_ge hT M ω t.val ⟨r, by omega⟩ u (by omega)
      simp [xPrev, h, huL, refStage, hr]
    by_cases hω : ω t = true
    · simp only [hω, ↓reduceIte, add_zero]
      let b := branchZ hT M ω t
      have hnext_eq : prefixProfile hT M ω (t.val + 1) = partialStageReplace xPrev tFin b k := by
        funext i u
        simp only [prefixProfile, t.isLt, ↓reduceDIte, Fin.eta, hω, ↓reduceIte,
          partialStageReplace, xPrev, tFin, b, branchZ]
        by_cases hut : u = ⟨t.val, by omega⟩
        · subst hut
          by_cases hik : i.val < k
          · simp [hik]
          · have h := prefixProfile_ge hT M ω t.val i ⟨t.val, by omega⟩ le_rfl
            simp [hik, t.isLt, refStage, h]
        · simp [hut]
      have hconst_eval : ∀ r : ℕ, r ≤ k →
          M.eval (partialStageReplace xPrev tFin b r) tFin = b := by
        intro r
        induction r with
        | zero =>
          intro _
          have h0 : partialStageReplace xPrev tFin b 0 = xPrev := by
            funext i u; simp [partialStageReplace]
          rw [h0]; rfl
        | succ r ih =>
          intro hr
          let ir : Fin (2 * k) := ⟨r, by omega⟩
          have hstep_r : partialStageReplace xPrev tFin b (r + 1) =
              Function.update (partialStageReplace xPrev tFin b r) ir
                (Function.update (partialStageReplace xPrev tFin b r ir) tFin
                  (M.eval (partialStageReplace xPrev tFin b r) tFin)) := by
            rw [ih (by omega)]
            funext j u
            by_cases hj : j = ir
            · subst hj
              by_cases hu : u = tFin
              · subst hu; simp [partialStageReplace, ir]
              · simp [partialStageReplace, hu]
            · have hne : j.val ≠ r := fun h => hj (Fin.ext h)
              have hiff : j.val < r + 1 ↔ j.val < r := by omega
              simp [Function.update_of_ne hj, partialStageReplace, hiff]
          rw [hstep_r, uncompromising_single hsp, ih (by omega)]
      have hH_le : ∀ r : ℕ, r ≤ k →
          ∑ u ∈ Finset.univ.filter (fun u : Fin T => t.val < u.val ∧ u.val < L),
            |M.eval (partialStageReplace xPrev tFin b r) u| ≤
          ∑ u ∈ Finset.univ.filter (fun u : Fin T => t.val < u.val ∧ u.val < L),
            |M.eval xPrev u| := by
        intro r
        induction r with
        | zero =>
          intro _
          have h0 : partialStageReplace xPrev tFin b 0 = xPrev := by
            funext i u; simp [partialStageReplace]
          rw [h0]
        | succ r ih =>
          intro hr
          have hsb := single_agent_future_bound hT hsp xPrev t.val t.isLt b r (by omega)
            (hfut r (by omega))
          have he1 := hconst_eval r (by omega)
          have he2 := hconst_eval (r + 1) hr
          rw [he1, he2, sub_self, abs_zero] at hsb
          linarith [ih (by omega)]
      rw [hG_next_eq, hnext_eq, hG_split]
      linarith [hH_le k le_rfl]
    · have hωf : ω t = false := Bool.eq_false_iff.mpr hω
      simp only [hωf, Bool.false_eq_true, ↓reduceIte]
      have hnext_eq : prefixProfile hT M ω (t.val + 1) = partialStageReplace xPrev tFin 1 k := by
        funext i u
        simp only [prefixProfile, t.isLt, ↓reduceDIte, Fin.eta, hωf, Bool.false_eq_true, ↓reduceIte,
          partialStageReplace, xPrev, tFin]
        by_cases hut : u = ⟨t.val, by omega⟩
        · subst hut
          by_cases hik : i.val < k
          · simp [hik]
          · have h := prefixProfile_ge hT M ω t.val i ⟨t.val, by omega⟩ le_rfl
            simp [hik, t.isLt, refStage, h]
        · simp [hut]
      have hH_le : ∀ r : ℕ, r ≤ k →
          ∑ u ∈ Finset.univ.filter (fun u : Fin T => t.val < u.val ∧ u.val < L),
            |M.eval (partialStageReplace xPrev tFin 1 r) u| -
          ∑ u ∈ Finset.univ.filter (fun u : Fin T => t.val < u.val ∧ u.val < L),
            |M.eval xPrev u| ≤
          M.eval (partialStageReplace xPrev tFin 1 r) tFin - M.eval xPrev tFin := by
        intro r
        induction r with
        | zero =>
          intro _
          have h0 : partialStageReplace xPrev tFin 1 0 = xPrev := by
            funext i u; simp [partialStageReplace]
          rw [h0]; linarith
        | succ r ih =>
          intro hr
          let ir : Fin (2 * k) := ⟨r, by omega⟩
          have hstep_r : partialStageReplace xPrev tFin 1 (r + 1) =
              Function.update (partialStageReplace xPrev tFin 1 r) ir
                (Function.update (partialStageReplace xPrev tFin 1 r ir) tFin 1) := by
            funext j u
            by_cases hj : j = ir
            · subst hj
              by_cases hu : u = tFin
              · subst hu; simp [partialStageReplace, ir]
              · simp [partialStageReplace, hu]
            · have hne : j.val ≠ r := fun h => hj (Fin.ext h)
              have hiff : j.val < r + 1 ↔ j.val < r := by omega
              simp [Function.update_of_ne hj, partialStageReplace, hiff]
          have hxr_val : partialStageReplace xPrev tFin 1 r ir tFin = 0 := by
            have h := prefixProfile_ge hT M ω t.val ir tFin le_rfl
            simp [partialStageReplace, ir, xPrev, tFin, h, t.isLt, refStage, show r < k by omega]
          have hmono : M.eval (partialStageReplace xPrev tFin 1 r) tFin ≤
              M.eval (partialStageReplace xPrev tFin 1 (r + 1)) tFin := by
            rw [hstep_r]
            refine monotone_single hsp _ ir tFin 1 ?_
            rw [hxr_val]; norm_num
          have hsb := single_agent_future_bound hT hsp xPrev t.val t.isLt 1 r (by omega)
            (hfut r (by omega))
          have habs : |M.eval (partialStageReplace xPrev tFin 1 r) tFin -
              M.eval (partialStageReplace xPrev tFin 1 (r + 1)) tFin| =
              M.eval (partialStageReplace xPrev tFin 1 (r + 1)) tFin -
              M.eval (partialStageReplace xPrev tFin 1 r) tFin := by
            rw [abs_of_nonpos (by linarith)]; ring
          rw [habs] at hsb
          linarith [ih (by omega)]
      have hy_eq : M.eval (partialStageReplace xPrev tFin 1 k) tFin = branchY hT M ω tFin := by
        rw [← hnext_eq]
        unfold branchY branchProfile
        refine M.causal _ _ tFin fun i u hu => ?_
        exact (prefixProfile_lt_eq hT M ω (t.val + 1) L (by omega) i u (by
          have : u.val ≤ t.val := hu; omega)).symm
      have hbound := hH_le k le_rfl
      rw [hy_eq] at hbound
      change ∑ u ∈ Finset.univ.filter (fun u : Fin T => t.val < u.val ∧ u.val < L),
            |M.eval (partialStageReplace xPrev tFin 1 k) u| -
          ∑ u ∈ Finset.univ.filter (fun u : Fin T => t.val < u.val ∧ u.val < L),
            |M.eval xPrev u| ≤
          branchY hT M ω tFin - branchZ hT M ω t at hbound
      have habs_le : branchY hT M ω tFin - branchZ hT M ω t ≤
          |branchY hT M ω tFin - branchZ hT M ω t| := le_abs_self _
      rw [hG_next_eq, hnext_eq, hG_split]
      linarith
  -- Telescope `G (m + 1) - G m` over `m = 0 .. L - 1`.
  have htele : ∑ t : Fin L, (G (t.val + 1) - G t.val) = G L - G 0 := sum_fin_telescope L G
  have hsum_step : ∑ t : Fin L, (G (t.val + 1) - G t.val) ≤
      ∑ t : Fin L, (-|branchZ hT M ω t| +
        if ω t then 0 else |branchY hT M ω ⟨t.val, by omega⟩ - branchZ hT M ω t|) :=
    Finset.sum_le_sum fun t _ => by linarith [hstep t]
  rw [htele, hGL, hG0, sub_self, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_step
  have hL_le : (L : ℝ) - ∑ t : Fin L, branchD hT M ω t ≤ ∑ t : Fin L, |branchZ hT M ω t| := by
    have hpt : ∀ t : Fin L, 1 - branchD hT M ω t ≤ |branchZ hT M ω t| := by
      intro t
      unfold branchD
      have := abs_add_le (branchZ hT M ω t) (1 - branchZ hT M ω t)
      rw [add_sub_cancel, abs_one, abs_sub_comm 1 (branchZ hT M ω t)] at this
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => hpt t
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have hrhs_le :
      ∑ t : Fin L, (if ω t then 0 else |branchY hT M ω ⟨t.val, by omega⟩ - branchZ hT M ω t|) ≤
      (∑ t : Fin L, branchD hT M ω t) - branchA hT M ω + branchB hT M ω := by
    have hpt : ∀ t : Fin L,
        (if ω t then (0 : ℝ) else |branchY hT M ω ⟨t.val, by omega⟩ - branchZ hT M ω t|) ≤
        (if ω t then 0 else branchD hT M ω t) +
        (if ω t then 0 else |branchY hT M ω ⟨t.val, by omega⟩ - 1|) := by
      intro t
      cases hω : ω t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold branchD
        have := abs_add_le (branchY hT M ω ⟨t.val, by omega⟩ - 1) (1 - branchZ hT M ω t)
        rw [sub_add_sub_cancel, abs_sub_comm 1 (branchZ hT M ω t)] at this
        linarith
      · simp
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => hpt t
    rw [Finset.sum_add_distrib] at hsum
    have hDA : ∑ t : Fin L, (if ω t then (0 : ℝ) else branchD hT M ω t) =
        (∑ t : Fin L, branchD hT M ω t) - branchA hT M ω := by
      unfold branchA
      have : ∀ t : Fin L, (if ω t then (0 : ℝ) else branchD hT M ω t) +
          (if ω t then branchD hT M ω t else 0) = branchD hT M ω t := by
        intro t; by_cases hω : ω t = true <;> simp [hω]
      have htot := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => this t
      rw [Finset.sum_add_distrib] at htot
      linarith
    have hB_ge : ∑ t : Fin L, (if ω t then (0 : ℝ) else |branchY hT M ω ⟨t.val, by omega⟩ - 1|) ≤
        branchB hT M ω := by
      unfold branchB
      let f : Fin L ↪ Fin T := ⟨fun t => ⟨t.val, by omega⟩,
        fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hf_app : ∀ t : Fin L, f t = ⟨t.val, by omega⟩ := fun _ => rfl
      have hmap : ∑ t : Fin L, (if ω t then (0 : ℝ) else |branchY hT M ω ⟨t.val, by omega⟩ - 1|) =
          ∑ u ∈ Finset.univ.map f, if isResetStage ω u then |branchY hT M ω u - 1| else 0 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hf_app t]
        simp only [isResetStage, t.isLt, ↓reduceDIte, Fin.eta]
        cases hω : ω t <;> simp
      rw [hmap]
      exact Finset.sum_le_univ_sum_of_nonneg fun u => by split_ifs <;> positivity
    linarith
  linarith

/-- Helper: facility position immediately before stage `m` (`0` at `m = 0`). -/
def prevVal {T : ℕ} (y : Fin T → ℝ) (m : ℕ) : ℝ :=
  if h : 0 < m ∧ m ≤ T then y ⟨m - 1, by omega⟩ else 0

/-- Anchor position: position of the most recent reset strictly before stage `m` (or `0`). -/
def runAnchor {L T : ℕ} (hT : L + 1 = T) (y : Fin T → ℝ) (ω : Fin L → Bool) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    if hm : m < L then
      if ω ⟨m, hm⟩ then runAnchor hT y ω m else y ⟨m, by omega⟩
    else if hmT : m < T then y ⟨m, hmT⟩ else runAnchor hT y ω m

lemma movement_lower_bound {k L T : ℕ} (hT : L + 1 = T) {M : OnlineMechanism (2 * k) T}
    (hsp : IsStrategyProof M) (ω : Fin L → Bool) :
    2 * branchA hT M ω - 2 * branchJ hT M ω - 2 * branchB hT M ω - 1 ≤
      ∑ u : Fin T, |branchY hT M ω u - prevPos 0 (branchY hT M ω) u| := by
  set y := branchY hT M ω
  have hinv : ∀ m : ℕ, m ≤ T →
      2 * (∑ t ∈ Finset.univ.filter (fun t : Fin L => t.val + 1 < m ∧ isRunEnd ω t = true),
            branchD hT M ω t) +
        |prevVal y m - runAnchor hT y ω m| ≤
      (∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < m), |y u - prevPos 0 y u|) +
        2 * (∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < m ∧ isResetStage ω u = true),
              |y u - 1|) +
        1 - |runAnchor hT y ω m - 1| := by
    intro m
    induction m with
    | zero =>
      intro _
      have hf1 : (Finset.univ.filter fun t : Fin L => t.val + 1 < 0 ∧ isRunEnd ω t = true) = ∅ := by
        ext t; simp
      have hf2 : (Finset.univ.filter fun u : Fin T => u.val < 0) = ∅ := by ext u; simp
      have hf3 : (Finset.univ.filter fun u : Fin T => u.val < 0 ∧ isResetStage ω u = true) = ∅ := by
        ext u; simp
      rw [hf1, hf2, hf3]
      simp [prevVal, runAnchor]
    | succ m ih =>
      intro hmT
      have hm_lt : m < T := by omega
      have hih := ih (by omega)
      let mFin : Fin T := ⟨m, hm_lt⟩
      have hprev_eq : prevPos 0 y mFin = prevVal y m := by
        unfold prevPos prevVal
        by_cases hm0 : m = 0
        · simp [mFin, hm0]
        · have h1 : 0 < m ∧ m ≤ T := by omega
          simp [mFin, hm0, h1]
      have hprev_succ : prevVal y (m + 1) = y mFin := by
        unfold prevVal
        have h1 : 0 < m + 1 ∧ m + 1 ≤ T := by omega
        simp [h1, mFin]
      have hM_succ :
          (∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < m + 1), |y u - prevPos 0 y u|) =
          (∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < m), |y u - prevPos 0 y u|) +
            |y mFin - prevVal y m| := by
        have hset : (Finset.univ.filter fun u : Fin T => u.val < m + 1) =
            insert mFin (Finset.univ.filter fun u : Fin T => u.val < m) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, mFin]; omega
        have hnot : mFin ∉ Finset.univ.filter (fun u : Fin T => u.val < m) := by simp [mFin]
        rw [hset, Finset.sum_insert hnot, hprev_eq]; ring
      by_cases htest : ∃ hmL : m < L, ω ⟨m, hmL⟩ = true
      · obtain ⟨hmL, hωm⟩ := htest
        have hrun_eq :
            (Finset.univ.filter fun t : Fin L => t.val + 1 < m + 1 ∧ isRunEnd ω t = true) =
            (Finset.univ.filter fun t : Fin L => t.val + 1 < m ∧ isRunEnd ω t = true) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hend⟩
            refine ⟨?_, hend⟩
            by_contra hge
            have htm : t.val + 1 = m := by omega
            have ht1 : t.val + 1 < L := by omega
            simp only [isRunEnd, ht1, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at hend
            have hidx : (⟨t.val + 1, ht1⟩ : Fin L) = ⟨m, hmL⟩ := Fin.ext htm
            rw [hidx, hωm] at hend
            exact Bool.noConfusion hend.2
          · rintro ⟨hlt, hend⟩; exact ⟨by omega, hend⟩
        have hreset_eq :
            (Finset.univ.filter fun u : Fin T => u.val < m + 1 ∧ isResetStage ω u = true) =
            (Finset.univ.filter fun u : Fin T => u.val < m ∧ isResetStage ω u = true) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hres⟩
            refine ⟨?_, hres⟩
            by_contra hge
            have hum : u.val = m := by omega
            have huL : u.val < L := by omega
            simp only [isResetStage, huL, ↓reduceDIte, Bool.not_eq_true'] at hres
            have hidx : (⟨u.val, huL⟩ : Fin L) = ⟨m, hmL⟩ := Fin.ext hum
            rw [hidx, hωm] at hres
            exact Bool.noConfusion hres
          · rintro ⟨hlt, hres⟩; exact ⟨by omega, hres⟩
        have hanc_eq : runAnchor hT y ω (m + 1) = runAnchor hT y ω m := by
          simp [runAnchor, hmL, hωm]
        rw [hrun_eq, hreset_eq, hM_succ, hprev_succ, hanc_eq]
        have htri : |y mFin - runAnchor hT y ω m| ≤
            |y mFin - prevVal y m| + |prevVal y m - runAnchor hT y ω m| := by
          have := abs_add_le (y mFin - prevVal y m) (prevVal y m - runAnchor hT y ω m)
          simpa [sub_add_sub_cancel] using this
        linarith
      · -- Stage `m` is a reset stage (`m = L` or `ω m = false`).
        have hres_m : isResetStage ω mFin = true := by
          unfold isResetStage
          by_cases hmL : m < L
          · simp only [mFin, hmL, ↓reduceDIte, Bool.not_eq_true']
            have hne : ω ⟨m, hmL⟩ ≠ true := fun h => htest ⟨hmL, h⟩
            exact Bool.eq_false_iff.mpr hne
          · simp [mFin, hmL]
        have hanc_succ : runAnchor hT y ω (m + 1) = y mFin := by
          unfold runAnchor
          by_cases hmL : m < L
          · have hne : ω ⟨m, hmL⟩ = false := Bool.eq_false_iff.mpr (fun h => htest ⟨hmL, h⟩)
            simp [hmL, hne, mFin]
          · simp [hmL, hm_lt, mFin]
        have hB_succ :
            (∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < m + 1 ∧ isResetStage ω u = true),
              |y u - 1|) =
            (∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < m ∧ isResetStage ω u = true),
              |y u - 1|) + |y mFin - 1| := by
          have hset :
              (Finset.univ.filter fun u : Fin T => u.val < m + 1 ∧ isResetStage ω u = true) =
              insert mFin (Finset.univ.filter fun u : Fin T => u.val < m ∧ isResetStage ω u = true) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, mFin]
            constructor
            · rintro ⟨hlt, hr⟩
              by_cases hum : u.val = m
              · exact Or.inl hum
              · exact Or.inr ⟨by omega, hr⟩
            · rintro (rfl | ⟨hlt, hr⟩)
              · exact ⟨by omega, hres_m⟩
              · exact ⟨by omega, hr⟩
          have hnot : mFin ∉ Finset.univ.filter (fun u : Fin T => u.val < m ∧ isResetStage ω u = true) := by
            simp [mFin]
          rw [hset, Finset.sum_insert hnot]; ring
        by_cases hprev_test : ∃ (hm0 : 0 < m) (hpredL : m - 1 < L), ω ⟨m - 1, hpredL⟩ = true
        · obtain ⟨hm0, hpredL, hωprev⟩ := hprev_test
          let pFin : Fin L := ⟨m - 1, hpredL⟩
          have hpend : isRunEnd ω pFin = true := by
            unfold isRunEnd
            simp only [pFin, hωprev, Bool.true_and]
            by_cases hmL : m < L
            · have hpm : m - 1 + 1 < L := by omega
              have hne : ω ⟨m - 1 + 1, hpm⟩ = false := by
                have heq : (⟨m - 1 + 1, hpm⟩ : Fin L) = ⟨m, hmL⟩ := Fin.ext (by dsimp; omega)
                rw [heq]; exact Bool.eq_false_iff.mpr (fun h => htest ⟨hmL, h⟩)
              simp [hpm, hne]
            · have hnpm : ¬ (m - 1 + 1 < L) := by omega
              simp [hnpm]
          have hrun_succ :
              (∑ t ∈ Finset.univ.filter (fun t : Fin L => t.val + 1 < m + 1 ∧ isRunEnd ω t = true),
                branchD hT M ω t) =
              (∑ t ∈ Finset.univ.filter (fun t : Fin L => t.val + 1 < m ∧ isRunEnd ω t = true),
                branchD hT M ω t) + branchD hT M ω pFin := by
            have hset :
                (Finset.univ.filter fun t : Fin L => t.val + 1 < m + 1 ∧ isRunEnd ω t = true) =
                insert pFin (Finset.univ.filter fun t : Fin L => t.val + 1 < m ∧ isRunEnd ω t = true) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, pFin]
              constructor
              · rintro ⟨hlt, hend⟩
                by_cases htm : t.val = m - 1
                · exact Or.inl htm
                · exact Or.inr ⟨by omega, hend⟩
              · rintro (htm | ⟨hlt, hend⟩)
                · have ht : t = pFin := Fin.ext htm
                  subst ht
                  exact ⟨by dsimp [pFin]; omega, hpend⟩
                · exact ⟨by omega, hend⟩
            have hnot : pFin ∉ Finset.univ.filter (fun t : Fin L => t.val + 1 < m ∧ isRunEnd ω t = true) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, pFin, not_and]; omega
            rw [hset, Finset.sum_insert hnot]; ring
          have hprev_eq_z : prevVal y m = branchZ hT M ω pFin := by
            unfold prevVal
            have h1 : 0 < m ∧ m ≤ T := by omega
            simp only [h1, and_self, ↓reduceDIte]
            exact branchY_test_eq_branchZ hT hsp ω pFin hωprev
          have htri1 : branchD hT M ω pFin ≤
              |prevVal y m - runAnchor hT y ω m| + |runAnchor hT y ω m - 1| := by
            unfold branchD
            rw [← hprev_eq_z]
            have := abs_add_le (prevVal y m - runAnchor hT y ω m) (runAnchor hT y ω m - 1)
            simpa [sub_add_sub_cancel] using this
          have htri2 : branchD hT M ω pFin ≤ |y mFin - prevVal y m| + |y mFin - 1| := by
            unfold branchD
            rw [← hprev_eq_z]
            have := abs_add_le (prevVal y m - y mFin) (y mFin - 1)
            rw [sub_add_sub_cancel, abs_sub_comm (prevVal y m) (y mFin)] at this
            exact this
          rw [hrun_succ, hM_succ, hB_succ, hprev_succ, hanc_succ, sub_self, abs_zero]
          linarith
        · have hrun_eq :
              (Finset.univ.filter fun t : Fin L => t.val + 1 < m + 1 ∧ isRunEnd ω t = true) =
              (Finset.univ.filter fun t : Fin L => t.val + 1 < m ∧ isRunEnd ω t = true) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hend⟩
              refine ⟨?_, hend⟩
              by_contra hge
              have htm : t.val + 1 = m := by omega
              have hωt : ω t = true := by
                unfold isRunEnd at hend
                exact (Bool.and_eq_true _ _).mp hend |>.1
              have hm0 : 0 < m := by omega
              have hpredL : m - 1 < L := by omega
              have ht_eq : (⟨m - 1, hpredL⟩ : Fin L) = t := Fin.ext (by dsimp; omega)
              exact hprev_test ⟨hm0, hpredL, by rw [ht_eq]; exact hωt⟩
            · rintro ⟨hlt, hend⟩; exact ⟨by omega, hend⟩
          rw [hrun_eq, hM_succ, hB_succ, hprev_succ, hanc_succ, sub_self, abs_zero]
          linarith [abs_nonneg (prevVal y m - runAnchor hT y ω m),
            abs_nonneg (y mFin - prevVal y m), abs_nonneg (y mFin - 1),
            abs_nonneg (runAnchor hT y ω m - 1)]
  have hfinal := hinv T le_rfl
  have hM_all : (Finset.univ.filter fun u : Fin T => u.val < T) = Finset.univ := by
    ext u; simp
  have hB_all :
      (∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < T ∧ isResetStage ω u = true),
        |y u - 1|) = branchB hT M ω := by
    unfold branchB
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext u; simp
  have hrun_all :
      (∑ t ∈ Finset.univ.filter (fun t : Fin L => t.val + 1 < T ∧ isRunEnd ω t = true),
        branchD hT M ω t) = branchA hT M ω - branchJ hT M ω := by
    have hfilt : (Finset.univ.filter fun t : Fin L => t.val + 1 < T ∧ isRunEnd ω t = true) =
        (Finset.univ.filter fun t : Fin L => isRunEnd ω t = true) := by
      ext t
      have htT : t.val + 1 < T := by have := t.isLt; omega
      simp [htT]
    rw [hfilt]
    have hlhs : ∑ t ∈ Finset.univ.filter (fun t : Fin L => isRunEnd ω t = true), branchD hT M ω t =
        ∑ t : Fin L, if isRunEnd ω t then branchD hT M ω t else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hlhs]
    unfold branchA branchJ
    have hpt : ∀ t : Fin L,
        (if isRunEnd ω t then branchD hT M ω t else 0) +
        (if h : t.val + 1 < L then
          (if ω t && ω ⟨t.val + 1, h⟩ then branchD hT M ω t else 0) else 0) =
        (if ω t then branchD hT M ω t else 0) := by
      intro t
      unfold isRunEnd
      by_cases h1 : t.val + 1 < L
      · simp only [h1, ↓reduceDIte]
        cases hω1 : ω t <;> cases hω2 : ω ⟨t.val + 1, h1⟩ <;> simp
      · simp only [h1, ↓reduceDIte]
        cases hω1 : ω t <;> simp
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => hpt t
    rw [Finset.sum_add_distrib] at hsum
    linarith
  rw [hM_all, hB_all, hrun_all] at hfinal
  linarith [abs_nonneg (prevVal y T - runAnchor hT y ω T), abs_nonneg (runAnchor hT y ω T - 1)]

lemma branch_comparator_cost {k L T : ℕ} (_hk : 0 < k) (hT : L + 1 = T)
    (M : OnlineMechanism (2 * k) T) (ω : Fin L → Bool) :
    socialCost 0 (branchProfile hT M ω) (fun _ => 1) = 1 + (k : ℝ) * branchA hT M ω := by
  unfold socialCost branchA
  have hT_pos : 0 < T := by omega
  let t0 : Fin T := ⟨0, hT_pos⟩
  have hmove : ∑ u : Fin T, |(1 : ℝ) - prevPos 0 (fun _ => 1) u| = 1 := by
    have hpt : ∀ u : Fin T, |(1 : ℝ) - prevPos 0 (fun _ => 1) u| = if u = t0 then 1 else 0 := by
      intro u
      by_cases hu : u = t0
      · subst hu; simp [prevPos, t0]
      · have hu0 : u.val ≠ 0 := fun h => hu (Fin.ext h)
        simp [prevPos, hu, hu0]
    simp_rw [hpt]; simp
  rw [Finset.sum_add_distrib, hmove]
  congr 1
  have hlast : ∑ i : Fin (2 * k), |(1 : ℝ) - branchProfile hT M ω i ⟨L, by omega⟩| = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [branchProfile_last hT M ω i, sub_self, abs_zero]
  let f : Fin L ↪ Fin T := ⟨fun t => ⟨t.val, by omega⟩,
    fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hf_app : ∀ t : Fin L, f t = ⟨t.val, by omega⟩ := fun _ => rfl
  have huniv : (Finset.univ : Finset (Fin T)) = insert ⟨L, by omega⟩ (Finset.univ.map f) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.ext_iff, true_and, true_iff]
    by_cases hu : u.val = L
    · exact Or.inl hu
    · exact Or.inr ⟨⟨u.val, by omega⟩, rfl⟩
  have hnot : (⟨L, by omega⟩ : Fin T) ∉ Finset.univ.map f := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff, not_exists]
    intro t ht
    rw [hf_app t] at ht
    dsimp at ht
    have := t.isLt
    omega
  rw [huniv, Finset.sum_insert hnot, hlast, zero_add, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hf_app t]
  cases hω : ω t
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [prefixProfile_stage_eq hT M ω t i]
    simp [hω]
  · simp only [↓reduceIte]
    have hterms : ∀ i : Fin (2 * k),
        |(1 : ℝ) - branchProfile hT M ω i ⟨t.val, by omega⟩| =
        if i.val < k then branchD hT M ω t else 0 := by
      intro i
      rw [prefixProfile_stage_eq hT M ω t i]
      simp only [hω, ↓reduceIte]
      by_cases hik : i.val < k
      · simp [hik, branchD, abs_sub_comm]
      · simp [hik]
    simp_rw [hterms, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k).card = k := by
      have hbij : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k).card =
          (Finset.range k).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm; simp only [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcard]

lemma branch_service_cost {k L T : ℕ} (hT : L + 1 = T) {M : OnlineMechanism (2 * k) T}
    (hsp : IsStrategyProof M) (ω : Fin L → Bool) :
    ∑ u : Fin T, ∑ i : Fin (2 * k), |branchY hT M ω u - branchProfile hT M ω i u| =
      (k : ℝ) * branchA hT M ω + 2 * (k : ℝ) * branchB hT M ω := by
  have hcard_lt : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k).card = k := by
    have hbij : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k).card =
        (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; simp only [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
    rw [hbij, Finset.card_range]
  have hcard_ge : (Finset.univ.filter fun i : Fin (2 * k) => ¬ i.val < k).card = k := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * k) => i.val < k)
        (Finset.univ.filter fun i : Fin (2 * k) => ¬ i.val < k) :=
      Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k) ∪
        (Finset.univ.filter fun i : Fin (2 * k) => ¬ i.val < k) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact em _
    have htot : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k).card +
        (Finset.univ.filter fun i : Fin (2 * k) => ¬ i.val < k).card = 2 * k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let f : Fin L ↪ Fin T := ⟨fun t => ⟨t.val, by omega⟩,
    fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hf_app : ∀ t : Fin L, f t = ⟨t.val, by omega⟩ := fun _ => rfl
  have huniv : (Finset.univ : Finset (Fin T)) = insert ⟨L, by omega⟩ (Finset.univ.map f) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.ext_iff, true_and, true_iff]
    by_cases hu : u.val = L
    · exact Or.inl hu
    · exact Or.inr ⟨⟨u.val, by omega⟩, rfl⟩
  have hnot : (⟨L, by omega⟩ : Fin T) ∉ Finset.univ.map f := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff, not_exists]
    intro t ht
    rw [hf_app t] at ht
    dsimp at ht
    have := t.isLt
    omega
  unfold branchA branchB
  rw [huniv, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_map, Finset.sum_map]
  have hlast_lhs : ∑ i : Fin (2 * k),
      |branchY hT M ω ⟨L, by omega⟩ - branchProfile hT M ω i ⟨L, by omega⟩| =
      2 * (k : ℝ) * |branchY hT M ω ⟨L, by omega⟩ - 1| := by
    have hterms : ∀ i : Fin (2 * k),
        |branchY hT M ω ⟨L, by omega⟩ - branchProfile hT M ω i ⟨L, by omega⟩| =
        |branchY hT M ω ⟨L, by omega⟩ - 1| := fun i => by rw [branchProfile_last]
    simp_rw [hterms, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hlast_reset : isResetStage ω (⟨L, by omega⟩ : Fin T) = true := by simp [isResetStage]
  have hlast_ite : (if isResetStage ω (⟨L, by omega⟩ : Fin T) = true then
      |branchY hT M ω ⟨L, by omega⟩ - 1| else 0) = |branchY hT M ω ⟨L, by omega⟩ - 1| := by
    rw [hlast_reset]; simp
  rw [hlast_lhs, hlast_ite, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hmid : ∑ t : Fin L, ∑ i : Fin (2 * k), |branchY hT M ω (f t) - branchProfile hT M ω i (f t)| =
      ∑ t : Fin L, ((k : ℝ) * (if ω t then branchD hT M ω t else 0) +
        2 * (k : ℝ) * (if isResetStage ω (f t) then |branchY hT M ω (f t) - 1| else 0)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hf_app t]
    cases hω : ω t
    · have hres : isResetStage ω (⟨t.val, by omega⟩ : Fin T) = true := by
        simp [isResetStage, t.isLt, hω]
      rw [hres]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
      have hterms : ∀ i : Fin (2 * k),
          |branchY hT M ω ⟨t.val, by omega⟩ - branchProfile hT M ω i ⟨t.val, by omega⟩| =
          |branchY hT M ω ⟨t.val, by omega⟩ - 1| := by
        intro i
        rw [prefixProfile_stage_eq hT M ω t i]
        simp [hω]
      simp_rw [hterms, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · have hres : isResetStage ω (⟨t.val, by omega⟩ : Fin T) = false := by
        simp [isResetStage, t.isLt, hω]
      rw [hres]
      simp only [↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
      have hy : branchY hT M ω ⟨t.val, by omega⟩ = branchZ hT M ω t :=
        branchY_test_eq_branchZ hT hsp ω t hω
      have hterms : ∀ i : Fin (2 * k),
          |branchY hT M ω ⟨t.val, by omega⟩ - branchProfile hT M ω i ⟨t.val, by omega⟩| =
          if i.val < k then 0 else branchD hT M ω t := by
        intro i
        rw [hy, prefixProfile_stage_eq hT M ω t i]
        simp only [hω, ↓reduceIte]
        by_cases hik : i.val < k
        · simp [hik]
        · simp [hik, branchD]
      simp_rw [hterms, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul, hcard_ge]
  rw [hmid, Finset.sum_add_distrib]
  ring

lemma branch_ratio_inequalities {k L T : ℕ} (hk : 0 < k) (hT : L + 1 = T)
    {M : OnlineMechanism (2 * k) T} (hsp : IsStrategyProof M)
    {R : ℝ} (hR0 : 0 ≤ R) (hRM : compRatio 0 M ≤ ENNReal.ofReal R) (ω : Fin L → Bool) :
    2 * (k : ℝ) * branchB hT M ω ≤ R * (1 + (k : ℝ) * branchA hT M ω) ∧
    ((k : ℝ) + 2 - (k : ℝ) * R) * branchA hT M ω ≤ R + 1 + 2 * branchJ hT M ω := by
  have hx_pos : 0 < optCost 0 (branchProfile hT M ω) := by
    refine (optCost_pos_iff 0 _).mpr ⟨⟨0, by omega⟩, ⟨L, by omega⟩, ?_⟩
    rw [branchProfile_last]; norm_num
  have hrat := socialCost_le_of_compRatio_le hRM hR0 (branchProfile hT M ω) hx_pos (fun _ => 1)
  rw [branch_comparator_cost hk hT M ω] at hrat
  change socialCost 0 (branchProfile hT M ω) (branchY hT M ω) ≤
      R * (1 + (k : ℝ) * branchA hT M ω) at hrat
  have hsplit : socialCost 0 (branchProfile hT M ω) (branchY hT M ω) =
      (∑ u : Fin T, |branchY hT M ω u - prevPos 0 (branchY hT M ω) u|) +
      ((k : ℝ) * branchA hT M ω + 2 * (k : ℝ) * branchB hT M ω) := by
    unfold socialCost
    rw [Finset.sum_add_distrib, branch_service_cost hT hsp ω]
  rw [hsplit] at hrat
  have hmove_nonneg : 0 ≤ ∑ u : Fin T, |branchY hT M ω u - prevPos 0 (branchY hT M ω) u| :=
    Finset.sum_nonneg fun u _ => abs_nonneg _
  have hA_nonneg : 0 ≤ branchA hT M ω :=
    Finset.sum_nonneg fun t _ => by unfold branchD; split_ifs <;> positivity
  have hB_nonneg : 0 ≤ branchB hT M ω :=
    Finset.sum_nonneg fun u _ => by split_ifs <;> positivity
  have hmove_lb := movement_lower_bound hT hsp ω
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  constructor
  · nlinarith
  · nlinarith

/-- Product Bernoulli(`p`) weight on `Fin L → Bool`. -/
def bernWeight {L : ℕ} (p : ℝ) (ω : Fin L → Bool) : ℝ :=
  ∏ t : Fin L, if ω t then p else 1 - p

lemma bernWeight_nonneg {L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : Fin L → Bool) :
    0 ≤ bernWeight p ω :=
  Finset.prod_nonneg fun t _ => by split_ifs <;> linarith

lemma sum_bernWeight {L : ℕ} (p : ℝ) :
    ∑ ω : Fin L → Bool, bernWeight p ω = 1 := by
  unfold bernWeight
  have h := Fintype.prod_sum (fun (_ : Fin L) (b : Bool) => if b then p else 1 - p)
  have h1 : (∏ _t : Fin L, ∑ b : Bool, if b then p else 1 - p) = 1 := by
    refine Finset.prod_eq_one fun t _ => ?_
    simp
  rw [← h, h1]

lemma bernWeight_update_true_false {L : ℕ} (p : ℝ) (ω : Fin L → Bool) (t : Fin L) :
    bernWeight p (Function.update ω t true) + bernWeight p (Function.update ω t false) =
      ∏ s ∈ Finset.univ.erase t, if ω s then p else 1 - p := by
  unfold bernWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
  have h1 : (∏ s ∈ Finset.univ.erase t, if Function.update ω t true s then p else 1 - p) =
      ∏ s ∈ Finset.univ.erase t, if ω s then p else 1 - p :=
    Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  have h2 : (∏ s ∈ Finset.univ.erase t, if Function.update ω t false s then p else 1 - p) =
      ∏ s ∈ Finset.univ.erase t, if ω s then p else 1 - p :=
    Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [h1, h2]
  simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]
  ring

lemma bern_marginal_coord {L : ℕ} (p : ℝ) (t : Fin L) (f : (Fin L → Bool) → ℝ)
    (hindep : ∀ ω : Fin L → Bool, f (Function.update ω t false) = f ω) :
    ∑ ω : Fin L → Bool, bernWeight p ω * (if ω t then f ω else 0) =
      p * ∑ ω : Fin L → Bool, bernWeight p ω * f ω := by
  let St : Finset (Fin L → Bool) := Finset.univ.filter fun ω => ω t = true
  let Sf : Finset (Fin L → Bool) := Finset.univ.filter fun ω => ω t = false
  have hdisj : Disjoint St Sf := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [St, Sf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; exact Bool.noConfusion h2
  have hunion : St ∪ Sf = Finset.univ := by
    ext ω
    simp only [St, Sf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases ω t <;> simp
  have hlhs : ∑ ω : Fin L → Bool, bernWeight p ω * (if ω t then f ω else 0) =
      ∑ ω ∈ St, bernWeight p ω * f ω := by
    rw [← hunion, Finset.sum_union hdisj]
    have hSt : ∑ ω ∈ St, bernWeight p ω * (if ω t then f ω else 0) =
        ∑ ω ∈ St, bernWeight p ω * f ω :=
      Finset.sum_congr rfl fun ω hω => by
        have ht : ω t = true := (Finset.mem_filter.mp hω).2
        simp [ht]
    have hSf : ∑ ω ∈ Sf, bernWeight p ω * (if ω t then f ω else 0) = 0 :=
      Finset.sum_eq_zero fun ω hω => by
        have ht : ω t = false := (Finset.mem_filter.mp hω).2
        simp [ht]
    rw [hSt, hSf, add_zero]
  have hSf_bij : ∑ ω ∈ Sf, bernWeight p ω * f ω =
      ∑ ω ∈ St, bernWeight p (Function.update ω t false) * f ω := by
    refine Finset.sum_bij (fun ω _ => Function.update ω t true) ?_ ?_ ?_ ?_
    · intro ω _; simp [St]
    · intro ω₁ h₁ ω₂ h₂ heq
      have h1f : ω₁ t = false := (Finset.mem_filter.mp h₁).2
      have h2f : ω₂ t = false := (Finset.mem_filter.mp h₂).2
      funext s
      by_cases hst : s = t
      · subst hst; rw [h1f, h2f]
      · have := congrFun heq s
        simpa [Function.update_of_ne hst] using this
    · intro ω hω
      refine ⟨Function.update ω t false, by simp [Sf], ?_⟩
      have h1t : ω t = true := (Finset.mem_filter.mp hω).2
      funext s
      by_cases hst : s = t
      · subst hst; simp [h1t]
      · simp [Function.update_of_ne hst]
    · intro ω hω
      have h1f : ω t = false := (Finset.mem_filter.mp hω).2
      have hupd : Function.update (Function.update ω t true) t false = ω := by
        funext s
        by_cases hst : s = t
        · subst hst; simp [h1f]
        · simp [Function.update_of_ne hst]
      have hf : f (Function.update ω t true) = f ω := by
        have := hindep (Function.update ω t true)
        rw [hupd] at this
        exact this.symm
      rw [hupd, hf]
  rw [hlhs, ← hunion, Finset.sum_union hdisj, hSf_bij, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have hωt : ω t = true := (Finset.mem_filter.mp hω).2
  have hwt : bernWeight p ω = p * ∏ s ∈ Finset.univ.erase t, if ω s then p else 1 - p := by
    unfold bernWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
    simp [hωt]
  have hupd_t : Function.update ω t true = ω := by
    funext s
    by_cases hst : s = t
    · subst hst; simp [hωt]
    · simp [Function.update_of_ne hst]
  have hsum_w := bernWeight_update_true_false p ω t
  rw [hupd_t] at hsum_w
  calc
    bernWeight p ω * f ω =
        p * (∏ s ∈ Finset.univ.erase t, if ω s then p else 1 - p) * f ω := by rw [hwt]
    _ = p * ((bernWeight p ω + bernWeight p (Function.update ω t false)) * f ω) := by
        rw [hsum_w]; ring
    _ = p * (bernWeight p ω * f ω + bernWeight p (Function.update ω t false) * f ω) := by ring

lemma even_tree_algebra {k L R : ℝ} (hk1 : 1 ≤ k) (hR1 : 1 ≤ R)
    {δ D ES EB EJ : ℝ} (hδ_def : δ = k + 2 - k * R) (hδ_pos : 0 < δ)
    (hD_eq : D = (δ / 4) * ES) (hEJ_le : EJ ≤ (δ / 4) * D)
    (hE_key : L ≤ 2 * ES - D + EB) (hE_B : 2 * k * EB ≤ R * (1 + k * D))
    (hE_2 : δ * D ≤ R + 1 + 2 * EJ) :
    δ ^ 2 * L ≤ 64 := by
  have hk_pos : 0 < k := by linarith
  have hδ_le2 : δ ≤ 2 := by nlinarith
  have hD_bound : δ * D ≤ 2 * (R + 1) := by linarith
  have hES_eq : δ * ES = 4 * D := by linarith
  have hEB_bound : EB ≤ R / (2 * k) + R / 2 * D := by
    have h2k : 0 < 2 * k := by positivity
    rw [show R / (2 * k) + R / 2 * D = R * (1 + k * D) / (2 * k) by field_simp]
    exact (le_div_iff₀ h2k).mpr (by linarith)
  have hδL : δ * L ≤ 8 * D - δ * D + δ * (R / (2 * k) + R / 2 * D) := by
    have h1 : δ * L ≤ δ * (2 * ES - D + EB) := mul_le_mul_of_nonneg_left hE_key (le_of_lt hδ_pos)
    have h2 : δ * EB ≤ δ * (R / (2 * k) + R / 2 * D) :=
      mul_le_mul_of_nonneg_left hEB_bound (le_of_lt hδ_pos)
    nlinarith
  have hδ2L_step : δ ^ 2 * L ≤ (8 + δ * (R / 2 - 1)) * (δ * D) + δ ^ 2 * R / (2 * k) := by
    have h3 : δ * (δ * L) ≤ δ * (8 * D - δ * D + δ * (R / (2 * k) + R / 2 * D)) :=
      mul_le_mul_of_nonneg_left hδL (le_of_lt hδ_pos)
    have h4 : δ * (8 * D - δ * D + δ * (R / (2 * k) + R / 2 * D)) =
        (8 + δ * (R / 2 - 1)) * (δ * D) + δ ^ 2 * R / (2 * k) := by ring
    nlinarith
  have hR_le : R ≤ 3 - δ := by
    have h1 : k * (R - 1) = 2 - δ := by linarith
    have h2 : 0 ≤ R - 1 := by linarith
    nlinarith
  have hcoef_pos : 0 ≤ 8 + δ * (R / 2 - 1) := by nlinarith
  have hterm1 : (8 + δ * (R / 2 - 1)) * (δ * D) ≤ (8 + δ * (R / 2 - 1)) * (2 * (R + 1)) :=
    mul_le_mul_of_nonneg_left hD_bound hcoef_pos
  have hterm2 : (8 + δ * (R / 2 - 1)) * (2 * (R + 1)) ≤ 64 - 12 * δ := by
    have hquad : (R - 2) * (R + 1) ≤ 4 := by nlinarith
    have hlin : 16 * (R + 1) ≤ 64 - 16 * δ := by linarith
    nlinarith
  have hterm3 : δ ^ 2 * R / (2 * k) ≤ 3 * δ := by
    have h2k : 0 < 2 * k := by positivity
    rw [div_le_iff₀ h2k]
    nlinarith
  linarith

/-- `C5`: For every even `n = 2k` (`k ≥ 1`), `T ≥ 2`, `s : ℝ`, and strategy-proof online `M`,
    `R_{2k} ≤ ρ_{2k,T,s}(M) + 8 / (k * √(T - 1))`. -/
theorem even_finite_horizon_lower_bound
    {k T : ℕ} (hk : 0 < k) (hT : 2 ≤ T) (s : ℝ)
    (M : OnlineMechanism (2 * k) T) (hsp : IsStrategyProof M) :
    ENNReal.ofReal (optRatio (2 * k)) ≤
      compRatio s M + ENNReal.ofReal (8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1))) := by
  by_cases hge : ENNReal.ofReal (optRatio (2 * k)) ≤ compRatio s M
  · exact le_trans hge le_self_add
  push Not at hge
  have hn_pos : 0 < 2 * k := by omega
  have hT_pos : 0 < T := by omega
  obtain ⟨R, hR1, hRlt, hRMeq⟩ := exists_real_bound_of_compRatio_lt hn_pos hT_pos hge
  let M0 := shiftMech s M
  have hsp0 : IsStrategyProof M0 := shiftMech_isStrategyProof s hsp
  have hRM0 : compRatio 0 M0 ≤ ENNReal.ofReal R := by
    dsimp [M0]; rw [compRatio_shiftMech s M, hRMeq]
  let L : ℕ := T - 1
  have hL_eq : L + 1 = T := by omega
  have hL_pos : 0 < L := by omega
  have hopt_even : optRatio (2 * k) = ((k : ℝ) + 2) / (k : ℝ) := by
    unfold optRatio
    have hnot_odd : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr (even_two_mul k)
    simp only [hnot_odd, ↓reduceIte]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring
  let δ : ℝ := (k : ℝ) + 2 - (k : ℝ) * R
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ_pos : 0 < δ := by
    rw [hopt_even] at hRlt
    have := (lt_div_iff₀ hk_pos).mp hRlt
    dsimp only [δ]
    linarith
  have hδ_le2 : δ ≤ 2 := by dsimp only [δ]; nlinarith
  let p : ℝ := δ / 4
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hp_le1 : p ≤ 1 := by dsimp only [p]; linarith
  let D : ℝ := ∑ ω : Fin L → Bool, bernWeight p ω * branchA hL_eq M0 ω
  let ES : ℝ := ∑ ω : Fin L → Bool, bernWeight p ω * (∑ t : Fin L, branchD hL_eq M0 ω t)
  let EB : ℝ := ∑ ω : Fin L → Bool, bernWeight p ω * branchB hL_eq M0 ω
  let EJ : ℝ := ∑ ω : Fin L → Bool, bernWeight p ω * branchJ hL_eq M0 ω
  have hD_eq : D = p * ES := by
    have h1 : D = ∑ t : Fin L, ∑ ω : Fin L → Bool,
        bernWeight p ω * (if ω t then branchD hL_eq M0 ω t else 0) := by
      dsimp only [D, branchA]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : ES = ∑ t : Fin L, ∑ ω : Fin L → Bool,
        bernWeight p ω * branchD hL_eq M0 ω t := by
      dsimp only [ES]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine bern_marginal_coord p t (fun ω => branchD hL_eq M0 ω t) fun ω => ?_
    refine branchD_congr_of_lt hL_eq M0 _ _ t fun u hu => ?_
    have hne : u ≠ t := fun h => by subst h; omega
    exact Function.update_of_ne hne false ω
  have hEJ_le : EJ ≤ p * D := by
    have h1 : EJ = ∑ t : Fin L, ∑ ω : Fin L → Bool,
        bernWeight p ω * (if h : t.val + 1 < L then
          (if ω t && ω ⟨t.val + 1, h⟩ then branchD hL_eq M0 ω t else 0) else 0) := by
      dsimp only [EJ, branchJ]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : D = ∑ t : Fin L, ∑ ω : Fin L → Bool,
        bernWeight p ω * (if ω t then branchD hL_eq M0 ω t else 0) := by
      dsimp only [D, branchA]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases h1L : t.val + 1 < L
    · let t1 : Fin L := ⟨t.val + 1, h1L⟩
      have hrewrite : ∀ ω : Fin L → Bool,
          (if h : t.val + 1 < L then
            (if ω t && ω ⟨t.val + 1, h⟩ then branchD hL_eq M0 ω t else 0) else 0) =
          (if ω t1 then (if ω t then branchD hL_eq M0 ω t else 0) else 0) := by
        intro ω
        simp only [h1L, ↓reduceDIte, t1]
        cases ω t <;> cases ω ⟨t.val + 1, h1L⟩ <;> simp
      simp_rw [hrewrite]
      have hmarg := bern_marginal_coord p t1 (fun ω => if ω t then branchD hL_eq M0 ω t else 0)
        (fun ω => by
          have hne : t ≠ t1 := fun h => by
            have := congrArg Fin.val h; simp [t1] at this
          have hωt : Function.update ω t1 false t = ω t := Function.update_of_ne hne false ω
          have hd : branchD hL_eq M0 (Function.update ω t1 false) t = branchD hL_eq M0 ω t :=
            branchD_congr_of_lt hL_eq M0 _ _ t fun u hu => by
              have hne' : u ≠ t1 := fun h => by
                have := congrArg Fin.val h; simp [t1] at this; omega
              exact Function.update_of_ne hne' false ω
          rw [hωt, hd])
      exact le_of_eq hmarg
    · simp only [h1L, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      refine mul_nonneg (le_of_lt hp_pos) (Finset.sum_nonneg fun ω _ => ?_)
      refine mul_nonneg (bernWeight_nonneg (le_of_lt hp_pos) hp_le1 ω) ?_
      unfold branchD; split_ifs <;> positivity
  have hE_key : (L : ℝ) ≤ 2 * ES - D + EB := by
    have hsum : ∑ ω : Fin L → Bool, bernWeight p ω * (L : ℝ) ≤
        ∑ ω : Fin L → Bool, bernWeight p ω *
          (2 * (∑ t : Fin L, branchD hL_eq M0 ω t) - branchA hL_eq M0 ω + branchB hL_eq M0 ω) :=
      Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left
          (key_inequality_branch hk hL_eq hT hsp0 (by linarith) hRlt hRM0 ω)
          (bernWeight_nonneg (le_of_lt hp_pos) hp_le1 ω)
    rw [← Finset.sum_mul, sum_bernWeight, one_mul] at hsum
    have hrhs : ∑ ω : Fin L → Bool, bernWeight p ω *
          (2 * (∑ t : Fin L, branchD hL_eq M0 ω t) - branchA hL_eq M0 ω + branchB hL_eq M0 ω) =
        2 * ES - D + EB := by
      dsimp only [ES, D, EB]
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have : ∑ ω : Fin L → Bool, bernWeight p ω * (2 * ∑ t : Fin L, branchD hL_eq M0 ω t) =
          2 * ∑ ω : Fin L → Bool, bernWeight p ω * ∑ t : Fin L, branchD hL_eq M0 ω t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
    linarith
  have hE_B : 2 * (k : ℝ) * EB ≤ R * (1 + (k : ℝ) * D) := by
    have hsum : ∑ ω : Fin L → Bool, bernWeight p ω * (2 * (k : ℝ) * branchB hL_eq M0 ω) ≤
        ∑ ω : Fin L → Bool, bernWeight p ω * (R * (1 + (k : ℝ) * branchA hL_eq M0 ω)) :=
      Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left
          (branch_ratio_inequalities hk hL_eq hsp0 (by linarith) hRM0 ω).1
          (bernWeight_nonneg (le_of_lt hp_pos) hp_le1 ω)
    have hlhs : ∑ ω : Fin L → Bool, bernWeight p ω * (2 * (k : ℝ) * branchB hL_eq M0 ω) =
        2 * (k : ℝ) * EB := by
      dsimp only [EB]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hrhs : ∑ ω : Fin L → Bool, bernWeight p ω * (R * (1 + (k : ℝ) * branchA hL_eq M0 ω)) =
        R * (1 + (k : ℝ) * D) := by
      dsimp only [D]
      have hpt : ∀ ω : Fin L → Bool,
          bernWeight p ω * (R * (1 + (k : ℝ) * branchA hL_eq M0 ω)) =
          bernWeight p ω * R + R * (k : ℝ) * (bernWeight p ω * branchA hL_eq M0 ω) := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, sum_bernWeight, one_mul,
        ← Finset.mul_sum]
      ring
    linarith
  have hE_2 : δ * D ≤ R + 1 + 2 * EJ := by
    have hsum : ∑ ω : Fin L → Bool, bernWeight p ω * (δ * branchA hL_eq M0 ω) ≤
        ∑ ω : Fin L → Bool, bernWeight p ω * (R + 1 + 2 * branchJ hL_eq M0 ω) :=
      Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left
          (branch_ratio_inequalities hk hL_eq hsp0 (by linarith) hRM0 ω).2
          (bernWeight_nonneg (le_of_lt hp_pos) hp_le1 ω)
    have hlhs : ∑ ω : Fin L → Bool, bernWeight p ω * (δ * branchA hL_eq M0 ω) = δ * D := by
      dsimp only [D]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hrhs : ∑ ω : Fin L → Bool, bernWeight p ω * (R + 1 + 2 * branchJ hL_eq M0 ω) =
        R + 1 + 2 * EJ := by
      dsimp only [EJ]
      have hpt : ∀ ω : Fin L → Bool,
          bernWeight p ω * (R + 1 + 2 * branchJ hL_eq M0 ω) =
          bernWeight p ω * (R + 1) + 2 * (bernWeight p ω * branchJ hL_eq M0 ω) := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, sum_bernWeight, one_mul,
        ← Finset.mul_sum]
    linarith
  have hδ2L_le : δ ^ 2 * (L : ℝ) ≤ 64 :=
    even_tree_algebra hk_ge1 hR1 rfl hδ_pos hD_eq hEJ_le hE_key hE_B hE_2
  have hL_real : (L : ℝ) = (T : ℝ) - 1 := by
    have hT1 : (1 : ℕ) ≤ T := by omega
    rw [Nat.cast_sub hT1, Nat.cast_one]
  have hL_rpos : (0 : ℝ) < (T : ℝ) - 1 := by rw [← hL_real]; exact Nat.cast_pos.mpr hL_pos
  have hsqrt_pos : 0 < Real.sqrt ((T : ℝ) - 1) := Real.sqrt_pos.mpr hL_rpos
  have hsq : (δ * Real.sqrt ((T : ℝ) - 1)) ^ 2 ≤ 8 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hL_rpos), ← hL_real]
    linarith
  have hδ_sqrt : δ * Real.sqrt ((T : ℝ) - 1) ≤ 8 := by
    nlinarith [mul_pos hδ_pos hsqrt_pos]
  have hreal_bound : optRatio (2 * k) ≤ R + 8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1)) := by
    rw [hopt_even]
    have hden_pos : 0 < (k : ℝ) * Real.sqrt ((T : ℝ) - 1) := mul_pos hk_pos hsqrt_pos
    have hdiv : ((k : ℝ) + 2) / (k : ℝ) - R = δ / (k : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      dsimp only [δ]
      field_simp
    have hstep : δ / (k : ℝ) ≤ 8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1)) := by
      rw [div_le_div_iff₀ hk_pos hden_pos]
      nlinarith
    linarith
  calc
    ENNReal.ofReal (optRatio (2 * k))
        ≤ ENNReal.ofReal (R + 8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1))) :=
          ENNReal.ofReal_le_ofReal hreal_bound
    _ = ENNReal.ofReal R + ENNReal.ofReal (8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1))) :=
          ENNReal.ofReal_add (by linarith) (by positivity)
    _ = compRatio s M + ENNReal.ofReal (8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1))) := by
          rw [hRMeq]

end FacilityReallocation
