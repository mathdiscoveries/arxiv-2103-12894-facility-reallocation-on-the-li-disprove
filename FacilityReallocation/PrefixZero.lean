/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FacilityReallocation.Incentives

set_option autoImplicit false

@[expose] public section

namespace FacilityReallocation

lemma exists_superset_card {n : ℕ} (A : Finset (Fin n)) (h : ℕ) (hA : A.card ≤ h) (hh : h ≤ n) :
    ∃ S : Finset (Fin n), A ⊆ S ∧ S.card = h := by
  have hdiff : h - A.card ≤ (Aᶜ).card := by
    have hc : A.card + (Aᶜ).card = n := by simp [Fintype.card_fin]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨A ∪ B, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint A B := Finset.disjoint_of_subset_right hBsub disjoint_compl_right
  rw [Finset.card_union_of_disjoint hdisj, hBcard]
  omega

lemma prefix_zero_at_zero {n T : ℕ} (hn : 0 < n) (_hT : 2 ≤ T)
    {M : OnlineMechanism n T} (hsp : IsStrategyProof M)
    {R : ℝ} (hR0 : 0 ≤ R) (hRlt : R < optRatio n) (hRM : compRatio 0 M ≤ ENNReal.ofReal R) :
    ∀ (t : ℕ) (ht : t + 1 < T) (x : Fin n → Fin T → ℝ),
      (∀ u : Fin T, u.val ≤ t →
        (Finset.univ.filter fun i : Fin n => x i u ≠ 0).card ≤ (n + 1) / 2) →
      M.eval x ⟨t, Nat.lt_of_succ_lt ht⟩ = 0 := by
  set h : ℕ := (n + 1) / 2
  have hh_pos : 0 < h := by omega
  have hh_le : h ≤ n := by omega
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih_t =>
    intro ht
    have ht_lt : t < T := Nat.lt_of_succ_lt ht
    let tFin : Fin T := ⟨t, ht_lt⟩
    let tNext : Fin T := ⟨t + 1, ht⟩
    have hpast_zero : ∀ (x : Fin n → Fin T → ℝ),
        (∀ u : Fin T, u.val ≤ t →
          (Finset.univ.filter fun i : Fin n => x i u ≠ 0).card ≤ h) →
        ∀ u : Fin T, u.val < t → M.eval x u = 0 := by
      intro x hx u hu
      have hu1 : u.val + 1 < T := by omega
      have hcall := ih_t u.val hu hu1 x (fun v hv => hx v (by omega))
      simpa [Fin.eta] using hcall
    suffices hinner : ∀ (N : ℕ) (x : Fin n → Fin T → ℝ),
        (∀ u : Fin T, u.val ≤ t →
          (Finset.univ.filter fun i : Fin n => x i u ≠ 0).card ≤ h) →
        (∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < t),
          (Finset.univ.filter fun i : Fin n => x i u ≠ 0).card) = N →
        M.eval x tFin = 0 by
      intro x hx
      exact hinner _ x hx rfl
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih_N =>
      intro x hx hN
      by_contra hzne
      set z : ℝ := M.eval x tFin
      have hz_abs_pos : 0 < |z| := abs_pos.mpr hzne
      obtain ⟨S, hS_sub, hS_card⟩ := exists_superset_card
        (Finset.univ.filter fun i : Fin n => x i tFin ≠ 0) h (hx tFin le_rfl) hh_le
      by_cases hN0 : N = 0
      · -- Base case: all entries strictly before stage `t` are zero.
        have hall_past : ∀ (u : Fin T), u.val < t → ∀ i : Fin n, x i u = 0 := by
          intro u hu i
          have hsum0 : ∑ v ∈ Finset.univ.filter (fun v : Fin T => v.val < t),
              (Finset.univ.filter fun j : Fin n => x j v ≠ 0).card = 0 := by omega
          have hcard0 : (Finset.univ.filter fun j : Fin n => x j u ≠ 0).card = 0 := by
            have := Finset.sum_eq_zero_iff.mp hsum0 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
            exact this
          by_contra hne
          have hpos : 0 < (Finset.univ.filter fun j : Fin n => x j u ≠ 0).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
          omega
        let x' : Fin n → Fin T → ℝ := fun i u => if i ∈ S ∧ u = tFin then z else 0
        have hx'_pre : ∀ u : Fin T, u.val ≤ t →
            (Finset.univ.filter fun i : Fin n => x' i u ≠ 0).card ≤ h := by
          intro u hu
          by_cases hut : u = tFin
          · subst hut
            have hsub : (Finset.univ.filter fun i : Fin n => x' i tFin ≠ 0) ⊆ S := by
              intro i hi
              simp only [x', Finset.mem_filter, Finset.mem_univ, true_and] at hi
              by_contra hnot
              simp [hnot] at hi
            exact le_trans (Finset.card_le_card hsub) (le_of_eq hS_card)
          · have hempty : (Finset.univ.filter fun i : Fin n => x' i u ≠ 0) = ∅ := by
              ext i; simp [x', hut]
            rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        have hx'_past_eq : ∀ u : Fin T, u.val < t → M.eval x' u = 0 := hpast_zero x' hx'_pre
        have hx'_eval_t : M.eval x' tFin = z := by
          let xMid : Fin n → Fin T → ℝ := fun i u => if i ∈ S ∧ u = tFin then z else x i u
          have hMid_t : M.eval xMid tFin = z := uncompromising_finset hsp x tFin S
          have hEq : M.eval x' tFin = M.eval xMid tFin := by
            refine M.causal x' xMid tFin fun i u hut => ?_
            by_cases hu_eq : u = tFin
            · subst hu_eq
              by_cases hiS : i ∈ S
              · simp [x', xMid, hiS]
              · have hx0 : x i tFin = 0 := by
                  by_contra hne
                  exact hiS (hS_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
                simp [x', xMid, hiS, hx0]
            · have hult : u.val < t := by
                have hle : u.val ≤ t := hut
                have hne' : u.val ≠ t := fun h => hu_eq (Fin.ext h)
                omega
              simp [x', xMid, hu_eq, hall_past u hult i]
          rw [hEq, hMid_t]
        have hx'_pos : 0 < optCost 0 x' := by
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          refine (optCost_pos_iff 0 x').mpr ⟨i₀, tFin, ?_⟩
          simp [x', hi₀, hzne]
        -- Cost of staying at 0 is `h * |z|`.
        have hcost0 : socialCost 0 x' (fun _ => 0) = (h : ℝ) * |z| := by
          unfold socialCost
          have hsingle : ∀ u : Fin T,
              (|(0 : ℝ) - prevPos 0 (fun _ => 0) u| + ∑ i : Fin n, |(0 : ℝ) - x' i u|) =
              if u = tFin then (h : ℝ) * |z| else 0 := by
            intro u
            have hp : prevPos 0 (fun _ => 0) u = 0 := by unfold prevPos; split_ifs <;> rfl
            rw [hp, sub_self, abs_zero, zero_add]
            by_cases hut : u = tFin
            · subst hut
              simp only [↓reduceIte]
              have hterms : ∀ i : Fin n, |(0 : ℝ) - x' i tFin| = if i ∈ S then |z| else 0 := by
                intro i; by_cases hiS : i ∈ S <;> simp [x', hiS]
              simp_rw [hterms, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
                hS_card]
            · simp only [hut, ↓reduceIte]
              exact Finset.sum_eq_zero fun i _ => by simp [x', hut]
          simp_rw [hsingle]
          simp
        -- Lower bound on `socialCost 0 x' (M.eval x')` from stages `tFin` and `tNext`.
        set y := M.eval x'
        have hprev_t : prevPos 0 y tFin = 0 := by
          by_cases ht0 : t = 0
          · exact prevPos_zero 0 y tFin ht0
          · have hlt : t - 1 < t := by omega
            have hpred : prevPos 0 y tFin = y ⟨t - 1, by omega⟩ := by
              unfold prevPos; simp [tFin, ht0]
            rw [hpred]
            exact hx'_past_eq ⟨t - 1, by omega⟩ hlt
        have hstage_t : (1 + ((n : ℝ) - (h : ℝ))) * |z| ≤
            |y tFin - prevPos 0 y tFin| + ∑ i : Fin n, |y tFin - x' i tFin| := by
          rw [hprev_t, hx'_eval_t, sub_zero]
          have hserv : ((n : ℝ) - (h : ℝ)) * |z| ≤ ∑ i : Fin n, |z - x' i tFin| := by
            have hsum_compl : ∑ i ∈ Sᶜ, |z - x' i tFin| = ((Sᶜ).card : ℝ) * |z| := by
              have hterms : ∀ i ∈ Sᶜ, |z - x' i tFin| = |z| := by
                intro i hi
                have hnot : i ∉ S := Finset.mem_compl.mp hi
                simp [x', hnot]
              rw [Finset.sum_congr rfl hterms, Finset.sum_const, nsmul_eq_mul]
            have hcard_compl : ((Sᶜ).card : ℝ) = (n : ℝ) - (h : ℝ) := by
              have hc : S.card + (Sᶜ).card = n := by simp [Fintype.card_fin]
              have : (h : ℝ) + ((Sᶜ).card : ℝ) = (n : ℝ) := by
                rw [← hS_card]; exact_mod_cast hc
              linarith
            have hle := Finset.sum_le_univ_sum_of_nonneg (s := Sᶜ)
              (f := fun i : Fin n => |z - x' i tFin|) (fun i => abs_nonneg _)
            nlinarith
          linarith
        have hstage_next : |z| ≤
            |y tNext - prevPos 0 y tNext| + ∑ i : Fin n, |y tNext - x' i tNext| := by
          have hprev_next : prevPos 0 y tNext = z := by
            have hp : prevPos 0 y tNext = y tFin := prevPos_succ 0 y t ht
            rw [hp, hx'_eval_t]
          rw [hprev_next]
          have hne_next : tNext ≠ tFin := by intro h; exact absurd (congrArg Fin.val h) (by simp [tNext, tFin])
          have hserv_next : ∑ i : Fin n, |y tNext - x' i tNext| = (n : ℝ) * |y tNext| := by
            have hterms : ∀ i : Fin n, |y tNext - x' i tNext| = |y tNext| := by
              intro i; simp [x', hne_next]
            simp_rw [hterms, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hserv_next]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have htri : |z| ≤ |y tNext - z| + |y tNext| := by
            have := abs_add_le (z - y tNext) (y tNext)
            rw [sub_add_cancel, abs_sub_comm z (y tNext)] at this
            exact this
          nlinarith [abs_nonneg (y tNext)]
        have hpair : (tFin : Fin T) ≠ tNext := by
          intro h; exact absurd (congrArg Fin.val h) (by simp [tFin, tNext])
        have hcost_lb : ((n : ℝ) - (h : ℝ) + 2) * |z| ≤ socialCost 0 x' y := by
          unfold socialCost
          have hsub : ({tFin, tNext} : Finset (Fin T)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun u : Fin T => |y u - prevPos 0 y u| + ∑ i : Fin n, |y u - x' i u|) hsub
            (fun u _ _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _))
          rw [Finset.sum_pair hpair] at hle
          linarith
        have hcost_ub : socialCost 0 x' y ≤ R * ((h : ℝ) * |z|) := by
          rw [← hcost0]
          exact socialCost_le_of_compRatio_le hRM hR0 x' hx'_pos (fun _ => 0)
        have hopt_mul : optRatio n * ((h : ℝ) * |z|) = ((n : ℝ) - (h : ℝ) + 2) * |z| := by
          have hh_def : h = (n + 1) / 2 := rfl
          rw [optRatio_eq_ceil_formula hn, ← hh_def]
          have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
        have hstrict : R * ((h : ℝ) * |z|) < optRatio n * ((h : ℝ) * |z|) :=
          mul_lt_mul_of_pos_right hRlt (mul_pos (Nat.cast_pos.mpr hh_pos) hz_abs_pos)
        linarith
      · -- Inductive step: some entry `(i₀, u₀)` strictly before `t` is nonzero.
        have hNpos : 0 < ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < t),
            (Finset.univ.filter fun i : Fin n => x i u ≠ 0).card := by omega
        obtain ⟨u₀, hu₀_mem, hu₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hNpos)
        have hu₀_lt : u₀.val < t := (Finset.mem_filter.mp hu₀_mem).2
        obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu₀_pos)
        have hi₀_ne : x i₀ u₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
        let x₁ : Fin n → Fin T → ℝ := fun i u => if i ∈ S ∧ u = tFin then z else x i u
        have hx₁_t : M.eval x₁ tFin = z := uncompromising_finset hsp x tFin S
        have hx₁_pre : ∀ u : Fin T, u.val ≤ t →
            (Finset.univ.filter fun i : Fin n => x₁ i u ≠ 0).card ≤ h := by
          intro u hu
          by_cases hut : u = tFin
          · subst hut
            have hsub : (Finset.univ.filter fun i : Fin n => x₁ i tFin ≠ 0) ⊆ S := by
              intro i hi
              simp only [x₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              by_contra hnot
              simp only [hnot, false_and, ↓reduceIte] at hi
              exact hnot (hS_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
            exact le_trans (Finset.card_le_card hsub) (le_of_eq hS_card)
          · have heq : (Finset.univ.filter fun i : Fin n => x₁ i u ≠ 0) =
                (Finset.univ.filter fun i : Fin n => x i u ≠ 0) := by
              ext i; simp [x₁, hut]
            rw [heq]; exact hx u hu
        let x₂ : Fin n → Fin T → ℝ := Function.update x₁ i₀ (Function.update (x₁ i₀) u₀ 0)
        have hx₂_pre : ∀ u : Fin T, u.val ≤ t →
            (Finset.univ.filter fun i : Fin n => x₂ i u ≠ 0).card ≤ h := by
          intro u hu
          have hsub : (Finset.univ.filter fun i : Fin n => x₂ i u ≠ 0) ⊆
              (Finset.univ.filter fun i : Fin n => x₁ i u ≠ 0) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_cases hji : i = i₀
            · subst hji
              by_cases huu : u = u₀
              · subst huu; simp [x₂] at hi
              · simpa [x₂, huu] using hi
            · simpa [x₂, hji] using hi
          exact le_trans (Finset.card_le_card hsub) (hx₁_pre u hu)
        have hx₂_count_lt : (∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < t),
            (Finset.univ.filter fun i : Fin n => x₂ i u ≠ 0).card) < N := by
          rw [← hN]
          refine Finset.sum_lt_sum ?_ ⟨u₀, hu₀_mem, ?_⟩
          · intro u hu
            have hult : u.val < t := (Finset.mem_filter.mp hu).2
            have hne_t : u ≠ tFin := fun he => by
              have := congrArg Fin.val he; simp [tFin] at this; omega
            have hsub : (Finset.univ.filter fun i : Fin n => x₂ i u ≠ 0) ⊆
                (Finset.univ.filter fun i : Fin n => x i u ≠ 0) := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases hji : i = i₀
              · subst hji
                by_cases huu : u = u₀
                · subst huu; simp [x₂] at hi
                · simpa [x₂, x₁, hne_t, huu] using hi
              · simpa [x₂, x₁, hne_t, hji] using hi
            exact Finset.card_le_card hsub
          · have hne_t : u₀ ≠ tFin := fun he => by
              have := congrArg Fin.val he; simp [tFin] at this; omega
            refine Finset.card_lt_card ⟨?_, ?_⟩
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases hji : i = i₀
              · subst hji; simp [x₂] at hi
              · simpa [x₂, x₁, hne_t, hji] using hi
            · intro hsub
              have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_ne⟩)
              simp [x₂] at hmem
        have hx₂_t : M.eval x₂ tFin = 0 := ih_N _ hx₂_count_lt x₂ hx₂_pre rfl
        have hx₁_past : ∀ u : Fin T, u.val < t → M.eval x₁ u = 0 := hpast_zero x₁ hx₁_pre
        have hx₂_past : ∀ u : Fin T, u.val < t → M.eval x₂ u = 0 := hpast_zero x₂ hx₂_pre
        have hsplit : Finset.univ.filter (fun u : Fin T => u.val < t + 1) =
            insert tFin (Finset.univ.filter (fun u : Fin T => u.val < t)) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
            tFin]
          omega
        have hnotmem : tFin ∉ Finset.univ.filter (fun u : Fin T => u.val < t) := by simp [tFin]
        by_cases hi₀S : i₀ ∈ S
        · -- `x₂ i₀ tFin = z`; take `x₂` as true and deviate row `i₀` to `x₁ i₀`.
          have hupd : Function.update x₂ i₀ (x₁ i₀) = x₁ := by
            funext j u
            by_cases hji : j = i₀
            · subst hji; simp
            · simp [x₂, hji]
          have hpre := prefix_strategyProof hsp (t + 1) x₂ i₀ (x₁ i₀)
          rw [hupd, hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem] at hpre
          have hpast :
              ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < t), |x₂ i₀ u - M.eval x₂ u| =
              ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < t), |x₂ i₀ u - M.eval x₁ u| := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hult : u.val < t := (Finset.mem_filter.mp hu).2
            rw [hx₁_past u hult, hx₂_past u hult]
          have hu₀_ne_t : tFin ≠ u₀ := fun h => by
            have := congrArg Fin.val h; simp [tFin] at this; omega
          have hx₂_val : x₂ i₀ tFin = z := by simp [x₂, x₁, hu₀_ne_t, hi₀S]
          rw [hpast, hx₂_val, hx₂_t, hx₁_t, sub_zero, sub_self, abs_zero] at hpre
          linarith
        · -- `x₁ i₀ tFin = 0`; take `x₁` as true and deviate row `i₀` to `x₂ i₀`.
          have hupd : Function.update x₁ i₀ (x₂ i₀) = x₂ := by
            funext j u
            by_cases hji : j = i₀
            · subst hji; simp
            · simp [x₂, hji]
          have hpre := prefix_strategyProof hsp (t + 1) x₁ i₀ (x₂ i₀)
          rw [hupd, hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem] at hpre
          have hpast :
              ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < t), |x₁ i₀ u - M.eval x₁ u| =
              ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < t), |x₁ i₀ u - M.eval x₂ u| := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hult : u.val < t := (Finset.mem_filter.mp hu).2
            rw [hx₁_past u hult, hx₂_past u hult]
          have hx₁_val : x₁ i₀ tFin = 0 := by
            have hx0 : x i₀ tFin = 0 := by
              by_contra hne
              exact hi₀S (hS_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hne⟩))
            simp [x₁, hi₀S, hx0]
          rw [hpast, hx₁_val, hx₁_t, hx₂_t, sub_self, abs_zero, zero_sub, abs_neg] at hpre
          linarith

/-- `C3`: For fixed horizon `T ≥ 2`, if a deterministic online individually strategy-proof mechanism
    `M` satisfies strict improvement `ρ_{n,T,s}(M) < R_n`, then on any proper prefix of length
    `m < T` with at most `⌈n/2⌉` reports different from `s` at each stage, every output at stages
    `u < m` equals `s`. -/
theorem prefix_stays_at_start_of_strict_improvement
    {n T : ℕ} (hn : 0 < n) (hT : 2 ≤ T) (s : ℝ)
    (M : OnlineMechanism n T) (hsp : IsStrategyProof M)
    (hR : compRatio s M < ENNReal.ofReal (optRatio n))
    (m : ℕ) (hm : m < T) (x : Fin n → Fin T → ℝ)
    (hx : ∀ u : Fin T, u.val < m →
      (Finset.univ.filter fun i : Fin n => x i u ≠ s).card ≤ (n + 1) / 2) :
    ∀ u : Fin T, u.val < m → M.eval x u = s := by
  have hTpos : 0 < T := by omega
  obtain ⟨R, hR1, hRlt, hRMeq⟩ := exists_real_bound_of_compRatio_lt hn hTpos hR
  have hsp0 : IsStrategyProof (shiftMech s M) := shiftMech_isStrategyProof s hsp
  have hRM0 : compRatio 0 (shiftMech s M) ≤ ENNReal.ofReal R := by
    rw [compRatio_shiftMech s M, hRMeq]
  intro u hum
  let x0 : Fin n → Fin T → ℝ := fun i v => x i v - s
  have hx0_pre : ∀ v : Fin T, v.val ≤ u.val →
      (Finset.univ.filter fun i : Fin n => x0 i v ≠ 0).card ≤ (n + 1) / 2 := by
    intro v hvu
    have hvm : v.val < m := lt_of_le_of_lt hvu hum
    have heq : (Finset.univ.filter fun i : Fin n => x0 i v ≠ 0) =
        (Finset.univ.filter fun i : Fin n => x i v ≠ s) := by
      ext i; simp [x0, sub_ne_zero]
    rw [heq]
    exact hx v hvm
  have hu1 : u.val + 1 < T := by omega
  have hzero := prefix_zero_at_zero hn hT hsp0 (by linarith) hRlt hRM0 u.val hu1 x0 hx0_pre
  have hxx : (fun i v => x0 i v + s) = x := by funext i v; simp [x0]
  have heval : (shiftMech s M).eval x0 u = M.eval x u - s := by
    simp [shiftMech, hxx]
  have hzero' : (shiftMech s M).eval x0 u = 0 := by simpa [Fin.eta] using hzero
  linarith

/-- `C4`: For every odd `n ≥ 1`, `T ≥ 2`, `s : ℝ`, and strategy-proof online `M`,
    `ρ_{n,T,s}(M) ≥ R_n = (n + 3) / (n + 1)`. -/
theorem odd_competitive_ratio_lower_bound
    {n T : ℕ} (hn : Odd n) (hT : 2 ≤ T) (s : ℝ)
    (M : OnlineMechanism n T) (hsp : IsStrategyProof M) :
    ENNReal.ofReal (optRatio n) ≤ compRatio s M := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, rfl⟩ := hn
  have hn_pos : 0 < 2 * k + 1 := by omega
  have hT_pos : 0 < T := by omega
  obtain ⟨R, hR1, hRlt, hRMeq⟩ := exists_real_bound_of_compRatio_lt hn_pos hT_pos hlt
  let M0 := shiftMech s M
  have hsp0 : IsStrategyProof M0 := shiftMech_isStrategyProof s hsp
  have hRM0 : compRatio 0 M0 ≤ ENNReal.ofReal R := by
    dsimp [M0]; rw [compRatio_shiftMech s M, hRMeq]
  have hlt0 : compRatio 0 M0 < ENNReal.ofReal (optRatio (2 * k + 1)) := by
    dsimp [M0]; rwa [compRatio_shiftMech s M]
  let h : ℕ := k + 1
  have hdiv : (2 * k + 1 + 1) / 2 = h := by omega
  let x : Fin (2 * k + 1) → Fin T → ℝ := fun i u =>
    if u.val = 0 then (if i.val < h then 1 else 0) else 1
  have hx_pre : ∀ u : Fin T, u.val < 1 →
      (Finset.univ.filter fun i : Fin (2 * k + 1) => x i u ≠ 0).card ≤ (2 * k + 1 + 1) / 2 := by
    intro u hu
    have hu0 : u.val = 0 := by omega
    rw [hdiv]
    have hsub : (Finset.univ.filter fun i : Fin (2 * k + 1) => x i u ≠ 0) ⊆
        (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < h) := by
      intro i hi
      simp only [x, hu0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hnot
      simp [hnot] at hi
    have hcard : (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < h).card = h := by
      have hfin : (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < h) =
          (Finset.range h).attach.map
            ⟨fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (by omega)⟩,
             fun _ _ hab => Subtype.ext (congrArg Fin.val hab)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi; exact ⟨i.val, hi, Fin.eta i i.isLt⟩
        · rintro ⟨m, hm, rfl⟩; exact hm
      rw [hfin, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
  let t0 : Fin T := ⟨0, by omega⟩
  let t1 : Fin T := ⟨1, by omega⟩
  have hy0 : M0.eval x t0 = 0 :=
    prefix_stays_at_start_of_strict_improvement hn_pos hT 0 M0 hsp0 hlt0 1 (by omega) x hx_pre t0
      (by simp [t0])
  have hx_pos : 0 < optCost 0 x := by
    refine (optCost_pos_iff 0 x).mpr ⟨⟨0, hn_pos⟩, t0, ?_⟩
    simp [x, t0, h]
  -- Comparator `v ≡ 1` has cost `1 + k = h`.
  have hcost1 : socialCost 0 x (fun _ => 1) = (h : ℝ) := by
    unfold socialCost
    have hstage : ∀ u : Fin T,
        (|(1 : ℝ) - prevPos 0 (fun _ => 1) u| + ∑ i : Fin (2 * k + 1), |(1 : ℝ) - x i u|) =
        if u = t0 then (h : ℝ) else 0 := by
      intro u
      by_cases hu0 : u = t0
      · subst hu0
        simp only [↓reduceIte, prevPos_zero 0 (fun _ => 1) t0 rfl, sub_zero, abs_one]
        have hserv : ∑ i : Fin (2 * k + 1), |(1 : ℝ) - x i t0| = (k : ℝ) := by
          have hterms : ∀ i : Fin (2 * k + 1), |(1 : ℝ) - x i t0| = if i.val < h then 0 else 1 := by
            intro i; by_cases hi : i.val < h <;> simp [x, t0, hi]
          simp_rw [hterms, Finset.sum_ite, Finset.sum_const_zero, zero_add,
            Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ i.val < h).card = k := by
            have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < h)
                (Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ i.val < h) :=
              Finset.disjoint_left.mpr fun i h1 h2 =>
                (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
            have hunion : (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < h) ∪
                (Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ i.val < h) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                iff_true]; exact em _
            have htot : (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < h).card +
                (Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ i.val < h).card = 2 * k + 1 := by
              rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
            have hlt_card : (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < h).card = h := by
              have hfin : (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < h) =
                  (Finset.range h).attach.map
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
          exact_mod_cast hcard
        rw [hserv]
        push_cast [h]
        ring
      · simp only [hu0, ↓reduceIte]
        have hu_ne0 : u.val ≠ 0 := fun h0 => hu0 (Fin.ext h0)
        have hp : prevPos 0 (fun _ => 1) u = 1 := by unfold prevPos; simp [hu_ne0]
        rw [hp, sub_self, abs_zero, zero_add]
        exact Finset.sum_eq_zero fun i _ => by simp [x, hu_ne0]
    simp_rw [hstage]
    simp
  -- Mechanism pays `≥ h` at `t0` and `≥ 1` at `t1`.
  set y := M0.eval x
  have hst0 : (h : ℝ) ≤ |y t0 - prevPos 0 y t0| + ∑ i : Fin (2 * k + 1), |y t0 - x i t0| := by
    rw [hy0, prevPos_zero 0 y t0 rfl, sub_self, abs_zero, zero_add]
    have hterms : ∀ i : Fin (2 * k + 1), |(0 : ℝ) - x i t0| = if i.val < h then 1 else 0 := by
      intro i; by_cases hi : i.val < h <;> simp [x, t0, hi]
    simp_rw [hterms, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < h).card = h := by
      have hfin : (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < h) =
          (Finset.range h).attach.map
            ⟨fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (by omega)⟩,
             fun _ _ hab => Subtype.ext (congrArg Fin.val hab)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi; exact ⟨i.val, hi, Fin.eta i i.isLt⟩
        · rintro ⟨m, hm, rfl⟩; exact hm
      rw [hfin, Finset.card_map, Finset.card_attach, Finset.card_range]
    rw [hcard]
  have hst1 : (1 : ℝ) ≤ |y t1 - prevPos 0 y t1| + ∑ i : Fin (2 * k + 1), |y t1 - x i t1| := by
    have hp : prevPos 0 y t1 = 0 := by
      have := prevPos_succ 0 y 0 (by omega : 0 + 1 < T)
      simpa [t1, t0, hy0] using this
    rw [hp, sub_zero]
    have hserv : ∑ i : Fin (2 * k + 1), |y t1 - x i t1| = ((2 * k + 1 : ℕ) : ℝ) * |y t1 - 1| := by
      have hterms : ∀ i : Fin (2 * k + 1), |y t1 - x i t1| = |y t1 - 1| := by
        intro i; simp [x, t1]
      simp_rw [hterms, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hserv]
    have hn1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hn_pos
    have htri : (1 : ℝ) ≤ |y t1| + |y t1 - 1| := by
      have := abs_add_le (y t1) (1 - y t1)
      rw [add_sub_cancel, abs_one, abs_sub_comm 1 (y t1)] at this
      exact this
    nlinarith [abs_nonneg (y t1 - 1)]
  have hpair : t0 ≠ t1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [t0, t1])
  have hlb : (h : ℝ) + 1 ≤ socialCost 0 x y := by
    unfold socialCost
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun u : Fin T => |y u - prevPos 0 y u| + ∑ i : Fin (2 * k + 1), |y u - x i u|)
      (Finset.subset_univ ({t0, t1} : Finset (Fin T)))
      (fun u _ _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _))
    rw [Finset.sum_pair hpair] at hle
    linarith
  have hub : socialCost 0 x y ≤ R * (h : ℝ) := by
    rw [← hcost1]
    exact socialCost_le_of_compRatio_le hRM0 (by linarith) x hx_pos (fun _ => 1)
  have hopt : optRatio (2 * k + 1) * (h : ℝ) = (h : ℝ) + 1 := by
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    unfold optRatio
    simp only [hodd, ↓reduceIte]
    push_cast [h]
    have hk_ne : (2 : ℝ) * (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hstrict : R * (h : ℝ) < optRatio (2 * k + 1) * (h : ℝ) :=
    mul_lt_mul_of_pos_right hRlt (by positivity)
  linarith

end FacilityReallocation
