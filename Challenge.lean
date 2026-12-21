/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Real.Sqrt
set_option autoImplicit false
@[expose] public section
namespace FacilityReallocation

/-- Deterministic online facility-reallocation mechanism on `ℝ` for `n` agents and `T` stages. -/
structure OnlineMechanism (n T : ℕ) where
  eval : (Fin n → Fin T → ℝ) → Fin T → ℝ
  causal : ∀ (x x' : Fin n → Fin T → ℝ) (t : Fin T),
    (∀ i (u : Fin T), u ≤ t → x i u = x' i u) → eval x t = eval x' t

/-- Individual strategy-proofness over entire trajectories without transfers. -/
def IsStrategyProof {n T : ℕ} (M : OnlineMechanism n T) : Prop :=
  ∀ (x : Fin n → Fin T → ℝ) (i : Fin n) (u : Fin T → ℝ),
    ∑ t : Fin T, |x i t - M.eval x t| ≤
    ∑ t : Fin T, |x i t - M.eval (Function.update x i u) t|

/-- Previous facility position `v^{t-1}` with `v^0 = s`. -/
def prevPos {T : ℕ} (s : ℝ) (v : Fin T → ℝ) (t : Fin T) : ℝ :=
  if t.val = 0 then s else v ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

/-- Total social cost `C_x(v) = ∑_t (|v^t - v^{t-1}| + ∑_i |v^t - x_i^t|)` from start `s`. -/
def socialCost {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) (v : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, (|v t - prevPos s v t| + ∑ i : Fin n, |v t - x i t|)

/-- Offline optimal social cost `OPT(x) = inf_{v ∈ ℝ^T} C_x(v)` (attained by `optCost_attained`). -/
noncomputable def optCost {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) : ℝ :=
  sInf (Set.range (socialCost s x))

/-- Fixed-horizon multiplicative competitive ratio `ρ_{n,T,s}(M)` over positive-optimum inputs. -/
noncomputable def compRatio {n T : ℕ} (s : ℝ) (M : OnlineMechanism n T) : ENNReal :=
  ⨆ (x : Fin n → Fin T → ℝ) (_ : 0 < optCost s x),
    ENNReal.ofReal (socialCost s x (M.eval x) / optCost s x)

/-- Worst-case competitive ratio `ρ_n(M) = sup_{T≥1, s∈ℝ} ρ_{n,T,s}(M)` of a mechanism family. -/
noncomputable def familyCompRatio {n : ℕ}
    (M : (T : ℕ) → 0 < T → ℝ → OnlineMechanism n T) : ENNReal :=
  ⨆ (T : ℕ) (hT : 0 < T) (s : ℝ), compRatio s (M T hT s)

/-- Optimal ratio `R_n`: `(n + 3) / (n + 1)` for odd `n` and `(n + 4) / n` for even `n`. -/
noncomputable def optRatio (n : ℕ) : ℝ :=
  if Odd n then ((n : ℝ) + 3) / ((n : ℝ) + 1) else ((n : ℝ) + 4) / (n : ℝ)

/-- Lower median (`⌈n/2⌉`-th smallest entry) of `n ≥ 1` real numbers. -/
noncomputable def lowerMedian {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) : ℝ :=
  a (Tuple.sort a ⟨(n - 1) / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hn Nat.one_pos)⟩)

/-- Online mechanism outputting the `⌈n/2⌉`-th smallest current report at every stage. -/
noncomputable def lowerMedianMech (n : ℕ) (hn : 0 < n) (T : ℕ) : OnlineMechanism n T where
  eval x t := lowerMedian hn (fun i => x i t)
  causal _ _ _ h := congrArg (lowerMedian hn) (funext fun i => h i _ le_rfl)

theorem optCost_attained {n T : ℕ} (s : ℝ) (x : Fin n → Fin T → ℝ) :
    ∃ v : Fin T → ℝ, socialCost s x v = optCost s x := by sorry

theorem lowerMedian_attains_ratio {n T : ℕ} (hn : 0 < n) (hT : 0 < T) (s : ℝ) :
    IsStrategyProof (lowerMedianMech n hn T) ∧
    compRatio s (lowerMedianMech n hn T) ≤ ENNReal.ofReal (optRatio n) ∧
    (∀ x, optCost s x = 0 → socialCost s x ((lowerMedianMech n hn T).eval x) = 0) := by sorry

theorem prefix_stays_at_start_of_strict_improvement
    {n T : ℕ} (hn : 0 < n) (hT : 2 ≤ T) (s : ℝ)
    (M : OnlineMechanism n T) (hsp : IsStrategyProof M)
    (hR : compRatio s M < ENNReal.ofReal (optRatio n))
    (m : ℕ) (hm : m < T) (x : Fin n → Fin T → ℝ)
    (hx : ∀ u : Fin T, u.val < m →
      (Finset.univ.filter fun i : Fin n => x i u ≠ s).card ≤ (n + 1) / 2) :
    ∀ u : Fin T, u.val < m → M.eval x u = s := by sorry

theorem odd_competitive_ratio_lower_bound
    {n T : ℕ} (hn : Odd n) (hT : 2 ≤ T) (s : ℝ)
    (M : OnlineMechanism n T) (hsp : IsStrategyProof M) :
    ENNReal.ofReal (optRatio n) ≤ compRatio s M := by sorry

theorem even_finite_horizon_lower_bound
    {k T : ℕ} (hk : 0 < k) (hT : 2 ≤ T) (s : ℝ)
    (M : OnlineMechanism (2 * k) T) (hsp : IsStrategyProof M) :
    ENNReal.ofReal (optRatio (2 * k)) ≤
      compRatio s M + ENNReal.ofReal (8 / ((k : ℝ) * Real.sqrt ((T : ℝ) - 1))) := by sorry

theorem optimal_competitive_ratio (n : ℕ) (hn : 0 < n) :
    (∀ T (hT : 0 < T), IsStrategyProof (lowerMedianMech n hn T)) ∧
    (∀ T (hT : 0 < T) s x, optCost s x = 0 → socialCost s x ((lowerMedianMech n hn T).eval x) = 0) ∧
    familyCompRatio (fun T _ _ => lowerMedianMech n hn T) = ENNReal.ofReal (optRatio n) ∧
    (∀ (M : (T : ℕ) → 0 < T → ℝ → OnlineMechanism n T),
      (∀ T hT s, IsStrategyProof (M T hT s)) →
      ENNReal.ofReal (optRatio n) ≤ familyCompRatio M) := by sorry

end FacilityReallocation
