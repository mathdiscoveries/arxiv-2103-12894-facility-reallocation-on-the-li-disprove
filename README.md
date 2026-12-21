# Optimal Competitive Ratios for Deterministic Strategy-Proof Facility Reallocation on the Line (`FacilityReallocation`)

Pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization proving the competitive-ratio optimality conjecture of Bart de Keijzer and Dominik Wojtczak (*Facility Reallocation on the Line*, `arXiv:2103.12894v1`, §7, p. 25; *Algorithmica* **84**, 2022, `doi:10.1007/s00453-022-00993-1`). For every positive integer `n`, among all deterministic online individually strategy-proof mechanisms without transfers on `ℝ`, the optimal worst-case competitive ratio is `R_n = (n + 3) / (n + 1)` for odd `n` and `R_n = (n + 4) / n` for even `n`, attained by the stagewise lower-median mechanism (`⌈n/2⌉`-th smallest current report).

Companion page: https://mathdiscoveries.org/results/arxiv-2103-12894-facility-reallocation-on-the-li-disprove

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Model Scope

- **Mechanisms (`OnlineMechanism`):** Single facility on `ℝ`, deterministic and causal through the current stage report, without monetary transfers.
- **Incentives (`IsStrategyProof`):** Individual trajectory-wide strategy-proofness (a single agent may misreport its entire `T`-stage trajectory) where each agent's cost is its summed service distance across stages.
- **Competitive ratio (`compRatio`, `familyCompRatio`):** Purely multiplicative worst-case ratio `C_x(M(x)) / OPT(x)` over all positive-optimum profiles (`OPT(x) > 0`), with `familyCompRatio` taking the supremum over all positive horizons `T ≥ 1` and all real starting positions `s ∈ ℝ`. Offline, randomized, coalitional/group-strategy-proof, and bounded-domain mechanisms are outside scope.
- **Positive agent counts (`optRatio`, `lowerMedian`, `lowerMedianMech`):** All optimality statements and the stagewise lower-median mechanism (which uses only the current stage's `n` reports) apply for every positive number of agents `n ≥ 1`.

## Compared Declarations (`1` Main Theorem and `5` Supporting Propositions; `6/6` Proved, Zero External Hypotheses)

All six compared declarations (`C6` main theorem and `C1`–`C5` supporting propositions) are proved unconditionally in `Solution.lean` and the audited `FacilityReallocation` library modules with zero `sorry`, zero `native_decide`, and only the standard axioms `{propext, Classical.choice, Quot.sound}` across all explicitly listed theorem and lemma declarations in [FacilityReallocation/Verify.lean](FacilityReallocation/Verify.lean). By design of the Palomar Comparator interface, [Challenge.lean](Challenge.lean) holds 6 intentional `sorry` stubs checked against `Solution.lean` via [comparator.json](comparator.json):

| ID | Declaration | Scope | Module |
|---|---|---|---|
| `C1` | `optCost_attained` | Offline social-cost infimum `optCost s x` is attained on `ℝ^T` for every `n, T, s, x` | [Basic.lean](FacilityReallocation/Basic.lean) |
| `C2` | `lowerMedian_attains_ratio` | Stagewise lower-median mechanism is individually strategy-proof, has ratio `≤ R_n`, and has zero cost on zero-optimum inputs | [MedianAttainment.lean](FacilityReallocation/MedianAttainment.lean) |
| `C3` | `prefix_stays_at_start_of_strict_improvement` | For fixed horizon `T ≥ 2` and deterministic online individually strategy-proof `M`, strict improvement `ρ_{n,T,s}(M) < R_n` forces `M(x)^u = s` for all `u < m` on any proper prefix of length `m < T` with `≤ ⌈n/2⌉` reports away from `s` per stage | [PrefixZero.lean](FacilityReallocation/PrefixZero.lean) |
| `C4` | `odd_competitive_ratio_lower_bound` | For every odd `n ≥ 1`, `T ≥ 2`, `s ∈ ℝ`, and strategy-proof online `M`, `ρ_{n,T,s}(M) ≥ R_n = (n + 3) / (n + 1)` | [PrefixZero.lean](FacilityReallocation/PrefixZero.lean) |
| `C5` | `even_finite_horizon_lower_bound` | For every even `n = 2k` (`k ≥ 1`), `T ≥ 2`, `s ∈ ℝ`, and strategy-proof online `M`, `R_{2k} ≤ ρ_{2k,T,s}(M) + 8 / (k √(T - 1))` | [EvenTree.lean](FacilityReallocation/EvenTree.lean) |
| `C6` | `optimal_competitive_ratio` | Exact optimality `ρ_n(lowerMedianMech) = R_n ≤ ρ_n(M)` over all deterministic online individually strategy-proof mechanism families | [Main.lean](FacilityReallocation/Main.lean) |

## Repository Structure

- [Challenge.lean](Challenge.lean) — Frozen Palomar specification defining the 10 public domain objects and all 6 compared theorem statements (`C1`–`C6`).
- [Solution.lean](Solution.lean) — Re-exports `FacilityReallocation` for Palomar Comparator checking against `Challenge.lean`.
- [FacilityReallocation.lean](FacilityReallocation.lean) — Root library import hub.
- [FacilityReallocation/Defs.lean](FacilityReallocation/Defs.lean) — Exact mirror of the 10 domain definitions.
- [FacilityReallocation/Basic.lean](FacilityReallocation/Basic.lean) — Cost positivity/attainment (`C1`), ratio algebra, and start-point translation invariance (`shiftMech`).
- [FacilityReallocation/MedianAttainment.lean](FacilityReallocation/MedianAttainment.lean) — Rank counts, single-stage strategy-proofness, service/movement inequalities, and proof of `C2`.
- [FacilityReallocation/Incentives.lean](FacilityReallocation/Incentives.lean) — Prefix strategy-proofness, uncompromisingness, and single-agent monotonicity.
- [FacilityReallocation/PrefixZero.lean](FacilityReallocation/PrefixZero.lean) — Double induction forcing zero prefix output under strict improvement (`C3`) and odd-`n` tight lower bound (`C4`).
- [FacilityReallocation/EvenTree.lean](FacilityReallocation/EvenTree.lean) — Adaptive test/reset tree, single-agent replacement telescoping, run-end movement potential, finite Bernoulli(`δ/4`) averaging, and proof of `C5`.
- [FacilityReallocation/Main.lean](FacilityReallocation/Main.lean) — Horizon limit and exact family optimality (`C6`).
- [FacilityReallocation/Sanity.lean](FacilityReallocation/Sanity.lean) — Affirmative and standalone negative calibration lemmas for all 10 domain definitions, plus an explicit non-vacuity witness for `C3` (`n = 2, T = 2, s = 0` via the phantom-zero median achieving ratio `≤ 5/2 < 3`).
- [FacilityReallocation/Verify.lean](FacilityReallocation/Verify.lean) — `#check` and `#print axioms` audit across the explicitly listed theorem and lemma declarations in `FacilityReallocation`.

## Prior Work and Antecedents

- Bart de Keijzer and Dominik Wojtczak, *Facility Reallocation on the Line*, `arXiv:2103.12894v1` (preliminary IJCAI 2018; *Algorithmica* **84**, 2022, `doi:10.1007/s00453-022-00993-1`) — originating paper posing the competitive-ratio optimality conjecture in §7, p. 25 and establishing the upper bound in Theorem 4.
- Dimitris Fotakis, Loukas Kavouras, Panagiotis Kostopanagiotis, Philip Lazos, Stratis Skoulakis, and Nikolas Zarifis, *Reallocating Multiple Facilities on the Line*, `arXiv:1905.12379v1` (*Theoretical Computer Science*, 2021) — offline LP-based optimization and non-strategic online competitive algorithms for multi-facility reallocation (metadata/abstract checked; full text not read).
- Hau Chan, Aris Filos-Ratsikas, Bo Li, Minming Li, and Chenhao Wang, *Mechanism design for facility location problems: a survey*, `arXiv:2106.03457` (IJCAI 2021) — survey of strategy-proof facility location citing De Keijzer and Wojtczak (metadata/abstract checked; full text not read).
- Xuezhen Wang, Vincent Chau, Hau Chan, Ken C.K. Fong, and Minming Li, *Multi-stage facility location problems with transient agents*, AAAI 2023 (`https://doi.org/10.1609/aaai.v37i5.25725`) — transient-agent extension with arrival/departure windows (metadata/abstract checked; full text not read).
- Chi Kit Ken Fong, Xingchen Sha, Hau Chan, Vincent Chau, and Wai-Lun Lo, *Randomized Strategyproof Mechanisms for Multi-Stage Facility Location Problem with Capacity Constraints*, IJTCS-FAW 2024 (`doi:10.1007/978-981-97-7752-5_17`) — randomized capacitated multi-stage facility location (metadata/abstract checked; full text not read).
- Christian Coester, Yichen Huang, and Michael Mitzenmacher, *Competitive Online Clustering with Movement Cost*, `arXiv:2610.22824v1` (2026) — non-strategic online k-clustering with movement cost (metadata/abstract checked; full text not read).

## Build and Verification

```bash
lake build FacilityReallocation FacilityReallocation.Sanity FacilityReallocation.Verify Solution
```

This repository is prepared for Palomar Comparator preflight checking against `Challenge.lean` and `comparator.json`.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
