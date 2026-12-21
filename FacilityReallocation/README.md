# `FacilityReallocation` Library Notes

Pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization proving 1 main theorem (`C6`) and 5 supporting propositions (`C1`–`C5`; `6/6` compared declarations) for De Keijzer and Wojtczak's online strategy-proof facility reallocation conjecture (`arXiv:2103.12894v1`, §7, p. 25), with zero external hypotheses.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Architecture

- `Defs.lean` mirrors the 10 public definitions in `Challenge.lean`.
- `Basic.lean` proves existence of an offline minimizer (`optCost_attained`), characterizes positive vs. zero optimum, relates `optRatio n` to `(n - ⌈n/2⌉ + 2) / ⌈n/2⌉`, and establishes translation invariance (`shiftMech`, `compRatio_shiftMech`).
- `MedianAttainment.lean` proves individual strategy-proofness, the `R_n` competitive-ratio upper bound, and zero cost on zero-optimum inputs for `lowerMedianMech` (`lowerMedian_attains_ratio`).
- `Incentives.lean` derives prefix strategy-proofness via future-matching continuations, uncompromisingness (`uncompromising_finset`), and single-agent monotonicity (`monotone_single`).
- `PrefixZero.lean` executes the double induction (prefix length and count of prior nonzero reports) proving `prefix_stays_at_start_of_strict_improvement` and the tight `T ≥ 2` odd-`n` lower bound (`odd_competitive_ratio_lower_bound`).
- `EvenTree.lean` constructs the finite adaptive test/reset tree (`prefixProfile`, `branchProfile`), proves the single-agent telescoping key inequality (1), proves the run-end movement potential bound (`movement_lower_bound`), averages over `Fin L → Bool` under finite product Bernoulli(`δ/4`) weights (`bernWeight`, `bern_marginal_coord`), and derives `even_finite_horizon_lower_bound`.
- `Main.lean` combines the odd and even bounds across growing horizons `T = m² + 1` to prove exact family optimality (`optimal_competitive_ratio`).
- `Sanity.lean` validates all 10 domain definitions with affirmative and standalone negative calibration lemmas and provides a constructive `n = 2, T = 2` witness (`phantomZeroMech 2`, ratio `≤ 5/2 < 3`) establishing non-vacuity of `C3`.
- `Verify.lean` runs `#check` and `#print axioms` on all explicitly listed theorem and lemma declarations (`zero sorry`, `zero native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally holds 6 Palomar Comparator `sorry` placeholders).
