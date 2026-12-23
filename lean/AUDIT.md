# Kernel axiom audit

Lean reported dependencies for 56 distinct declarations in 57 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SpikingTimeAsymmetry.prop_1a_det` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_eq_zero_iff` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_gaussKL` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_gaussian_klDiv` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_klDiv` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_nonneg` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_single_lag_remark` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_trace_form` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1b_drift` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1b_frobenius` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1b_limit_pairAsym` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1b_limit_rotScore` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1b_pair_posDef` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_centering_equivariant` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_counterexample_i` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_counterexample_ii` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_counterexample_ii_fit` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_expectation` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_integrable_of_lower_bound` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_parity` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_ridge_insufficient` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_single_half_insufficient` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_swap_of_reversal` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_bits` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_copied_draw` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_pointwise_counterexample` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_pointwise_preserved` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_pooled_cov` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_product_cov` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_sufficient` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2a_additive` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2a_sufficient` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_deltaT_antisymm` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_gammaRev` | 39, 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_gammaRev_blocks` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_isSelf_example` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_nondecomposition` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_qXY_zero` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_reversible_var` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_symmetric_var_all_lags` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_dEff_deriv_zero` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_dEff_one` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_dEff_strictAntiOn` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_fFrac_strictMono` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_log_derivatives` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_no_universal_law` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3c_hermitian` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3c_ou_autocov` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3c_ou_exists` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3c_reversal_iff` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3c_sum_rule` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3c_sum_rule_cov` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.setup_finite_lag_example` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.setup_lambdaP_posDef` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.setup_mixture_counterexample` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.setup_mixture_trajectory` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
