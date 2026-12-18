# Kernel axiom audit

Lean reported dependencies for 37 distinct declarations in 38 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 11.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SpikingTimeAsymmetry.prop_1a_det` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_eq_zero_iff` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_gaussKL` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_gaussian_klDiv` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_klDiv` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_nonneg` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1a_trace_form` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1b_drift` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1b_frobenius` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1b_limit_pairAsym` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1b_limit_rotScore` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_counterexample_i` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_counterexample_ii` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_expectation` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1c_parity` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_bits` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_pointwise_counterexample` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_pointwise_preserved` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_product_cov` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_1d_sufficient` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2a_additive` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2a_sufficient` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_deltaT_antisymm` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_gammaRev` | 29, 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_gammaRev_blocks` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_isSelf_example` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_nondecomposition` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_qXY_zero` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_2b_reversible_var` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_dEff_deriv_zero` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_dEff_one` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_dEff_strictAntiOn` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_fFrac_strictMono` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.prop_3b_no_universal_law` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.setup_finite_lag_example` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.setup_lambdaP_posDef` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpikingTimeAsymmetry.setup_mixture_counterexample` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
