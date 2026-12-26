# Action Ignites Mouse Spiking Time Asymmetry While Reversible Controls Reproduce Its Predictive Hierarchy

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/EKXXU.NUQZS  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25454529  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25377075

## Abstract

We map empirical finite-lag Gaussian pair time-reversal asymmetry (ΔA_τ, τ = 20 ms), inter-regional asymmetry (ΔA_inter, Q_XY), and regularized one-step predictive asymmetry (ΔT_{X→Y}) across two mouse Neuropixels atlases totaling 1,406 populations (891 International Brain Laboratory [IBL], 10 CCFv3 divisions, 132 mice, 12 labs; 515 Allen Visual Coding, 4 divisions, 58 mice) and 2,567 simultaneous region pairs (654 IBL strictly different-probe, 1,913 Allen distinct dominant-probe), using exploratory cluster-aware inference without prior registration or familywise error control. First, during active IBL movement, unadjusted comparisons rank isocortex 10th of 10 divisions (paired non-isocortex 2.04×, p = 0.0166; strict subcortex 2.01×, p = 0.0138), whereas log10 firing-rate adjustment collapses strict subcortex (1.04×, p = 0.839) while keeping allocortical hippocampal formation (HPF, 2.44×, p = 7.05 × 10⁻⁶; persistent across strict QC, rank OLS, nested lab+mouse model, and 6/6 (N,K) point estimates with p ≤ 0.017 in 5/6) and olfactory areas (OLF, 3.31×, (N,K)-sensitive) elevated and cerebellum lowered (0.39×). In a 50-population IBL control (20 paired mice), coupled time-reversible VAR(1) calibration (ρ = 0.9992 vs. shuffle excess), train-half-fitted split-half cv-LLR (50/50 populations, 20/20 mice > 0, p = 1.91 × 10⁻⁶), and simultaneous gain/latency residualization (glres), reversible calibration, and per-epoch firing-rate control preserve the compartment-by-state interaction (t(19) = +3.01, p_wild = 0.0106); however, simulation shows these stationary and first-order controls do not exclude shared trial-gain variability across neurons with staggered latencies, so event-locked elevations measure empirical finite-lag covariance asymmetry rather than proving recurrent nonequilibrium dynamics. Second, in Allen spontaneous gray-screen epochs on exact 40-bin contiguous chunks (483 populations, 54 mice; lacking trial locking, though running transitions and arousal-coupled gain fluctuations remain potential nonstationary sources), visual isocortex drops during running on odd/even cv_matched (Δ = −0.00261, p = 4.22 × 10⁻⁴; secondary fitted-VAR(1) rev_ex p = 0.0044 with a stability-cap drift caveat; earlier 2-s shuffle kl_ex p = 0.828), while HPF surges (Δ = +0.0640, p = 3.35 × 10⁻⁸) and thalamus+midbrain (TH+MB) diverges positively after per-epoch firing-rate adjustment (t(53) = +3.97, p_wild = 0.0003); under 4–12 Hz bandstop filtering, HPF > isocortex persists during running (p = 3.75 × 10⁻⁴; FR-adjusted t(53) = +3.27, p_wild = 0.0029), whereas adding collinear pre-filter theta power (ρ = +0.754, p_t = 0.463), standalone running shifts in visual isocortex (p = 0.320), HPF (p = 0.228), and TH+MB (p = 0.143; Wilcoxon, while pooled Non-Iso still rises, p = 0.0112), and locomotion-by-division interactions (p_t = 0.13–0.47) are undetected. Third, across 654 deterministically seeded IBL pairs (83 mice), ΔA_inter surges 2.81× during action (p = 7.33 × 10⁻¹²; 40-mouse, 188-pair exact 0.50 s glres + coupled-reversible VAR(1) + epoch-FR t(39) = +6.53, p_wild = 10⁻⁴, with glres pair median near reversible baseline at quiescent inter-trial interval, Z = +0.07), whereas across 542 cross-division pairs an apparent caudal-to-rostral ΔT gradient (ρ = +0.580) is closely reproduced by a matched time-reversible Gaussian control (Q_τ ≡ 0, ρ = +0.582, pair-by-pair ρ = +0.922); the non-identified difference ΔT_obs − ΔT_rev is weak on all 542 pairs (ρ = +0.211, FR-adjusted OLS p = 0.011) and inconclusive on 462 ontology-non-nested pairs (OLS p = 0.250; 8/10 dyadic seeds crossing zero), and IBL pairs with Harris (2019) hierarchy scores (n = 76) show no reliable alignment (OLS p ≥ 0.348), providing no standalone evidence for a directed nonequilibrium hierarchy.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mouse-spiking-time-asymmetry/tree/main/lean (checked with lake comparator and nanoda 0.4.32). Propositions 1 and 2, Proposition 3(b) and (c), and the claims of the setup in Section 2 are proved (56 theorems), and no result of the literature is assumed. Scope note on Proposition 1(c): Lean proves reversal equivariance of separate endpoint centering for the three-bin, two-dimensional fit with ridge I/4 (the general statement takes equivariance as a premise), and the pooled-mean calculation assumes the fit is unchanged when all residual signs are reversed. In Propositions 1(b) and 3(c) the stationary Ornstein–Uhlenbeck process is given by its second-order properties, not by its stochastic differential equation. Not formalized: Proposition 3(a), a cited theorem that serves only as motivation; the simulations and numerical checks; and the empirical results.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mouse-spiking-time-asymmetry/

## Contents

- `paper/mouse_spiking_time_asymmetry_v3.pdf`: the paper (v3, 29 pages).
- `paper/mouse_spiking_time_asymmetry_v3.tex`: its LaTeX source.
- `paper/fig1_whole_brain_inversion.pdf, paper/fig2_cellular_spectral_cognitive.pdf, paper/fig3_dual_probe_dynamics.pdf, paper/fig4_controls_fm_geometry.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- The companion replay archive of version 2 (data tables and analysis programs) stays at the tag [`v2`](https://github.com/david44hello/paper_mouse-spiking-time-asymmetry/tree/v2).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:26:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981385** (`2026-12-24 03:40:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
