# Hilbert's (1912) Boltzmann Expansion Holds to Every Order Until the First Shock for Planar Hard-Sphere Gases: Only the Initial Relative Entropy Counts

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/LWZDZ.RSNFP  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25797174  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25797173

## Abstract

In 1912 Hilbert solved the Boltzmann equation formally by a power series in the mean free path ε. The series begins with a flow of Euler, and at the next order viscosity and heat conduction appear. To justify this step from the Boltzmann equation to the equations of fluids is a part of Hilbert's sixth problem. Is the series a property of the gas, or only of special solutions that are constructed near it? We prove for hard spheres and one space variable, up to the first shock of the flow, that it is a property of the gas, to every order: only one number counts, the entropy of the initial state relative to the series. Let Fₖ be the expansion up to the order εᵏ, written in a positive form, at a smooth flow without vacuum on [0,T] that is constant on each side of a bounded interval. Then for small ε the entropy of the gas relative to Fₖ is on [0,T] at most C(H₀+ε²ᵏ⁺²), where H₀ is its value at the time zero and C depends only on the expansion and on T. This holds for all initial states with finite H₀ that are bounded by some multiple, however large, of (1+|v|)^(−p), p > 6. They may contain dense drops, holes and beams of fast particles. The order is exact for infinitely many k, among them 0 and 1, for every flow that is not constant: no gas stays closer to Fₖ on the whole of [0,T] than c(H₀+ε²ᵏ⁺²). For the compressible equations of Navier–Stokes the same holds with ε⁴, if the gas is compared, at the time zero too, with the local Maxwellian of the viscous flow and its first correction, and this is exact too. And if the entropy of the initial state relative to the local equilibrium of a flow that is not constant is at most ε⁴, for example if the gas starts in this equilibrium, then its density, momentum and energy agree with Navier–Stokes up to Cε² in L¹ on bounded intervals, but at some time and on some interval they differ from Euler by at least c ε. The proof measures the entropy relative to M e^ψ, where M is a local Maxwellian and ψ its correction. The entropy production that belongs to ψ is zero exactly for vacuum and for the products of e^ψ with Maxwellians. If the gas is compared with these states and not with Maxwellians, all collision terms that are linear in the disturbance cancel, by an identity for the logarithmic mean.

## Contents

- `paper/hilbert_expansion_every_order_v1.pdf`: the paper (v1, 23 pages).
- `paper/hilbert_expansion_every_order_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hilbert_expansion_every_order/tree/main/lean (checked with Lean 4, lake comparator, and nanoda). This is a partial formalization of version 1 (5 compared declarations in `RegistryChallenge.lean`, using only Lean's three standard axioms, with no external literature results assumed and no custom Lean axioms): 4 unconditional declarations (`proposition_2_1`, `theorem_1_1_upper_zero`, `theorem_1_1_lower_zero` for nonconstant smooth flows, and `expansion_zero` for the k = 0 step of Lemma 2.2) plus 1 conditional declaration (`theorem_1_1_upper`, proving the upper bound of Theorem 1.1 for every k given an expansion at a smooth flow; the existence of such expansions for k ≥ 1 is an unproved step of this paper's own proof, Lemma 2.2, and is proved in Lean only for k = 0). Not formalized in Lean: the lower bound of Theorem 1.1 for k ≥ 1 and the last sentence of Theorem 1.1 on ℒψ_(k+1) (also for k = 0), Theorem 1.2 (Navier–Stokes), the construction of the expansions for k ≥ 1 in Lemma 2.2 (beyond ψ₁), Lemma 2.3 (initial layer), and Section 7. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hilbert_expansion_every_order/

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hilbert_expansion_every_order/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hilbert_expansion_every_order/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 15:30:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982328** (`2026-12-30 16:38:35 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hilbert_expansion_every_order/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hilbert_expansion_every_order/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (323 files: lean/) | RFC 3161 (DigiCert): `2026-12-31 08:17:43 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982416** (`2026-12-31 09:03:43 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
