<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Proposition 2.1 of the paper is proved, and both bounds of Theorem 1.1 for k = 0, the lower one for flows that are not constant. The upper bound of Theorem 1.1 is proved for every k, for every expansion that is given at a smooth flow. The existence of such an expansion is proved only for k = 0. No result of others is assumed, and there are no custom Lean axioms. The lower bound of Theorem 1.1 for k ≥ 1, the last sentence of Theorem 1.1 on ℒψ_(k+1) (also for k = 0), Theorem 1.2, the construction of the expansions for k ≥ 1 in Lemma 2.2, Lemma 2.3 and Section 7 are not in Lean.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The proof library builds and its terms pass Lean's kernel. | Passed |
| nanoda | An independent checker verified the exported proofs of the five compared theorems. | Passed |
| Comparator | All five compared theorems match the stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hilbert_expansion_every_order/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Hilbert's (1912) Boltzmann Expansion Holds to Every Order Until the First Shock for Planar Hard-Sphere Gases: Only the Initial Relative Entropy Counts

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hilbert_expansion_every_order).

This proof uses the enclosed definitions and lemmas from two earlier papers, [*A planar hard-sphere Boltzmann gas follows Euler's equations until the first shock, however far from local equilibrium it starts*](https://doi.org/10.5281/zenodo.25790940) and [*Hard-sphere Boltzmann gases varying in one direction relax exponentially fast, however far from equilibrium they start*](https://doi.org/10.5281/zenodo.25767900). The verification described here covers the results listed below.

## What is proved

The gas consists of hard spheres. Its state depends on one space variable x ∈ ℝ, on the time and on the velocity v ∈ ℝ³. H(f | g) is the relative entropy. A smooth flow of Euler on [0, T], T > 0, has positive density and temperature and is constant on each side of a bounded interval. The data f₀ are measurable and nonnegative, the essential supremum of (1 + |v|²)^(p/2) f₀ is finite for some p > 6, and their entropy relative to the reference is finite. No constant depends on this number or on the gas in any other way.

The five declarations below have the prefix `HilbertExpansion.Results`. The independent [statement file](RegistryChallenge.lean) has five open proof bodies, and the short files in [RegistryChallenge](RegistryChallenge) repeat the definitions that it needs. None of them imports the proof library. The [solution](RegistrySolution.lean) imports the proofs.

| Printed result | Lean declaration | Conclusion |
|---|---|---|
| Proposition 2.1 | `proposition_2_1` | Let F be an approximate solution near a smooth flow, in the sense of (A1) to (A4), with the error r(t), and let 𝗋 ≤ 1 be the integral of r from 0 to T/ε, in the units of the mean free path. Then H(f(t) \| F) ≤ C (H(f₀ \| F(0)) + 𝗋²) on [0, T], for every ε in (0, 1], all data and every solution f with these data. C depends on the flow, on T, on the constants in (A1) to (A4) and on the cut-off. |
| Theorem 1.1, upper bound, k = 0 | `theorem_1_1_upper_zero` | For every smooth flow there is C such that for every ε in (0, 1] and all data there is a solution on [0, T], unique at each time up to a set of measure zero, and its entropy relative to the local Maxwellian of the flow is at most C (H₀ + ε²) on [0, T], where H₀ is its value at the time zero. |
| Theorem 1.1, lower bound, k = 0 | `theorem_1_1_lower_zero` | If the smooth flow is not constant, there are c, ε₀ > 0 such that for every ε in (0, ε₀], all data and every solution f with these data the largest entropy of f relative to the local Maxwellian of the flow on [0, T] (the supremum) is at least c (H₀ + ε²). |
| Theorem 1.1, upper bound, every k | `theorem_1_1_upper` | Let an expansion up to the order k at a smooth flow be given, and let the specific volume and the temperature of the truncated series be at least m > 0 for 0 < ε ≤ ε₁, where ε₁ ≤ 1. Let F_k be the truncated series in its positive form. Then there is C such that H(f(t) \| F_k(t)) ≤ C (H(f₀ \| F_k(0)) + ε^(2k+2)) on [0, T], for every ε in (0, ε₁], all data and every solution f with these data. |
| Lemma 2.2, the first step | `expansion_zero` | Every smooth flow has an expansion of the order zero, with its function ψ₁. So the hypothesis of the theorem above can be satisfied for k = 0. |

In Proposition 2.1 and in Theorem 1.1 for every k the function ψ in the exponent is cut off at velocities of the size δ ε^(−b), relative to the mean velocity, as in the paper. The statements hold for all small b > 0 and δ > 0, and C depends on these two numbers.

## What is not in Lean

- **Theorem 1.1, the lower bound for k ≥ 1, and the last sentence on ℒψ_(k+1):** for small ε no gas stays closer to F_k on [0, T] than c (H₀ + ε^(2k+2)), if ℒψ_(k+1) does not vanish identically. If the flow is not constant, it does not vanish identically for k = 0, for k = 1 and for infinitely many other k (Lemmas 6.1, 6.2 and 6.3). None of this is in Lean, also not for k = 0. The proof of `theorem_1_1_lower_zero` does not need it.
- **Theorem 1.2:** the comparison with the equations of Navier and Stokes, with all its parts.
- **Lemma 2.2, existence:** the construction of the fields U_j for j ≥ 1 and of the functions ψ_j for j ≥ 2. `theorem_1_1_upper` takes the expansion as given. A variant of the rest of the lemma is proved: a given expansion, with the fields up to the order k and the functions ψ_j up to the order k + 1, defines an approximate solution with a small error, after a small correction that is added to F.
- **Lemma 2.3:** the initial layer.
- **Section 7:** smooth flows of Navier and Stokes.

## Mathematical inputs

There are none besides Lean's three standard axioms and Mathlib. The results of the literature that the proofs use are proved here as well: Carleman's representation of the gain term in the form of [Zhu](https://arxiv.org/abs/2612.02164), Zhu's bound for the gain term in the weighted norm, the regularity of the gain term from Bouchut and Desvillettes, and the theorem that measurable collision invariants are the classical ones. These proofs come from the library of the first of the two earlier papers.

Some proofs differ from the printed ones, and some supporting lemmas are proved in another form that is enough for the proofs. The [proof guide](WHAT_TO_READ.md) says where. The [claim map](CLAIM_MAP.tsv) lists the compared statements and the supporting ones. Its notes on supporting lemmas are short and do not repeat each hypothesis.

The compared theorems make no claim about states that depend on more than one space variable, flows with vacuum, times after the first shock, or the convergence of the series. The constants are not explicit.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash and Python 3. Use a Linux environment that supports Lake's comparator sandbox. In this directory run

```sh
bash scripts/check.sh
```

The script checks the source hashes, builds the proof library with the pinned toolchain and Mathlib, prints the five theorem types and their axiom dependencies, and runs Lake Comparator. On success it ends with `PASS: the proofs match their Lean statements.` The expected placeholder warnings concern only the five comparison statements.

Copyright (C) Dave Goel 2026–now. All rights reserved.
