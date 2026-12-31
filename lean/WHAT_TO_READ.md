# Guide to the proof

Theorem numbers as in version 1 of the [paper](https://doi.org/10.5281/zenodo.25797174). The library contains Proposition 2.1, the upper bound of Theorem 1.1, and its lower bound for k = 0. Names are relative to the namespace `HilbertExpansion`. File names without a path are in the folder `HilbertExpansion/Steps`. The [claim map](CLAIM_MAP.tsv) lists the single entry points. Its notes on supporting lemmas are short and do not repeat each hypothesis, for example that the reference is admissible, that the point lies in 𝒢, or that a constant is large enough. The first of the two earlier papers, on the equations of Euler, is called [L] here.

## Start with the statements

[Theorems](HilbertExpansion/Theorems.lean) has the five compared theorems. They have no hypotheses besides the ones that they state. The notions behind them are in these files:

- [BoltzmannRelaxation/Defs](BoltzmannRelaxation/Defs.lean): velocities `Vec3`, the hard-sphere operator `Q` with the uniform probability measure on the sphere, the Maxwellians, and the weight `ang v` = (1 + |v|²)^(1/2).
- [GasFollowsEuler/Defs](GasFollowsEuler/Defs.lean) and [Flows](GasFollowsEuler/Flows.lean): the norm `phaseNorm`, the relative entropy `relEnt`, solutions `IsSolution`, states of the gas, smooth flows `IsSmoothFlow` and their local Maxwellians `flowGas`.
- [HilbertExpansion/Defs](HilbertExpansion/Defs.lean): the data `Approx` of an approximate solution, its function F = M e^ψ, the conditions (A1) to (A4) in `IsApprox`, and the mass coordinate `IsMassMap`.
- [HilbertExpansion/Series](HilbertExpansion/Series.lean): formal series, the truncated series `Series.approx`, and Hilbert's expansion `IsExpansion`.

Some points for the comparison with the paper:

- `relEnt` and `phaseNorm` have values in [0, ∞]. The integrand of the relative entropy is not negative, and in all statements the second gas is positive at each point.
- `IsSolution ε p 0 (Icc 0 T) f f₀` says that f is nonnegative and measurable, bounded in the norm with the power p, and along almost every free path its initial value plus the integral of Q(f, f)/ε, which is integrable there.
- A smooth flow is twice continuously differentiable here. The paper asks for derivatives of every order.
- The function F_k of the paper is `X.approx k k ε (δ * ε ^ (-b))`: fields up to the order k and functions ψ_j up to the order k, with the cut-off at the velocity δ ε^(−b). `Series.approx` is in the units of the mean free path, and `fieldEps` goes back to the original ones.
- The cut-off function is one fixed smooth function, with the value one on [0, 1] and zero on [2, ∞). The paper allows every such function.
- **`IsExpansion T U X k`** says what the series X has to satisfy: U₀ is the flow in its mass coordinate, the equation of the mass holds at each order up to k, the terms with j ≥ 1 vanish for large |y|, the functions ψ_j and their first derivatives grow at most like a power of |c|, with common constants near each point of the closed strip, equation (2.1) holds at the orders 1 to k + 1, and at these orders F has exactly the fields of the series. The order j of a function of ε is its Taylor coefficient at ε = 0, `coef j`. The fields are twice and the functions ψ_j once continuously differentiable. The field U_(k+1) does not occur in these conditions. That such an expansion exists is proved only for k = 0.
- In `theorem_1_1_upper` the number m is a lower bound for the specific volume and the temperature of the truncated series for ε ≤ ε₁. This is the compact set of states in the paper, since the fields are bounded anyway.
- In `proposition_2_1` and `theorem_1_1_upper` the function Y is the mass coordinate of the reference. The theorems say that it exists, and they hold for each such function.
- `theorem_1_1_upper` speaks about a given solution. That there is one for all data with finite entropy relative to the flow, unique up to sets of measure zero, is a part of `theorem_1_1_upper_zero`.
- The theorems assume that the entropy at the time zero is finite. For infinite entropy the printed inequality says nothing.

## How the proof goes

1. **The gas near an approximate solution** (Section 3). [ProdCorr](HilbertExpansion/Steps/ProdCorr.lean) compares the modified entropy production 𝔇_ψ with 𝔇. [Tail](HilbertExpansion/Steps/Tail.lean) proves Lemma 3.1, [LocalExists](HilbertExpansion/Steps/LocalExists.lean) and [Local](HilbertExpansion/Steps/Local.lean) Lemma 3.2 on the local family M_b e^ψ, with the dual function in [LocalDual](HilbertExpansion/Steps/LocalDual.lean) and the split of the collisions in [LocalSplit](HilbertExpansion/Steps/LocalSplit.lean). [LogMean](HilbertExpansion/Steps/LogMean.lean) treats the logarithmic mean, and [Cancel](HilbertExpansion/Steps/Cancel.lean) proves Lemma 3.3: the linear terms cancel.
2. **The balance of the entropy** (Section 4). [Identity](HilbertExpansion/Steps/Identity.lean) proves Lemma 4.1 for a gas that is only a measurable solution, and [PointForms](HilbertExpansion/Steps/PointForms.lean) the two forms of the integrand. Proposition 4.2 is in [GronwallAuxB](HilbertExpansion/Steps/GronwallAuxB.lean), from its cases in [PointGood](HilbertExpansion/Steps/PointGood.lean), [PointFar](HilbertExpansion/Steps/PointFar.lean) and [PointOut](HilbertExpansion/Steps/PointOut.lean).
3. **Dense gas and the displacement** (Section 5). [Dense](HilbertExpansion/Steps/Dense.lean) proves Lemma 5.1, [Displace](HilbertExpansion/Steps/Displace.lean) Lemma 5.2, [FirstPass](HilbertExpansion/Steps/FirstPass.lean) the first bound (5.1), [Gronwall](HilbertExpansion/Steps/Gronwall.lean) the bound (5.3), and [General](HilbertExpansion/Steps/General.lean) Proposition 2.1.
4. **From a truncated series to an approximate solution** (Section 2.2). [Raw](HilbertExpansion/Raw.lean) defines the condition `IsRaw`: (A1) and (A2) hold, and (A3) and (A4) up to a small error. [NormCoeff](HilbertExpansion/Steps/NormCoeff.lean), [NormPoint](HilbertExpansion/Steps/NormPoint.lean), [NormRes](HilbertExpansion/Steps/NormRes.lean) and [NormApprox](HilbertExpansion/Steps/NormApprox.lean) correct its density and mean velocity. [UpperSmall](HilbertExpansion/Steps/UpperSmall.lean) gives the upper bound for the truncated series itself, for small ε.
5. **The case k = 0.** [FirstFields](HilbertExpansion/Steps/FirstFields.lean), [FirstExp](HilbertExpansion/Steps/FirstExp.lean), [FirstMom](HilbertExpansion/Steps/FirstMom.lean) and [FirstRes](HilbertExpansion/Steps/FirstRes.lean) construct ψ₁ for every smooth flow and estimate the error. [OrderZero](HilbertExpansion/Steps/OrderZero.lean) proves the theorem, and [ExpansionZero](HilbertExpansion/Steps/ExpansionZero.lean) shows that this is an expansion in the sense of `IsExpansion`.
6. **The lower bound for k = 0** (Section 6.2, and Section 13.5 of [L]). [LowerZero](HilbertExpansion/Steps/LowerZero.lean) tests the equation with a product of a function of (t, x) and a function of v. If the flow is not constant, it does not solve the equation without collisions ([LowerFree](HilbertExpansion/Steps/LowerFree.lean), [LowerLeft](HilbertExpansion/Steps/LowerLeft.lean)). So the collisions of a gas near the flow cannot be too small, and they are bounded by its distance from the flow ([LowerQdiff](HilbertExpansion/Steps/LowerQdiff.lean), [LowerQbulk](HilbertExpansion/Steps/LowerQbulk.lean)).
7. **Every k.** [Jets](HilbertExpansion/Steps/Jets.lean) proves Taylor's formula in ε with a remainder. [SeriesPre](HilbertExpansion/Steps/SeriesPre.lean) gives (A1) and (A2) for the truncated series, [SeriesMom](HilbertExpansion/Steps/SeriesMom.lean) the error in (A3), and [SeriesRes](HilbertExpansion/Steps/SeriesRes.lean) the error in (A4), from the two sides of (2.1) in [TransJet](HilbertExpansion/Steps/TransJet.lean) and [CollJet](HilbertExpansion/Steps/CollJet.lean). [UpperEvery](HilbertExpansion/Steps/UpperEvery.lean) proves the theorem.

## Where the formal proof differs from the printed one

Some supporting lemmas have another form than in print, and it is enough for the proofs:

- **(3.5).** The comparison of 𝔇_ψ and 𝔇 has one more term C ε² R^(2q) 𝔇 on the right side, and so it holds for all ε in (0, 1].
- **Lemma 3.2.** The bounds (3.6) are stated for the power l = q + 4, which is the largest one that the proof uses. That M_b is the only such Maxwellian near the reference is not stated, because the proof does not need it.
- **Proposition 4.2.** The term with the error r stands on the whole set S, in print only where 𝖾 < κ₀.
- **Lemma 5.2.** The entropy is bounded by its supremum over the time interval, and the set S lies in an interval around zero.
- **(5.1)** has the rate ε in place of ε². So the library does not use Theorem 1.7 of [L]. Its upper bound is the case k = 0 of Theorem 1.1 and is proved here.
- **The normalization.** In print α + β c₁ is added to the exponent, and the implicit function theorem gives α and β. Here (a + b·c) η(c) is added to F itself, with a fixed smooth function η that vanishes for |c| ≥ 1. So the equations for a and b are linear.
- **Taylor's formula in ε.** The left side of (2.1) and the integrand on its right side are extended to complex ε near zero, and Cauchy's estimate bounds the remainder. No formula for higher derivatives is needed.
- **The orders of the expansion.** The paper goes up to n = k + 1 with U_(k+1)(0) = 0. Here the field U_(k+1) is not used.
- **The constants in (A1) to (A4).** Proposition 2.1 allows all natural numbers q and K₀, and the fields need only two derivatives. The number C₀ is the same for the flow and for the fields of the approximate solution.

## Results of the literature that are proved here

The structure `CitedInputs` in [Interface](GasFollowsEuler/Interface.lean) states them, many lemmas take it as an argument, and [Cited](GasFollowsEuler/Steps/Cited.lean) proves it. So no compared theorem depends on it as a hypothesis. It contains Carleman's representation of the gain term in the form of [Zhu](https://arxiv.org/abs/2612.02164), Zhu's bound for the gain term in the weighted norm, the regularity of the gain term from Bouchut and Desvillettes, the theorem on measurable collision invariants, and velocity averaging for free transport. The last one is a part of the structure. The proofs of the five compared theorems do not use it.

The folder `GasFollowsEuler` contains the parts of the library of [L] that are needed here, and `BoltzmannRelaxation` the ones of the other earlier paper: the collision operator, the mass coordinate, existence and uniqueness of solutions, the bulk of a gas and its entropy production. They are reduced to the declarations that the results above need, and a few beside them. Theorem numbers in the comments of these two folders are the ones of those papers.

## Reading the checks

The comments above the compared theorems state the hypotheses in words, and the exact form is the Lean statement below them. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

The statement file [RegistryChallenge](RegistryChallenge.lean) and the files of definitions in the folder of the same name import only Mathlib and each other. They repeat the definitions that the five statements need, in the order in which the library has them. The file [Imports](RegistryChallenge/Imports.lean) lists the parts of Mathlib that the definitions of the library import. Comparator checks that the five proved declarations match it. Lean checks the proofs and reports the axioms behind them, which are Lean's three standard axioms. Whether the Lean statements say the same as the paper is a question that a reader has to answer from the definitions.

The library uses Lean 4.37.1 and Mathlib v4.37.1. The command in the [README](README.md) includes the comparison. In addition, nanoda checked the exported proofs of the five results.

Copyright (C) Dave Goel 2026–now. All rights reserved.
