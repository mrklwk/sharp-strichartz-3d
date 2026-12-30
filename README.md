# The sharp Schrödinger Strichartz inequality in three dimensions

Mark Lewko

We establish the sharp Strichartz inequality for the free Schrödinger evolution on $\mathbb{R}^{3}$. The optimal constant from $L^{2}(\mathbb{R}^{3})$ to $L^{10/3}(\mathbb{R}\times\mathbb{R}^{3})$ is

$$
\left[\frac{1}{2}\left(\frac{3}{5}\right)^{3/2}\right]^{3/10},
$$

and a Gaussian attains equality. The proof combines analytic reductions with finite certificates checked by exact arithmetic in Lean.

## Statement and normalization

Let $f$ be a complex-valued function in $L^2(\mathbb R^3)$. Write $U(t)f$
for the inverse Fourier transform of
$e^{-4\pi^2 i t |\xi|^2}\widehat f(\xi)$, with the Fourier transform
defined on $L^2$ by continuity. We use Lebesgue measure in space and time.

The theorem `PalomarStrichartz.sharp_three_dimensional` has three parts.
For each $f$ there is a measurable function $u$ of space and time such that,
for almost every $t$, $u(t,\cdot)$ represents $U(t)f$. Every such function
satisfies

$$
\|u\|_{L^{10/3}(\mathbb R\times\mathbb R^3)}
\leq \left[\frac12\left(\frac35\right)^{3/2}\right]^{3/10}
\|f\|_{L^2(\mathbb R^3)}.
$$

Finally the function $g(x)=\pi^{-3/4}e^{-|x|^2/2}$ has norm one and
attains equality. The estimate includes $f=0$. The theorem concerns
dimension three and leaves the classification of all maximizers open
within this development.

[Challenge.lean](Challenge.lean) gives the definitions and statement using
Mathlib. Its single `sorry` marks the proof to be supplied.
[Solution.lean](Solution.lean) gives the same definitions and statement
and supplies the proof. It imports the proof development independently
of the challenge.

## Guide to the proof

The reduction in [SharpXI](Strichartz/SharpXI.lean) uses two facts about
a maximizing sequence. The first is a local estimate. For a normalized
input sufficiently close to the supremum, a squared inner product greater
than $191/1000$ with a normalized Gaussian implies the desired upper bound.
This is `JointTests.close`, with the polynomial inequalities supplied by
[polynomial_tests](Strichartz/SphNear.lean). The second fact is that
maximizers of the regularized problems have this overlap for arbitrarily
large indices. Their values approach the supremum, so the local estimate
gives the global bound.

[SharpFromTwoRows41](Strichartz/SharpFromTwoRows41.lean) proves the
overlap assertion by combining planar stability, estimates for the
variation and multiplier terms, and bounds on time integrals.
[SixExtraction](Strichartz/SixExtraction.lean) gives the alternative
which these bounds exclude. The stability argument reduces the remaining
Hermite tests to rows 0 and 10 in
[TwoRowsStability41](Strichartz/TwoRowsStability41.lean).
[StrichartzSharp57](StrichartzSharp57.lean) supplies both the low-degree
and matrix bounds for these rows. The radial estimates use rational
enclosures. [RadialTimeComplete30](Strichartz/RadialTimeComplete30.lean)
checks both the individual bounds and the coverage of the parameter
region by the certified sets. The numerical data enter the proof through
Lean definitions and lemmas checked by the kernel.

The calculation in [GaussianNorm](Strichartz/GaussianNorm.lean) gives
the reverse inequality for the optimal constant. The final passage to
any measurable representative uses almost-everywhere equality.

## Checking the proof

The project pins Lean 4.37.1 and Mathlib commit
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
With this toolchain installed, run the following in the project root.

```sh
lake exe cache get Challenge Solution
lake build +Challenge:olean +Solution:olean +AuditSharp57:olean +AuditInterface:olean
```

The source build and both audits passed locally. Each of the sharp
estimate, the constant, the equality case and the combined statement
uses only `propext`, `Classical.choice` and `Quot.sound`. The local build
was incremental. [comparator.json](comparator.json) selects the combined
statement for separate verification. No compiled proof objects are
distributed with the source.

## Acknowledgments and AI usage

The results of this work were obtained in the course of extensive
discussions with OpenAI's ChatGPT. Under Mark Lewko's direction,
ChatGPT and Codex contributed to the mathematical arguments, generated
certificate data, wrote and revised Lean proofs, and checked the
statement and axiom dependencies. This repository includes the
substantive development and ports an earlier private version of the same
project from Lean 4.29.0. There has been no independent human review of
the full proof. Priority has not been established.

## Background

The references below give context for sharp Strichartz inequalities,
Gaussian extremizers, and the use of orthogonal polynomials. The proof
of the three-dimensional estimate is developed here.

- Damiano Foschi, *Maximizers for the Strichartz inequality*, [arXiv:math/0404011v3](https://arxiv.org/abs/math/0404011v3).
- Felipe Gonçalves, *Orthogonal Polynomials and Sharp Estimates for the Schrödinger Equation*, [arXiv:1702.08510v2](https://arxiv.org/abs/1702.08510v2).
- Felipe Gonçalves, *A Sharpened Strichartz Inequality For Radial Functions*, [arXiv:1709.08100v2](https://arxiv.org/abs/1709.08100v2).
- Felipe Gonçalves and Don Zagier, *Strichartz Estimates with Broken Symmetries*, [arXiv:2011.02187v2](https://arxiv.org/abs/2011.02187v2).

## License

This project is released under the [Apache License, Version 2.0](LICENSE).
