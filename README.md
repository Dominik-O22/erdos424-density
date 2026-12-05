# Hofstadter's set has natural density 2/3 (Erdős 424) in Lean 4

Let A be the smallest set of natural numbers that contains 2 and 3 and contains `a * b - 1` for all distinct `a`, `b` in A
([Erdős problem 424](https://www.erdosproblems.com/424), [OEIS A005244](https://oeis.org/A005244)). No element of A is 1 mod 3.
Korsky ([arXiv:2608.07910](https://arxiv.org/abs/2608.07910)) proved that A has positive lower density. Here the density is shown to exist and to equal 2/3.
The statement is in [Challenge.lean](Challenge.lean):

```lean
theorem Hofstadter.density_eq_two_thirds :
    Filter.Tendsto (fun n : ℕ => (Set.ncard {m : ℕ | m < n ∧ Generated m} : ℝ) / n) Filter.atTop (nhds (2 / 3))
```

The density statement `erdos_424.variants.exact_density` of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) is proved on that project's own
definitions on the branch `formal-conjectures`.

## Build and check

Lean 4.35.0, Mathlib v4.35.0, no other dependency.

```
lake exe cache get
lake build
lake comparator --config comparator.json
```

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound` only, and neither `sorry` nor `native_decide`. The version on the branch `formal-conjectures` (Lean 4.33.1) was also
accepted by the kernels nanoda, [gruszka](https://github.com/jasisz/gruszka) and [nano-lean](https://github.com/sdiehl/nano-lean).

## Provenance

AI agents (Claude) found the argument and wrote the Lean code under human direction. No human mathematician has reviewed the argument. No earlier proof that the density exists was found
by keyword searches, which were not exhaustive. Positive lower density and the idea of the interval coding are due to Samuel Korsky, who confirmed this credit by email and
knew of no other work on the density. That the density is at most 2/3 (no element is 1 mod 3) was pointed out by Stefan Steinerberger, as recorded on
the Erdős problems page. The problem is also Problem 63 of [Ben Green's open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf). An earlier version of this repository used the
Lean formalization of Korsky's theorem by Boris Alexeev and Codex as an input; the present version does not.

## Idea of the proof

Call n missing if n is not 1 mod 3 and n is not in A.

1. A finite interval coding (an idea of Korsky) gives a positive proportion of all affine maps of one slope that preserve A (`E424/Input`, [docs/input.md](docs/input.md)).
2. With an additive large sieve, A contains a positive proportion of the integers without small prime factors, at every scale (`E424/RoughElements`).
3. If `s ∈ A` and `y ∈ A` then `sy − 1 ∈ A`. A variance argument over such s shows that "n − 1 is missing" agrees with "n/s is missing" for almost all n and s (`E424/DivisorMoments`, `E424/Rigidity`).
4. With 2, 3 and 9 in A, "missing" is almost invariant under n ↦ n + 1 and n ↦ sn, then locally constant on intervals of length any power of log n (`E424/PropD`).
5. Dirichlet polynomials and a packing argument show that it is constant on long multiplicative ranges. Positive density of A forces the constant to be "not missing" (`E424/MacroRigidity`, `E424/DirichletError`, `E424/HighBand`, `E424/LowBand`).
6. A last variance argument passes to natural density (`E424/NaturalDensity`, `E424/Main`).

`L33.lean` is Lemma 33 of the outline, `*Aux*.lean` are helpers of that lemma. Files such as `HighBand.lean` only import a folder.

Paper: [paper/short-proof.pdf](paper/short-proof.pdf), 28 pages, written to be read without the Lean. It proves every new estimate in the text, including the
Brun-Hooley coefficient bound (Appendix B), and cites standard tools (among them the large sieve, the mean value theorem for Dirichlet polynomials and Gallagher's lemma). Written by an AI agent from
the account below; no human mathematician has checked it. The 5 December version answers a read of the 2 December version by the AI referee of
erdosproblemaday.com.

Full account: [docs/proof.md](docs/proof.md) (three parts), a written proof with every lemma tagged by its Lean name, refereed against the Lean by an AI agent (no human has read it).
The earlier outline the Lean was written from is [docs/proof-outline.md](docs/proof-outline.md).

Licence: Apache-2.0.
