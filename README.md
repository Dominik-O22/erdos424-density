# Erdős 424: Hofstadter's set has natural density 2/3 (Lean 4)

A is the smallest set containing 2 and 3 and closed under `(a, b) ↦ ab − 1` for distinct `a, b`
([Erdős problem 424](https://www.erdosproblems.com/424), [OEIS A005244](https://oeis.org/A005244)). No element is 1 mod 3, so the density is at most 2/3.
Korsky ([arXiv:2608.07910](https://arxiv.org/abs/2608.07910)) proved that the lower density is positive. This repository proves in Lean that the density exists and equals 2/3:

```lean
theorem E424.hasDensity_two_thirds : A.HasDensity (2 / 3)
theorem E424.exact_density : Erdos424.generatedSet.HasPosDensity
```

The second is `Erdos424.erdos_424.variants.exact_density` of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), listed there as open at the commit used here
(`A` is defined as `Erdos424.generatedSet`).

## Status

- A rebuild of the whole library from source succeeds. No `sorry`, no `native_decide`, no added axioms. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.
- Four kernels accept it: Lean's own (4.33.1), [nanoda](https://github.com/ammkrn/nanoda_lib), [gruszka](https://github.com/jasisz/gruszka) 0.2.6 and [nano-lean](https://github.com/sdiehl/nano-lean) 0.4.4
  (58,073 declarations, axioms in the export: `propext`, `Classical.choice`, `Quot.sound`). On an earlier version, gruszka and nano-lean also rejected three deliberately corrupted copies.
- [Comparator](https://github.com/leanprover/comparator) v4.33.0 accepts two statements (folder `comparator`): the Formal Conjectures statement, and a self-contained Mathlib-only one, `Hofstadter.density_eq_two_thirds`.
  It was run on the author's machine, where the library had already been compiled.
- The argument and the Lean code were produced by AI agents (Claude). No human mathematician has reviewed the argument. I know of no earlier proof that the density exists, but the search was not exhaustive.

## Build

1. Check out Formal Conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1) and set it up as its README says.
2. Copy `E424/` into that checkout and append to its `lakefile.toml`:
   ```toml
   [[lean_lib]]
   name = "E424"
   globs = ["E424.+"]
   ```
3. `lake build E424` (about 7 minutes on 16 threads).

For Comparator, also copy the files of `comparator/` to the root and add libraries `Challenge`, `Solution`, `ChallengeFC`, `SolutionFC`.

## Idea of the proof

1. A finite interval coding (an idea of Korsky) gives a positive proportion of all affine maps of one slope that preserve A (`E424/Input`, [docs/input.md](docs/input.md)).
2. With an additive large sieve, A contains a positive proportion of the integers without small prime factors, at every scale (`E424/RoughElements`).
3. If `s ∈ A` and `y ∈ A` then `sy − 1 ∈ A`. A variance argument over such s shows that "n − 1 is missing" agrees with "n/s is missing" for almost all n and s (`E424/DivisorMoments`, `E424/Rigidity`).
4. With 2, 3 and 9 in A, "missing" is almost invariant under n ↦ n + 1 and n ↦ sn, then locally constant on intervals of length any power of log n (`E424/PropD`).
5. Dirichlet polynomials and a packing argument show that it is constant on long multiplicative ranges. Positive density of A forces the constant to be "not missing" (`E424/MacroRigidity`, `E424/DirichletError`, `E424/HighBand`, `E424/LowBand`).
6. A last variance argument passes to natural density (`E424/NaturalDensity`, `E424/Main`).

`L33.lean` is Lemma 33 of the outline, `*Aux*.lean` are helpers of that lemma. Files such as `HighBand.lean` only import a folder.

Proof: [docs/proof.md](docs/proof.md) (three parts), a written proof with every lemma tagged by its Lean name, refereed against the Lean by an AI agent (no human has read it).
The earlier outline the Lean was written from is [docs/proof-outline.md](docs/proof-outline.md).

## Licence and credit

Apache-2.0. Problem statement and definitions: Formal Conjectures (Apache-2.0). Positive lower density and the idea of the interval coding: Samuel Korsky. An earlier version of this
repository used the Lean formalisation of Korsky's theorem by Boris Alexeev and Codex as an input; the present version does not.
