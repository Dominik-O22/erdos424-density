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
- Checked with Lean's own kernel (4.33.1) and with two independent kernels, [gruszka](https://github.com/jasisz/gruszka) 0.2.6 and [nano-lean](https://github.com/sdiehl/nano-lean) 0.4.4,
  on a lean4export of both theorems and everything they use (58,865 declarations; axioms in the export: `propext`, `Classical.choice`, `Quot.sound`). Both accept it, and both reject three deliberately corrupted copies.
- The argument and the Lean code were produced by AI agents (Claude). No human mathematician has reviewed the argument. I know of no earlier proof that the density exists, but the search was not exhaustive.

## Build

1. Check out Formal Conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1) and set it up as its README says.
2. Run `./fetch_korsky.sh` here, then copy `E424/` into that checkout.
3. Append to its `lakefile.toml`:
   ```toml
   [[lean_lib]]
   name = "E424"
   globs = ["E424.+"]
   ```
4. `lake build E424` (about 8 minutes on 16 threads, 24 CPU minutes).

`fetch_korsky.sh` downloads the formalisation of Korsky's theorem by Boris Alexeev and Codex from
[plby/lean-proofs](https://github.com/plby/lean-proofs) at a pinned commit. That repository states no licence for the file, so it is not copied here.

## Idea of the proof

1. Korsky's affine maps and an additive large sieve show that A contains a positive proportion of the integers without small prime factors, at every scale (`E424/S3`).
2. If `s ∈ A` and `y ∈ A` then `sy − 1 ∈ A`. A variance argument over such s shows that "n − 1 is missing" agrees with "n/s is missing" for almost all n and s (`E424/S4`, `E424/S5`).
3. With 2, 3 and 9 in A, this makes "missing" almost invariant under n ↦ n + 1 and n ↦ sn, then locally constant on intervals of length any power of log n (`E424/PropD`).
4. Dirichlet polynomials and a packing argument show that it is constant on long multiplicative ranges. Positive density of A forces the constant to be "not missing" (`E424/S6` to `E424/PropL`).
5. A last variance argument passes to natural density (`E424/S10`, `E424/Main`).

Folders `S2` to `S10` are the sections of the outline, `L33.lean` is its Lemma 33, `*Aux*.lean` are helpers of that lemma. Files such as `S8.lean` only import a section's files.

Details: [docs/proof-outline.md](docs/proof-outline.md).

## Licence and credit

Apache-2.0 for the contents of this repository. Problem statement and definitions: Formal Conjectures (Apache-2.0). Positive lower density: Samuel Korsky, formalised by Boris Alexeev and Codex.
