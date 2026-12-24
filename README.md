# Minesweeper consistency is NP-complete

[Evolver](https://math.zero2x.org.cn/math-evolver/) used [DeepSeek-V4.1-Flash-1214](https://api-docs.deepseek.com/news/news261214/) to produce this Lean 4 proof in a fully automated run. This repository contains the solver's unmodified submission from iteration 12.

Given a rectangular board with some clues revealed, can mines be placed in the covered cells so that every clue counts exactly the mines in its eight neighboring positions?

The theorem [`minesweeper_np_complete`](Proof.lean) proves that this decision problem is NP-complete. The proof combines a [polynomial-time verifier](Proof/MinesweeperVerifierPackage.lean) with a [polynomial-time reduction from unary CNF-SAT](Proof/MinesweeperHardnessAssembly.lean). The reduction constructs a board that admits a consistent mine placement exactly when the formula is satisfiable.

## Check the proof

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
printf 'import Proof\n#print axioms minesweeper_np_complete\n' | lake env lean --stdin
```

The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`.

[`Statement.lean`](Statement.lean) contains the original theorem specification with a `sorry` placeholder for the evaluator. [`Proof.lean`](Proof.lean) imports the shared definitions from [`Statement/Minesweeper.lean`](Statement/Minesweeper.lean) and [`Statement/Complexity.lean`](Statement/Complexity.lean) and proves the theorem independently of that placeholder.

## Code credits

The agent cloned [solresol/lean-np-hardness at `95c31b9`](https://github.com/solresol/lean-np-hardness/tree/95c31b9e7d33fa4ccda20513677cbc2596a29f34) and adapted its complexity theory definitions, Turing machine constructions, verifier and reduction machinery, and Cook–Levin proof. The adapted code is in [`Proof/LeanNPHardness/`](Proof/LeanNPHardness/) and [`Statement/Complexity.lean`](Statement/Complexity.lean). The cited revision does not specify a license.

The project uses [Lean 4.37.1](https://github.com/leanprover/lean4/tree/v4.37.1) and imports [Mathlib 4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), including its computability library. [`lake-manifest.json`](lake-manifest.json) pins the dependency revisions.

## License

Original contributions to this project are licensed under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE) to the extent the licensor holds the relevant rights. Section 2 excludes Anthropic and the other parties it defines.

This license excludes third-party material, including the adapted files in [`Proof/LeanNPHardness/`](Proof/LeanNPHardness/) and [`Statement/Complexity.lean`](Statement/Complexity.lean). See [Code credits](#code-credits) for their source. External dependencies retain their own licenses.
