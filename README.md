# Integer 3SUM with eleven-position masks

[`Race.bound`](Submission.lean) proves a deterministic $O(n^e)$ time bound in the [Big O Speedrun word-RAM model](Submission/EndStatement.lean).

$$
e=\frac{199713609615199637}{109999999999999999}
  \approx 1.815578269229087626.
$$

The input is a list of integers. The question is whether three **distinct positions** sum to zero. For each fixed natural number $\kappa$, one program handles every list with $|x_i|\le n^\kappa$ at every word width above the threshold specified in the statement. The proof concerns asymptotic time. The fixed constants can be very large.

This is a derivative of [LamKappa’s submission #456](https://github.com/bigospeedrun/verifier/issues/456), maintained by **Chang Xu**. It uses that submission’s all-target construction, rectangular tensor rank proof, decision reduction and machine simulation. [`Race.improves`](Submission.lean) checks the strict comparison with $9079/5000$ by rational arithmetic. The decrease is approximately **0.0002217307709123744**.

## What changes

* Each mask uses a set of eleven possible positions. Seven affine orbits yield 44 representatives under translation and 484 distinct masks. A fixed histogram and two sets of weights give four bounds on conditional expectations.
* The new split balances the costs of probes, expansion and the rectangular product. All three have the same integer time charge. The final comparison keeps the fine grid through the list reduction and the machine simulation.
* Lean verifies the mask table, the four products, the strict rank inequality and the time bounds. Numerical optimization only proposed constants. The [method note](METHOD.md) explains the calculation and links to the proof. [The exact parameters](verification/rate.json) include the rational moments and integer costs.

## Building and checking

Use Lean **4.33.1** and the included package manifest. The [official profile](https://github.com/bigospeedrun/verifier/blob/b0a16d49fa427cfc7384c96453fbe21d672ad418/profiles/direct.json) specifies the challenge and toolchain. The locked Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. Keep these revisions if Lake warns about the spelling of a dependency URL or revision.

```sh
lake exe cache get
LEAN_NUM_THREADS=3 lake build Submission
lake env lean Submission.lean
lake env leanchecker --fresh Submission
```

Both theorems use only `propext`, `Classical.choice` and `Quot.sound`. The [local verification record](verification/receipt.json) covers the build, fresh replay and comparison against an independently instantiated target. A negative control lowers the numerator by one and must fail to match. The [Nanoda record](verification/nanoda.json) gives the independent checker version, export digest and settings. The local tools use the pinned source revisions. The public verifier applies its own [tool patches](https://github.com/bigospeedrun/verifier/blob/b0a16d49fa427cfc7384c96453fbe21d672ad418/profiles/anthropic-tools.json) and determines leaderboard status separately.

To repeat the Nanoda check after building, set `LEAN4EXPORT` and `NANODA` to the absolute paths of the corresponding executables.

```sh
dir=$(mktemp -d .lake/nanoda.XXXXXXXX)
lake env "$LEAN4EXPORT" Submission -- Race.bound Race.improves > "$dir/audit.ndjson"
jq '.config' verification/nanoda.json > "$dir/config.json"
(cd "$dir" && "$NANODA" config.json)
```

## Credits and terms

**Joseph Bebel** is the submitter of this revision. **OpenAI Codex** developed the eleven-position design, searched for and checked the new parameters, adapted the Lean proofs and prepared the documentation for him. This is AI-assisted work. No independent human proof review is claimed.

* The direct parent is [LamKappa’s word-RAM port](https://github.com/LamKappa/3sum-word-ram-speedrun/tree/58aadcbcb28a2ff72d33ae28bf82279ec9942396). The [v2 research release](https://github.com/LamKappa/research-results/releases/tag/3sum%2Fword-ram%2Fv2) and its predecessor are AI-generated works maintained by Chang Xu. The port supplies the compiler and the Lean 4.33.1 adaptation. Of 1,604 local Lean files, 1,550 are unchanged. The changes cover 51 `BOne` modules, two `Port` modules and the entry point.
* **Tao He** developed the [mask and signed subgroup approach](https://github.com/HtBest/3sum-bound/tree/1fb7e2da07506d887db997e453af2853ae2c047e). The v2 construction also draws on **Yilin Liu**’s [displacement and correction method](https://hexagonmath.org/pdf/2612.02029v1) and [sparse modular listing](https://hexagonmath.org/pdf/2612.01673v1).
* The rectangular bound uses the acute isosceles case of [Theorem 1.2 of Alman, Conner, Michałek and Vassilevska Williams](https://hexagonmath.org/pdf/2612.05793v1). Its Lean development uses [Huanyi Zhou’s spectral geometry](https://arxiv.org/abs/2611.38525v3) and [OpenAI Math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean). [`BOne.Verified.rank`](Submission/BOne/Closed.lean) proves the rank input used here.
* **Anthropic** supplied the [unchanged benchmark statement](https://github.com/bigospeedrun/verifier/blob/b0a16d49fa427cfc7384c96453fbe21d672ad418/challenges/3sum-apsp/EndStatement.lean), based on the work of **Josh Alman** and **Virginia Vassilevska Williams**.

See [NOTICE](NOTICE) for the source inventory and changes. The new material is released under the [Apache License, Version 2.0](LICENSE). All [upstream licenses and notices](licenses/) are preserved. The [original research release](https://github.com/LamKappa/research-results/blob/5f05ced9375a76e1c85ab4616e3196493d2f8fc5/results/3sum/word-ram/LICENSE.md) specifies separate terms for its paper and documentation.
