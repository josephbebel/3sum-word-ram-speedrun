# 3SUM on the Big O Speedrun word RAM

The Lean entry point is [Submission.lean](Submission.lean). The target is `Race.bound` for [ThreeSum](Submission/EndStatement.lean) at the reduced exponent **9079/5000 = 1.8158**. This repository is an AI-generated proof candidate. Only an independent run by Big O Speedrun can establish its leaderboard status.

## Rebuild

Use Lean **4.33.1**, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and the included package manifest. The [verifier revision](https://github.com/bigospeedrun/verifier/tree/b0a16d49fa427cfc7384c96453fbe21d672ad418) specifies [the profile](https://github.com/bigospeedrun/verifier/blob/b0a16d49fa427cfc7384c96453fbe21d672ad418/profiles/direct.json) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The source statement SHA-256 is `4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987`.

```sh
lake exe cache get
LEAN_NUM_THREADS=3 lake build Submission
printf 'import Submission\n#print axioms Race.bound\n' | lake env lean --stdin
```

The manifest and lakefile are the verifier's own pair. Keep the locked revisions even if Lake warns about the Mathlib URL and revision spelling. The verifier generates its challenge separately. Neither the challenge nor the audit module is imported by the solution.

## Proof outline

* [Rate](Submission/Port/Rate.lean) uses the **B2 single-list algorithm** with zero weights. Its first output word per row is an ordered count of pairs at distinct original indices, with the target index excluded. [RateCore](Submission/Port/RateCore.lean) proves both directions of the decision equivalence. It uses key degree κ+1 to cover κ=0 and handles the empty input by the absence of positions.
* [Layout](Submission/Port/Layout.lean) and [Access](Submission/Port/Access.lean) map the two equal length fields to input cell 0. All later reads use the predecessor address. The original values are followed by zeros as specified by the official initial memory. Work cell i is stored at −100−i. Fixed negative cells hold constants and scratch words. [Step](Submission/Port/Step.lean) charges for literal synthesis from one.
* [ALU](Submission/Port/ALU.lean) implements all seven source operations. [DivPos](Submission/Port/DivPos.lean) doubles the divisor and a unit in tandem, then subtracts the largest fitting multiple. Each outer iteration more than halves the remaining positive dividend. [Div](Submission/Port/Div.lean) corrects the signs for Euclidean division and implements the two zero-divisor conventions. The bound depends on the source magnitude limit B, independently of W.
* [Sim](Submission/Port/Sim.lean) translates the original finite execution derivation. [Lower](Submission/Port/Lower.lean) proves the structured code against the official instruction list and fuel semantics. Arithmetic commutes with reduction modulo 2^W. Every branch or indirect address is proved exact when read as signed. [Scan](Submission/Port/Scan.lean) inspects every fourth work word and sets the verdict. [Bridge](Submission/Port/Bridge.lean) includes startup, scanning, the final branch and the halt.
* For B=(n+2)^d the width coefficient is 2d+10. One fixed program works at **all** greater widths. The compiler pays a fixed multiple of (t+n+1) times the square of the binary length of n+2 with padding. Before rounding, B2 uses 1815798 powers of the [rounded scale](Submission/BOne/UniformCeiling.lean). A second application of [the logarithmic allowance](Submission/BOne/SoloScale.lean) uses one more power. The integer comparison is 1815799 × 5000 ≤ 1000000 × 9079. Unpadding only needs n ≥ 2 as in the official BigO definition. Correctness holds at every n.

This is an existence proof with potentially very large fixed constants. No practical executable solver or empirical runtime claim is included.

## Provenance and license

The 715 BOne and 580 Word3 modules are adapted from the AI-generated proof sources of [Deterministic All-Target Integer 3SUM on the Word RAM via Rectangular Tensor Rank, v2](https://github.com/LamKappa/research-results/releases/tag/3sum%2Fword-ram%2Fv2), maintained by Chang Xu (LamKappa). Changes include relocating imports and adapting proofs and APIs from Lean 4.35.0 to 4.33.1. The original distribution described in the historical notices kept a separate OpenAI Math dependency. This tree includes 291 adapted modules from [OpenAI Math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), with the radial formula dependencies excerpted in [GaussianPolar](Submission/OAI/Probability/Perceptron/Sphere/GaussianPolar.lean). The new Port modules provide the compiler, its proof and the cost and decision transfer. No code from competing submissions is required.

[EndStatement](Submission/EndStatement.lean) is the unchanged Anthropic statement carried by the pinned verifier, from upstream `e1a4e6508154ea59f030480661590a9fe3018011`. Preserve the [Apache license](licenses/Apache-2.0.txt), [v2](licenses/NOTICE.txt) and [v1 notices](licenses/NOTICE-W1.txt), [OpenAI Math license](licenses/OpenAI-Math-Apache-2.0.txt), [Anthropic notice](licenses/Anthropic-NOTICE.txt) and [license](licenses/Anthropic-LICENSE.txt). No endorsement or human proof review is claimed.
