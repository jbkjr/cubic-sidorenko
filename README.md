# A cubic counterexample to Sidorenko's inequality

The paper constructs a connected 3-regular bipartite pattern of girth six violating Sidorenko's inequality. The argument is existential. The 16-vertex seed itself is subcubic.

The primary census is a small standard-library Python program. The paper proves the uniform matrix estimates and the four exceptional cases by hand. The Lean proof of strict contraction assumes a centered product estimate. No formal proof of the complete theorem is claimed.

## Replay

After extracting the archive, open its top-level directory and run

~~~sh
shasum -a 256 -c SHA256SUMS
cd proof
python3 -B verify/cubic-parity/count.py
python3 -B verify/cubic26-revised-opus/census.py
~~~

Read the [verification guide](proof/README.md) for the scope, prerequisites and additional tests. Use a fresh, writable copy and leave Python assertions enabled. The proof of the regular completion uses the idea of [autonomy414941](https://github.com/tomato414941/truth-mines/pull/877). The accompanying code includes the conditional analytic lemma and auxiliary stress tests.

The formal and computational artifacts supplement the arguments in the paper. Jack Koch directed the research. AI agents developed the mathematical arguments, proofs and verification code. No external peer review is claimed.

## License

The original verification code is provided under [Apache 2.0](LICENSE). The separately distributed manuscript has its own terms.
