# Authorship and provenance

**Paper and formalization author** — Vjekoslav Kovač.

The source is the 14 December 2026 manuscript *Commutators close to the
identity*. The [statement comparison](../blueprints/statement.md) records
the input digest and relevant line numbers. The repository contains a
mathematical account of the argument and its formal version. The full
manuscript is not distributed here.

## Reused Lean proofs

[Jacob (@Jac0xb), c85a-norm-bound-lean](https://github.com/Jac0xb/c85a-norm-bound-lean/tree/7c12274da164abad86083eacdfd0a8f87063189d)
is the source of the adapted Hilbert-space lemmas. The pinned project
uses Lean 4.35.0 and the Apache License 2.0. See [NOTICE](../NOTICE)
and [LICENSE](../LICENSE).

| Original at commit `7c12274da164abad86083eacdfd0a8f87063189d` | Adaptation in [Cuntz.lean](../Commutators/Cuntz.lean) |
| --- | --- |
| [C85a/Basic.lean](https://github.com/Jac0xb/c85a-norm-bound-lean/blob/7c12274da164abad86083eacdfd0a8f87063189d/C85a/Basic.lean) | The two-isometry relations in `IsCuntzPair` |
| [C85a/MatrixCollapse.lean](https://github.com/Jac0xb/c85a-norm-bound-lean/blob/7c12274da164abad86083eacdfd0a8f87063189d/C85a/MatrixCollapse.lean) | The finite-family relations in `IsCuntzFamily` |
| [C85a/HilbertCuntz.lean](https://github.com/Jac0xb/c85a-norm-bound-lean/blob/7c12274da164abad86083eacdfd0a8f87063189d/C85a/HilbertCuntz.lean) | Infinite basis index, finite splitting, isometric embeddings, adjoint calculations and completeness of the family |

The namespace and imports have changed. The embedding construction is
generalized to arbitrary index types, which also lets the countable
amplification reuse it. The two-isometry corollary is derived from the
finite-family theorem. The comparison with a translate and the terminal
bound are proved in this project. They do not use Jacob's earlier bound
as a hypothesis or a black box. The earlier repository also served as
a reference for the Lake configuration and Comparator layout.

The mathematical background includes G.-C. Rota,
[On models for linear operators](https://doi.org/10.1002/cpa.3160130309)
and T. Tao,
[Commutators close to the identity](https://doi.org/10.7900/jot.2018may28.2206).
The finite nilpotent similarity argument is proved in
[Rota.lean](../Commutators/Rota.lean). Mathlib supplies the Hilbert basis
and Hilbert sum infrastructure, continuous functional calculus, contraction
mapping theorem, real logarithm and arithmetic tactics. See
[lake-manifest.json](../lake-manifest.json) for the frozen dependency graph.

## Method and review

OpenAI Codex (GPT-6) agents drafted the Lean statements, wrote and tested
the proofs and prepared the documentation. In particular, the reference
statement was AI-drafted and independently AI-reviewed. The human author
credit in [formalization.yaml](../formalization.yaml) follows the author's
designation. It is separate from the record of automated work.

The organization draws on the proof-guide and automation folders of
[lean-dfr](https://github.com/roos-j/lean-dfr/tree/ae7ca1ad73ec28df0d92641b573f792bd4d6c7de)
and its [Palomar entry, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-21-000004&version=1).
No Lean proof from that project is imported. This project has a separate
specification and proof, with one Comparator configuration for the two
declarations.

The reviews were cross-checks by separate AI agents in the same project.
They provide a mathematical reading of the source and the implementation.
The reviewers could see project context, contributed to other modules and
used the same model family. No independent human assessment is claimed.

| Report | What the reviewer checked |
| --- | --- |
| [Statement](../reviews/statement.md) | Input digest, quantifiers, types, domains and definitions |
| [Operators](../reviews/operators.md) | Hilbert space identifications, nilpotent scaling and shifts |
| [Companion and path](../reviews/companion.md) | Two pairings, stabilization, bounds and interpolation |
| [Translation and scale](../reviews/translation.md) | Fixed point, block exchange, constants and endpoint |
| [Assembly](../reviews/assembly.md) | Equivariance, construction of all data, final constants and conclusions |

For machine checks, see [verification](../verification/README.md).
The source-to-statement comparison and explanatory algebra in the
blueprint are mathematical reviews. The machine checks apply to the
Lean declarations.
