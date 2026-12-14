# Preparing the public revision

This project has one Comparator configuration for two results. Its
[metadata](../formalization.yaml) identifies the author, exact estimates
and source. A registry submission and registration are separate actions.

## GitHub

For a first publication from the supplied bundle into the empty repository,
run these commands in the directory containing the bundle.

```bash
git clone -b main lean-commutators.bundle lean-commutators
cd lean-commutators
git bundle verify ../lean-commutators.bundle
git rev-parse HEAD
git remote set-url origin https://github.com/VjekoKovac/lean-commutators.git
git push -u origin main
```

This pushes the existing commit. No additional commit or force push is
needed. The [Lean build](https://github.com/VjekoKovac/lean-commutators/actions/workflows/lean.yml)
workflow responds to the push when Actions is enabled. Its artifact name
contains the commit hash. The build, axiom report and sandboxed Comparator
each have a separate step.

For an optional advisory check, open
[Palomar mechanical preflight](https://github.com/VjekoKovac/lean-commutators/actions/workflows/palomar.yml),
select **Run workflow**, choose the revision and enter the relationship
that applies to you. The workflow calls the public verifier pinned in
[palomar.yml](../.github/workflows/palomar.yml). It has no registration
step. Check that the run used the intended commit.

## Submission fields

Use [Palomar's submission page](https://submit.palomar-registry.org/)
with the details below. The full commit hash comes from `git rev-parse HEAD`
in the checkout of the revision to submit. Compare it with the GitHub
revision before submitting.

| Field | Value |
| --- | --- |
| Repository | `VjekoKovac/lean-commutators` |
| Commit | Full 40-character hash of the public, checked revision |
| Project path | Repository root |
| Comparator configuration | `comparator.json` |
| Metadata | `formalization.yaml` |
| Specification | `Challenge.lean` |
| Proof module | `Solution.lean` |
| Selected declarations | `Commutators.witness_bound` and `Commutators.upper_bound` |
| Formalization author and maintainer | Vjekoslav Kovač |

The person submitting supplies their relationship to the project.
The registry performs its own verification and review. A successful
GitHub run alone does not register a result. The application details
above follow the [PalomarSubmission documentation](https://github.com/PalomarRegistry/PalomarSubmission/tree/e54accd4d2753bddebc7a485cad6f6ca73ec6df5).
