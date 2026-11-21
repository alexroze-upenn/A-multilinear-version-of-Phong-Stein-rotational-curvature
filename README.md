# A multilinear version of Phong–Stein rotational curvature

[![Lean verification](https://github.com/alexroze-upenn/A-multilinear-version-of-Phong-Stein-rotational-curvature/actions/workflows/verify.yml/badge.svg)](https://github.com/alexroze-upenn/A-multilinear-version-of-Phong-Stein-rotational-curvature/actions/workflows/verify.yml)

Lean 4 / Mathlib formalization of the **polynomial case of the first theorem**
in Alex Rose's *A multilinear version of Phong–Stein rotational curvature*.

The main result is [`MultilinearRotationalCurvature.localTheorem`](MultilinearRotationalCurvature/LocalTheorem.lean).
Its sole external mathematical assumption is **Gressman's sufficiency
criterion**, with its precise hypotheses and conventions stated in
[`External/Gressman.lean`](MultilinearRotationalCurvature/External/Gressman.lean).
The BL inequality, geometric bounds, area formulas, Bézout, and Crofton are
proved. There are no `sorry` terms in the proofs. The smooth, nonpolynomial
results later in the manuscript are outside this formalization.

## Read the result

- [Statement, quantifiers, and manuscript-to-Lean dictionary](STATEMENT.md)
- [Main theorem](MultilinearRotationalCurvature/LocalTheorem.lean) and
  [its definitions](MultilinearRotationalCurvature/LocalDefinitions.lean)
- [Proof overview, formalization conventions, and external assumption](FORMALIZATION.md)
- [Enforced axiom checks](Verification.lean) and
  [detailed axiom audit](MultilinearRotationalCurvature/Audit.lean)

Polynomiality is an explicit hypothesis. The estimate applies to real-valued
Lp inputs and smooth, compactly supported nonnegative cutoffs. A support
radius is chosen before the cutoffs; the finite estimate constant may depend
on them. See the statement guide for the exact scope.

## Verify from a fresh checkout

Install [Lean via elan](https://lean-lang.org/install/), Git, and the usual
C compiler/build tools for your platform. Then run:

```bash
git clone https://github.com/alexroze-upenn/A-multilinear-version-of-Phong-Stein-rotational-curvature.git
cd A-multilinear-version-of-Phong-Stein-rotational-curvature
lake exe cache get
./scripts/verify.sh
```

The toolchain is pinned by `lean-toolchain`; `lake-manifest.json` pins the
exact Mathlib and transitive dependency commits. No dependency update is
needed. The cache command downloads official compiled dependency artifacts;
it does not supply precompiled proofs for this project.

The verification script runs:

```bash
lake build
# Also run each of the seven MultilinearRotationalCurvature/*Audit.lean files, for example:
lake env lean MultilinearRotationalCurvature/Audit.lean
```

The default build includes `Verification.lean`. It **fails** if the main
theorem's axiom list changes, if the selected geometric theorems acquire
an external dependency, or if any imported declaration in the `MultilinearRotationalCurvature`
namespace uses an unapproved axiom. In particular, `sorryAx` is forbidden.
The expected final list is:

```text
propext
Classical.choice
Quot.sound
MultilinearRotationalCurvature.External.gressman_sufficiency
```

The first three are Lean's standard logical axioms. The fourth is the
explicitly adopted theorem from Gressman's paper. Lean checks the implication
from that precise assumption; the source citation and its specialization
remain available for mathematical review.

[GitHub Actions](https://github.com/alexroze-upenn/A-multilinear-version-of-Phong-Stein-rotational-curvature/actions/workflows/verify.yml)
runs the build and all audits on pushes and pull requests. To cite a verified
version, use a commit whose verification run passed, and include its commit
hash. For a fresh local rebuild, `lake clean multilinear_rotational_curvature` followed by
`./scripts/verify.sh` rebuilds the project from source while retaining the
cached dependencies.

## Proof notes

[BL inequality](BL_PROOF.md) ·
[Euclidean area formula](AREA_FORMULA_PROOF.md) ·
[Interlacing](INTERLACING_PROOF.md) ·
[Manifold area](MANIFOLD_AREA_PROOF.md) ·
[Bézout](BEZOUT_PROOF.md) ·
[Crofton](CROFTON_PROOF.md) ·
[Algebraic volume](ALGEBRAIC_VOLUME.md) ·
[Geometric bound](GEOMETRIC_BOUND.md) ·
[Integral bound](INTEGRAL_BOUND.md)

Earlier development reports are [archived](docs/archive/README.md).
They describe historical intermediate assumptions and are not build instructions.
The `External` namespace retains several proved theorem wrappers for
compatibility; only `gressman_sufficiency` is an axiom.

## Citation and license

Use [CITATION.cff](CITATION.cff), and include the verified commit hash when
citing the formalization. The Lean code and repository documentation use
Apache-2.0; see [LICENSE](LICENSE) and [LICENSE_SCOPE.md](LICENSE_SCOPE.md).
The paper is distributed separately and is not included in this repository.
The formalization was developed with assistance from OpenAI Codex and is
checked by Lean.
