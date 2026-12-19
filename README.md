# Additivity of coherent information for heterogeneous platypus channels

For every finite tensor product of the original platypus channels, independently
chosen parameters in `[0,1]` are allowed, including arbitrary mixtures of
endpoints and interior values. The maximum coherent information in nats over
all complex PSD trace-one inputs is `sum_i log C(max(s_i, 1-s_i))`, and it is
attained. For a homogeneous channel the regularized value in bits is
`log₂ C(max(s,1-s))`.

Here `C(p) = max_{x∈[1/2,1]} (x + exp(h(p)) x^p (1-x)^(1-p))`, where
`h` is binary entropy in nats. The same payload verifies the special value
`C(1/2) = (1+√5)/2`.

## Checked scope

Seven Comparator declarations cover the exact finite-block maximum, its
regularization, the symmetric scalar and regularized values, the actual
operational capacity, its equality to regularized coherent information, and
the symmetric operational value. The challenge defines the physical isometry,
complete finite Kraus encoders/decoders, normalized squared Bell fidelity and
asymptotic rates independently of the proof. The coding theorem here is a
specialized constructive proof for the platypus family, not an assumed
general coding theorem. The separate closed product-law entropy-alignment minimum and its unitary
corollary are checked in `PlatypusProductLawAlignment.lean` and re-audited
by `Audit.lean`; they are not among the seven protected statements. No
claim is made concerning alternate worst-case capacity conventions or
strong additivity with unrelated channels.

## Reproduce

See the [Lean build and interface audit](VERIFICATION.md).

With the exact toolchain from `lean-toolchain` and Linux bubblewrap available:

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Solution Audit
lake comparator --config comparator.json --paranoid
```

Use the normal protected invocation. A missing or failing sandbox is a tooling
blocker, not an accepted Comparator verdict. The only intentional proof holes
are in the standalone challenge. Solution/audit have no admitted result or
custom axiom. See `NOTICE.md` for dependency provenance.

Authors: John Tripodo. The proof and formalization were developed with AI
assistance; independent agent checks and mechanical replay are not human
refereeing.

The written proof and direct coding argument are in
[`paper/heterogeneous-platypus-capacity.pdf`](paper/heterogeneous-platypus-capacity.pdf).
The [TeX source](paper/main.tex) builds with pdfLaTeX. [Numerical controls](numerics/)
are separate from the formal proof.
