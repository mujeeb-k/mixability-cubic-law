# Minimum variance near complete mixability: a sharp cubic law for a mixture of two uniforms

Companion repository to the paper: a Lean 4 formalization of the lower bound and exact-arithmetic checks of the identities used in the proofs.

## Setting

For identically distributed risks with unknown dependence, the minimum attainable variance of the aggregate is zero exactly when the common law is completely mixable in the sense of Wang and Wang (2011). The paper quantifies how this floor rises when complete mixability fails by a small amount.

Let $U \sim \mathrm{Unif}[0,1]$. In uniformly random order, the triple $(1-U, U/2, U/2)$ sums to one, and each coordinate has law

```math
G_0 = \tfrac13\,\mathrm{Unif}[0,1] + \tfrac23\,\mathrm{Unif}[0,\tfrac12].
```

$G_0$ has a non-increasing density and mean $1/3$, the lower endpoint of the Wang–Wang mean condition for three copies. Shrinking the second component,

```math
G_\delta = \tfrac13\,\mathrm{Unif}[0,1] + \tfrac23\,\mathrm{Unif}[\delta,\tfrac12-\delta],
```

preserves the mean and the support but destroys complete mixability: for $0<t<\delta$, values above $1-t$ and values below $t$ each have probability $t/3$, while each value above $1-t$ requires two partners below $t$.

## Result

Let $V(\delta) = \min \mathrm{Var}(X_1+X_2+X_3)$ over all couplings with $X_i \sim G_\delta$. Then

```math
V(\delta) = \frac{144}{25}\,\delta^3 + O(\delta^4), \qquad \delta \downarrow 0,
```

with explicit rational lower and upper bounds valid for $0<\delta\le 1/26$. The lower bound is a dual certificate valid for every coupling. The upper bound is an explicit coupling with the same leading coefficient, so the constant is sharp.

For comparison, adapting the equal-partner construction of Bernard, Jiang and Wang (2014) gives $6\delta^3 + O(\delta^4)$. The improvement to $144/25$ comes from pairing the two small entries unequally.

## Verification

| File | Contents |
| --- | --- |
| [`lean/MixLean/Statements.lean`](lean/MixLean/Statements.lean) | `MixLean.main_lower_exact`: the lower bound of Proposition 2.6, for $0<\delta\le 1/22$. |
| [`lean/MixLean/Sanity.lean`](lean/MixLean/Sanity.lean) | Checks that the formal definitions of $G_\delta$, couplings and $V(\delta)$ match the paper. |
| [`lean/MixLean/Axioms.lean`](lean/MixLean/Axioms.lean) | Axiom reports for the formal development. |
| [`scripts/paper_draft_checks.py`](scripts/paper_draft_checks.py) | Exact rational and symbolic checks of the identities used in the proofs. |

## Reproducing the checks

Run from the repository root at tag `v1.0`.

### Lean

[`lean-toolchain`](lean/lean-toolchain) pins the Lean version and [`lake-manifest.json`](lean/lake-manifest.json) pins the Mathlib revision. With `elan` installed:

```sh
cd lean
lake exe cache get
lake build
printf 'import MixLean\n#print axioms MixLean.main_lower_exact\n' | lake env lean --stdin
cd ..
```

Expected:

```text
'MixLean.main_lower_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Python

Tested with Python 3.11.4, SymPy 1.11.1 and mpmath 1.4.1.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install sympy==1.11.1 mpmath==1.4.1
python scripts/paper_draft_checks.py
```

Expected: 121 of 121 checks pass.

## License

[Apache License 2.0](LICENSE)
