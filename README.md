# OMA `S_mo_258536`: Kasteleyn–Temperley–Fisher Identity K₁(n) = 1

Machine-checked Lean 4 / Mathlib formalization of [MathOverflow #258536](https://mathoverflow.net/questions/258536), structured for verification by the [Palomar Registry](https://palomar-registry.org).

## Theorem Formalized

- **`OMA.S_mo_258536.main`**: Self-contained Lean 4 / Mathlib formalization of the Kasteleyn–Temperley–Fisher trigonometric product identity K₁(n) = ∏_{l=1}^n 4 cos²(πl / (2n + 1)) = 1 for all n ∈ ℕ.

### Proof Overview

Reduces `K 1 n` to `∏_{l=1}^n 4 cos²(πl/(2n+1))`, lifts to ℂ with a primitive (2n+1)-th root of unity ζ, pairs factors `(1 + ζ^l)(1 + ζ^{2n+1-l})`, and evaluates `X^{2n+1} - 1 = ∏_{k=0}^{2n} (X - ζ^k)` at `X = -1`.

## Repository Layout

- `Challenge.lean` — Minimal statement surface (`OMA.S_mo_258536.main` with `sorry`).
- `OMA258536.lean` — Complete, zero-sorry proof of `OMA.S_mo_258536.main`.
- `Solution.lean` — Thin re-export of `OMA258536` for Palomar Comparator verification.
- `comparator.json` — Palomar Comparator configuration targeting `OMA.S_mo_258536.main` under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` — `formalization.yaml` v0.4 metadata.

## Building

```bash
lake exe cache get
lake --wfail build OMA258536
lake --wfail build Solution
lake build Challenge
```

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
