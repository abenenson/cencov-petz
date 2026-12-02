# cencov-petz

Lean 4 proof of the **finite Čencov–Petz uniqueness theorem**. A family of metrics on finite
open probability simplices that contracts under all Markov morphisms is one common scalar
multiple of the Fisher information metric.

This is the finite/discrete case of the Čencov–Petz characterisation: the Fisher information metric is the unique (up to scale) Riemannian metric on the space of probability distributions monotone under Markov morphisms.

> **Compatibility:** This branch targets Lean v4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The public library entry point remains `import CencovPetz`. Lean v4.29.1 users can use the [main branch](https://github.com/abenenson/cencov-petz/tree/main).

## Main results

For a fixed finite alphabet, `MonotoneMetricFamily.continuous_g_apply` derives continuity
of the metric in the base point from Markov monotonicity. It applies in any universe.
`MonotoneMetricFamily.eq_smul_fisher` gives the classification on every finite alphabet
in `Type`, with the scale determined by the uniform two-point simplex.

```lean
import CencovPetz

open CencovPetz

example {α : Type*} [Fintype α] (G : MonotoneMetricFamily)
    (u v : tangentSpace (α := α)) :
    Continuous fun p : Simplex α => G.g p u v :=
  G.continuous_g_apply u v

example (G : MonotoneMetricFamily) (p : Simplex (Fin 2))
    (u v : tangentSpace (α := Fin 2)) :
    G.g p u v = G.uniformScalar 2 (by decide) * fisherBilin p u v :=
  G.eq_smul_fisher p u v
```

## Proof strategy

1. Identify the metric at the uniform distribution and then at rational points by splitting.
2. Use Markov morphisms between nearby probabilities to bound squared tangent lengths
   from above and below. Polarization gives continuity of all metric evaluations.
3. Extend the identity by density of rational points and continuity of both sides.

## Dependencies

Lean 4 + [Mathlib](https://github.com/leanprover-community/mathlib4). No external dependencies.

For more detail on the internal organization of the development, see
[`docs/overview.md`](docs/overview.md).

## Organization

The development separates reusable finite-simplex, Fisher-metric, Markov-morphism, and splitting
lemmas from the final finite Čencov theorem.

## References

- N. N. Čencov, *Statistical Decision Rules and Optimal Inference*, AMS, 1982
- D. Petz, "Monotone metrics on matrix spaces", *Linear Algebra and its Applications*, 244, 1996
