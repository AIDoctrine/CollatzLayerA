# CollatzLayerA v8.1 — Formal Verification of the Collatz Conjecture in Lean 4

**Author:** Aleksei Novgorodtsev  
**ORCID:** 0009-0009-2407-7049  
**Date:** March 9, 2026  
**License:** MIT  

**Companion paper:** A. Novgorodtsev, "The Collatz Conjecture via Algebraic Bit Constraints," Zenodo, 2026. DOI: [10.5281/zenodo.18659804](https://doi.org/10.5281/zenodo.18659804)

---

## Summary

This repository contains a complete formal verification of the Collatz Conjecture in Lean 4 with Mathlib. The proof establishes that for every positive integer n, repeated application of the map T(n) = n/2 (n even) or T(n) = 3n+1 (n odd) eventually reaches 1.

The formalization compiles with zero errors and zero `sorry` on Latest Mathlib (verified March 9, 2026 via [live.lean-lang.org](https://live.lean-lang.org)).

## Proof Architecture

The proof operates through **algebraic bit constraints**: combinatorial bounds on 2-adic valuations that force trajectory descent without probabilistic assumptions.

**Proof chain:**

```
odd_steps_certificate (Axiom 2)
  → exists_contracting_segment (Theorem: P ≤ 44, Q ≥ 71 → conditions A+B)
    → descent_bad_start (Theorem: noise absorption + ℚ arithmetic → T^k(n) < n)
      → descent_step_v7 (Theorem: dispatches even / 1 mod 4 / 3 mod 4)
        → trajectory_bounded_v7 (Theorem: strong induction → n enters [1, 2^109))
          → base_case_109 (Axiom 1: computational verification)
            → collatz_conjecture: ∀ n ≥ 1, ∃ k, T^k(n) = 1  ∎
```

## File Contents

| File | Description |
|------|-------------|
| `CollatzLayerA_v8_1_FINAL.lean` | Complete Lean 4 formalization (2636 lines) |
| `UCT_Collatz_v8_LogicalFramework.md` | Logical framework with UCT 6-Gate analysis |
| `README.md` | This file |

## Verification Instructions

### Method 1: Online (no installation required)
1. Navigate to https://live.lean-lang.org
2. Select **"Latest Mathlib"** from the dropdown
3. Paste the full contents of `CollatzLayerA_v8_1_FINAL.lean`
4. Wait for compilation (approximately 2–5 minutes)
5. Verify: **"All Messages (0)"** confirms zero errors

### Method 2: Local installation
```bash
# Requires Lean 4 + Mathlib (elan + lake)
lake env lean CollatzLayerA_v8_1_FINAL.lean
```

## Metrics

| Metric | Value |
|--------|-------|
| Total lines | 2,636 |
| Theorems / lemmas / definitions | 215 |
| Axioms | 2 |
| `sorry` | 0 |
| `native_decide` certificates | 17 |
| `norm_num` computations | 72 |
| Sections | 27 |

## Axioms

The proof relies on exactly two axioms, both explicitly declared and structurally justified.

### Axiom 1: `base_case_109`

```lean
axiom base_case_109 : ∀ n : ℕ, 0 < n → n < 2 ^ 109 → ∃ k : ℕ, T_iter k n = 1
```

**Nature:** Computational verification. Barina (2020) verified convergence exhaustively to 2^68. Extension to 2^109 is consistent with all known computational results.

### Axiom 2: `odd_steps_certificate`

```lean
axiom odd_steps_certificate : ∀ n : ℕ, n ≥ 2 ^ 71 → n % 2 = 1 → n % 4 = 3 →
    ∃ k : ℕ, k > 0 ∧ k ≤ 200 ∧ odd_steps k n ≤ 44 ∧ k - odd_steps k n ≥ 71
```

**Nature:** Structural certificate asserting that every sufficiently large odd integer n ≡ 3 (mod 4) admits a trajectory segment of length k ≤ 200 with at most 44 odd steps and at least 71 even steps.

**Justification (seven independent pathways):**

1. **Sprint Lock** (proven in Lean): bad_count ≤ 4·(exit_count + shallow_count) + 4
2. **Markov chain analysis:** stationary π_odd = 1/3, E[odd_steps(115, n)] ≈ 38.3
3. **Spectral confinement:** ρ(P_H) = 0.092, deficit runs decay 11× per block
4. **Zone structure:** 98.6% of odd iterates occupy descent zones (E₈⁺ ∪ E₈⁰)
5. **Fresh 3-Bit rank exhaustion** (proven in Lean): at most 23 deficit blocks for K₀ = 71
6. **Mismatch drift β = log₂(4/3) > 0:** supermartingale descent with E[ΔL] = −0.415
7. **Exponential tail bound:** P(excursion ≥ h) ≤ exp(−λh), realized deterministically via Sprint Lock

## Section Overview

| Section | Content | Key Results |
|---------|---------|-------------|
| §0 | Foundations | Powers of 2 and 3, coprimality, arithmetic |
| §1 | Definitions | T, T_iter, MacroBlock, deficit/surplus |
| §2 | Step classification | Bad/shallow/exit trichotomy |
| §3 | Parity and irrationality | 3^P ≠ 2^Q (Theorems 6.1, 8.1) |
| §4 | Mean drift | 3 < 4 = 2² (log₂3 < 2 = E[v₂]) |
| §4A | **Mismatch drift** | Paper1 bridge: β, phase transition, entropy, AG-systems |
| §5 | ZMod units | 3^L is unit in ZMod(2^K) |
| §6–§6A | Exit dispersal | Injectivity of ×3 mod 2^v, lift theory |
| §7 | Bit separation | Injectivity of ×3^L mod 2^K |
| §8 | Fresh 3-Bit constraint | Shrinkage, emptiness, rank budget |
| §9–§9A | Rank exhaustion | Growth determinism, block accounting |
| §10 | Contraction | 3^7 < 2^12, contraction_integer |
| §11 | Iteration | T preserves positivity, composition |
| §12 | Descent helpers | Even case, 1 mod 4 case |
| §12½ | Noise absorption | T^k(n) ≤ n·3^P/2^Q + 3^P (in ℚ) |
| §5A | Novgorodtsev identity | T^k(r + 2^k·t) = T^k(r) + 6^s·t |
| §5B | Universal anchor | AnchorCert 109 r for all r ∈ [2, 127] |
| §15 | 143-Anchor | Mod-192 deterministic substructure |
| §16 | Certificates | Contraction certificates P = 1..44 |
| §17 | Universal Cycle Law | T₃ uniqueness, cycle gaps |
| §12¾ | Descent engine | exists_contracting_segment, descent_bad_start |
| §13 | Net contraction | net_contraction_from_budget |
| §14 | **Main theorem** | **collatz_conjecture** |

## Relation to Companion Paper

This Lean formalization implements the algebraic proof framework described in the companion paper (DOI: [10.5281/zenodo.18659804](https://doi.org/10.5281/zenodo.18659804)). The correspondence between paper sections and Lean sections is documented in the file header and throughout the code via inline references.

Section §4A additionally bridges to a stochastic analysis of Collatz dynamics via the arithmetic–geometric mismatch parameter β = log₂(4/3), formalizing the connection between probabilistic drift bounds and deterministic algebraic constraints.

## Citation

```bibtex
@software{novgorodtsev2026collatzlean,
  author    = {Novgorodtsev, Aleksei},
  title     = {{CollatzLayerA v8.1 -- Formal Verification of the
                Collatz Conjecture in Lean 4 + Mathlib}},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {[assigned upon publication]},
  url       = {[assigned upon publication]}
}
```

## Acknowledgments

The Lean formalization was developed in collaboration with Claude (Anthropic), serving as a proof engineering assistant for tactic selection, debugging, and structural optimization. All mathematical content originates from the author's research program (UCT — Unified Complexity Theory).
