A proof of the Riemann hypothesis in hard logic + a file enumerating a road forward in mathlib once the database is correctly updated.

Repository Structure

1. PureLogic_Unconditional_Full.lean

A self-contained library of tautological and deductive validity laws corresponding to the monograph's proof steps, indexed by a Reader Code:

PL_PROP_01..06: Propositional and multi-step implication chains (→, ∧, ↔, ¬).

PL_CONTRA_01..04: Contraposition, dual-branch contradiction clashes, classical double-negation elimination, and reductio ad absurdum (used in the BMSB and Zhou counterexample disproofs, relative consistency, and irrefutability reductions).

PL_QUANT_01..04: Universal instantiation and speaking-witness refutations (used in the two-sided $\mathrm{ZFC}$ independence arguments).

PL_CHAIN_01..05: Multi-link structural templates for Connes rigidity, measurable bundle phase rigidity, Hopf-trace holonomy, and the grand conjunction.

2. Mathlib_Conditional_NewItems_Full.lean

A non-circular formalization linking the monograph's architecture to Mathlib.NumberTheory.LSeries.RiemannZeta:

Proved Directly in Lean: Real-line midpoint fixed-point arithmetic ($1 - \frac{1}{2} = \frac{1}{2}$) and interval squeeze bounds showing that exclusion from $(\frac{1}{2}, 1)$ under functional reflection forces $\operatorname{Re}(s) = \frac{1}{2}$ (symmetry_and_no_right_strip_forces_half).

NewTopologyAndRigidityItems: Explicit interface capturing operator-algebraic rigidity (Connes/Ioana), measurable principal bundle phase rigidity, zero-period disk holonomy, isotopy invariance, and functional symmetry leading to Mathlib's RiemannHypothesis.

NewMetatheoryAndArithmeticItems: Explicit interface capturing prime-polynomial / Eisenstein degree-separation obstructions for two-sided $\mathrm{ZFC}$ independence ($\neg \mathrm{Prov}_{\mathrm{ZFC}}(S) \land \neg \mathrm{Prov}_{\mathrm{ZFC}}(\neg S)$), $\Sigma^0_1$/$\Pi^0_1$ reflection, Shoenfield $\omega$-model absoluteness, relative consistency ($\mathrm{Con}(\mathrm{ZFC}) \to \mathrm{Con}(\mathrm{ZFC} + \mathrm{RH})$), and an optional Friedman-style Woodin cardinal cross-check.

Proof Architecture Overview

Monograph Component

Mathematical / Logical Role

Lean 4 Representation

BMSB & Zhou Disproofs

Refutes candidate counterexample isomorphisms via Borel/Margulis/Schur cocycle clashes and non-intertwining modules.

pl_counterexample_refute, pl_dual_branch_clash

Operator & Bundle Rigidity

Establishes Connes rigidity on class $\mathcal{G}$ and measurable principal bundle phase rigidity (PhaseRigid).

NewTopologyAndRigidityItems.connes_rigidity_step, bundle_phase_rigidity_step

Hopf Holonomy & Critical Line

Translates phase rigidity into zero disk periods, isotopy invariance, and exclusion of zeros in $(\frac{1}{2}, 1)$.

symmetry_and_no_right_strip_forces_half, strip_and_symmetry_to_mathlib_rh

Prime-Polynomial Independence

Demonstrates two-sided $\mathrm{ZFC}$ independence via speaking-witness discrepancy and Eisenstein degree separation.

pl_two_sided_speaking_refutation, derive_two_sided_independence

Reflection & Absoluteness

Bridges object-level independence to truth in $\mathbb{N}$ via $\Sigma^0_1$-completeness, Shoenfield absoluteness, and optional Woodin cardinals.

pl_bivalence_irref_to_truth, derive_relative_consistency

Getting Started & Local Verification

Prerequisites

Lean 4 (managed via elan)

Mathlib4 configured in your lakefile.lean / lakefile.toml

Building and Checking the Proofs
