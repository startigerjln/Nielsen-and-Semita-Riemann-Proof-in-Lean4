import Mathlib.Tactic

/-!
# Unconditional Pure-Logic Proof Architecture (Full Deductive Library)

Every theorem below is a **pure-logic law** checked in Lean's kernel with **zero**
domain premises, **zero** `sorry`, and **zero** custom `axiom` declarations.

- Mathlib ref: `Mathlib.Tactic` (`by_contra` via classical reasoning).
- Lean core ref: `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Exists.intro`, `And.intro`.

## Reader Code Index (Claim IDs -> Monograph Sections & Roles)
- `PL_PROP_01..06` : Propositional & implication chain laws (`→`, `∧`, `↔`, `¬`)
    used across deductive steps in the proof chain.
- `PL_CONTRA_01..04`: Contradiction, contraposition, double negation, and
    reductio laws used in counterexample disproofs (`BMSB`, `Zhou`) and
    consistency/irrefutability steps (`thm:con_zfc_rh`, `thm:irref_to_n`).
- `PL_QUANT_01..04` : Existential witness elimination/introduction and universal
    instantiation laws used in speaking-witness obstructions (`thm:lam1`–`thm:lam3`,
    `thm:lambda_indep`).
- `PL_CHAIN_01..05` : Multi-link implication chains, consistency transfer,
    bivalence-to-truth reductio, and conjunction builders (`thm:connes_main`,
    `thm:phase_rigid`, `thm:hopf_rh`, `thm:lcac_route`, `thm:grand_final`).
-/

namespace PureLogicUnconditionalFull

section PropositionalLaws

/-- `[PL_PROP_01]` Reflexivity of logical implication (`P → P`). -/
theorem pl_imp_refl (P : Prop) : P → P :=
  fun hP => hP

/-- `[PL_PROP_02]` Modus ponens (`A → (A → B) → B`). -/
theorem pl_modus_ponens (A B : Prop) : A → (A → B) → B :=
  fun hA hAB => hAB hA

/-- `[PL_PROP_03]` Two-step transitivity of implication (`(A → B) → (B → C) → (A → C)`). -/
theorem pl_imp_trans2 (A B C : Prop) : (A → B) → (B → C) → (A → C) :=
  fun hAB hBC hA => hBC (hAB hA)

/-- `[PL_PROP_04]` Three-step transitivity of implication (`A → B → C → D` from links). -/
theorem pl_imp_trans3 (A B C D : Prop) :
    (A → B) → (B → C) → (C → D) → (A → D) :=
  fun hAB hBC hCD hA => hCD (hBC (hAB hA))

/-- `[PL_PROP_05]` Four-step transitivity of implication (`A → E` from four links). -/
theorem pl_imp_trans4 (A B C D E : Prop) :
    (A → B) → (B → C) → (C → D) → (D → E) → (A → E) :=
  fun hAB hBC hCD hDE hA => hDE (hCD (hBC (hAB hA)))

/-- `[PL_PROP_06]` Biconditional split (`(P ↔ Q) → (P → Q) ∧ (Q → P)`).
    Lean core ref: `Iff.mp`, `Iff.mpr`, `And.intro`. -/
theorem pl_iff_split (P Q : Prop) : (P ↔ Q) → (P → Q) ∧ (Q → P) :=
  fun h => ⟨h.mp, h.mpr⟩

end PropositionalLaws

section ContradictionAndReductioLaws

/-- `[PL_CONTRA_01]` Modus tollens (`(A → B) → ¬B → ¬A`). -/
theorem pl_modus_tollens (A B : Prop) : (A → B) → (¬ B) → (¬ A) :=
  fun hAB hnB hA => hnB (hAB hA)

/-- `[PL_CONTRA_02]` Two-branch contradiction clash (`(A → C) → (A → ¬C) → ¬A`). -/
theorem pl_dual_branch_clash (A C : Prop) :
    (A → C) → (A → ¬ C) → (¬ A) := by
  intro hAC hAnC hA
  exact hAnC hA (hAC hA)

/-- `[PL_CONTRA_03]` Reductio ad absurdum (`((¬P) → Q) → (¬Q) → P`).
    Mathlib ref: `Mathlib.Tactic` (`by_contra`). -/
theorem pl_reductio (P Q : Prop) : ((¬ P) → Q) → (¬ Q) → P := by
  intro hNQ hnQ
  by_contra hnP
  exact hnQ (hNQ hnP)

/-- `[PL_CONTRA_04]` Classical double-negation elimination (`¬¬P → P`).
    Mathlib ref: `Mathlib.Tactic` (`by_contra`). -/
theorem pl_dne (P : Prop) : (¬ ¬ P) → P := by
  intro hnnP
  by_contra hnP
  exact hnnP hnP

end ContradictionAndReductioLaws

section QuantifierAndObstructionLaws

/-- `[PL_QUANT_01]` Universal instantiation (`(∀ x : α, P x) → ∀ y : α, P y`). -/
theorem pl_forall_inst {α : Type*} (P : α → Prop) :
    (∀ x : α, P x) → ∀ y : α, P y :=
  fun hAll y => hAll y

/-- `[PL_QUANT_02]` Existential witness push-forward (`(∃ x : α, F x) → (∀ x : α, F x → G x) → ∃ x : α, G x`).
    Lean core ref: `Exists.intro`. -/
theorem pl_exists_map {α : Type*} (F G : α → Prop) :
    (∃ x : α, F x) → (∀ x : α, F x → G x) → ∃ x : α, G x := by
  rintro ⟨x, hx⟩ hFG
  exact ⟨x, hFG x hx⟩

/-- `[PL_QUANT_03]` Single-premise speaking-witness refutation (`(P → ∃ x : α, F x) → (∀ x : α, ¬F x) → ¬P`). -/
theorem pl_speaking_refutation {α : Type*} (P : Prop) (F : α → Prop) :
    (P → ∃ x : α, F x) → (∀ x : α, ¬ F x) → ¬ P := by
  intro hSpeak hObs hP
  rcases hSpeak hP with ⟨x, hx⟩
  exact hObs x hx

/-- `[PL_QUANT_04]` Symmetric two-claim speaking-witness refutation (`(¬P) ∧ (¬Q)`).
    Lean core ref: `And.intro`. -/
theorem pl_two_sided_speaking_refutation {α β : Type*}
    (P Q : Prop) (F : α → Prop) (G : β → Prop) :
    (P → ∃ x : α, F x) →
    (Q → ∃ y : β, G y) →
    (∀ x : α, ¬ F x) →
    (∀ y : β, ¬ G y) →
    (¬ P) ∧ (¬ Q) := by
  intro hP hQ hObsF hObsG
  constructor
  · exact pl_speaking_refutation P F hP hObsF
  · exact pl_speaking_refutation Q G hQ hObsG

end QuantifierAndObstructionLaws

section MultiStepChainPatterns

/-- `[PL_CHAIN_01]` Counterexample disproof pattern (`Iso → (Iso → Clash) → (Clash → False) → ¬Iso`). -/
theorem pl_counterexample_refute (Iso Clash : Prop) :
    (Iso → Clash) → (Clash → False) → ¬ Iso :=
  fun hIC hCF hI => hCF (hIC hI)

/-- `[PL_CHAIN_02]` Rigidity-to-target chain with side condition (`A → (A → B) → (B → S → C) → S → C`). -/
theorem pl_chain_with_side (A B S C : Prop) :
    A → (A → B) → (B → S → C) → S → C :=
  fun hA hAB hBSC hS => hBSC (hAB hA) hS

/-- `[PL_CHAIN_03]` Consistency transfer from non-refutability (`((¬ConT) → ProvNotS) → (¬ProvNotS) → ConB → ConT`).
    Mathlib ref: `Mathlib.Tactic` (`by_contra`). -/
theorem pl_consistency_transfer (ConB ConT ProvNotS : Prop) :
    ((¬ ConT) → ProvNotS) → (¬ ProvNotS) → ConB → ConT := by
  intro hDed hIrref _hB
  by_contra hnT
  exact hIrref (hDed hnT)

/-- `[PL_CHAIN_04]` Bivalence + `Σ¹`-style step + irrefutability to truth (`((¬N) ↔ NotN) → (NotN → ProvNotS) → (¬ProvNotS) → N`).
    Mathlib ref: `Mathlib.Tactic` (`by_contra`); Lean core ref: `Iff.mp`. -/
theorem pl_bivalence_irref_to_truth (N NotN ProvNotS : Prop) :
    ((¬ N) ↔ NotN) → (NotN → ProvNotS) → (¬ ProvNotS) → N := by
  intro hBiv hSig hIrref
  by_contra hnN
  exact hIrref (hSig (hBiv.mp hnN))

/-- `[PL_CHAIN_05]` Grand triple conjunction builder (`U ∧ I ∧ T` from three proved propositions).
    Lean core ref: `And.intro`. -/
theorem pl_triple_conj (U I T : Prop) : U → I → T → (U ∧ I ∧ T) :=
  fun hU hI hT => ⟨hU, hI, hT⟩

end MultiStepChainPatterns

#print axioms pl_imp_trans3
#print axioms pl_two_sided_speaking_refutation
#print axioms pl_consistency_transfer
#print axioms pl_bivalence_irref_to_truth

end PureLogicUnconditionalFull
