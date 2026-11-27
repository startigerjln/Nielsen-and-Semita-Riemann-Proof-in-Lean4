import RH.Paper.ProofI
import Mathlib.Analysis.Complex.Circle
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The unified RH argument
JL Nielsen, based on work with Lucis Semita.

The conclusion uses Mathlib's analytic RH. All interfaces below are local
hypotheses. In particular a finite proof is not itself a translation.
The geometric and set-theoretic interfaces do not construct a Hopf pullback,
prove group-factor rigidity, or construct an elementary embedding.
-/
namespace RH.Paper.Unified

/-- Preservation of a sentence in every model of the chosen arithmetic theory. -/
def FaithfulAt (S : Setting) (τ : TranslationPair) : Prop :=
  ∀ M, S.ZFCModel M → (M.Sat S.RH ↔ M.Sat (τ.RL S.RH))

/-- Reduction soundness for the repository's semantics. From a syntactic
derivation, model soundness gives the source sentence in every model.
Preservation of provable sentences gives its round-trip there too. -/
theorem reduction_soundness {S : Setting} {Derivation : Sent → Type}
    (interpret : ∀ {φ}, Derivation φ → S.Prov φ)
    (d : Derivation S.RH) (τ : TranslationPair) (preserves : RoundTripPreserves S τ) :
    FaithfulAt S τ := by
  intro M hM
  have h := interpret d
  exact ⟨fun _ => preserves S.RH h M hM, fun _ => h M hM⟩

/-- Section 1. A derivation must supply a sound translation that also preserves
analytic content. Reduction soundness supplies model faithfulness for that
same translation. The obstruction then contradicts the derivation. -/
theorem lambda_unprovability {S : Setting} {Derivation : Sent → Type}
    {sound content : TranslationPair → Prop}
    (extract : Derivation S.RH → ∃ τ, sound τ ∧ content τ)
    (reduce : Derivation S.RH → ∀ τ, sound τ → FaithfulAt S τ)
    (obstruction : ∀ τ, sound τ → ¬ (FaithfulAt S τ ∧ content τ)) :
    ¬ Nonempty (Derivation S.RH) := by
  rintro ⟨d⟩
  obtain ⟨τ, hs, hc⟩ := extract d
  exact obstruction τ hs ⟨reduce d τ hs, hc⟩

/-- Mathlib's three hypotheses selecting the zeros relevant to analytic RH. -/
def RelevantZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1

/-- Section 2. The rigidity-to-holonomy bridge and the assertion that
every off-line zero produces a defect are explicit geometric inputs. -/
structure PhaseInputs where
  /-- Index the intended class of countable ICC property-(T) groups. -/
  GroupIndex : Type
  factorIso : GroupIndex → GroupIndex → Prop
  groupIso : GroupIndex → GroupIndex → Prop
  rigidity : ∀ G H, factorIso G H → groupIso G H
  Loop : Type
  holonomy : Loop → Circle
  phaseRigid : (∀ G H, factorIso G H → groupIso G H) → ∀ γ, holonomy γ = 1
  offLine : ∀ s, RelevantZero s → s.re ≠ 1 / 2 → ∃ γ, holonomy γ ≠ 1

theorem phase_route (P : PhaseInputs) : RiemannHypothesis := by
  intro s hz hnt hne
  by_contra hoff
  obtain ⟨γ, hγ⟩ := P.offLine s ⟨hz, hnt, hne⟩ hoff
  exact hγ (P.phaseRigid P.rigidity γ)

/-- Section 3. The Weil route requires positivity on every admissible test.
The extra positivity bridge isolates the sign information needed in addition
to absoluteness and uniqueness of the zero multiset. -/
structure CardinalInputs where
  Woodin : Prop
  LCAC : Prop
  absoluteData : Prop
  uniqueZeros : Prop
  Test : Type
  weilValue : Test → ℝ
  woodinExists : Woodin
  lcacOfWoodin : Woodin → LCAC
  absoluteOfLCAC : LCAC → absoluteData
  uniqueOfAbsolute : absoluteData → uniqueZeros
  positive : LCAC → absoluteData → uniqueZeros → ∀ t, 0 ≤ weilValue t
  criterion : (∀ t, 0 ≤ weilValue t) → RiemannHypothesis

theorem lcac_route (C : CardinalInputs) : RiemannHypothesis := by
  have h := C.lcacOfWoodin C.woodinExists
  have a := C.absoluteOfLCAC h
  exact C.criterion (C.positive h a (C.uniqueOfAbsolute a))

/-- Section 4, using the repository's witness-reflection theorem. The
needed metatheoretic input is non-provability of the *negation* of the
arithmetic sentence. Its equivalence to analytic RH is a separate bridge. -/
theorem reflection_route (S : Setting) (piOne : IsPi1 S.RH)
    (reflects : WitnessReflection S) (unrefutable : ¬ S.Prov (neg S.RH))
    (encoding : TrueInN S.RH ↔ RiemannHypothesis) :
    TrueInN S.RH ∧ RiemannHypothesis := by
  have h := truth_from_unrefutability S reflects piOne unrefutable
  exact ⟨h, encoding.mp h⟩

/-- Three ways to supply evidence for the truth part of the conclusion. -/
inductive TruthRoute (S : Setting) : Type 1 where
  | phase (evidence : PhaseInputs)
  | cardinal (evidence : CardinalInputs)
  | reflection (piOne : IsPi1 S.RH) (reflects : WitnessReflection S)
      (unrefutable : ¬ S.Prov (neg S.RH))

/-- Section 5. To specialize the first conjunct to syntactic ZFC provability,
instantiate Derivation with ZFC derivations of encoded sentences and discharge the extraction, preservation and obstruction premises. -/
theorem combined {S : Setting} {Derivation : Sent → Type}
    {sound content : TranslationPair → Prop}
    (extract : Derivation S.RH → ∃ τ, sound τ ∧ content τ)
    (interpret : ∀ {φ}, Derivation φ → S.Prov φ)
    (preserves : ∀ τ, sound τ → RoundTripPreserves S τ)
    (obstruction : ∀ τ, sound τ → ¬ (FaithfulAt S τ ∧ content τ))
    (encoding : TrueInN S.RH ↔ RiemannHypothesis) (route : TruthRoute S) :
    (¬ Nonempty (Derivation S.RH)) ∧ TrueInN S.RH ∧ RiemannHypothesis := by
  refine ⟨lambda_unprovability extract
    (fun d τ hs => reduction_soundness interpret d τ (preserves τ hs)) obstruction, ?_⟩
  cases route with
  | phase p => exact ⟨encoding.mpr (phase_route p), phase_route p⟩
  | cardinal c => exact ⟨encoding.mpr (lcac_route c), lcac_route c⟩
  | reflection hp hr hn => exact reflection_route S hp hr hn encoding

#print axioms combined

end RH.Paper.Unified
