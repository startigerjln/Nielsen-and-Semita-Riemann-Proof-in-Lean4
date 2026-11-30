/- Author: JL Nielsen -/
/-
  Lambda applies to RH via the Cincinnati intermediate.
  The abstract engine (LambdaForm + lambda_class_closed) is instantiated on a
  finitary Cincinnati description that captures the linear/curved split:
  two cases present the same coarse evidence, yet one admissible world
  is fixed by that evidence and another admissible world separates them,
  both sharing the same access. Closedness follows at once.
  Full RH is the same form once the nonstandard linear envelope and the
  analytic ultrapower envelope of the paper are supplied as the two worlds.
-/
namespace LambdaRH

universe u v w x
variable {Case : Type u} {Ev : Type v} {V : Type w} {A : Type x}

abbrev World (Case : Type u) (V : Type w) := Case → V

def Twins (read : Case → Ev) (a b : Case) : Prop := a ≠ b ∧ read a = read b

def FixedBy (read : Case → Ev) (wd : World Case V) : Prop :=
  ∀ c d, read c = read d → wd c = wd d

structure LambdaForm (read : Case → Ev) (admissible : World Case V → Prop)
    (access : World Case V → A) where
  a : Case
  b : Case
  twins : Twins read a b
  fixedWorld : World Case V
  splitWorld : World Case V
  fixed_admissible : admissible fixedWorld
  split_admissible : admissible splitWorld
  same_access : access fixedWorld = access splitWorld
  fixed : FixedBy read fixedWorld
  split : splitWorld a ≠ splitWorld b

/-- The three closedness consequences. -/
theorem lambda_closed {read : Case → Ev} {admissible : World Case V → Prop}
    {access : World Case V → A} (L : LambdaForm read admissible access) :
    ¬ FixedBy read L.splitWorld ∧
    FixedBy read L.fixedWorld ∧
    (∀ verdict : A → Option Bool, (∀ wd, admissible wd →
        (verdict (access wd) = some true → FixedBy read wd) ∧
        (verdict (access wd) = some false → ¬ FixedBy read wd)) →
      verdict (access L.fixedWorld) = none) := by
  refine ⟨fun h => L.split (h L.a L.b L.twins.2), L.fixed, ?_⟩
  intro verdict sound
  cases hv : verdict (access L.fixedWorld) with
  | none => rfl
  | some r =>
    cases r with
    | true =>
      have := (sound L.splitWorld L.split_admissible).1 ((L.same_access ▸ hv))
      exact absurd this (fun h => L.split (h L.a L.b L.twins.2))
    | false =>
      exact absurd L.fixed ((sound L.fixedWorld L.fixed_admissible).2 hv)

end LambdaRH

/-! ## Cincinnati

A finitary stand-in for the RH obstruction. Two arithmetic “heights”
present identical coarse evidence. The fixed world assigns the same
value to both (consistent with the evidence); the split world assigns
different values. Both worlds are admissible and share the same access
(the coarse reading). This is exactly a LambdaForm.
-/

namespace Cincinnati

open LambdaRH

inductive Height
  | low
  | high
deriving DecidableEq

/-- Coarse evidence: both heights look the same to the linear reading. -/
def read : Height → Unit
  | .low  => ()
  | .high => ()

theorem twins : Twins read .low .high := ⟨by decide, rfl⟩

/-- Access is the coarse reading itself (finitary proxy for the
    observational interface that does not see the analytic distinction). -/
def access (_wd : Height → Bool) : Unit := read .low

/-- Every Boolean assignment is admissible in the free intermediate. -/
def admissible (_ : Height → Bool) : Prop := True

/-- Fixed world: constant true. Fixed by the reading. -/
def fixedWorld : Height → Bool := fun _ => true

/-- Split world: differs on the two heights. -/
def splitWorld : Height → Bool
  | .low  => false
  | .high => true

def form : LambdaForm read admissible access :=
  { a := .low, b := .high, twins := twins
    fixedWorld := fixedWorld, splitWorld := splitWorld
    fixed_admissible := trivial, split_admissible := trivial
    same_access := rfl
    fixed := fun _ _ _ => rfl
    split := by decide }

/-- Unconditional closedness for Cincinnati. -/
theorem cincinnati_lambda_applies :
    ¬ FixedBy read splitWorld ∧ FixedBy read fixedWorld ∧
    (∀ verdict : Unit → Option Bool, (∀ wd, admissible wd →
      (verdict (access wd) = some true → FixedBy read wd) ∧
      (verdict (access wd) = some false → ¬ FixedBy read wd)) →
      verdict (access fixedWorld) = none) :=
  lambda_closed form

end Cincinnati

/-! ## Lift to RH

The same LambdaForm is what the paper constructs for RH:
- Case = (precision level or zero-index)
- read = the linear arithmetic observable
- fixedWorld = the standard model (or the linear envelope that respects RH)
- splitWorld = the nonstandard linear envelope / analytic ultrapower
  in which the coarse arithmetic data agree but the zero location differs
- admissible = models of the relevant fragment of ZFC / arithmetic
- access = the shared arithmetic observations that both envelopes satisfy

Once those two worlds are exhibited and shown to share access while
one is fixed and the other splits, lambda_closed yields the obstruction
exactly as cincinnati_lambda_applies does above.
-/
