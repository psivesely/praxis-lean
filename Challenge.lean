import Praxis.Lift.Record
import Praxis.Proofs.Basic

/-!
# Statements for comparator

This file states the theorems in the table of the README's "Results" section, other than
`Praxis.Proofs.Assembly.target_failure_bound`, with `sorry` as their proofs. `scripts/comparator.sh` runs comparator,
which checks that the library `Praxis` proves each of them exactly as stated here. Comparator compares the elaborated
statements and every declaration they use, so `Scheme.Correctness` and `Scheme.Extraction`, copied from
`Praxis/Main.lean`, must agree with the originals. They keep the order of `Praxis/Main.lean`, since `Extraction` reuses
an auxiliary proof that Lean generates for `Correctness`.
-/

namespace Praxis

open OracleComp OracleSpec

open Praxis.Algebra (Vec)

namespace Scheme

variable (sch : Scheme)

def Correctness : Prop :=
  ∀ S : Relation sch.params, InShape sch.params S →
  ∀ x : Vec (Fq sch.params) sch.params.N, IsWitness S x →
  ∀ m : Msg sch.params,
    (Pr[fun out => out ≠ some m | sch.decExp S m x]).toReal ≤ 2 / (sch.params.q : ℝ)

def Extraction : Prop :=
  ∀ S : Relation sch.params, InShape sch.params S →
  ∀ (Q QH : ℕ) (A : Adversary sch.params), InClass A Q QH →
  ∀ m0 m1 : Msg sch.params,

    (∀ input ∈ support (sch.extractInputs S m0 m1 A),
      WithinUnits (sch.extractor (sparseOf S) input.1 input.2)
          (simBudget Q * (Constants.running_time_extractor_per_w +
              Constants.running_time_extractor_per_w_per_S * size S) +
            Constants.running_time_extractor_setup) ∧
        SmallSamples (sch.extractor (sparseOf S) input.1 input.2)) ∧

    ((Pr[= true | sch.extractExp S m0 m1 A]).toReal ≤
        1 / 2 + 1 / 2 * ((ledgerE (simBudget Q) : ℝ) + sch.succ S m0 A + sch.succ S m1 A) ∧
      (ledgerE (simBudget Q) : ℝ) ≤
        min (((Q : ℝ) + 1) / (Constants.T : ℝ)) (1 - (Constants.ledger_delta : ℝ))) ∧

    ∀ (pub : PubView sch.params) (tr : List (TrOp sch.params)) (x : Vec (Fq sch.params) sch.params.N),
      some x ∈ support (runUnits (sch.extractor (sparseOf S) pub tr)) → IsWitness S x

end Scheme

theorem correctness (ch : AdmissibleChoice Params.main) : (scheme ch).Correctness := by
  sorry

theorem extraction (ch : AdmissibleChoice Params.main) : (scheme ch).Extraction := by
  sorry

end Praxis

namespace Praxis.Lift

theorem liftHolds : LiftHolds := by
  sorry

end Praxis.Lift

namespace Praxis.Proofs.Coupling

open OracleComp OracleSpec

theorem couple_stopped (ch : AdmissibleChoice P0) (S : Relation P0) (A : Adversary P0)
    (m0 m1 : Msg P0) (o : Bool) :
    Pr[fun w => w.o = o ∧ ¬ TargetQueried (ppOf ch S) w | worldRun (ppOf ch S) m0 A] =
      Pr[fun w => w.o = o ∧ ¬ TargetQueried (ppOf ch S) w | worldRun (ppOf ch S) m1 A] := by
  sorry

theorem couple_half (ch : AdmissibleChoice P0) (S : Relation P0) (A : Adversary P0)
    (m0 m1 : Msg P0) :
    (Pr[= true | (scheme ch).extractExp S m0 m1 A]).toReal ≤
      1 / 2 + 1 / 2 * (1 / 2 * (Pr[fun f => TargetQueried (ppOf ch S) f.w ∧ ExtFails S f.x |
          worldFull (ppOf ch S) m0 A extF]).toReal +
        1 / 2 * (Pr[fun f => TargetQueried (ppOf ch S) f.w ∧ ExtFails S f.x |
          worldFull (ppOf ch S) m1 A extF]).toReal) := by
  sorry

end Praxis.Proofs.Coupling
