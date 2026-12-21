import Lean.Replay
import Lean.Util.FoldConsts

/-!
This executable is separate from the proofs. It collects the actual dependency closure of the named theorems, compares
all axioms to an isolated Init, and replays the closure into an empty kernel.
-/
open Lean

def main (args : List String) : IO Unit := do
  let mod :: names := args | throw <| IO.userError "expected module and target names"
  if names.isEmpty then throw <| IO.userError "no targets"
  initSearchPath (← findSysroot)
  let saved ← searchPathRef.get
  searchPathRef.set [(← findSysroot) / "lib" / "lean"]
  let canonical ← importModules #[{module := `Init}] {} 0
  searchPathRef.set saved
  let src ← importModules #[{module := mod.toName}] {} 0
  let roots := names.map String.toName
  let mut queue := roots
  let mut deps : Std.HashMap Name ConstantInfo := {}
  let mut axioms : List Name := []
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if deps.contains n then continue
    let some ci := src.find? n | throw <| IO.userError s!"missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial {n}"
    if let .axiomInfo _ := ci then
      unless [``propext, ``Quot.sound, ``Classical.choice].contains n &&
          canonical.find? n == some ci do throw <| IO.userError s!"unapproved axiom {n}"
      axioms := n :: axioms
    deps := deps.insert n ci
    for d in ci.getUsedConstantsAsSet do queue := d :: queue
    match ci with
    | .inductInfo x => queue := x.all ++ x.ctors ++ queue
    | .ctorInfo x => queue := x.induct :: queue
    | .recInfo x => queue := x.all ++ queue
    | .quotInfo _ => queue := ``Eq :: queue
    | _ => pure ()
  IO.println s!"Replaying {deps.size} declarations from an empty kernel at trust level 0"
  IO.println s!"Axioms {axioms}"
  (← IO.getStdout).flush
  let checked ← (← mkEmptyEnvironment 0).toKernelEnv.replay deps
  for n in roots do
    let some (.thmInfo _) := checked.find? n | throw <| IO.userError s!"not a theorem {n}"
    IO.println s!"PASS {n}"
