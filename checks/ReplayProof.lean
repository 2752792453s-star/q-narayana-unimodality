module

import Lean
import Lean.Replay

public section

/-!
Optional additional check for the compiled project.
Run with the new object directory first in LEAN_PATH.
Only external libraries are imported into the initial environment.
Each module's proof terms are then resubmitted to the standard Lean kernel.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := if args.isEmpty then [`Narayana] else args.map String.toName
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut ext : Array Import := #[]
  let mut localData : Array (Name × ModuleData) := #[]
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    unless Name.isPrefixOf `Narayana m do
      ext := ext.push { module := m }
      continue
    let (data, _) ← readModuleData (← findOLean m)
    localData := localData.push (m, data)
    for i in data.imports do
      todo := i.module :: todo
  if localData.isEmpty then throw <| IO.userError "No project modules found"
  let base ← importModules ext {} (trustLevel := 0)
  for m in base.header.moduleNames do
    if Name.isPrefixOf `Narayana m then
      throw <| IO.userError s!"Unexpected project module {m} in base environment"
  IO.println s!"Base: {base.header.moduleNames.size} external modules. Local input: {localData.size} modules."
  let mut current := base.toKernelEnv
  let mut done : NameSet := {}
  let mut total := 0
  let mut ignored := 0
  let mut nTheorems := 0
  let mut duplicates := 0
  while !localData.isEmpty do
    let mut left := #[]
    for (m, data) in localData do
      if data.imports.any (fun i =>
          Name.isPrefixOf `Narayana i.module && !done.contains i.module) then
        left := left.push (m, data)
        continue
      let mut pending : Std.HashMap Name ConstantInfo := {}
      let mut ts := 0
      for ci in data.constants do
        if pending.contains ci.name then
          throw <| IO.userError s!"Duplicate declaration within {m}: {ci.name}"
        match ci with
        | .axiomInfo a => throw <| IO.userError s!"Local axiom {a.name} in {m}"
        | .thmInfo t =>
          if ci.isUnsafe || ci.isPartial then
            throw <| IO.userError s!"Unexpected unsafe theorem {t.name}"
          ts := ts + 1
        | _ => pure ()
        if ci.isUnsafe || ci.isPartial then
          unless ci.name.toString.endsWith "._unsafe_rec" do
            throw <| IO.userError s!"Unexpected skipped declaration {ci.name}"
          ignored := ignored + 1
          IO.println s!"REPLAY_SKIP_NONPROOF {m} {ci.name}"
        if let some previous := current.find? ci.name then
          -- Independent modules can materialize the same equation theorem.
          -- Accept only an identical theorem including its proof, already checked here.
          match previous, ci with
          | .thmInfo a, .thmInfo b =>
            if a.levelParams == b.levelParams && Expr.equal a.type b.type && Expr.equal a.value b.value &&
                a.all == b.all && (base.toKernelEnv.find? ci.name).isNone then
              duplicates := duplicates + 1
              IO.println s!"REPLAY_IDENTICAL {m} {ci.name}"
              continue
          | _, _ => pure ()
          throw <| IO.userError s!"Different declarations named {ci.name} at {m}"
        pending := pending.insert ci.name ci
      -- Keep the checked kernel environment across modules. Recreate the
      -- frontend's temporary name index so private names in different files
      -- with the same unqualified spelling cannot collide in that index.
      let checked ← Environment.replay pending (Environment.ofKernelEnv current)
      current := checked.toKernelEnv
      for ci in data.constants do
        unless ci.isUnsafe || ci.isPartial do
          unless (current.find? ci.name).isSome do
            throw <| IO.userError s!"Missing replayed declaration {ci.name}"
      total := total + 1
      done := done.insert m
      nTheorems := nTheorems + ts
      IO.println s!"REPLAY_MODULE {m} {ts}"
      (← IO.getStdout).flush
    if left.size == localData.size then
      throw <| IO.userError "Dependency cycle or missing module"
    localData := left
  IO.println s!"REPLAY_OK {total} modules, {nTheorems} theorem entries ({duplicates} identical repeats), {ignored} unsafe/partial non-proof declarations ignored."
