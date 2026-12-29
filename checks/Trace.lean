module

import Narayana
import Lean.Util.FoldConsts

public section

/-!
Inspect the actual proof-term dependencies of the plain mathematical
statement. Only project declarations are followed. External libraries
have no imports from this project. The separate audit checks the
transitive axioms, including those in external libraries.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names : NameSet := {}
  let mut projectTheorems : NameSet := {}
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if Name.isPrefixOf `Narayana m then
      for ci in data.constants do
        names := names.insert ci.name
        if let .thmInfo _ := ci then projectTheorems := projectTheorems.insert ci.name
  let mut todo : List Name := [`Narayana.in_full]
  let mut seen : NameSet := {}
  let mut nProofs := 0
  let mut nDecls := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some info := env.checked.get.find? n | throwError "Missing project declaration {n}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe dependency {n}"
    seen := seen.insert n
    nDecls := nDecls + 1
    if projectTheorems.contains n then nProofs := nProofs + 1
    for dep in info.getUsedConstantsAsSet do
      if names.contains dep && !seen.contains dep then
        todo := dep :: todo
  for i in [1:108] do
    let n := Name.str `Narayana.Word s!"checked{i}"
    unless seen.contains n do throwError "Missing row dependency {n}"
  let required := #[`Narayana.conjecture1, `Narayana.strict_all, `Narayana.strict_original,
    `Narayana.peak_positions, `Narayana.factorial_statement,
    `Narayana.strict_expand, `Narayana.P_pfaff,
    `Narayana.G_hill, `Narayana.G_strong, `Narayana.core_three,
    `Narayana.Word.checked, `Narayana.Start.small_product,
    `Narayana.Wing.Base.split, `Narayana.Wing.Base.central, `Narayana.positive_circle]
  let excluded := #[`Narayana.QinRange, `Narayana.weak_reduction, `Narayana.strict_large,
    `Narayana.from_checked_and_Qin, `Narayana.strict_from_checked_and_Qin,
    `Narayana.earlier_check, `Narayana.Check.batch_from_strict]
  for n in required do
    unless seen.contains n do throwError "Missing proof-term dependency {n}"
    logInfo m!"TRACE_USED {n}"
  for n in excluded do
    unless names.contains n do throwError "Unknown declaration in optional route {n}"
    if seen.contains n then throwError "Unexpected dependency {n}"
    logInfo m!"TRACE_UNUSED {n}"
  logInfo m!"TRACE_OK {nDecls} distinct project declarations, {nProofs} theorem names, 107 row proofs."
