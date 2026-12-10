import FltLean.Main.Three

/-! Diagnostic: which declarations pull flagged modules into a theorem's dependency closure. -/

open Lean Elab Command in
elab "#trace_flag " id:ident pat:str : command => do
  let env ← getEnv
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let modOf (c : Name) : String :=
    match env.getModuleIdxFor? c with
    | some i => toString env.header.moduleNames[i.toNat]!
    | none => "<this file>"
  let flagged (c : Name) : Bool := ((modOf c).splitOn pat.getString).length > 1
  let mut seen : NameSet := {}
  let mut stack : Array (Name × Name) := #[(n, n)]
  let mut out : Array String := #[]
  while !stack.isEmpty do
    let (c, par) := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if flagged c && !flagged par then
      out := out.push s!"EDGE {par} [{modOf par}] -> {c} [{modOf c}]"
    if let some ci := env.find? c then
      let mut cs := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then cs := cs ++ v.getUsedConstants
      if let .inductInfo i := ci then cs := cs ++ i.ctors.toArray
      for d in cs do
        if !seen.contains d then stack := stack.push (d, c)
  for l in out do IO.println l

#trace_flag FLTElem.Three.fermat_three_nat "RingTheory.Ideal"

open Lean Elab Command in
elab "#closure_names " id:ident pat:str : command => do
  let env ← getEnv
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[n]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      let mut cs := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then cs := cs ++ v.getUsedConstants
      if let .inductInfo i := ci then cs := cs ++ i.ctors.toArray
      for d in cs do
        if !seen.contains d then stack := stack.push d
  let hits := seen.toList.filter fun c => ((toString c).splitOn pat.getString).length > 1
  IO.println s!"CLOSURE {n}: {seen.size} constants; names containing \"{pat.getString}\": {hits}"
  IO.println s!"fermatLastTheoremThree declared in environment: {env.contains `fermatLastTheoremThree}"

#closure_names FLTElem.Three.fermat_three_nat "ermatLastTheorem"
#closure_names FLTElem.Three.fermat_three_nat "yclotomic"
#closure_names FLTElem.Three.fermat_three_nat "Eisenstein"
#closure_names FLTElem.Three.fermat_three_nat "IsPrimitiveRoot"
