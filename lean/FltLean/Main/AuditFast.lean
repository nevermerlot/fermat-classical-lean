import FltLean.Main.Summary
import FltLean.Main.LegendreClean
import FltLean.Main.CaseII
import FltLean.Main.Eisenstein
import FltLean.Main.Root11

/-! Audit of the theorems added on 2026-12-02 (fast Case I certificates, Legendre, second case,
Eisenstein pairs, units for the eleventh root of 2). -/

open Lean Elab Command in
elab "#deps_modules " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[n]
  let mut novalue := 0
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      let mut cs := ci.type.getUsedConstants
      match ci.value? (allowOpaque := true) with
      | some v => cs := cs ++ v.getUsedConstants
      | none => if ci matches .thmInfo _ then novalue := novalue + 1
      if let .inductInfo i := ci then cs := cs ++ i.ctors.toArray
      for d in cs do
        if !seen.contains d then stack := stack.push d
  let mut mods : NameSet := {}
  for c in seen do
    if let some i := env.getModuleIdxFor? c then
      mods := mods.insert env.header.moduleNames[i.toNat]!
  IO.println s!"DEPS {n} constants={seen.size} theorems_without_visible_proof={novalue}"
  for m in mods do IO.println s!"USED {n} {m}"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do IO.println s!"IMPORT {m}"


#print axioms FLTElem.Fast.caseI
#print axioms FLTElem.counterexample_shape
#print axioms FLTElem.sq_dvd_of_solution
#print axioms FLTElem.aux_dvd_of_solution
#print axioms FLTElem.pow_dvd_add_of_dvd
#print axioms FLTElem.LegendreClean.caseI_legendre
#print axioms FLTElem.abel_second_case
#print axioms FLTElem.sq_dvd_of_dvd
#print axioms FLTElem.prime_dvd_cof
#print axioms FLTElem.Eisenstein.sum_epow
#print axioms FLTElem.Root11.factor
#print axioms FLTElem.Root11.unit5
#print axioms FLTElem.prime_of_pocklington

#deps_modules FLTElem.Fast.caseI
#deps_modules FLTElem.counterexample_shape
#deps_modules FLTElem.sq_dvd_of_solution
#deps_modules FLTElem.aux_dvd_of_solution
#deps_modules FLTElem.pow_dvd_add_of_dvd
#deps_modules FLTElem.LegendreClean.caseI_legendre
#deps_modules FLTElem.abel_second_case
#deps_modules FLTElem.sq_dvd_of_dvd
#deps_modules FLTElem.prime_dvd_cof
#deps_modules FLTElem.Eisenstein.sum_epow
