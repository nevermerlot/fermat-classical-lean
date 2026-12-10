import FltLean.Main.QuadRec

/-! Audit of the hand proof of quadratic reciprocity and of Terjanian's theorem with no
hypothesis (main track). -/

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

#print axioms FLTElem.QR.gauss_lemma_aux
#print axioms FLTElem.QR.eisenstein_lemma_aux
#print axioms FLTElem.QR.leg_recip
#print axioms FLTElem.QR.jac_recip
#print axioms FLTElem.QR.jac_isQRSymbol
#print axioms FLTElem.terjanian
#print axioms FLTElem.terjanian_nat

#deps_modules FLTElem.QR.leg_recip
#deps_modules FLTElem.QR.jac_recip
#deps_modules FLTElem.terjanian
