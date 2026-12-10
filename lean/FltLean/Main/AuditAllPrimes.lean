import FltLean.Main.EvenExponent
import FltLean.Main.PrimePower
import FltLean.Main.ModSquare
import FltLean.Main.Size
import FltLean.Main.EvenProgression
import FltLean.Main.EvenSharp
import FltLean.Main.PowSubSq
import FltLean.Main.EvenPowers
import FltLean.Main.Progression
import FltLean.Main.Eleven
import FltLean.Main.CaseIISize
import FltLean.Main.CaseISize
/-! Audit of the all-prime corollaries: even exponents, no prime powers in a solution,
and the congruences modulo p²
(main track). -/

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

#print axioms FLTElem.two_mul_dvd_of_even_exponent
#print axioms FLTElem.dvd_of_even_exponent
#print axioms FLTElem.sum_ne_prime_pow
#print axioms FLTElem.sub_eq_one_of_prime_pow
#print axioms FLTElem.abel_moeller
#print axioms FLTElem.sq_dvd_pow_sub_add
#print axioms FLTElem.sq_dvd_pow_sub_self
#print axioms FLTElem.fermat_quotient_of_solution
#print axioms FLTElem.sq_lt_of_solution
#print axioms FLTElem.three_pow_lt_two_mul
#print axioms FLTElem.mul_pow_lt_pow
#print axioms FLTElem.even_exponent_progression
#print axioms FLTElem.no_solution_of_denes
#print axioms FLTElem.TerjanianInt.key
#print axioms FLTElem.TerjanianInt.Qz_not_sq
#print axioms FLTElem.even_exponent_sharp
#print axioms FLTElem.two_mul_sq_dvd_of_even_exponent
#print axioms FLTElem.dvd_of_pow_sub_pow_eq_sq
#print axioms FLTElem.sub_eq_pow_of_pow_sub_pow_eq_sq
#print axioms FLTElem.even_exponent_powers
#print axioms FLTElem.eight_mul_sq_dvd_of_even_exponent
#print axioms FLTElem.no_progression
#print axioms FLTElem.lt_sq_of_solution
#print axioms FLTElem.Eleven.cof_eq
#print axioms FLTElem.Eleven.eleven_dvd_of_cof_eq_pow
#print axioms FLTElem.Eleven.case_one
#print axioms FLTElem.Eleven.case_two_structure
#print axioms FLTElem.Eleven.case_two_size
#print axioms FLTElem.Eleven.eleven_lower_bound
#print axioms FLTElem.case_two_size_strong
#print axioms FLTElem.case_two_size
#print axioms FLTElem.size_of_not_dvd
#print axioms FLTElem.first_case_size

#deps_modules FLTElem.two_mul_dvd_of_even_exponent
#deps_modules FLTElem.sum_ne_prime_pow
#deps_modules FLTElem.abel_moeller
#deps_modules FLTElem.sq_dvd_pow_sub_self
#deps_modules FLTElem.fermat_quotient_of_solution
#deps_modules FLTElem.sq_lt_of_solution
#deps_modules FLTElem.three_pow_lt_two_mul
#deps_modules FLTElem.mul_pow_lt_pow
#deps_modules FLTElem.even_exponent_progression
#deps_modules FLTElem.TerjanianInt.Qz_not_sq
#deps_modules FLTElem.even_exponent_sharp
#deps_modules FLTElem.dvd_of_pow_sub_pow_eq_sq
#deps_modules FLTElem.even_exponent_powers
#deps_modules FLTElem.eight_mul_sq_dvd_of_even_exponent
#deps_modules FLTElem.no_progression
#deps_modules FLTElem.lt_sq_of_solution
#deps_modules FLTElem.Eleven.cof_eq
#deps_modules FLTElem.Eleven.eleven_dvd_of_cof_eq_pow
#deps_modules FLTElem.Eleven.case_one
#deps_modules FLTElem.Eleven.case_two_structure
#deps_modules FLTElem.Eleven.case_two_size
#deps_modules FLTElem.Eleven.eleven_lower_bound
#deps_modules FLTElem.case_two_size_strong
#deps_modules FLTElem.case_two_size
#deps_modules FLTElem.size_of_not_dvd
#deps_modules FLTElem.first_case_size
