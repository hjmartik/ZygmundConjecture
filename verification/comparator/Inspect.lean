import Lean
import Zygmund.Statements

open Lean

private def specificationModules : Array String := #[
  "Zygmund.Definitions.Dyadic",
  "Zygmund.Definitions.Geometry",
  "Zygmund.Definitions.LabelCounts",
  "Zygmund.Definitions.Maximal",
  "Zygmund.Definitions.SideLengths",
  "Zygmund.Definitions.StandardGrid",
  "Zygmund.Definitions.Weights",
  "Zygmund.Specification",
  "Zygmund.Specification.ConcreteDependentSideExamples",
  "Zygmund.Specification.ContinuousTransfer",
  "Zygmund.Specification.Counting",
  "Zygmund.Specification.CountingOverlap",
  "Zygmund.Specification.CountingReduction",
  "Zygmund.Specification.DensityFibres",
  "Zygmund.Specification.DensityStops",
  "Zygmund.Specification.DependentSideExamples",
  "Zygmund.Specification.DependentSides",
  "Zygmund.Specification.DyadicContainment",
  "Zygmund.Specification.DyadicSideLengths",
  "Zygmund.Specification.FixedFamily",
  "Zygmund.Specification.GraphAndCountingStatements",
  "Zygmund.Specification.Lacunary",
  "Zygmund.Specification.LacunaryCounting",
  "Zygmund.Specification.Main.Counting",
  "Zygmund.Specification.Main.DependentSides",
  "Zygmund.Specification.Main.Lacunary",
  "Zygmund.Specification.Main.Monotone",
  "Zygmund.Specification.Main.SignedDyadic",
  "Zygmund.Specification.Main.WeaklyIncomparable",
  "Zygmund.Specification.Main.ZygmundAndRey",
  "Zygmund.Specification.Martingale",
  "Zygmund.Specification.MartingaleDensityAndLacunary",
  "Zygmund.Specification.Monotone",
  "Zygmund.Specification.PrescribedCover",
  "Zygmund.Specification.Projection",
  "Zygmund.Specification.ProjectionConsequences",
  "Zygmund.Specification.SignedDyadic",
  "Zygmund.Specification.Slicing",
  "Zygmund.Specification.SupportingStatements",
  "Zygmund.Specification.WeaklyIncomparable",
  "Zygmund.Specification.WeightedComparison",
  "Zygmund.Specification.ZygmundAndRey",
  "Zygmund.Statements",
  "Zygmund.Statements.Counting",
  "Zygmund.Statements.FiniteLabelConstructions",
  "Zygmund.Statements.FiniteLabels",
  "Zygmund.Statements.IntegerPowers",
  "Zygmund.Statements.MainStatements",
  "Zygmund.Statements.NamedStatements",
  "Zygmund.Statements.StrongGrowth",
  "Zygmund.Statements.SupportingEstimates"]

private def withinSpec (env : Environment) (name : Name) : Bool :=
  (env.getModuleIdxFor? name).any fun idx =>
    let moduleName := env.header.moduleNames[idx.toNat]!.toString
    specificationModules.contains moduleName

private def inspectEdition : MetaM Unit := do
  let env ← getEnv
  let mut output := #[]
  for (name, info) in env.constants.toList do
    if !withinSpec env name then continue
    let some idx := env.getModuleIdxFor? name | continue
    let mut refs := info.getUsedConstantsAsSet
    if let .inductInfo inductiveInfo := info then
      for ctor in inductiveInfo.ctors do refs := refs.insert ctor
    if let some structureInfo := getStructureInfo? env name then
      for field in structureInfo.fieldNames do refs := refs.insert (name ++ field)
    let deps := (refs.toList.filter fun n => n != name && withinSpec env n).map Name.toString
    let axioms ← collectAxioms name
    output := output.push <| Json.mkObj [
      ("name", toJson name.toString), ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("type", toJson (reprStr info.type)), ("value", toJson (info.value?.map reprStr)),
      ("projectReferences", toJson (deps.mergeSort (· ≤ ·))),
      ("axioms", toJson ((axioms.toList.map Name.toString).mergeSort (· ≤ ·)))]
  IO.FS.writeFile "environment.json" (Json.arr output).compress

#eval inspectEdition
