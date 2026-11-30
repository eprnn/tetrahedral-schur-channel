import NamedComparison
import PaddedDiamond
import ThresholdTensor
import CollectiveNearest
import AllNoiseBounds
import FixedMarginal.ThirdUseBracket
import FixedMarginal.ThirdUseUpper
import FixedMarginal.ThirdUseRationalUpper
import FixedMarginal.DiamondUniqueness
import Lean.Util.CollectAxioms

/-! Check the transitive axiom set of every imported project declaration. -/

open Lean Elab Command

set_option maxRecDepth 65536
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let additionalModules := #[
    "AllNoiseBounds",
    "ChannelCompact",
    "ChannelEffects",
    "ChannelFinalBridge",
    "ChannelPadding",
    "CollectiveGram",
    "IntegrationCheck",
    "NamedComparison",
    "PaddedDiamond",
    "PhaseMixtureRecovery",
    "ThresholdTensor",
    "CollectiveClassification",
    "CollectiveNearest",
    "CollectiveOrbitRigidity",
    "CollectiveTwoUseEquality",
  ]
  let belongs := fun (moduleName : Name) =>
    (Name.mkSimple "FixedMarginal").isPrefixOf moduleName ||
      additionalModules.contains moduleName.toString
  let projectModules := moduleNames.filter belongs
  if projectModules.size != 56 then
    throwError "Expected 56 imported project modules, found {projectModules.size}"
  let mut declarations : Array Name := #[]
  let mut theorems : Nat := 0
  let mut directAxioms : Array Name := #[]
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if belongs moduleNames[idx.toNat]! then
        declarations := declarations.push name
        match info with
        | .axiomInfo _ => directAxioms := directAxioms.push name
        | .thmInfo _ => theorems := theorems + 1
        | _ => pure ()
  let (_, state) := ((declarations.forM CollectAxioms.collect).run env).run {}
  let axioms := state.axioms.qsort Name.quickLt
  let allowed := #[Name.mkSimple "propext", Name.str (Name.mkSimple "Classical") "choice",
    Name.str (Name.mkSimple "Quot") "sound"]
  IO.println s!"Project modules: {projectModules.size}"
  IO.println s!"Project declarations: {declarations.size}"
  IO.println s!"Project theorems: {theorems}"
  IO.println s!"Direct project axioms: {directAxioms}"
  IO.println s!"Transitive axioms: {axioms}"
  if theorems == 0 || !directAxioms.isEmpty || axioms.any (fun name => !allowed.contains name) then
    throwError "Unexpected project axiom dependencies"
