import Lean

open Lean Elab

/-- Read the actual macro expansion and the original range of its sum symbol. -/
private def finiteSumRange? (i : MacroExpansionInfo) : Option (Nat × Nat) := do
  guard (i.stx.getKind == `BigOperators.bigsum)
  let .atom (.original _ a _ b) "∑" := i.stx[0] | none
  guard (i.output.getKind == `Lean.Parser.Term.app)
  let .ident _ _ _ [.decl `Finset.sum []] := i.output[0] | none
  return (a.byteIdx, b.byteIdx)

private partial def sumRanges (t : InfoTree) (ranges : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  match t with
  | .context _ child => return sumRanges child ranges
  | .hole _ => return ranges
  | .node info children =>
    let mut acc := ranges
    if let .ofMacroExpansionInfo expansion := info then
      if let some range := finiteSumRange? expansion then acc := acc.push range
    for child in children do acc := sumRanges child acc
    return acc

/-- Run the source with its declared imports, original parser scopes and macro rules. -/
unsafe def main (args : List String) : IO Unit := do
  let [file, modName, outFile] := args
    | throw (IO.userError "Usage: notation-collect SOURCE MODULE OUTPUT.json")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let contents ← IO.FS.readFile file
  let ctx := Parser.mkInputContext contents file
  let (header, ps, msgs) ← Parser.parseHeader ctx
  let opts : Options := ({} : Options).setBool `autoImplicit false
  let level := if HeaderSyntax.isModule header then .server else .private
  let env ← importModules (headerToImports header) opts (loadExts := true) (level := level)
  let env := env.setMainModule modName.toName
  let state ← IO.processCommands ctx ps (Command.mkState env msgs opts)
  if state.commandState.messages.hasErrors then
    for m in state.commandState.messages.toArray do IO.eprintln (← m.toString)
    throw (IO.userError s!"Lean reported an error in {modName}")
  let mut ranges := #[]
  for t in state.commandState.infoState.trees do ranges := sumRanges t ranges
  IO.FS.writeFile outFile (toJson ranges).compress
