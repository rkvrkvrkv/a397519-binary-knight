import Lean.Replay
import Lean.Util.Path

/- Replay the project declarations over Init in a separate environment.
   This uses the same Lean kernel, not an external proof checker. -/
open Lean

def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Init}] {}
  let mut newcs : Std.HashMap Name ConstantInfo := {}
  let mut checked := 0
  for s in mods do
    let (md, _) ← readModuleData (← findOLean (Name.mkSimple s))
    for c in md.constants do
      if let .axiomInfo _ := c then if !c.isUnsafe && !c.isPartial then throw <| IO.userError s!"unexpected axiom {c.name}"
      if newcs.contains c.name then throw <| IO.userError s!"duplicate declaration {c.name}"
      newcs := newcs.insert c.name c
      if !c.isUnsafe && !c.isPartial then checked := checked + 1
  let out ← Lean.Environment.replay newcs env
  for n in [`DP.collision_rate, `DP.loss_rate, `DP.almost_all, `DP.little_o, `DP.Digital.no_square, `DP.squareCount_zero, `DP.Digital.square_classification, `DP.Digital.ternary_family] do
    unless (env.find? n).isNone && (out.find? n).isSome do
      throw <| IO.userError s!"target not replayed {n}"
    IO.println s!"replayed {n}"
  IO.println s!"OK: {checked} safe declarations in {mods.length} modules over Init"
