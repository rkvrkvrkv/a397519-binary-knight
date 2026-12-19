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
  for n in [`DP.Gen.collision_rate_uniform, `DP.Gen.collision_finite, `DP.Gen.almost_all, `DP.Gen.growth_cuts, `DP.Gen.Rate.numerical_all_three, `DP.Gen.ZeroRate.golden_lower, `DP.Gen.Rate.slice_bracket, `DP.Gen.Fixed.sharp, `DP.Gen.Fixed.varying_sharp, `DP.Gen.Binary.rate] do
    unless (env.find? n).isNone && (out.find? n).isSome do
      throw <| IO.userError s!"target not replayed {n}"
    IO.println s!"replayed {n}"
  IO.println s!"OK: {checked} safe declarations in {mods.length} modules over Init"
