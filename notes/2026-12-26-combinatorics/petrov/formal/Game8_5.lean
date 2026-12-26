import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game8_5
theorem start : Win 8 5 (initial 8 5) := by
  exact moveCols [41, 37, 138, 14] (by decide) (endgame 3 2 (by decide))
#print axioms start
end Ribbon.Game8_5
