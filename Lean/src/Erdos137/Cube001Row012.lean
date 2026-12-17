import Erdos137.Cube001Row012Part000
import Erdos137.Cube001Row012Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_12_h2324 : Batch 50653 3724795 34 1 296358 :=
  batchJoin cube001_12_h1744 cube001_12_h2323

theorem cube001_12 : CubePart 50653 3724795 34 889071 :=
  batchFinish cube001_12_h2324


end Erdos137.Cube
