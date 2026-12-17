import Erdos137.Cube001Row015Part000
import Erdos137.Cube001Row015Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_15_h2120 : Batch 103823 2174383 34 1 262947 :=
  batchJoin cube001_15_h1605 cube001_15_h2119

theorem cube001_15 : CubePart 103823 2174383 34 788839 :=
  batchFinish cube001_15_h2120


end Erdos137.Cube
