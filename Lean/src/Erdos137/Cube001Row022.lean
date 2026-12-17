import Erdos137.Cube001Row022Part000
import Erdos137.Cube001Row022Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_22_h1720 : Batch 300763 979237 34 1 220232 :=
  batchJoin cube001_22_h1289 cube001_22_h1719

theorem cube001_22 : CubePart 300763 979237 34 660693 :=
  batchFinish cube001_22_h1720


end Erdos137.Cube
