import Erdos137.Cube001Row028Part000
import Erdos137.Cube001Row028Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_28_h1526 : Batch 614125 573276 34 1 195528 :=
  batchJoin cube001_28_h1144 cube001_28_h1525

theorem cube001_28 : CubePart 614125 573276 34 586581 :=
  batchFinish cube001_28_h1526


end Erdos137.Cube
