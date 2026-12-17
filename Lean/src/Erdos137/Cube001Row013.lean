import Erdos137.Cube001Row013Part000
import Erdos137.Cube001Row013Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_13_h2614 : Batch 68921 2956600 34 1 281530 :=
  batchJoin cube001_13_h2062 cube001_13_h2613

theorem cube001_13 : CubePart 68921 2956600 34 844589 :=
  batchFinish cube001_13_h2614


end Erdos137.Cube
