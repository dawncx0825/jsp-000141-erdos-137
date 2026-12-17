import Erdos137.Cube001Row017Part000
import Erdos137.Cube001Row017Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_17_h1944 : Batch 148877 1659341 34 1 247616 :=
  batchJoin cube001_17_h1459 cube001_17_h1943

theorem cube001_17 : CubePart 148877 1659341 34 742847 :=
  batchFinish cube001_17_h1944


end Erdos137.Cube
