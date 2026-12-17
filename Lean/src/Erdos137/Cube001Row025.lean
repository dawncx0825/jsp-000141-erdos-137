import Erdos137.Cube001Row025Part000
import Erdos137.Cube001Row025Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_25_h1604 : Batch 456533 716064 34 1 205434 :=
  batchJoin cube001_25_h1202 cube001_25_h1603

theorem cube001_25 : CubePart 456533 716064 34 616299 :=
  batchFinish cube001_25_h1604


end Erdos137.Cube
