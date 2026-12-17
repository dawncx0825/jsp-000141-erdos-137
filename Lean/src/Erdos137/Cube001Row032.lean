import Erdos137.Cube001Row032Part000
import Erdos137.Cube001Row032Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_32_h1446 : Batch 912673 425912 34 1 183034 :=
  batchJoin cube001_32_h1087 cube001_32_h1445

theorem cube001_32 : CubePart 912673 425912 34 549100 :=
  batchFinish cube001_32_h1446


end Erdos137.Cube
