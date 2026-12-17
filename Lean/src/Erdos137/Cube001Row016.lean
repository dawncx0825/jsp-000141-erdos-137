import Erdos137.Cube001Row016Part000
import Erdos137.Cube001Row016Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_16_h2148 : Batch 117649 1979771 34 1 257525 :=
  batchJoin cube001_16_h1643 cube001_16_h2147

theorem cube001_16 : CubePart 117649 1979771 34 772572 :=
  batchFinish cube001_16_h2148


end Erdos137.Cube
