import Erdos137.Cube001Row019Part000
import Erdos137.Cube001Row019Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_19_h1992 : Batch 205379 1303584 34 1 234688 :=
  batchJoin cube001_19_h1532 cube001_19_h1991

theorem cube001_19 : CubePart 205379 1303584 34 704062 :=
  batchFinish cube001_19_h1992


end Erdos137.Cube
