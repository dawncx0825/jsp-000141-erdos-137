import Erdos137.Cube001Row014Part000
import Erdos137.Cube001Row014Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_14_h2188 : Batch 79507 2656148 34 1 274905 :=
  batchJoin cube001_14_h1649 cube001_14_h2187

theorem cube001_14 : CubePart 79507 2656148 34 824713 :=
  batchFinish cube001_14_h2188


end Erdos137.Cube
