import Erdos137.Cube001Row011Part000
import Erdos137.Cube001Row011Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_11_h2438 : Batch 42875 4220882 34 1 304707 :=
  batchJoin cube001_11_h1840 cube001_11_h2437

theorem cube001_11 : CubePart 42875 4220882 34 914120 :=
  batchFinish cube001_11_h2438


end Erdos137.Cube
