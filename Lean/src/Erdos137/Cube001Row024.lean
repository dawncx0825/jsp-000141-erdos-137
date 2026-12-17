import Erdos137.Cube001Row024Part000
import Erdos137.Cube001Row024Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_24_h1690 : Batch 389017 807383 34 1 210987 :=
  batchJoin cube001_24_h1276 cube001_24_h1689

theorem cube001_24 : CubePart 389017 807383 34 632959 :=
  batchFinish cube001_24_h1690


end Erdos137.Cube
