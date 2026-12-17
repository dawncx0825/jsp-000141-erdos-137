import Erdos137.Cube001Row018Part000
import Erdos137.Cube001Row018Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_18_h1974 : Batch 166375 1526652 34 1 243072 :=
  batchJoin cube001_18_h1497 cube001_18_h1973

theorem cube001_18 : CubePart 166375 1526652 34 729215 :=
  batchFinish cube001_18_h1974


end Erdos137.Cube
