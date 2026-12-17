import Erdos137.Cube001Row021Part000
import Erdos137.Cube001Row021Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_21_h1756 : Batch 274625 1048337 34 1 223594 :=
  batchJoin cube001_21_h1318 cube001_21_h1755

theorem cube001_21 : CubePart 274625 1048337 34 670780 :=
  batchFinish cube001_21_h1756


end Erdos137.Cube
