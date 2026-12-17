import Erdos137.Cube001Row031Part000
import Erdos137.Cube001Row031Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_31_h1444 : Batch 857375 446352 34 1 184950 :=
  batchJoin cube001_31_h1082 cube001_31_h1443

theorem cube001_31 : CubePart 857375 446352 34 554849 :=
  batchFinish cube001_31_h1444


end Erdos137.Cube
