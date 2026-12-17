import Erdos137.Cube001Row023Part000
import Erdos137.Cube001Row023Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_23_h1734 : Batch 357911 859458 34 1 213938 :=
  batchJoin cube001_23_h1315 cube001_23_h1733

theorem cube001_23 : CubePart 357911 859458 34 641812 :=
  batchFinish cube001_23_h1734


end Erdos137.Cube
