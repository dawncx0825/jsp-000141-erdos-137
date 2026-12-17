import Erdos137.Cube001Row005Part000
import Erdos137.Cube001Row005Part001
import Erdos137.Cube001Row005Part002
import Erdos137.Cube001Row005Part003

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_5_h3354 : Batch 4913 21431189 34 1 217611 :=
  batchJoin cube001_5_h2925 cube001_5_h3353

private theorem cube001_5_h4211 : Batch 4913 21431189 34 217611 437212 :=
  batchJoin cube001_5_h3782 cube001_5_h4210

private theorem cube001_5_h4212 : Batch 4913 21431189 34 1 437212 :=
  batchJoin cube001_5_h3354 cube001_5_h4211

theorem cube001_5 : CubePart 4913 21431189 34 1311635 :=
  batchFinish cube001_5_h4212


end Erdos137.Cube
