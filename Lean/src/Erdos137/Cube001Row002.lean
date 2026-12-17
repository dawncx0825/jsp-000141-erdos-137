import Erdos137.Cube001Row002Part000
import Erdos137.Cube001Row002Part001
import Erdos137.Cube001Row002Part002
import Erdos137.Cube001Row002Part003
import Erdos137.Cube001Row002Part004

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_2_h4282 : Batch 343 157792284 34 1 81943 :=
  batchJoin cube001_2_h4115 cube001_2_h4281

private theorem cube001_2_h4617 : Batch 343 157792284 34 1 167703 :=
  batchJoin cube001_2_h4282 cube001_2_h4616

private theorem cube001_2_h5286 : Batch 343 157792284 34 1 338967 :=
  batchJoin cube001_2_h4617 cube001_2_h5285

private theorem cube001_2_h6623 : Batch 343 157792284 34 338967 681346 :=
  batchJoin cube001_2_h5954 cube001_2_h6622

private theorem cube001_2_h6624 : Batch 343 157792284 34 1 681346 :=
  batchJoin cube001_2_h5286 cube001_2_h6623

theorem cube001_2 : CubePart 343 157792284 34 2044036 :=
  batchFinish cube001_2_h6624


end Erdos137.Cube
