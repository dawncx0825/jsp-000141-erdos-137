import Erdos137.Cube001Row030Part000
import Erdos137.Cube001Row030Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_30_h1508 : Batch 753571 491714 34 1 188972 :=
  batchJoin cube001_30_h1138 cube001_30_h1507

theorem cube001_30 : CubePart 753571 491714 34 566913 :=
  batchFinish cube001_30_h1508


end Erdos137.Cube
