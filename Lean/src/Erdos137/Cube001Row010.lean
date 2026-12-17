import Erdos137.Cube001Row010Part000
import Erdos137.Cube001Row010Part001
import Erdos137.Cube001Row010Part002

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_10_h2543 : Batch 29791 5546161 34 1 161287 :=
  batchJoin cube001_10_h2226 cube001_10_h2542

private theorem cube001_10_h3178 : Batch 29791 5546161 34 1 323770 :=
  batchJoin cube001_10_h2543 cube001_10_h3177

theorem cube001_10 : CubePart 29791 5546161 34 971307 :=
  batchFinish cube001_10_h3178


end Erdos137.Cube
