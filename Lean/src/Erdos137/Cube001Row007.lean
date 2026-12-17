import Erdos137.Cube001Row007Part000
import Erdos137.Cube001Row007Part001
import Erdos137.Cube001Row007Part002
import Erdos137.Cube001Row007Part003

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_7_h2266 : Batch 12167 10855972 34 1 187653 :=
  batchJoin cube001_7_h1898 cube001_7_h2265

private theorem cube001_7_h3001 : Batch 12167 10855972 34 187653 375883 :=
  batchJoin cube001_7_h2633 cube001_7_h3000

private theorem cube001_7_h3002 : Batch 12167 10855972 34 1 375883 :=
  batchJoin cube001_7_h2266 cube001_7_h3001

theorem cube001_7 : CubePart 12167 10855972 34 1127648 :=
  batchFinish cube001_7_h3002


end Erdos137.Cube
