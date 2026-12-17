import Erdos137.Cube001Row009Part000
import Erdos137.Cube001Row009Part001
import Erdos137.Cube001Row009Part002

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_9_h2577 : Batch 24389 6444079 34 1 166663 :=
  batchJoin cube001_9_h2248 cube001_9_h2576

private theorem cube001_9_h3234 : Batch 24389 6444079 34 1 334748 :=
  batchJoin cube001_9_h2577 cube001_9_h3233

theorem cube001_9 : CubePart 24389 6444079 34 1004242 :=
  batchFinish cube001_9_h3234


end Erdos137.Cube
