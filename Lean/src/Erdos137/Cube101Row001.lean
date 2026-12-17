import Erdos137.Cube101Row001Part000
import Erdos137.Cube101Row001Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube101_1_h3004 : Batch 250 36608156 34 1 114446 :=
  batchJoin cube101_1_h2775 cube101_1_h3003

private theorem cube101_1_h3462 : Batch 250 36608156 34 1 231515 :=
  batchJoin cube101_1_h3004 cube101_1_h3461

theorem cube101_1 : CubePart 250 36608156 34 694542 :=
  batchFinish cube101_1_h3462


end Erdos137.Cube
