import Erdos137.Cube101Row002Part000
import Erdos137.Cube101Row002Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube101_2_h3306 : Batch 686 17170770 34 1 97032 :=
  batchJoin cube101_2_h3113 cube101_2_h3305

private theorem cube101_2_h3692 : Batch 686 17170770 34 1 195666 :=
  batchJoin cube101_2_h3306 cube101_2_h3691

theorem cube101_2 : CubePart 686 17170770 34 586995 :=
  batchFinish cube101_2_h3692


end Erdos137.Cube
