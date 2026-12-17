import Erdos137.Cube001Row026Part000
import Erdos137.Cube001Row026Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_26_h1648 : Batch 493039 675920 34 1 202817 :=
  batchJoin cube001_26_h1251 cube001_26_h1647

theorem cube001_26 : CubePart 493039 675920 34 608448 :=
  batchFinish cube001_26_h1648


end Erdos137.Cube
