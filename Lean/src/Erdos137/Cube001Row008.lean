import Erdos137.Cube001Row008Part000
import Erdos137.Cube001Row008Part001
import Erdos137.Cube001Row008Part002

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_8_h2164 : Batch 15625 8998939 34 1 179974 :=
  batchJoin cube001_8_h1811 cube001_8_h2163

private theorem cube001_8_h2870 : Batch 15625 8998939 34 1 360535 :=
  batchJoin cube001_8_h2164 cube001_8_h2869

theorem cube001_8 : CubePart 15625 8998939 34 1081602 :=
  batchFinish cube001_8_h2870


end Erdos137.Cube
