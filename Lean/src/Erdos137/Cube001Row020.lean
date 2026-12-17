import Erdos137.Cube001Row020Part000
import Erdos137.Cube001Row020Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_20_h1978 : Batch 226981 1209384 34 1 230809 :=
  batchJoin cube001_20_h1525 cube001_20_h1977

theorem cube001_20 : CubePart 226981 1209384 34 692424 :=
  batchFinish cube001_20_h1978


end Erdos137.Cube
