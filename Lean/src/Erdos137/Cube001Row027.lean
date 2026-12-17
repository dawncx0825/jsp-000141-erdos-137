import Erdos137.Cube001Row027Part000
import Erdos137.Cube001Row027Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_27_h1562 : Batch 571787 604826 34 1 197869 :=
  batchJoin cube001_27_h1174 cube001_27_h1561

theorem cube001_27 : CubePart 571787 604826 34 593606 :=
  batchFinish cube001_27_h1562


end Erdos137.Cube
