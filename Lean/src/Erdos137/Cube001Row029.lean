import Erdos137.Cube001Row029Part000
import Erdos137.Cube001Row029Part001

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_29_h1572 : Batch 704969 516926 34 1 191083 :=
  batchJoin cube001_29_h1197 cube001_29_h1571

theorem cube001_29 : CubePart 704969 516926 34 573247 :=
  batchFinish cube001_29_h1572


end Erdos137.Cube
