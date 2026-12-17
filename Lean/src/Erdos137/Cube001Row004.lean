import Erdos137.Cube001Row004Part000
import Erdos137.Cube001Row004Part001
import Erdos137.Cube001Row004Part002
import Erdos137.Cube001Row004Part003
import Erdos137.Cube001Row004Part004

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_4_h3633 : Batch 2197 39190771 34 1 60427 :=
  batchJoin cube001_4_h3510 cube001_4_h3632

private theorem cube001_4_h3878 : Batch 2197 39190771 34 1 123147 :=
  batchJoin cube001_4_h3633 cube001_4_h3877

private theorem cube001_4_h4369 : Batch 2197 39190771 34 1 248843 :=
  batchJoin cube001_4_h3878 cube001_4_h4368

private theorem cube001_4_h5349 : Batch 2197 39190771 34 248843 499971 :=
  batchJoin cube001_4_h4858 cube001_4_h5348

private theorem cube001_4_h5350 : Batch 2197 39190771 34 1 499971 :=
  batchJoin cube001_4_h4369 cube001_4_h5349

theorem cube001_4 : CubePart 2197 39190771 34 1499912 :=
  batchFinish cube001_4_h5350


end Erdos137.Cube
