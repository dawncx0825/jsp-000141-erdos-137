import Erdos137.Cube001Row006Part000
import Erdos137.Cube001Row006Part001
import Erdos137.Cube001Row006Part002
import Erdos137.Cube001Row006Part003
import Erdos137.Cube001Row006Part004

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_6_h4448 : Batch 6859 16686327 34 1 24072 :=
  batchJoin cube001_6_h4397 cube001_6_h4447

private theorem cube001_6_h4549 : Batch 6859 16686327 34 1 49928 :=
  batchJoin cube001_6_h4448 cube001_6_h4548

private theorem cube001_6_h4752 : Batch 6859 16686327 34 1 101896 :=
  batchJoin cube001_6_h4549 cube001_6_h4751

private theorem cube001_6_h5158 : Batch 6859 16686327 34 1 205832 :=
  batchJoin cube001_6_h4752 cube001_6_h5157

private theorem cube001_6_h5969 : Batch 6859 16686327 34 205832 413561 :=
  batchJoin cube001_6_h5563 cube001_6_h5968

private theorem cube001_6_h5970 : Batch 6859 16686327 34 1 413561 :=
  batchJoin cube001_6_h5158 cube001_6_h5969

theorem cube001_6 : CubePart 6859 16686327 34 1240682 :=
  batchFinish cube001_6_h5970


end Erdos137.Cube
