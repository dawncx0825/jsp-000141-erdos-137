import Erdos137.Cube001Row003Part000
import Erdos137.Cube001Row003Part001
import Erdos137.Cube001Row003Part002
import Erdos137.Cube001Row003Part003
import Erdos137.Cube001Row003Part004
import Erdos137.Cube001Row003Part005
import Erdos137.Cube001Row003Part006
import Erdos137.Cube001Row003Part007

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_3_h2046 : Piece 1331 57071963 34 5 48 0 456576 :=
  join cube001_3_h1022 cube001_3_h2045

private theorem cube001_3_h4093 : Piece 1331 57071963 34 5 77 0 456576 :=
  join cube001_3_h3069 cube001_3_h4092

private theorem cube001_3_h4094 : Batch 1331 57071963 34 1 2 :=
  batchOne (lo := 1) (fun hp h5 =>
    finish (p := 5) (r := 48) hp h5 (by decide +kernel) cube001_3_h2046 cube001_3_h4093)

private theorem cube001_3_h6323 : Batch 1331 57071963 34 1 7 :=
  batchJoin cube001_3_h4094 cube001_3_h4095

private theorem cube001_3_h6325 : Batch 1331 57071963 34 1 10 :=
  batchJoin cube001_3_h6323 cube001_3_h6324

private theorem cube001_3_h6329 : Batch 1331 57071963 34 1 15 :=
  batchJoin cube001_3_h6325 cube001_3_h6328

private theorem cube001_3_h6337 : Batch 1331 57071963 34 1 1808 :=
  batchJoin cube001_3_h6329 cube001_3_h6336

private theorem cube001_3_h6354 : Batch 1331 57071963 34 1 6160 :=
  batchJoin cube001_3_h6337 cube001_3_h6353

private theorem cube001_3_h6387 : Batch 1331 57071963 34 1 14608 :=
  batchJoin cube001_3_h6354 cube001_3_h6386

private theorem cube001_3_h6454 : Batch 1331 57071963 34 1 31760 :=
  batchJoin cube001_3_h6387 cube001_3_h6453

private theorem cube001_3_h6587 : Batch 1331 57071963 34 1 65808 :=
  batchJoin cube001_3_h6454 cube001_3_h6586

private theorem cube001_3_h6854 : Batch 1331 57071963 34 1 134160 :=
  batchJoin cube001_3_h6587 cube001_3_h6853

private theorem cube001_3_h7387 : Batch 1331 57071963 34 1 270608 :=
  batchJoin cube001_3_h6854 cube001_3_h7386

private theorem cube001_3_h8453 : Batch 1331 57071963 34 270608 543526 :=
  batchJoin cube001_3_h7919 cube001_3_h8452

private theorem cube001_3_h8454 : Batch 1331 57071963 34 1 543526 :=
  batchJoin cube001_3_h7387 cube001_3_h8453

theorem cube001_3 : CubePart 1331 57071963 34 1630576 :=
  batchFinish cube001_3_h8454


end Erdos137.Cube
