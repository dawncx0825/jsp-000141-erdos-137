import Erdos137.Cube001Row001Part000
import Erdos137.Cube001Row001Part001
import Erdos137.Cube001Row001Part002
import Erdos137.Cube001Row001Part003
import Erdos137.Cube001Row001Part004
import Erdos137.Cube001Row001Part005
import Erdos137.Cube001Row001Part006
import Erdos137.Cube001Row001Part007
import Erdos137.Cube001Row001Part008
import Erdos137.Cube001Row001Part009
import Erdos137.Cube001Row001Part010
import Erdos137.Cube001Row001Part011
import Erdos137.Cube001Row001Part012
import Erdos137.Cube001Row001Part013
import Erdos137.Cube001Row001Part014

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube001_1_h2047 : Piece 125 336413832 34 7 15 0 490399 :=
  join cube001_1_h1023 cube001_1_h2046

private theorem cube001_1_h4094 : Piece 125 336413832 34 7 15 490399 980799 :=
  join cube001_1_h3070 cube001_1_h4093

private theorem cube001_1_h4095 : Piece 125 336413832 34 7 15 0 980799 :=
  join cube001_1_h2047 cube001_1_h4094

private theorem cube001_1_h6142 : Piece 125 336413832 34 7 328 0 490399 :=
  join cube001_1_h5118 cube001_1_h6141

private theorem cube001_1_h8189 : Piece 125 336413832 34 7 328 490399 980799 :=
  join cube001_1_h7165 cube001_1_h8188

private theorem cube001_1_h8190 : Piece 125 336413832 34 7 328 0 980799 :=
  join cube001_1_h6142 cube001_1_h8189

private theorem cube001_1_h8191 : Batch 125 336413832 34 2 3 :=
  batchOne (lo := 2) (fun hp h5 =>
    finish (p := 7) (r := 15) hp h5 (by decide +kernel) cube001_1_h4095 cube001_1_h8190)

private theorem cube001_1_h11924 : Batch 125 336413832 34 2 7 :=
  batchJoin cube001_1_h8191 cube001_1_h8192

private theorem cube001_1_h11925 : Batch 125 336413832 34 1 7 :=
  batchJoin cube001_1_h0 cube001_1_h11924

private theorem cube001_1_h11928 : Batch 125 336413832 34 1 10 :=
  batchJoin cube001_1_h11925 cube001_1_h11927

private theorem cube001_1_h11934 : Batch 125 336413832 34 1 21 :=
  batchJoin cube001_1_h11928 cube001_1_h11933

private theorem cube001_1_h11946 : Batch 125 336413832 34 1 2076 :=
  batchJoin cube001_1_h11934 cube001_1_h11945

private theorem cube001_1_h11971 : Batch 125 336413832 34 1 8476 :=
  batchJoin cube001_1_h11946 cube001_1_h11970

private theorem cube001_1_h12020 : Batch 125 336413832 34 1 21020 :=
  batchJoin cube001_1_h11971 cube001_1_h12019

private theorem cube001_1_h12119 : Batch 125 336413832 34 1 46364 :=
  batchJoin cube001_1_h12020 cube001_1_h12118

private theorem cube001_1_h12317 : Batch 125 336413832 34 1 97052 :=
  batchJoin cube001_1_h12119 cube001_1_h12316

private theorem cube001_1_h12713 : Batch 125 336413832 34 1 198428 :=
  batchJoin cube001_1_h12317 cube001_1_h12712

private theorem cube001_1_h13504 : Batch 125 336413832 34 198428 401180 :=
  batchJoin cube001_1_h13108 cube001_1_h13503

private theorem cube001_1_h13505 : Batch 125 336413832 34 1 401180 :=
  batchJoin cube001_1_h12713 cube001_1_h13504

private theorem cube001_1_h14295 : Batch 125 336413832 34 401180 603676 :=
  batchJoin cube001_1_h13899 cube001_1_h14294

private theorem cube001_1_h15086 : Batch 125 336413832 34 603676 806179 :=
  batchJoin cube001_1_h14690 cube001_1_h15085

private theorem cube001_1_h15087 : Batch 125 336413832 34 401180 806179 :=
  batchJoin cube001_1_h14295 cube001_1_h15086

private theorem cube001_1_h15088 : Batch 125 336413832 34 1 806179 :=
  batchJoin cube001_1_h13505 cube001_1_h15087

theorem cube001_1 : CubePart 125 336413832 34 2418536 :=
  batchFinish cube001_1_h15088


end Erdos137.Cube
