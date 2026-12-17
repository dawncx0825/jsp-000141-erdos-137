import Erdos137.Cube101Row000Part000
import Erdos137.Cube101Row000Part001
import Erdos137.Cube101Row000Part002
import Erdos137.Cube101Row000Part003
import Erdos137.Cube101Row000Part004
import Erdos137.Cube101Row000Part005
import Erdos137.Cube101Row000Part006
import Erdos137.Cube101Row000Part007
import Erdos137.Cube101Row000Part008
import Erdos137.Cube101Row000Part009
import Erdos137.Cube101Row000Part010
import Erdos137.Cube101Row000Part011
import Erdos137.Cube101Row000Part012
import Erdos137.Cube101Row000Part013
import Erdos137.Cube101Row000Part014

namespace Erdos137.Cube
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem cube101_0_h2047 : Piece 2 1368549052 34 11 293 0 514106 :=
  join cube101_0_h1023 cube101_0_h2046

private theorem cube101_0_h4094 : Piece 2 1368549052 34 11 293 514106 1028212 :=
  join cube101_0_h3070 cube101_0_h4093

private theorem cube101_0_h4095 : Piece 2 1368549052 34 11 293 0 1028212 :=
  join cube101_0_h2047 cube101_0_h4094

private theorem cube101_0_h6142 : Piece 2 1368549052 34 11 1038 0 514106 :=
  join cube101_0_h5118 cube101_0_h6141

private theorem cube101_0_h8189 : Piece 2 1368549052 34 11 1038 514106 1028212 :=
  join cube101_0_h7165 cube101_0_h8188

private theorem cube101_0_h8190 : Piece 2 1368549052 34 11 1038 0 1028212 :=
  join cube101_0_h6142 cube101_0_h8189

private theorem cube101_0_h8191 : Batch 2 1368549052 34 3 4 :=
  batchOne (lo := 3) (fun hp h5 =>
    finish (p := 11) (r := 293) hp h5 (by decide +kernel) cube101_0_h4095 cube101_0_h8190)

private theorem cube101_0_h17133 : Batch 2 1368549052 34 1 4 :=
  batchJoin cube101_0_h0 cube101_0_h8191

private theorem cube101_0_h12287 : Batch 2 1368549052 34 5 6 :=
  batchOne (lo := 5) (fun hp h5 =>
    finish (p := 17) (r := 1746) hp h5 (by decide +kernel) cube101_0_h10239 cube101_0_h12286)

private theorem cube101_0_h17134 : Batch 2 1368549052 34 4 6 :=
  batchJoin cube101_0_h8192 cube101_0_h12287

private theorem cube101_0_h17135 : Batch 2 1368549052 34 1 6 :=
  batchJoin cube101_0_h17133 cube101_0_h17134

private theorem cube101_0_h17138 : Batch 2 1368549052 34 6 15 :=
  batchJoin cube101_0_h17136 cube101_0_h17137

private theorem cube101_0_h17139 : Batch 2 1368549052 34 1 15 :=
  batchJoin cube101_0_h17135 cube101_0_h17138

private theorem cube101_0_h17147 : Batch 2 1368549052 34 1 28 :=
  batchJoin cube101_0_h17139 cube101_0_h17146

private theorem cube101_0_h17163 : Batch 2 1368549052 34 1 1070 :=
  batchJoin cube101_0_h17147 cube101_0_h17162

private theorem cube101_0_h17195 : Batch 2 1368549052 34 1 9262 :=
  batchJoin cube101_0_h17163 cube101_0_h17194

private theorem cube101_0_h17259 : Batch 2 1368549052 34 1 25646 :=
  batchJoin cube101_0_h17195 cube101_0_h17258

private theorem cube101_0_h17387 : Batch 2 1368549052 34 1 58414 :=
  batchJoin cube101_0_h17259 cube101_0_h17386

private theorem cube101_0_h17643 : Batch 2 1368549052 34 1 123950 :=
  batchJoin cube101_0_h17387 cube101_0_h17642

private theorem cube101_0_h18156 : Batch 2 1368549052 34 1 255278 :=
  batchJoin cube101_0_h17643 cube101_0_h18155

private theorem cube101_0_h19181 : Batch 2 1368549052 34 255278 517682 :=
  batchJoin cube101_0_h18668 cube101_0_h19180

private theorem cube101_0_h19182 : Batch 2 1368549052 34 1 517682 :=
  batchJoin cube101_0_h18156 cube101_0_h19181

theorem cube101_0 : CubePart 2 1368549052 34 1553043 :=
  batchFinish cube101_0_h19182


end Erdos137.Cube
