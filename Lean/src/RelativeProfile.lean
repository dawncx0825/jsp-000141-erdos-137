import OAI.NumberTheory.Beal.Spectral

namespace Erdos364.Relative
open OAI.NumberTheory.Beal

/-- The matrix part of this flag is never read by Design. The actual
flag acts through the two input forms and the coefficients hot and cold. -/
def profile (w c d : ℝ) (hw : 0 ≤ w) (hc : 0 ≤ c) (hd : d ≤ c) : Spectral.Flag :=
  ⟨1,Matrix.det_one,w,c,d,hw,hc,hd⟩

end Erdos364.Relative
