import UpChebGround
import UpChebCounts
import UpChebInterval
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates
/- Two upstream proof nodes are used here, in the version pinned in
   scripts/cheb-build.py. No local field theory or analytic axioms. -/
namespace Erdos137.PrimeSplit
open NumberField Filter Finset OAI.NumberTheory.Transcendence Arith Arith.Local
open PeriodRelations.Frobenius
open scoped Classical
noncomputable section

theorem distribution (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :
    Distribution E := by
  letI : CFT.Reciprocity := CFT.Reciprocity.assembled
  letI : Thesis.LTheory.{0} := Thesis.LTheory.assembled
  let ι : E →ₐ[ℚ] qbar := IsAlgClosed.lift
  choose fr hfr using (fun v : FinPlace ground => frobs_nonempty v)
  intro a
  have ht := geo_twists ι fr hfr
  have hm := twisted_mean (quotient ι) (quotient_onto ι) (quotient_open ι)
    fr hfr a⁻¹ (share a) (ht.mono (fun p hp => hp a))
  exact mass_limit hm (fun p => (share_bound a p).1) (fun p => (share_bound a p).2)

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.distribution
