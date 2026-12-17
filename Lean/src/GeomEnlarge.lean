import GeomPacket
import GeomPull

namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField Erdos364.Stability Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Real
open Erdos137.Scalar
open scoped Classical
noncomputable section

section enlarge

variable {K : Type} [Field K] [NumberField K] {r q ζ : K}
    [IsTotallyReal (base r)] [IsTotallyComplex (point r q)] [IsGalois (base r) (point r q)]
    {L : Type} [Field L] [NumberField L] [Algebra (base r) L] [Algebra (point r q) L]
    [IsScalarTower (base r) (point r q) L] [IsGalois (base r) L] [IsTotallyComplex L]

/-- Feeding a presentation constructed upstairs to the original packet.
The finite-place terms are now over L; the flag heights equal log(2)/2,
and the inverse marks are evaluated with the pulled-back metric. -/
theorem packetOfEnlargement (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0) {n m : ℕ}
    (i : FinitePlace (point r q) → Fin 12) {T : Profile} {ε : ℝ}
    (A : FrameData m (Module.finrank (base r) L) (pivotSum L n) (contactSum L n)
      (chargeSum L n) (∫ x : ℝ, Mixed.profile x ^ 2)
      (∑ g : Gal(L/(base r)), (79/50)*upMark q ζ g) (edgeVolume (base r) L) ε T) :
    Nonempty (PacketAt ζ hr n i T ε (Module.finrank (point r q) L) m) := by
  let j := algebraMap (point r q) L
  unfold PacketAt
  dsimp only
  rw [← Module.finrank_mul_finrank (base r) (point r q) L,Nat.cast_mul,
    mul_comm (Module.finrank (base r) (point r q) : ℝ),pull_pivot j,pull_contact j,
    pull_charge j,← flag_volume hr hζ n i,up_volume,lifted_edges (E:=point r q) (base_degree hr)] at A
  exact ⟨A⟩

end enlarge
end
end Erdos137.Relative
#print axioms Erdos137.Relative.packetOfEnlargement
