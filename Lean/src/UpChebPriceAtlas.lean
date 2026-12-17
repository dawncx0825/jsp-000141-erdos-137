import UpChebPriceLinear
import UpChebPriceLength
import PricePriorAssembly
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.PrimeSplit Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G)
variable [IsGalois ℚ E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  {v : FinPlace E} {s : ℝ}

structure Historic where
  j : MarkIndex B.J I X Z
  k : Fin (batch G)
  σ : Gal(E/ℚ)
  d : Band

variable {B}
namespace Historic
variable (b : Historic B)
def matchesOld (a : Track E B.env) : Prop :=
  a.height = B.H ∧ a.sector = (B.C b.j).I b.k ∧
    a.x = (fun y => b.σ • (B.C b.j).signal b.k y) ∧
    a.band = b.d.scale (Up.factor b.j * B.κ) (mul_pos (factor_pos b.j) B.hk)

def profit (r : ℝ) := B.ω b.j * (r / Up.factor b.j)

set_option maxHeartbeats 1200000 in
theorem local_cost (a : Track E B.env) (hm : b.matchesOld a)
    (lower : Lower E) (hu : v.abv (discr E) = 1) (hh : 0 ≤ s * B.H)
    (ht : log v.resPrime.val ≤ v.resPrime.val * Up.factor b.j * (s*B.H))
    {r : ℝ} (he : earnsOn A.m (cells hζ V fee D b.j) b.σ v b.d r) :
    WarmUB v B.κ (a.old.scale s) (baseWindows hζ V U fee D A B (s*B.H))
      (s * (a.sector.mass * a.height * a.band.len) - b.profit r) := by
  have h := he.charge ((B.C b.j).typed b.k) B.hk (factor_pos b.j) lower hu hh ht
  have heq : a.old.scale s = previous b.σ ((B.C b.j).typed b.k) B.hk
      (factor_pos b.j) (s*B.H) b.d := by
    rcases a with ⟨I₀,x,hx,d,H,m,hm'⟩
    simp only [matchesOld] at hm
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hm
    simp only [Track.old,mark,Test.win,Test.scale_run]
    rfl
  rw [heq,hm.1,hm.2.1,hm.2.2.2,(B.C _).mass,Band.len_scale,profit]
  rw [(B.C _).mass] at h
  rw [show s*(B.ω b.j*B.H*b.d.len) - B.ω b.j*(r/Up.factor b.j) =
    B.ω b.j * (b.d.len*(s*B.H)-r/Up.factor b.j) by ring]
  intro L
  refine (h L).mono le_rfl (Read.le_iff.mpr fun W z hz => ?_)
  simp only [baseWindows,leafPool,Test.read_sum,World.sees_finset_sup,mem_univ,
    forall_true_left] at hz
  exact (hz.2 b.j).2 b.k

end Historic
end
end Erdos137.Price
#print axioms Erdos137.Price.Historic.local_cost
