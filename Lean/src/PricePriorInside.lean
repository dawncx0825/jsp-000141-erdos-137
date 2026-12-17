import PricePriorArchive
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Z → Sector}
  {J : Sector} (F : Group B e H f J) (Y : Stage E F.work.env) (hY : Y.Flat)
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
open Erdos137.Scalar.Frame.Cold.Prior

def Inside (a : Track E B.env) : Prop :=
  a.height ≤ B.H ∧ ∃ (j : MarkIndex B.J I X Z) (k : Fin (batch G)) (σ : Gal(E/ℚ)),
    a.sector = (B.C j).I k ∧ a.x = (fun y => σ • (B.C j).signal k y) ∧
    ∀ z ∈ a.band, ∃ l ∈ A.m.active (cells hζ V fee D j) σ,
      z ∈ (A.m.band l).scale (Up.factor j * B.κ) (mul_pos (factor_pos j) B.hk)

set_option maxHeartbeats 1300000 in
omit [IsTotallyComplex E] in
theorem inside_le {a : Track E B.env} (hi : Inside B hζ V U fee D A a)
    {v : FinPlace E} (L : ScaledModel v 0) :
    (a.old.read L) ≤ (baseWindows hζ V U fee D A B B.H).read L := by
  obtain ⟨hh,j,k,σ,hI,hx,hcov⟩ := hi
  refine Read.le_iff.mpr fun W y hy => ?_
  have ha := hy.assigns
  simp only [baseWindows,leafPool,leafWindows,Track.old,mark,Test.read_sum,World.sees_finset_sup,
    Test.read_win,Win.sees_read,ha,true_and,Win.slope_one (w:=Win.marker _ _ _) rfl,
    Band.lid_zero,mem_univ,forall_true_left] at hy ⊢
  simp only [Win.marker] at hy ⊢
  rw [hI,hx]
  have hu := realizes_cover a.band
    (fun l => (A.m.band l).scale (Up.factor j * B.κ) (mul_pos (factor_pos j) B.hk))
    hcov (fun i hi => hy j k σ i hi)
  refine hu.mono (a.band.window_up ..).toRadial (a.band.window_up ..).toRadial fun r _ => ?_
  by_cases hr : r ∈ a.band
  · rw [Band.up_of_mem _ _ _ hr,Band.up_of_mem _ _ _ hr]
    exact max_le_max_left _ hh
  rw [Band.up_of_notMem _ _ _ hr,Band.up_of_notMem _ _ _ hr]

end
end Erdos137.Price
#print axioms Erdos137.Price.inside_le
