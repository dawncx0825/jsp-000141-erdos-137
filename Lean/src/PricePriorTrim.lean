import PricePriorMargin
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
variable (P : WindowPrice.System E) (R : Test E (loaded B F Y hY).env)
open Erdos137.Scalar.Frame.Cold.Prior
variable {ι : Type} [Fintype ι] (a : ι → Track E B.env) (s : Finset ι)
variable (d : ι → Band)

omit [IsGalois ℚ E] [IsTotallyComplex E] [Fintype I] in
theorem archive_trim (v : FinPlace E) (he : ∀ i ∈ sᶜ, enlarged (a i) (d i) G) :
    WarmUB v 0 (archived a sᶜ) (archived (fun i => trim (a i) (d i)) sᶜ)
      (archivedCost a sᶜ - archivedCost (fun i => trim (a i) (d i)) sᶜ) := by
  have h := WarmUB.sum (S:=sᶜ) fun i hi => enlarged_cost (a i) (d i) G v (he i hi)
  simp only [margin, mul_sub, sum_sub_distrib] at h
  exact h

omit [IsGalois ℚ E] [IsTotallyComplex E] in
private theorem trim_grow {X' : Type} [Finite X'] [Nonempty X'] {A' : Env X'}
    {v : FinPlace E} {a T U : Test E A'} {b : ℝ} (Q : Test E A')
    (h : WarmUB v 0 T (a + U) b) : WarmUB v 0 T (a + Q + U) b := by
  intro L
  refine (h L).mono le_rfl ?_
  rw [Test.read_add,Test.read_add,Test.read_add]
  exact sup_le_sup le_sup_left le_rfl

set_option maxHeartbeats 900000 in
omit [IsTotallyComplex E] in
theorem trim_recovers (he : ∀ i ∈ sᶜ, enlarged (a i) (d i) G)
    (hi : ∀ i ∈ sᶜ, Inside B hζ V U fee D A (trim (a i) (d i))) :
    WarmUB P.v₀ 0 (show Test E (loaded B F Y hY).env from ((Track.archive a).pull F.work.loc).pull Y.loc)
      (priorTail B F Y hY R a s + baseWindows hζ V U fee D A (loaded B F Y hY) B.H)
      (archivedCost a sᶜ - archivedCost (fun i => trim (a i) (d i)) sᶜ) := by
  have ht : WarmUB P.v₀ 0 (archived a sᶜ) (baseWindows hζ V U fee D A B B.H)
      (archivedCost a sᶜ - archivedCost (fun i => trim (a i) (d i)) sᶜ) := by
    intro L
    exact (archive_trim B a s d P.v₀ he L).mono le_rfl
      (archived_seen (fun i => trim (a i) (d i)) sᶜ L (fun i h =>
        inside_le B hζ V U fee D A (hi i h) L))
  have hw := ((ht.pull F.work.loc).pull Y.loc)
  rw [loaded_windows B F Y hY hζ V U fee D A] at hw
  have hh := hw.above (((archived a s).pull F.work.loc).pull Y.loc)
  rw [← archived_add a s,map_add,map_add]
  exact trim_grow (A':=Y.env) R hh

end
end Erdos137.Price
#print axioms Erdos137.Price.trim_recovers
