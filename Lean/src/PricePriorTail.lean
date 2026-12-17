import PricePriorInside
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
local notation "S" => loaded B F Y hY
variable (P : WindowPrice.System E) (R : Test E (loaded B F Y hY).env)
open Erdos137.Scalar.Frame.Cold.Prior
variable {ι : Type} [Fintype ι] (a : ι → Track E B.env) (s : Finset ι)

def priorTail : Test E (loaded B F Y hY).env :=
  (show Test E (S).env from ((archived a s).pull F.work.loc).pull Y.loc) + R

omit [IsGalois ℚ E] [IsTotallyComplex E] [Fintype ι] in
theorem tail_pure (hp : R.Pure) : (priorTail B F Y hY R a s).Pure := by
  have ha : (archived a s).Pure := by simp [archived,Track.old,mark,Test.Pure,Win.marker]
  exact (Test.all_add ..).mpr ⟨pure_comap (pure_comap ha F.work.loc) Y.loc,hp⟩

omit [IsGalois ℚ E] [IsTotallyComplex E] [Fintype ι] in
theorem tail_upper {b : ℝ} (hr : WarmUB P.v₀ 0 R 0 b) (hh : ∀ i ∈ s, 0 ≤ (a i).height) :
    WarmUB P.v₀ 0 (priorTail B F Y hY R a s) 0 (archivedCost a s + b) := by
  have h := (((archived_cold a s P.v₀ hh).pull F.work.loc).pull Y.loc)
  rw [map_zero,map_zero] at h
  simpa only [zero_add] using! h.add hr

omit [IsGalois ℚ E] [IsTotallyComplex E] in
private theorem warm_enlarge {X' : Type} [Finite X'] [Nonempty X'] {A' : Env X'}
    {v : FinPlace E} {a T U : Test E A'} (Q : Test E A')
    (h : WarmUB v 0 T (a + U) 0) : WarmUB v 0 T (a + Q + U) 0 := by
  intro L
  refine (h L).mono le_rfl ?_
  rw [Test.read_add,Test.read_add,Test.read_add]
  exact sup_le_sup le_sup_left le_rfl

set_option maxHeartbeats 800000 in
omit [IsTotallyComplex E] in
theorem tail_recovers (hi : ∀ i ∈ sᶜ, Inside B hζ V U fee D A (a i)) :
    WarmUB P.v₀ 0 (show Test E (S).env from ((Track.archive a).pull F.work.loc).pull Y.loc)
      (priorTail B F Y hY R a s + baseWindows hζ V U fee D A (S) B.H) 0 := by
  have ht : WarmUB P.v₀ 0 (archived a sᶜ) (baseWindows hζ V U fee D A B B.H) 0 := by
    intro L
    rw [map_zero]
    exact (Read.ub_refl _).mono (archived_seen a sᶜ L (fun i h => inside_le B hζ V U fee D A
      (hi i h) L)) le_rfl
  have hw := ((ht.pull F.work.loc).pull Y.loc)
  rw [loaded_windows B F Y hY hζ V U fee D A] at hw
  have hh := hw.above (((archived a s).pull F.work.loc).pull Y.loc)
  rw [← archived_add a s,map_add,map_add]
  exact warm_enlarge (A':=Y.env) R hh
end
end Erdos137.Price
#print axioms Erdos137.Price.tail_recovers
