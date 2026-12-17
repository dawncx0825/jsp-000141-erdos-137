import PricePriorJoin
import ScalarFrameShadowLoaded

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open Erdos137.Up Calendar
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {N Z G : ℕ}
  (B : Signals I K N Z G)

attribute [local instance] Erdos137.Relative.Reading.finite Erdos137.Relative.Reading.nonempty
open Erdos137.Price Erdos137.Relative.Joint

variable {e : ℝ} {H : B.J × I → ℝ} {f : Parts N Z → Sector}
    {J : Sector} (F : Group B e H f J) (V : Stage K F.work.env) (hV : V.Flat)



local notation "C" => loaded B F V hV

variable [IsGalois ℚ K] [IsTotallyComplex K]
  {M : ℕ} [NeZero M] {ζ : K} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (Y U : I → Actual K) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t N Z (Y i) (fee i)) (A : Arrangement hζ Y U fee D)
  (cmd : Signals.Commands (loaded B F V hV))
  {v : FinPlace K} {α : ℝ} {L : ScaledModel v B.κ} {W : World L.series}


open Real
attribute [local instance] Erdos137.Relative.Joint.allProfiles
omit [IsGalois ℚ K] [IsTotallyComplex K] in
theorem raw_output_typed (j : B.J × Fin (Calendar.batch G)) (i : I) :
    V.env.Typed J (fun z => vector B F V (j.1,i) z j.2) :=
  fun _ _ h => congrFun (F.typed _ (V.loc h)) j.2

def rawPrefix (N₀ : ℕ) (t₀ : ℝ) : Test K V.env :=
  ∑ j, ∑ i, typedPrefix (raw_output_typed B F V j i) t₀ N₀

omit [IsGalois ℚ K] [IsTotallyComplex K] in
theorem scale_rawPrefix (N₀ : ℕ) (t₀ s : ℝ) :
    (rawPrefix B F V N₀ t₀).scale s = rawPrefix B F V N₀ (s*t₀) := by
  simp only [rawPrefix,typedPrefix,map_sum,Test.tap,Test.scale_run]

set_option maxHeartbeats 1200000 in
theorem raw_emits (hf : fixed B f)
    (aux : Test K (C).env) (hpure : aux.Pure)
    (haux : ∃ R : Test K (C).env, aux = auxiliary B F V hV + R)
    {u : ℝ} (hp : ∀ j, u ≤ α*H j) (he : e < 1)
    (hh : ∀ t : Parts N Z, ∀ d : ℕ, portion t = 1/(2:ℝ)^d →
      (Calendar.pad G).z ≤ (1-e)^d ∧ levelTop u d ≤ α*B.H)
    (L : ScaledModel v B.κ) :
    ∀ W : World L.series, ∀ x,
      W.Sees (((((C).scheduledPlan hζ Y U fee D A aux).test).scale α).read L) x →
      ∀ (j : B.J × Fin (Calendar.batch G)) i g l, 0 < A.orders i g l →
        Emits L W g⁻¹ J ((A.m.band l).scale B.κ B.hk) (A.orders i g l) u
          (fun n w => vector B F V (j.1,i) (x n w) j.2) := by
  let T : Signals.Commands (C) := ⟨∅,aux,hpure,0,0,fun _ => 0⟩
  intro W x hx j i g l _
  have hy : W.Sees ((((C).read hζ Y U fee D A T).neutral.scale α).read L) x := by
    simp only [Signals.read,T,add_zero]
    exact hx
  have h₁ := branch B F V hV hζ Y U fee D A T hf haux x hy j.1 i j.2
  let L₀ : ScaledModel v (C).κ := L
  exact packet_marker hζ Y U fee D A (C) T (L:=L₀) (W:=W) x hy j.1 i g l he hh
    (Erdos137.Taps.branch_lower h₁ (hp _))

end
end Erdos137.Scalar.Frame.Cold.Shadow
#print axioms Erdos137.Scalar.Frame.Cold.Shadow.raw_emits
