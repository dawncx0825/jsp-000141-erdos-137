import ScalarFrameShadowSource

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open Erdos137.Up Calendar
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {N Z G : ℕ}
  (B : Signals I K N Z G)


variable {S : Type} [Fintype S] (b : Module.Basis S ℤ (𝓞 K))
  {e : ℝ} {H : B.J × I → ℝ} {f : Parts N Z → Sector} {J : Sector}
  {ℓ : ℝ}

def logSize (q : B.J × I) (l : Parts N Z) := radius b (input B q l)

def matrixCost (T : Canvas portion e f 0 univ J)
    (M : B.J × I → Parts N Z → Fin (Calendar.batch G) → Vec K (Calendar.batch G))
    (P : B.J × I → Bil K (Calendar.batch G)) (ℓ : ℝ) (q : B.J × I) :=
  (T.build (M q) (P q)).width b (logSize B b q) ℓ

theorem make (hf : fixed B f) (hh : ∀ q, 0 ≤ H q) (hs : 0 ≤ ℓ)
    (T : Canvas portion e f 0 univ J)
    (M : B.J × I → Parts N Z → Fin (Calendar.batch G) → Vec K (Calendar.batch G))
    (P : B.J × I → Bil K (Calendar.batch G)) :
    ∃ F : Group B e H f J,
      F.work.err ≤ ∑ q, (gateCount (T.build (M q) (P q)):ℝ) *
        rate (Nat.card (Fin (Calendar.batch G) × S))
          (levelTop (H q) (Fintype.card (Parts N Z))) (matrixCost B b T M P ℓ q) ℓ ∧
      ∀ q t i, Within b (matrixCost B b T M P ℓ q) (F.out q t i) := by
  obtain ⟨F,he,hg⟩ := Fleet.generate b (fun q => T.build (M q) (P q)) (source_typed B hf)
    hh hs (logSize B b) (fun _ _ => radius_nonneg b _) (fun q l => fits b (input B q l)) univ
  refine ⟨F,?_,fun q => hg q (mem_univ q)⟩
  simpa only [matrixCost,card_univ,zero_add] using he

end
end Erdos137.Scalar.Frame.Cold.Shadow
