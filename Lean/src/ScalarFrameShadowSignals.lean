import ScalarFrameShadowGroup
import UpSignals

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open Erdos137.Up Calendar
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {N Z G : ℕ}
  (B : Signals I K N Z G)

def input (q : B.J × I) (l : Parts N Z) (z : B.S) : Vec K (Calendar.batch G) :=
  fun r => (B.C (q.1,q.2,l)).signal r z

def fixed (f : Parts N Z → Sector) :=
  ∀ j i l r, (B.C (j,i,l)).I r = f l

omit [Fintype I] in
theorem source_typed {f : Parts N Z → Sector} (hf : fixed B f) :
    ∀ q l r, B.env.Typed (f l) (fun y => input B q l y r) := by
  intro q l r
  rw [← hf q.1 q.2 l r]
  exact (B.C _).typed r

abbrev Group (e : ℝ) (H : B.J × I → ℝ) (f : Parts N Z → Sector) (J : Sector) :=
  Fleet B.env (input B) e H portion (fun l _ => f l) 0 univ J univ

variable (V : Stage K B.env)

def current (t : MarkIndex B.J I N Z) : Current K V.env (Calendar.batch G) (B.ω t) where
  I := (B.C t).I
  mass := (B.C t).mass
  signal i := (B.C t).signal i ∘ V.proj
  typed i := ((B.C t).typed i).comp V.loc

omit [Fintype I] in
theorem current_eq (hV : V.Flat) (t : MarkIndex B.J I N Z) :
    (current B V t).square = (B.C t).square := by
  let _ := Fintype.ofFinite V.Y
  let _ := Fintype.ofFinite B.S
  dsimp only [Current.square]
  refine expect_congr rfl fun i _ => expect_congr rfl fun σ _ => ?_
  exact hV.mean (fun z => ‖σ ((B.C t).signal i z : K)‖^2)

def lift (hV : V.Flat) : Signals I K N Z G where
  S := V.Y
  env := V.env
  J := B.J
  κ := B.κ
  hk := B.hk
  ω₀ := B.ω₀
  pos := B.pos
  ω := B.ω
  dev := B.dev
  C := current B V
  H := B.H
  Y := B.Y
  nonneg := B.nonneg
  rms t := (current_eq B V hV t).le.trans (B.rms t)
  W := B.W
  old := B.old

omit [Fintype I] in
theorem scale_eq (hV : V.Flat) : (lift B V hV).scale = B.scale := rfl

end
end Erdos137.Scalar.Frame.Cold.Shadow
