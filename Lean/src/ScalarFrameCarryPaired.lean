import ScalarFrameCarryChart
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


open Jets
variable {K P : Type} [Field K] [NumberField K] {n N : ℕ}
    {e h u : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {T : Finset P} {J : Sector}
    {δ : 𝓞 K} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    [Finite F] [IsDomain R]
    {Q Z X : Type} [Fintype Q] [Fintype Z] [Finite X] [Nonempty X]
    {A₀ : Env X} {x : Q → P → X → Vec K n} {H : Q → ℝ}
    {Y : Type} [Finite Y] [Nonempty Y] {U : Env Y}

namespace Model
variable (M : P → MatrixAt K n) (A : Model K n δ R F)
    (B : Factory K Z Q n e H weight I 0 T J)
    (hx : ∀ q l i, A₀.Typed (I l i) (fun w => x q l w i))
    [NeZero n] (q : Q) (hN : 0 < N) (g : Gradient)
    (value : Y → ((start M B δ).run hx).work.Y)
    (clean : Y → Fin N → F)
    (hot : g.base+u ≤ H q) (spare : u + g.depth*g.slack ≤ g.bonus)
    (width : g.step*N = g.span)

def channel : Column Y where
  R := R
  F := F
  s := A.s
  g := g
  C := J
  n := N
  pos := hN
  h := u
  t := H q
  hot := hot
  spare := spare
  width := width
  raw y := A.extraction N (((start M B δ).run hx).out q (value y))
  clean := clean

theorem paired (p : Ramp L.series U)
    (hr : ∀ (W : World L.series) (z : W.Val (fun _ => Y)), W.Sees (p.read g.span) z →
      W.Sees ((((start M B δ).run hx).work.aux.scale 1).read L) (fun i w => value (z i w)))
    (ht : ∀ (W : World L.series) (z : W.Val (fun _ => Y)), W.Sees (p.read g.span) z →
      ∃ c : Chart M A (W:=W)
        (fun l i w => x q l (((start M B δ).run hx).work.proj (value (z i w))))
        (H q) g N hN (B.D q) N,
        c.pure = (fun i w => clean (z i w))) :
    (channel M A B hx q hN g value clean hot spare width).Paired p := by
  intro W z hz
  obtain ⟨c,hc⟩ := ht W z hz
  have hw := A.real_descent M B hx L W (fun i w => value (z i w)) (hr W z hz) q N
  have hd := c.recover _ hw
  rw [hc,show levelTop (H q) 0 = H q by simp [levelTop]] at hd
  exact ⟨c.D,c.finite,c.p,c.tuple,hd⟩

end Model

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Carry
#print axioms Model.Chart.start
#print axioms Model.Chart.join
#print axioms Model.paired
#check Model.paired
