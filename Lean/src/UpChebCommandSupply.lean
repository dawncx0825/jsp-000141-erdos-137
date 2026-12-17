import UpChebCommands
import UpChebAlignRate
import UpSignals
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E I J Z F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype Z]
  [IsGalois F E] {K : Type} [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
  [Algebra K E] [IsScalarTower F K E] {r : 𝓞 F} (hr : r^2=3)
  (hF : Module.finrank ℚ F = 2) {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i) {X Y G N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : J → Actual E) (fee : J → ℝ)
  (D : ∀ i, LeafData hζ t X Y (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  (S : Signals J E X Y G)
  (B : Board I J Z E S.env (2*N)) (L : I → Coordinates (2*N) J → 𝓞 E)
  (o : Option J → ℕ) (d : Z → ℝ) (hs : B.spaced o d)
  (ht : ∀ k i, S.env.Typed (B.c k).I (B.Φ k (Pi.single (.inl i) 1)))
  (T : Finset (FinPlace E)) (aux : Test E S.env) (hp : aux.Pure)
  (P : Joint.Common E) (z : Fin 2 → 𝓞 E)
  (Q : Gal(E/ℚ) → ↥A.m.s → I → ℕ)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "Δ" => discount (t:=t) hζ Z (2*N) X U

local notation "cmd" => commands S B L o d hs ht T aux hp fl Δ
local notation "rd" => S.read hζ V U fee D A cmd

include h in
set_option maxHeartbeats 1600000 in
theorem commands_supply
    (hc : Multiplex.Calibrated.Realization P S.κ S.hk)
    (hS : baseSupport E a ⊆ T) (hX : 9 ≤ X) (hN : 0 < 2*N)
    (hz : (z 0:E) ≠ 0) (hu : (z 1:E) = (z 0:E)*algebraMap K E q)
    (he : Δ = rate (Z:=Z) A.m (offset hF A.m N X E) (stair A.m X)
      (fun j => amounts A.m (U j)) F (2*N))
    (hr' : routed hF A.m N X L o Q z (fun j => amounts A.m (U j)))
    (hv : ∀ v ∉ T, regular L v)
    (hm : ∀ v ∉ T, normal F v z (algebraMap K E q) → ∀ b, b ∈ Set.Ioc (0:ℝ) 1 →
      Board.marked (R:=rd) B d A.m Q v b) : (rd).Supplies P.P := by
  have ha := commands_arranged hζ V U fee D A S B L o d hs ht T aux hp fl Δ
  refine channel h hr A.m hF N X (fun j => amounts A.m (U j)) P (S.markers hζ V U fee D A cmd)
    B.bundle z L o Q B.Φ hc hS hX hN hz hu ha ?_ hr' (Board.links (R:=rd) B) hv ?_
  · rw [← he]
    rfl
  intro v hv hn b hb
  exact Board.stage (R:=rd) o d A.m Q B L hs
    (Board.captures_of_split (R:=rd) B _ ha.1 v b) hb.1.le
    (commands_fixed hζ V U fee D A S B L o d hs ht T aux hp fl Δ v b)
    (hm v hv hn b hb)

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.commands_supply
