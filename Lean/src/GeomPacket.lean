import GeomFiltered
import GeomLift
import ScalarPacket

namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField Erdos364.Stability Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Real
open Erdos137.Scalar
open scoped Classical
noncomputable section

/-- One fixed family of cutoffs. The one-sided estimate suffices. -/
def TraceSmall (T : ℕ → Scalar.Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, 9 ≤ X ∧ (T X).energy 1 0 ≤ ε

/-- The five independent finite estimates, in the units of S §§9–10.
The field-dependent log root discriminant is Dabs, while log 12 / 2 is
the base-field term. These are obligations of the presentation theorem. -/
structure FrameData (m : ℕ) (d V C S R₂ P Edge ε : ℝ) (T : Scalar.Profile) where
  I : Type
  H : Type
  [iFinite : Fintype I]
  [hFinite : Fintype H]
  p : I → Scalar.Profile
  f : H → Scalar.Profile
  leaf : I → ℝ
  Dabs : ℝ
  U : ℝ
  G : ℝ
  frame : ℝ
  leading : ℝ
  vol : ℝ
  squares : (∑ i, (p i).Q) = (2*d*(m+1)*m^2*T.Q+d*index m*R₂/2) + ∑ j, (f j).Q
  volume :
    let δ := (Dabs-log 12/2)/2*R₂
    index m*(d*(V+δ)+U-d*(C+δ)/2)+(m+1)*(2*d*(m^2*T.C+Dabs/2*(m^2*T.Q))) ≤ vol
  lead : leading - 2*d*(m*T.R)*G ≤ index m*(U + P)
  error : errors (2*d) Dabs p f leaf
    (2*d*(m+1)*m^2*T.A+index m/2*Edge) frame leading ≤ ε*(2*d)*index m
  comparison : vol + (∑ j, (f j).C) ≤
    m*T.R*(2*d*(m+1)*m*T.B - 2*d*G) +
    (∑ j, (f j).B*(f j).R/(2*d)) + 2*d*(index m*S) +
      (∑ i, (p i).bill (2*d) (leaf i)) + frame

theorem FrameData.step {m : ℕ} {d V C S R₂ P Edge ε : ℝ} {T : Scalar.Profile}
    (A : FrameData m d V C S R₂ P Edge ε T) :
    d*index m*(V-C/2-(log 12/2)/4*R₂-2*S) ≤ index m*P+index m/2*Edge+
      2*d*(m+1)*m^2*T.energy 1 0 + ε*(2*d)*index m := by
  let _ := A.iFinite
  let _ := A.hFinite
  exact frame_step m d A.Dabs (log 12/2) V C S R₂ P Edge A.U ε T A.p A.f A.leaf
    A.frame A.leading A.G A.vol A.squares A.volume A.lead A.error A.comparison

section sums

variable {K : Type} [Field K] [NumberField K] {r q ζ : K} {n : ℕ}
  [IsTotallyReal (base r)] [IsGalois (base r) (point r q)]

def PacketAt (ζ : K) (hr : r^2=3) (n : ℕ) (i : FinitePlace (point r q) → Fin 12)
    (T : Scalar.Profile) (ε : ℝ) (t m : ℕ) :=
  let E := point r q
  FrameData m (t*(Module.finrank (base r) E:ℝ))
    (pivotSum E n) (contactSum E n) (flagVolume ζ hr n i)
    (∫ x : ℝ, Mixed.profile x ^ 2) (t*markVolume r ζ q) (t*edgeVolume (base r) E) ε T

def PacketBound (T : ℕ → Scalar.Profile) (ζ : K) (hr : r^2=3) (n : ℕ)
    (i : FinitePlace (point r q) → Fin 12) : Prop :=
  ∀ X : ℕ, 9 ≤ X → ∀ ε : ℝ, 0 < ε →
    ∃ t m : ℕ, 0 < t ∧ 0 < m ∧ Even m ∧ Nonempty (PacketAt ζ hr n i (T X) ε t m)

theorem uniformOfPacketBound {T : ℕ → Scalar.Profile} (smallT : TraceSmall T)
    {hr : r^2=3} {i : FinitePlace (point r q) → Fin 12}
    (h : PacketBound T ζ hr n i) : UniformBound ζ hr n i := by
  intro ε hε
  obtain ⟨X,hX,hTX⟩ := smallT ε hε
  obtain ⟨t,m,ht,hm,_,⟨A⟩⟩ := h X hX ε hε
  refine ⟨t,m,(T X).energy 1 0,ht,hm,hTX,?_⟩
  dsimp only
  simpa only [mul_assoc] using FrameData.step A

end sums

def PacketInput (T : ℕ → Scalar.Profile) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {a : ℕ}, 1 ≤ a → Restricted a → 2^44 ≤ a+1 →
  ∀ {r ζ I z : K} (hr : r^2=3), ζ^2-r*ζ+1=0 → I^2 = -1 →
    z^12-1=2*I*(a+1:ℕ)*z^6 → I=2*ζ-r →
  let q := Orbit.coord r ζ z
  let E := point r q
  ∀ [IsGalois ℚ E] [IsTotallyComplex E] [IsTotallyReal (base r)] [IsGalois (base r) E],
  Module.finrank ℚ (base r) = 2 →
  2 ≤ Module.finrank (base r) E → Module.finrank (base r) E ≤ 12 →
  HeightFormula (a+1) (rootAt r q) (generator r q) → FlagHeights (rootAt r q) →
  ∀ (i : FinitePlace E → Fin 12) (hw : WedgeBound (a+1) i),
    (∀ v, projected (rootAt_sq q hr) (generator r q) (a+1) v (i v)) →
    FlagStable (realFrame i hw) hr → MarkedStable r q →
    let r₀ := integralRoot hr
    let flags := mixedFlag (a+1) r₀ (integralRoot_sq hr) (generator r q) i
    {v : FinPlace E | ¬(flags v).Null}.Finite →
    (∀ (x : Fin 2 → E), x 0 ≠ 0 → x 1 = x 0*generator r q →
      ∀ v, (flags v).Fits r₀ v x) →
    PacketBound T ζ hr (a+1) i

theorem uniformOfPacket {T : ℕ → Scalar.Profile} (smallT : TraceSmall T)
    (h : PacketInput T) : UniformInput := by
  intro K _ _ _ _ a ha hs hb r ζ I z hr hζ hi he hI q E _ _ _ _ hdeg hk hk' hh hf i hw hp hfs hms r₀ flags hfin hfits
  exact uniformOfPacketBound smallT
    (h ha hs hb hr hζ hi he hI hdeg hk hk' hh hf i hw hp hfs hms hfin hfits)

theorem heightOfPacket {T : ℕ → Scalar.Profile} (smallT : TraceSmall T)
    (h : PacketInput T) : HeightInput :=
  heightOfUniform (uniformOfPacket smallT h)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.FrameData.step
#print axioms Erdos137.Relative.heightOfPacket
