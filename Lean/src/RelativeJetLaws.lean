/-
Adapted from OpenAI math d8a83e95 JetBounds/JetLaws.lean,
Apache License 2.0. Only the relative components are new. The ordinary
taper, sweep and unramified rules still come from the absolute JetAPI.
-/
import QuadraticInput
import OAI.NumberTheory.Beal.JetBounds.JetLaws

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter
open scoped Classical

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]
variable {v : FinPlace K} {κ : ℝ}

def Input.window (_s : Input R K) : Band := band

def absAut (τ : Gal(K/R)) : Gal(K/ℚ) := τ.restrictScalars ℚ

def Flag.rowA (f : Flag R) (K : Type) [Field K] [Algebra R K] (j : Fin 2) : 𝓞 K :=
  RingOfIntegers.mapRingHom (algebraMap R K) (f.mat 0 j)

def Flag.rowB (f : Flag R) (K : Type) [Field K] [Algebra R K] (j : Fin 2) : 𝓞 K :=
  RingOfIntegers.mapRingHom (algebraMap R K) (f.mat 1 j)

abbrev overlapCoords (s : Input R K) := s.Rows ⊕ Fin 2

structure LeafPack (L : ScaledModel v κ) (hk : 0 < κ) (s : Input R K)
    (I : Sector) (t loss : ℝ) where
  N : ℕ
  [ne : NeZero N]
  probe : Probe L.series I (fun _ => s.Rows → ModO K N)
  floor : Probe.tap 0 ≤ probe
  cap : probe.cap 0 = Asymptotic.const L.U (I.mass *
    (Module.finrank R K * s.window.len * t - 2 * loss))
  supply {W : World L.series} (x : s.Rows → W.Val (fun _ => 𝓞 K))
      (htyped : ∀ i, W.Typed I (x i)) (hfloor : ∀ i, W.At 0 (x i))
      (hp : W.Has probe (fun i w j => modO N (x j i w))) (τ : Gal(K/R)) :
    L.RealizesProfile W (.full I) ((s.window.scale (κ/2) (by positivity)).up 0 t)
      ((absAut τ)⁻¹ • x (s.slot τ))

attribute [instance] LeafPack.ne

def gain (s : Input R K) (v : FinPlace K) (A loss : ℝ) : ℝ :=
  Module.finrank R K * (2 * s.window.len * A + (s.flag v).psi +
    2 * s.window.width * s.δ v) -
    s.window.width * (Real.log (v.abv (discr K)) - Module.finrank R K * Real.log (v.abv 12)) -
    4 * loss

structure FlagOverlap (L : ScaledModel v κ) (hk : 0 < κ) (s : Input R K)
    (c : Cut) (d U₀ U loss : ℝ) (N : ℕ) [NeZero N] where
  probe : Probe L.series c.J (fun _ => overlapCoords s → ModO K N)
  floor : Probe.tap (up d) ≤ probe
  ceil : probe ≤ Probe.tap (up (d + U))
  le_cap : Asymptotic.const L.U (c.J.mass * gain s v U₀ loss) ≤ probe.cap (up d)
  by_marker {W : World L.series} (x : overlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (feed : ∀ τ, L.Feeds W c ⟨absAut τ,s.window.scale κ hk⟩ (d+U) (x (.inl (s.slot τ)))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))
  by_taps {W : World L.series} (x : overlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (cipher : ∀ i, W.HasTapMod c (d+U) 0 (x (.inl i) - ∑ j, s.L i j • x (.inr j)))
      (alpha : W.HasTapMod c (d+(U₀ + (s.flag v).w/2)) 0
        (∑ j, (s.flag v).rowA K j • x (.inr j)))
      (beta : W.HasTapMod c (d+(U₀ - (s.flag v).w/2)) 0
        (∑ j, (s.flag v).rowB K j • x (.inr j))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))

class RelativeJetAPI (R K : Type) [Field R] [NumberField R] [Field K] [NumberField K]
    [Algebra R K] [IsGalois ℚ K] : Prop extends JetAPI K where
  flagOverlapRel (s : Input R K) (v : FinPlace K)
      (U₀ : ℝ) (h : (s.flag v).w/2 ≤ U₀) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (LeafPack L hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (FlagOverlap L hk s c d U₀ U loss N))

end Erdos364.Relative
