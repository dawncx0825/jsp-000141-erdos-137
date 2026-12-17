import ScalarFrameCarryWire
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K X S : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Finite S] {A : Env X} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {I J : Type} [Fintype I] [Fintype J] {m n : ℕ} {a : Angle} {H ℓ : ℝ}
    {x : X → I → R} {y : X → J → R}

namespace Wire
variable [Finite R] [Finite F] {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {w : Y → J → R}
    (b : Module.Basis S ℤ (𝓞 K))
    (f : Vec K m →+ (I × J → R)) (hf : Function.Surjective f)
    (hx : A.Typed a.left x) (hw : B.Typed a.right w) (hh : 0 ≤ H) (hs : 0 ≤ ℓ)
    (p : Terms I) (q : Terms J) (r : R →+* F)
    {t α β ε δ : ℝ} {U : Read L.series (fun _ => A)} {V : Read L.series (fun _ => B)}

def pairStage :=
  stage b f hf (hx.comp (A:=A.prod B) Env.local_fst) (hw.comp Env.local_snd) hh hs

def pairResult :=
  result b f hf (hx.comp (A:=A.prod B) Env.local_fst) (hw.comp Env.local_snd) hh hs

theorem fragment (L : ScaledModel v κ) (ht : t ≤ H) (hp : p.Short n) (hq : q.Short n) :
    Fragment a (pairStage b f hf hx hw hh hs)
      ((p.join q).fieldEval r (2*n) ∘ pairResult b f hf hx hw hh hs) L
      (p.fieldEval r n ∘ x) (q.fieldEval r n ∘ w) t := by
  intro W z hz
  have hg := read b f hf (hx.comp (A:=A.prod B) Env.local_fst) (hw.comp Env.local_snd)
    hh hs L W z hz
  exact Terms.Gate.field_mask p q hg ht r hp hq

theorem combine (ht : t ≤ H) (h₀ : 0 ≤ t) (hp : p.Short n) (hq : q.Short n)
    (hu : RingTree L F U (p.fieldEval r n ∘ x) a.left (3*t) α ε)
    (hv : RingTree L F V (q.fieldEval r n ∘ w) a.right (3*t) β δ) :
    RingTree L F (background (pairStage b f hf hx hw hh hs) U V)
      ((p.join q).fieldEval r (2*n) ∘ pairResult b f hf hx hw hh hs) a.mid t
      (α+β+(pairStage b f hf hx hw hh hs).base) (ε+δ+fall a n F t) := by
  exact .gate a _ _ h₀ (hx.post _) (hw.post _)
    ((result_typed b f hf (hx.comp (A:=A.prod B) Env.local_fst) (hw.comp Env.local_snd)
      hh hs).post _) (fragment b f hf hx hw hh hs p q r L ht hp hq) hu hv

end Wire

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
