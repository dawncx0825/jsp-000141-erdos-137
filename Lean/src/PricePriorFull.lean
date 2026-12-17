import PricePriorThree
import PricePriorPull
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
variable (R : Test E (loaded B F Y hY).env) {ι : Type} [Fintype ι]
  (a : ι → Prior.Track E B.env) (s : Finset ι) (N : ℕ) (T : ℝ)
  {Y₁ : Type} [Finite Y₁] [Nonempty Y₁] {A₁ : Env Y₁}
  (U₁ : Test E A₁) (Q₁ : Test E ((loaded B F Y hY).env.prod A₁))
local notation "S" => loaded B F Y hY
local notation "S₂" => extraSignals B F Y hY A₁


def primaryAux : Test E (S).env :=
  priorAux B F Y hY R a s + (show Test E (S).env from rawPrefix B F Y N T)

def fullAux : Test E (S₂).env :=
  withSide U₁ Q₁ (primaryAux B F Y hY R a s N T)

omit [IsGalois ℚ E] [IsTotallyComplex E] [Fintype ι] in
theorem full_pure (hr : R.Pure) (hu : U₁.Pure) (hq : Q₁.Pure) :
    (fullAux B F Y hY R a s N T U₁ Q₁).Pure := by
  have hx : (rawPrefix B F Y N T).Taps := by simp [rawPrefix,typedPrefix,Test.Taps]
  have hp : (priorAux B F Y hY R a s).Pure := (Test.all_add ..).mpr
    ⟨(aux_taps B F Y hY).pure,tail_pure B F Y hY R a s hr⟩
  exact side_pure U₁ Q₁ ((Test.all_add ..).mpr ⟨hp,hx.pure⟩) hu hq

omit [IsTotallyComplex E] [Fintype ι] in
theorem full_plan :
    ((S₂).scheduledPlan hζ V U fee D A (fullAux B F Y hY R a s N T U₁ Q₁)).test =
      (show Test E (S₂).env from withSide U₁ Q₁
        ((S).scheduledPlan hζ V U fee D A (primaryAux B F Y hY R a s N T)).test) :=
  extra_plan B F Y hY hζ V U fee D A A₁ (primaryAux B F Y hY R a s N T)
    (show Test E (S₂).env from U₁.pull (Env.local_snd (A:=(S).env)) + Q₁)

omit [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E] in
private theorem two_pulls {X₀ X₁ X₂ : Type} {A₀ : Env X₀} {A₁ : Env X₁} {A₂ : Env X₂}
    {f : X₁ → X₀} {g : X₂ → X₁} (hf : A₁.Local A₀ f) (hg : A₂.Local A₁ g)
    (T : Test E A₀) : T.pull (hf.comp hg) = (T.pull hf).pull hg := by
  induction T using Test.induct2 with
  | zero => simp
  | tap t h => simp only [Test.tap,Test.pull_run]; rfl
  | win w d h => simp only [Test.win,Test.pull_run]; rfl
  | add t u it iu => simp only [map_add,it,iu]

omit [IsGalois ℚ E] [IsTotallyComplex E] [Fintype ι] in
theorem full_plus :
    ∃ q' : Test E (S₂).env, fullAux B F Y hY R a s N T U₁ Q₁ =
      (show Test E (S₂).env from auxiliary B F (extraStage B F Y A₁) (extraFlat B F Y hY A₁)) + q' := by
  let h := Env.local_fst (A:=(S).env) (B:=A₁)
  have he : auxiliary B F (extraStage B F Y A₁) (extraFlat B F Y hY A₁) =
      (show Test E (S₂).env from (auxiliary B F Y hY).pull h) := by
    let h' := Env.local_fst (A:=Y.env) (B:=A₁)
    change F.work.aux.pull (Y.loc.comp h') + (Y.aux.pull h' + 0) =
      (F.work.aux.pull Y.loc + Y.aux).pull h'
    rw [map_add,add_zero,two_pulls]
  rw [he]
  let g : Test E (S).env := rawPrefix B F Y N T
  let k := U₁.pull (Env.local_snd (A:=(S).env)) + Q₁
  refine ⟨((priorTail B F Y hY R a s).pull h + g.pull h) + k,?_⟩
  change ((auxiliary B F Y hY + priorTail B F Y hY R a s) + g).pull h + k =
      (auxiliary B F Y hY).pull h + _
  simp only [map_add,add_assoc]
end
end Erdos137.Price
#print axioms Erdos137.Price.full_pure
#print axioms Erdos137.Price.full_plan
#print axioms Erdos137.Price.full_plus
