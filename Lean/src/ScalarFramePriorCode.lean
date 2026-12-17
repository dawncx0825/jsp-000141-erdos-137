import ScalarFramePriorTray
import ScalarFramePriorOutputs
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Profile Real
variable {M R Z : Type} [AddCommGroup M] [Module (𝓞 K) M] [Fintype R] {J : Sector}
  {W : World L.series} {x : X → M} (hx : A.Typed J x) {T : ℝ}
  (f : M → Z) (r : R → Query K M J)

def Coded (T : ℝ) : Prop :=
  ∀ j, (r j).m ≠ 0 ∧ (r j).t ≤ T ∧
    ∀ a b, f a = f b → modO (r j).m ((r j).g a) = modO (r j).m ((r j).g b)

theorem coded_le (hc : Coded f r T) :
    (outputs r hx).read L ≤ Read.tap (up T) (fun _ => f ∘ x) := by
  refine Read.le_iff.mpr fun W z hz => (read_outputs r hx hz.assigns).mpr fun j => ?_
  obtain ⟨hm,ht,he⟩ := hc j
  let _ : NeZero (r j).m := ⟨hm⟩
  let c := (r j).cut
  let g := (r j).g
  have hg : W.Typed c.I (fun i w => g (x (z i w))) :=
    ((hz.assigns.typed (.of_forall fun _ => hx)).map (fun _ => g)).mono (r j).narrow
  have hh' : W.At (up (r j).t) (fun i w => f (x (z i w))) :=
    (World.sees_tap.mp hz).2.cool (by simpa using ht)
  have hh : W.At (up (r j).t) (fun i w => modO (r j).m (g (x (z i w)))) :=
    hh'.of_factors
      (.of_forall fun i a b h => he _ _ h)
  have h₀ : W.At 0 (fun i w => g (x (z i w))) :=
    hz.assigns.zero.map (fun _ z => g (x z))
  have hu : W.HasTapMod (.full c.I) (r j).t (r j).m (fun i w => g (x (z i w))) := by
    rw [World.hasTapMod_iff_mod (c:=.full c.I) hg h₀]
    simp only [Cut.full,Probe.mask_self]
    exact World.has_tap.mpr ⟨hg.map _,hh⟩
  exact hu.change hg c.le

theorem coded_calibration [Profiles] [Finite Z] [AddCommGroup Z]
    (B : WindowPrice.System K) {I : Type} [Fintype I] (σ : M → I → 𝓞 K) (hσ : Function.Injective σ)
    {m : ℕ} [NeZero m] (φ : Z →+ (I → ModO K m))
    (hp : Function.Surjective φ) (he : ∀ z i, φ (f z) i = modO m (σ z i))
    {d b : ℝ} (hd : d ≤ T) (V : Test K A) (hc : Coded f r T)
    (hl : b + J.mass*T*log (Nat.card Z) ≤ B.C.cost (V + outputs r hx)) :
    b + J.mass * (d * log (Nat.card Z) + (T-d) * log (Nat.card (I → ModO K m))) ≤
      B.C.cost (V + tray (hx.post σ) 0 d + tray (hx.post σ) m T) := by
  refine full B φ hp (hx.post f) hd (V:=V) ?_ ?_ ?_ ?_ hl
  · exact le_trans le_self_add le_self_add
  · intro L
    rw [Test.read_add,Test.read_add]
    refine le_trans ?_ (le_sup_right.trans le_sup_left)
    refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,?_⟩
    have ha := (World.sees_tap.mp (hz.mono (literal_le (hx.post σ) id))).2
    exact ha.of_factors (.of_forall fun i u w h => congrArg f (hσ h))
  · intro L
    have hφ : φ ∘ (f ∘ x) = fun z i => modO m (σ (x z) i) := funext fun z => funext (he (x z))
    rw [Test.read_add,hφ]
    exact (prefix_le (hx.post σ)).trans le_sup_right
  intro L
  rw [Test.read_add]
  exact sup_le_sup le_rfl (coded_le hx f r hc)

end
end Erdos137.Scalar.Frame.Cold.Prior
