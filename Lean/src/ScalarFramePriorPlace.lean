import ScalarFramePriorFragment
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter
open Real (log sqrt)
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {κ : ℝ} {L : ScaledModel v κ}
  {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}

  {F : Type} [Field F] [Finite F] {n : ℕ} {t : ℝ}

  {x : X → Fin n → F} {y : Y → Fin n → F} (a : Angle)


open Shadow Jets
variable {m : ℕ} {G : Type} [AddCommGroup G] [Finite G]
  {W : World L.series} {J : Cut}

theorem send_vector (g : Vec K m →+ G) {u : W.Val (fun _ => Vec K m)}
    (hu : ∀ j, W.HasTapMod J t 0 (fun i w => u i w j)) :
    W.Has (mask J.I J.J t G) (fun i w => g (u i w)) := by
  have he : (fun i w => g (u i w)) =
      ∑ j : Fin m, (fun i w => g (Pi.single j (u i w j))) := by
    funext i w
    rw [Finset.sum_apply,Finset.sum_apply,← map_sum,Finset.univ_sum_single]
  rw [he]
  exact World.has_sum fun j _ => (hu j).send_exact
    (fun _ => g.comp (AddMonoidHom.single (fun _ : Fin m => 𝓞 K) j))

variable {S : Type} [Finite S] (b : Module.Basis S ℤ (𝓞 K))
    {H ℓ : ℝ} {f : X × Y → Vec K m}
    (hf : (A.prod B).Typed (output a).I f)
    (hh : 0 ≤ H) (hs : 0 ≤ ℓ)

theorem fragment_place (L : ScaledModel v κ) (g : Vec K m →+ (Fin (2*n) → F))
    (hc : ∀ u, g (f u) = convolve (x u.1) (y u.2)) (ht : t ≤ H) :
    Fragment a (place b hf hh hs) (g ∘ value b hf hh hs) L x y t := by
  intro W w hw
  have hr := (value_read b hf hh hs w (α:=1) (by rw [Test.scale_one];exact hw)).2
  rw [one_mul] at hr
  let r := fun i s => f ((place b hf hh hs).proj (w i s)) - value b hf hh hs (w i s)
  have hd := send_vector (W:=W) (u:=r) (J:=output a) (t:=t) g
    (fun j => (hr j).mono ht)
  exact hd.congr (.of_forall fun i => funext fun s => by simp [r,hc])

end
end Erdos137.Scalar.Frame.Cold.Prior
