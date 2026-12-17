import ScalarFramePriorCRT
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

theorem split_orbit (he : v.e = 1) (hf : v.f = 1) :
    Function.Injective fun g : Gal(K/ℚ) => (g • v).asIdeal := by
  intro g h hgh
  have hv : g • v = h • v := IsDedekindDomain.HeightOneSpectrum.ext hgh
  let u : PPlace K v.resPrime.val := ⟨v,rfl⟩
  have hc := u.card_fiber (PadicAlgCl v.resPrime.val)
  change _ = v.deg at hc
  rw [FinPlace.deg,he,hf,one_mul] at hc
  let t := g⁻¹ * h
  have htv : t • v = v := by
    rw [show t = g⁻¹ * h from rfl,mul_smul,← hv,inv_smul_smul]
  let σ := u.embedding
  have ht : PPlace.ofHom v.resPrime.val (σ.comp (t.symm : K →+* K)) = u := by
    apply (PPlace.ofHom_eq_iff _ _).mpr
    intro x
    have hu := (PPlace.ofHom_eq_iff _ _).mp u.ofHom_embedding (t.symm x)
    exact hu.trans ((FinPlace.abv_smul t v x).symm.trans
      (congrArg (fun w : FinPlace K => w.abv x) htv))
  have hs := (Nat.card_eq_one_iff_unique.mp hc).1
  have hh := congrArg Subtype.val (hs.allEq ⟨_,ht⟩ ⟨_,u.ofHom_embedding⟩)
  ext x
  have heq : t.symm x = x := σ.injective (congrArg (fun f : K →+* _ => f x) hh)
  change (h.symm (g x)) = x at heq
  simpa using congrArg h heq

variable {I : Type} [Fintype I]
def selectedStep (he : v.e = 1) (hf : v.f = 1) (g : I → Gal(K/ℚ))
    (hg : Function.Injective g) (mult : 𝓞 K)
    (hmult : Ideal.span {mult} = ∏ i, ((g i)⁻¹ • v).asIdeal) : Step v I where
  g := g
  distinct := fun _ _ hij => hg (inv_injective (split_orbit he hf hij))
  factor := mult
  principal := hmult

end
end Erdos137.Scalar.Frame.Cold.Prior
